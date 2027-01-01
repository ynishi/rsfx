//! Integration tests for the opt-outs (`#[no_contract]`, `#[allow_swallow]`,
//! `#[allow_wildcard_match]`) in Rust that rsfx passes through: the `impl` of a trait, a default
//! method, an `extern "C" fn`, and a function without a body.

use std::path::Path;
use std::process::Command;

fn rsfx(name: &str, command: &str, files: &[(&str, &str)]) -> (bool, String) {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("opt_outs")
        .join(name);
    std::fs::create_dir_all(&dir).unwrap();
    for (file, text) in files {
        std::fs::write(dir.join(file), text).unwrap();
    }
    let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .current_dir(&dir)
        .args(["--work-dir", "work", command, "main.rsfx"])
        .output()
        .unwrap();
    let said = String::from_utf8(out.stdout).unwrap();
    (out.status.success(), said)
}

fn check(name: &str, program: &str) -> (bool, String) {
    rsfx(name, "check", &[("main.rsfx", program)])
}

/// Asserts that `rsfx check` accepts the program and reports nothing.
fn assert_clean(name: &str, program: &str) {
    let (ok, said) = check(name, program);
    assert!(ok && said.trim() == "OK", "{said}");
}

/// The line of `src` that ends with `// @<mark>`.
fn line_of(src: &str, mark: &str) -> usize {
    let mark = format!("// @{mark}");
    let at = src
        .lines()
        .position(|line| line.trim_end().ends_with(&mark));
    1 + at.unwrap()
}

fn assert_reported(said: &str, src: &str, mark: &str, code: &str, message: &str) {
    let severity = if code.starts_with('W') {
        "warning"
    } else {
        "error"
    };
    let line = line_of(src, mark);
    let start = format!("{severity}[{code}] main.rsfx:{line}: ");
    let found = said
        .lines()
        .any(|one| one.starts_with(&start) && one.contains(message));
    assert!(found, "no `{start}..{message}` in:\n{said}");
}

const SWALLOW_IN_A_TRAIT_IMPL: &str = r#"
fn save() -> Result<(), String> with {} {
    Ok(())
}

trait Go {
    fn go(&self);
}

struct Job;

#[no_swallow]
mod jobs {
    use super::*;

    impl Go for Job {
        #[allow_swallow = "best effort"]
        fn go(&self) {
            let _ = save();
        }
    }
}

fn main() {}
"#;

const WILDCARD_IN_A_TRAIT_IMPL: &str = r#"
pub enum Token {
    Ident,
    Number,
}

trait Go {
    fn go(&self, token: Token) -> u8;
}

struct Job;

#[no_wildcard_match]
mod jobs {
    use super::*;

    impl Go for Job {
        #[allow_wildcard_match = "only identifiers count"]
        fn go(&self, token: Token) -> u8 {
            match token {
                Token::Ident => 1,
                _ => 0,
            }
        }
    }
}

fn main() {}
"#;

#[test]
fn a_method_in_the_impl_of_a_trait_can_opt_out() {
    assert_clean("impl_swallow", SWALLOW_IN_A_TRAIT_IMPL);
    assert_clean("impl_wildcard", WILDCARD_IN_A_TRAIT_IMPL);
}

#[test]
fn other_functions_that_rsfx_passes_through_can_opt_out() {
    let src = r#"
pub enum Token { Ident, Number }

fn save() -> Result<(), String> { Ok(()) }

pub struct Job;

#[require_contracts]
#[no_swallow]
#[no_wildcard_match]
mod jobs {
    use super::*;

    pub trait Provided {
        #[allow_swallow = "best effort"]
        #[allow_wildcard_match = "only identifiers count"]
        fn provided(&self, token: Token) -> u8 {
            let _ = save();
            match token { Token::Ident => 1, _ => 0 }
        }
    }

    #[effect]
    pub trait Port {
        fn get(&self) -> u8;

        #[allow_swallow = "best effort"]
        #[allow_wildcard_match = "only identifiers count"]
        fn count(&self, token: Token) -> u8 {
            let _ = save();
            match token { Token::Ident => 1, _ => 0 }
        }
    }

    #[no_contract = "called from C"]
    #[allow_swallow = "best effort"]
    #[allow_wildcard_match = "only identifiers count"]
    pub extern "C" fn from_c(number: u8) -> u8 {
        let _ = save();
        let token = if number == 0 { Token::Ident } else { Token::Number };
        match token { Token::Ident => 1, _ => 0 }
    }

    impl Job {
        #[no_contract = "called from C"]
        #[allow_swallow = "best effort"]
        #[allow_wildcard_match = "only identifiers count"]
        pub extern "C" fn method(number: u8) -> u8 {
            let _ = save();
            let token = if number == 0 { Token::Ident } else { Token::Number };
            match token { Token::Ident => 1, _ => 0 }
        }
    }
}

fn main() {}
"#;
    assert_clean("passed_through", src);
}

#[test]
fn an_opt_out_in_a_trait_impl_is_checked() {
    let src = r#"
pub enum Token { Ident, Number }

fn save() -> Result<(), String> { Ok(()) }

trait Go {
    fn unneeded(&self);
    fn empty(&self, token: Token) -> u8;
    fn malformed(&self, token: Token) -> u8;
    fn twice(&self, token: Token) -> u8;
    fn exempt(&self);
    fn bare(&self);
}

struct Job;

#[no_swallow]
#[no_wildcard_match]
mod jobs {
    use super::*;

    impl Go for Job {
        #[allow_swallow = "one"] // @unneeded_swallow
        #[allow_wildcard_match = "one"] // @unneeded_wildcard
        fn unneeded(&self) {}

        #[allow_swallow = ""] // @empty_swallow
        #[allow_wildcard_match = " "] // @empty_wildcard
        fn empty(&self, token: Token) -> u8 {
            let _ = save(); // @empty_discard
            match token {
                Token::Ident => 1,
                _ => 0, // @empty_arm
            }
        }

        #[allow_swallow] // @malformed_swallow
        #[allow_wildcard_match = 42] // @malformed_wildcard
        fn malformed(&self, token: Token) -> u8 {
            let _ = save(); // @malformed_discard
            match token {
                Token::Ident => 1,
                _ => 0, // @malformed_arm
            }
        }

        #[allow_swallow = "one"]
        #[allow_swallow = "two"] // @twice_swallow
        #[allow_wildcard_match = "one"]
        #[allow_wildcard_match = "two"] // @twice_wildcard
        fn twice(&self, token: Token) -> u8 {
            let _ = save();
            match token { Token::Ident => 1, _ => 0 }
        }

        #[allow_swallow = "best effort"]
        fn exempt(&self) {
            let _ = save();
        }

        fn bare(&self) {
            let _ = save(); // @bare_discard
        }
    }
}

fn main() {}
"#;
    let (ok, said) = check("impl_checked", src);
    assert!(!ok, "{said}");
    let expected = [
        ("unneeded_swallow", "W0403", "body contains no error"),
        ("unneeded_wildcard", "W0404", "body contains no match"),
        ("empty_swallow", "E0409", "non-empty reason"),
        ("empty_wildcard", "E0411", "non-empty reason"),
        ("empty_discard", "E0408", "function `empty`"),
        ("empty_arm", "E0410", "function `empty`"),
        ("malformed_swallow", "E0409", "malformed"),
        ("malformed_wildcard", "E0411", "malformed"),
        ("malformed_discard", "E0408", "function `malformed`"),
        ("malformed_arm", "E0410", "function `malformed`"),
        ("twice_swallow", "W0403", "duplicate"),
        ("twice_wildcard", "W0404", "duplicate"),
        ("bare_discard", "E0408", "function `bare`"),
    ];
    for (mark, code, message) in expected {
        assert_reported(&said, src, mark, code, message);
    }
    let reported = said.lines().filter(|line| line.contains("] main.rsfx:"));
    assert_eq!(reported.count(), expected.len(), "{said}");
}

#[test]
fn an_opt_out_is_checked_where_the_program_has_no_mark() {
    let src = r#"
trait Go {
    fn go(&self);
}

struct Job;

impl Go for Job {
    #[allow_swallow = "not in a scope"] // @swallow
    #[allow_wildcard_match = "not in a scope"] // @wildcard
    fn go(&self) {}
}

fn main() {}
"#;
    let (ok, said) = check("no_mark", src);
    assert!(ok, "{said}");
    assert_reported(&said, src, "swallow", "W0403", "not in a `#[no_swallow]`");
    let message = "not in a `#[no_wildcard_match]`";
    assert_reported(&said, src, "wildcard", "W0404", message);
}

/// Each program has its opt-outs in one kind of item only, so that no other item leads to them.
#[test]
fn an_opt_out_without_a_mark_is_checked_in_each_kind_of_item() {
    let effect_trait = r#"
#[effect]
pub trait Port {
    #[allow_swallow = "no body"] // @swallow
    #[allow_wildcard_match = "no body"] // @wildcard
    fn get(&self) -> u8;
}

fn main() {}
"#;
    let member = r#"
pub struct Job;

impl Job {
    #[allow_swallow = "not in a scope"] // @swallow
    #[allow_wildcard_match = "not in a scope"] // @wildcard
    pub extern "C" fn run() {}
}

fn main() {}
"#;
    for (name, src) in [("effect_trait", effect_trait), ("member", member)] {
        let (ok, said) = check(name, src);
        assert!(ok, "{said}");
        assert_reported(&said, src, "swallow", "W0403", "`#[no_swallow]`");
        assert_reported(&said, src, "wildcard", "W0404", "`#[no_wildcard_match]`");
    }
}

#[test]
fn a_function_without_a_body_needs_no_opt_out() {
    let declarations = r#"
pub trait Plain {
    #[allow_swallow = "no body"] // @plain_swallow
    fn a(&self);
    #[allow_wildcard_match = "no body"] // @plain_wildcard
    fn b(&self);
    #[allow_swallow] // @plain_malformed
    fn c(&self);
    #[allow_wildcard_match = ""] // @plain_empty
    fn d(&self);
}

#[effect]
pub trait Port {
    #[allow_swallow = "no body"] // @port_swallow
    fn get(&self) -> u8;
    #[allow_wildcard_match = "no body"] // @port_wildcard
    fn put(&self);
}

unsafe extern "C" {
    #[allow_swallow = "no body"] // @extern_swallow
    pub fn getpid() -> i32;
    #[allow_wildcard_match = "no body"] // @safe_wildcard
    pub safe fn abs(x: i32) -> i32;
}
"#;
    let main = "mod decls;\n\nfn main() {}\n";
    let files = [("main.rsfx", main), ("decls.rsfx", declarations)];
    let (ok, said) = rsfx("declarations", "check", &files);
    assert!(!ok, "{said}");
    let swallow = "not subject to `#[no_swallow]`";
    let wildcard = "not subject to `#[no_wildcard_match]`";
    for (mark, start, message) in [
        ("plain_swallow", "warning[W0403]", swallow),
        ("plain_wildcard", "warning[W0404]", wildcard),
        ("plain_malformed", "error[E0409]", "malformed"),
        ("plain_empty", "error[E0411]", "non-empty reason"),
        ("port_swallow", "warning[W0403]", swallow),
        ("port_wildcard", "warning[W0404]", wildcard),
        ("extern_swallow", "warning[W0403]", swallow),
        ("safe_wildcard", "warning[W0404]", wildcard),
    ] {
        let line = line_of(declarations, mark);
        let start = format!("{start} decls.rsfx:{line}: ");
        let found = said
            .lines()
            .any(|one| one.starts_with(&start) && one.contains(message));
        assert!(found, "no `{start}..{message}` in:\n{said}");
    }
}

/// Every kind of function that rsfx passes through, each with all the opt-outs on its line.
/// `{n}` makes the names of a copy distinct.
const EVERY_KIND: &str = r#"
pub struct Job{n};

pub trait Go{n} {
    #[no_contract = "x"] #[allow_swallow = "x"] #[allow_wildcard_match = "x"] fn declared(&self);
    #[no_contract = "x"] #[allow_swallow = "x"] #[allow_wildcard_match = "x"] fn provided(&self) {}
}

impl Go{n} for Job{n} {
    #[no_contract = "x"] #[allow_swallow = "x"] #[allow_wildcard_match = "x"] fn declared(&self) {}
}

impl Job{n} {
    #[no_contract = "x"] #[allow_swallow = "x"] #[allow_wildcard_match = "x"] pub extern "C" fn method() {}
}

#[effect]
pub trait Port{n} {
    #[no_contract = "x"] #[allow_swallow = "x"] #[allow_wildcard_match = "x"] fn get(&self) -> u8;
    #[no_contract = "x"] #[allow_swallow = "x"] #[allow_wildcard_match = "x"] fn twice(&self) -> u8 { 2 }
}

#[no_contract = "x"] #[allow_swallow = "x"] #[allow_wildcard_match = "x"] pub extern "C" fn from_c{n}() {}

unsafe extern "C" {
    #[no_contract = "x"] #[allow_swallow = "x"] #[allow_wildcard_match = "x"] pub fn declared_in_c{n}();
}
"#;

#[test]
fn every_opt_out_that_is_left_out_is_read() {
    let nested = EVERY_KIND.replace("{n}", "Inner");
    let src = format!(
        "{}\nmod inner {{\n{nested}\n}}\n\nfn main() {{}}\n",
        EVERY_KIND.replace("{n}", "")
    );
    let (ok, said) = check("every_kind", &src);
    assert!(ok, "{said}");
    let marked = src.lines().enumerate();
    for (at, _) in marked.filter(|(_, line)| line.contains("#[no_contract")) {
        for code in ["W0402", "W0403", "W0404"] {
            let start = format!("warning[{code}] main.rsfx:{}: ", at + 1);
            let found = said.lines().any(|one| one.starts_with(&start));
            assert!(found, "no `{start}` in:\n{said}");
        }
    }

    let (ok, rust) = rsfx("every_kind", "emit-rust", &[("main.rsfx", &src)]);
    assert!(ok, "{rust}");
    for name in ["no_contract", "allow_swallow", "allow_wildcard_match"] {
        assert!(!rust.contains(name), "{rust}");
    }
}

#[test]
fn an_opt_out_that_a_macro_generates_is_left_to_rustc() {
    let src = r#"
trait Go {
    fn go(&self);
}

struct Job;

#[no_swallow]
mod jobs {
    use super::*;

    macro_rules! member {
        () => {
            impl Go for Job {
                #[allow_swallow = "not read"]
                fn go(&self) {}
            }
        };
    }
    member!();
}

fn main() {}
"#;
    let (ok, said) = check("generated", src);
    assert!(!ok, "{said}");
    assert!(
        said.contains("cannot find attribute `allow_swallow`") && !said.contains("W0403"),
        "{said}"
    );
}

#[test]
fn an_opt_out_without_a_body_that_a_macro_generates_is_left_to_rustc() {
    let src = r#"
#[no_swallow]
mod jobs {
    macro_rules! declare {
        () => {
            pub trait Go {
                #[allow_swallow = "not read"]
                fn go(&self);
            }
        };
    }
    declare!();
}

fn main() {}
"#;
    let (ok, said) = check("generated_trait", src);
    assert!(!ok, "{said}");
    assert!(
        said.contains("cannot find attribute `allow_swallow`") && !said.contains("W0403"),
        "{said}"
    );
}

#[test]
fn an_opt_out_is_checked_in_code_that_rustc_leaves_out() {
    let src = r#"
trait Go {
    fn go(&self);
}

struct Job;

#[cfg(test)]
impl Go for Job {
    #[allow_swallow] // @malformed
    fn go(&self) {}
}

fn main() {}
"#;
    let (ok, said) = check("cfg_test", src);
    assert!(!ok, "{said}");
    assert_reported(&said, src, "malformed", "E0409", "malformed");
}
