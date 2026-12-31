//! The exact `rsfx check` diagnostics for the opt-outs that take a reason (`#[allow_swallow]`,
//! `#[no_contract]`) and for the scope of `#[no_alloc]`: these checks share code, and a test that
//! looks only for the diagnostic code would miss a swapped message.

use std::path::Path;
use std::process::Command;

fn check(name: &str, files: &[(&str, &str)]) -> String {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("scoped_rules")
        .join(name);
    std::fs::create_dir_all(&dir).unwrap();
    for (file, text) in files {
        std::fs::write(dir.join(file), text).unwrap();
    }
    let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .current_dir(&dir)
        .args(["--work-dir", "work", "check", "main.rsfx"])
        .output()
        .unwrap();
    String::from_utf8(out.stdout).unwrap()
}

#[test]
fn allow_swallow_opt_outs() {
    let src = r#"
fn may_fail() -> Result<i32, String> { Ok(1) }

#[no_swallow]
mod strict {
    use super::may_fail;

    #[allow_swallow = "a fallback is fine"]
    pub fn exempt() -> i32 { may_fail().unwrap_or(0) }

    #[allow_swallow = " "]
    pub fn empty() -> i32 { may_fail().unwrap_or(0) }

    #[allow_swallow]
    pub fn malformed() -> i32 { may_fail().unwrap_or(0) }

    #[allow_swallow = "one"]
    #[allow_swallow = "two"]
    pub fn duplicate() -> i32 { may_fail().unwrap_or(0) }

    #[allow_swallow = "one"]
    pub fn unused() -> i32 { 0 }

    #[allow_swallow = "one"]
    #[allow_swallow = "two"]
    pub fn duplicate_and_unused() -> i32 { 0 }

    #[allow_swallow = ""]
    #[allow_swallow = "one"]
    pub fn empty_then_valid() -> i32 { may_fail().unwrap_or(0) }
}

#[allow_swallow = "one"]
#[allow_swallow = "two"]
fn out_of_scope() -> i32 { may_fail().unwrap_or(0) }

struct Holder;

impl Holder {
    #[no_swallow]
    #[allow_swallow]
    fn method(&self) -> i32 { may_fail().unwrap_or(0) }
}

fn main() {}
"#;
    insta::assert_snapshot!(check("allow_swallow", &[("main.rsfx", src)]));
}

#[test]
fn an_opt_out_is_checked_where_no_function_is_in_scope() {
    let src = r#"
#[allow_swallow = "one"]
fn out_of_scope() -> i32 { 0 }

fn main() {}
"#;
    insta::assert_snapshot!(check("opt_out_alone", &[("main.rsfx", src)]));
}

#[test]
fn no_contract_opt_outs() {
    let src = r#"
#[require_contracts]
mod strict {
    #[no_contract = "plain wiring"]
    pub fn exempt(x: i32) -> i32 { x }

    #[no_contract = " "]
    pub fn empty(x: i32) -> i32 { x }

    #[no_contract]
    pub fn malformed(x: i32) -> i32 { x }

    #[no_contract = "one"]
    #[no_contract = "two"]
    pub fn duplicate(x: i32) -> i32 { x }

    #[no_contract = "one"]
    #[no_contract = "two"]
    pub fn contracted(x: i32) -> i32
        ensures result == x
    {
        x
    }

    #[no_contract = "one"]
    fn private(x: i32) -> i32 { x }
}

#[no_contract = "one"]
#[no_contract = "two"]
fn out_of_scope(x: i32) -> i32 { x }

fn main() {}
"#;
    insta::assert_snapshot!(check("no_contract", &[("main.rsfx", src)]));
}

#[test]
fn no_alloc_scope() {
    let main = r#"
#[no_alloc]
mod hot {
    pub fn direct() -> Vec<i32> { vec![1] }

    pub mod inner {
        pub fn inherited() -> Vec<i32> { vec![1] }
    }

    pub mod filed;
}

mod cold {
    pub fn free() -> Vec<i32> { vec![1] }

    #[no_alloc]
    pub fn marked() -> Vec<i32> { vec![1] }
}

struct Holder;

impl Holder {
    #[no_alloc]
    fn method(&self) -> Vec<i32> { vec![1] }
}

fn main() {}
"#;
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("scoped_rules/no_alloc/hot");
    std::fs::create_dir_all(dir).unwrap();
    let filed = "pub fn in_a_file() -> Vec<i32> { vec![1] }\n";
    insta::assert_snapshot!(check(
        "no_alloc",
        &[("main.rsfx", main), ("hot/filed.rsfx", filed)]
    ));
}

#[test]
fn strict_rules_example_passes_and_needs_each_attribute() {
    let example = include_str!("../examples/strict_rules.rsfx");
    let check_source = |name: &str, text: &str| check(name, &[("main.rsfx", text)]);
    assert_eq!(check_source("example", example), "OK\n");

    let hidden = check_source(
        "example_hides",
        &example.replace("Load::High => 5", "_ => 5"),
    );
    assert!(
        hidden.contains("error[E0410]") && hidden.contains("hides `Load::High`"),
        "{hidden}"
    );
    let without = |attribute: &str| -> String {
        let lines = example.lines().filter(|line| !line.contains(attribute));
        lines.map(|line| format!("{line}\n")).collect()
    };
    let bare = check_source("example_no_reason", &without("#[no_contract"));
    assert!(
        bare.contains("error[E0403]") && bare.contains("`width`"),
        "{bare}"
    );
    let bare = check_source("example_swallows", &without("#[allow_swallow"));
    assert!(
        bare.contains("error[E0408]") && bare.contains("`width`"),
        "{bare}"
    );
}

/// A function with an ABI cannot have a contract, so a public one needs the opt-out, which is
/// checked as on any other function.
#[test]
fn extern_functions_and_their_no_contract() {
    let src = r#"
#[require_contracts]
mod strict {
    pub struct S;

    #[no_contract = "called from C"]
    pub extern "C" fn exempt(x: i32) -> i32 { x }

    pub extern "C" fn bare(x: i32) -> i32 { x }

    impl S {
        #[no_contract = "called from C"]
        pub extern "C" fn exempt_method() {}

        pub unsafe extern "C" fn bare_method() {}

        extern "C" fn private() {}
    }

    #[no_contract = " "]
    pub extern "C" fn empty() {}

    #[no_contract]
    pub extern "C" fn malformed() {}

    #[no_contract = "private"]
    extern "C" fn unneeded() {}

    macro_rules! make {
        ($name:ident) => {
            #[no_contract = "not read"]
            pub extern "C" fn $name() {}
        };
    }
    make!(generated);

    macro_rules! member {
        () => {
            #[no_contract = "not read"]
            pub extern "C" fn generated_method() {}
        };
    }
    impl S {
        member!();
    }
}

#[no_contract = "out of scope"]
pub extern "C" fn outside() {}

pub trait T {
    #[no_contract = "out of scope"]
    fn provided(&self) {}
}

unsafe extern "C" {
    pub fn declared(x: i32) -> i32;
}

fn main() {}
"#;
    insta::assert_snapshot!(check("extern_no_contract", &[("main.rsfx", src)]));
}

/// A function without a body has no contract obligation, so its opt-out is never needed.
#[test]
fn no_contract_of_functions_without_a_body() {
    let src = r#"
#[require_contracts]
mod strict {
    pub trait Plain {
        #[no_contract = "no body"]
        fn valid(&self);
        #[no_contract = " "]
        fn empty(&self);
        #[no_contract]
        fn malformed(&self);
        #[no_contract = "one"]
        #[no_contract = "two"]
        fn duplicate(&self);
        fn bare(&self);
    }
    #[effect]
    pub trait Port {
        #[no_contract = "no body"]
        fn get(&self) -> u8;
    }
    unsafe extern "C" {
        #[no_contract = "no body"]
        pub fn getpid() -> i32;
        #[no_contract = "no body"]
        pub safe fn abs(x: i32) -> i32;
    }
}
pub trait Outside {
    #[no_contract = "no body"]
    fn outside(&self);
}
fn main() {}
"#;
    let out = check("no_contract_without_body", &[("main.rsfx", src)]);
    let expected = [
        ("warning[W0402] main.rsfx:5: unnecessary", "valid"),
        ("error[E0407] main.rsfx:7: `#[no_contract]`", "empty"),
        ("error[E0407] main.rsfx:9: malformed", "malformed"),
        ("warning[W0402] main.rsfx:11: unnecessary", "duplicate"),
        ("warning[W0402] main.rsfx:12: duplicate", "duplicate"),
        ("warning[W0402] main.rsfx:18: unnecessary", "get"),
        ("warning[W0402] main.rsfx:22: unnecessary", "getpid"),
        ("warning[W0402] main.rsfx:24: unnecessary", "abs"),
        ("warning[W0402] main.rsfx:29: unnecessary", "outside"),
    ];
    for (start, name) in expected {
        let on = format!("on function `{name}`");
        assert!(
            out.lines()
                .any(|line| line.starts_with(start) && line.contains(&on)),
            "{start} {name}: {out}"
        );
    }
    let reported = out.lines().filter(|line| line.contains("no_contract"));
    assert_eq!(reported.count(), expected.len(), "{out}");
    assert!(!out.contains("E0403"), "{out}");
}

/// `rustc` reports the attribute of a function that a macro generates.
#[test]
fn no_contract_of_a_generated_function_without_a_body_is_not_read() {
    let src = r#"
macro_rules! member {
    () => {
        #[no_contract = "not read"]
        fn generated(&self);
    };
}
trait T {
    member!();
}
fn main() {}
"#;
    let out = check("no_contract_generated", &[("main.rsfx", src)]);
    assert!(
        out.contains("cannot find attribute `no_contract`") && !out.contains("W0402"),
        "{out}"
    );
}

/// `Self` in a member that rsfx passes through is the type of its `impl`.
#[test]
fn self_in_an_extern_method_is_the_type_of_the_impl() {
    let src = r#"
struct S;

impl S {
    fn say() with { Console } { println!("x") }

    pub extern "C" fn run() { Self::say() }
}

fn main() {}
"#;
    let out = check("extern_self", &[("main.rsfx", src)]);
    assert!(
        out.contains("error[E0101] main.rsfx:7: ") && out.contains("`Self::say`"),
        "{out}"
    );
}
