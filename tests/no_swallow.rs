//! Integration tests for `#[no_swallow]` (`E0408`) and `#[allow_swallow = "..."]`
//! (`E0409` / `W0403`), including module inheritance across files, all 5 swallow patterns,
//! `Option` non-false-positives, inner-attribute handling, and `emit-rust` attribute stripping.

use std::path::{Path, PathBuf};
use std::process::Command;

fn write_files(name: &str, files: &[(&str, &str)]) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("no_swallow")
        .join(name);
    std::fs::create_dir_all(&dir).unwrap();
    for (rel, text) in files {
        let path = dir.join(rel);
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent).unwrap();
        }
        std::fs::write(path, text).unwrap();
    }
    dir
}

fn write(name: &str, text: &str) -> PathBuf {
    write_files(name, &[("main.rsfx", text)])
}

fn rsfx(dir: &Path, args: &[&str]) -> (bool, String, String) {
    let mut full = vec!["--work-dir", "work"];
    full.extend_from_slice(args);
    let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .current_dir(dir)
        .args(full)
        .output()
        .unwrap();
    (
        out.status.success(),
        String::from_utf8(out.stdout).unwrap(),
        String::from_utf8(out.stderr).unwrap(),
    )
}

#[test]
fn rejects_all_five_swallow_patterns_in_module_and_function_scopes() {
    let src = r#"
fn may_fail() -> Result<i32, String> { Ok(1) }

#[no_swallow]
mod strict {
    use super::may_fail;

    pub fn via_ok() -> Option<i32> { may_fail().ok() }
    pub fn via_ufcs_ok() -> Option<i32> { std::result::Result::ok(may_fail()) }
    pub fn via_unwrap_or() -> i32 { may_fail().unwrap_or(0) }
    pub fn via_ufcs_unwrap_or() -> i32 { Result::unwrap_or(may_fail(), 0) }
    pub fn via_unwrap_or_default() -> i32 { may_fail().unwrap_or_default() }
    pub fn via_ufcs_unwrap_or_default() -> i32 { Result::unwrap_or_default(may_fail()) }
    pub fn via_parse_unwrap_or(s: &str) -> i32 { s.parse::<i32>().unwrap_or(0) }
    pub fn via_unwrap_or_else() -> i32 { may_fail().unwrap_or_else(|_| 0) }
    pub fn via_ufcs_unwrap_or_else() -> i32 { Result::unwrap_or_else(may_fail(), |_| 0) }
    pub fn via_ext_unwrap_or_else() -> i32 { external_crate::call().unwrap_or_else(|_| 0) }
    pub fn via_let_wild() { let _ = may_fail(); }
    pub fn via_let_underscore() { let _ignored = may_fail(); }
    pub fn via_match_err_wild() -> i32 {
        match may_fail() {
            Ok(v) => v,
            Err(_) => 0,
        }
    }
    pub fn via_match_err_rest() -> i32 {
        match may_fail() {
            Ok(v) => v,
            Err(..) => 0,
        }
    }
    pub fn via_match_err_underscore() -> i32 {
        match may_fail() {
            Ok(v) => v,
            Err(_e) => 0,
        }
    }
    pub fn via_match_return_fallback() -> i32 {
        match may_fail() {
            Ok(v) => v,
            Err(_) => return 0,
        }
    }
    pub fn via_match_wildcard_arm() -> i32 {
        match may_fail() {
            Ok(v) => v,
            _ => 0,
        }
    }
    pub fn via_if_let_ok() {
        if let Ok(v) = may_fail() {
            let _n = v;
        }
    }

    pub mod nested {
        use super::super::may_fail;
        pub fn inherited_bad() -> i32 { may_fail().unwrap_or(0) }
    }
}

#[no_swallow]
fn standalone_bad() -> Option<i32> {
    may_fail().ok()
}

struct Worker;
impl Worker {
    #[no_swallow]
    fn method_bad(&self) -> i32 {
        may_fail().unwrap_or(0)
    }
}

fn main() {}
"#;
    let dir = write("all_five_patterns", src);
    let (ok, stdout, _) = rsfx(&dir, &["check", "main.rsfx"]);
    assert!(!ok, "{stdout}");

    for name in [
        "via_ok",
        "via_ufcs_ok",
        "via_unwrap_or",
        "via_ufcs_unwrap_or",
        "via_unwrap_or_default",
        "via_ufcs_unwrap_or_default",
        "via_parse_unwrap_or",
        "via_unwrap_or_else",
        "via_ufcs_unwrap_or_else",
        "via_ext_unwrap_or_else",
        "via_let_wild",
        "via_let_underscore",
        "via_match_err_wild",
        "via_match_err_rest",
        "via_match_err_underscore",
        "via_match_return_fallback",
        "via_match_wildcard_arm",
        "via_if_let_ok",
        "inherited_bad",
        "standalone_bad",
        "method_bad",
    ] {
        assert!(
            stdout
                .lines()
                .any(|l| l.contains("error[E0408]") && l.contains(name)),
            "expected E0408 for {name}, got:\n{stdout}"
        );
    }
}

#[test]
fn inherits_no_swallow_into_external_mod_file() {
    let dir = write_files(
        "multi_file",
        &[
            (
                "main.rsfx",
                r#"
#[no_swallow]
mod sub;

fn main() {}
"#,
            ),
            (
                "sub.rsfx",
                r#"
fn fallible() -> Result<i32, String> { Ok(1) }

pub fn bad_in_sub() -> i32 {
    fallible().unwrap_or(0)
}
"#,
            ),
        ],
    );
    let (ok, stdout, _) = rsfx(&dir, &["check", "main.rsfx"]);
    assert!(!ok, "{stdout}");
    assert!(
        stdout.lines().any(|l| l.contains("error[E0408]")
            && l.contains("sub.rsfx:")
            && l.contains("bad_in_sub")),
        "{stdout}"
    );
}

#[test]
fn does_not_false_positive_on_option_proper_handling_or_custom_enum() {
    let src = r#"
enum MyEnum {
    Ok(i32),
    Err(i32),
}

fn may_fail() -> Result<i32, String> { Ok(1) }
fn maybe() -> Option<i32> { Some(1) }

#[no_swallow]
mod clean {
    use super::{MyEnum, may_fail, maybe};

    pub fn option_methods() -> i32 {
        let a = maybe().unwrap_or(0);
        let b = maybe().unwrap_or_default();
        let c = maybe().unwrap_or_else(|| 0);
        a + b + c
    }

    pub fn unknown_zero_arg_closure() -> i32 {
        std::iter::empty::<i32>().next().unwrap_or_else(|| 0)
    }

    pub fn propagate() -> Result<i32, String> {
        let v = may_fail()?;
        Ok(v)
    }

    pub fn handle_bound_err() -> i32 {
        match may_fail() {
            Ok(v) => v,
            Err(e) => {
                let _n = e.len();
                0
            }
        }
    }

    pub fn diverge_on_err() -> i32 {
        match may_fail() {
            Ok(v) => v,
            Err(_) => panic!("fatal"),
        }
    }

    pub fn return_err_on_err() -> Result<i32, String> {
        match may_fail() {
            Ok(v) => Ok(v),
            Err(_) => return Err("wrapped".to_string()),
        }
    }

    pub fn tail_err_on_err() -> Result<i32, String> {
        match may_fail() {
            Ok(v) => Ok(v),
            Err(_) => Err("wrapped".to_string()),
        }
    }

    pub fn custom_enum_match(x: MyEnum) -> i32 {
        match x {
            MyEnum::Ok(v) => v,
            MyEnum::Err(_) => 0,
        }
    }

    pub fn if_let_ok_with_else() -> i32 {
        if let Ok(v) = may_fail() {
            v
        } else {
            panic!("handled in else")
        }
    }
}

fn main() {}
"#;
    let dir = write("no_false_positives", src);
    let (ok, stdout, _) = rsfx(&dir, &["check", "main.rsfx"]);
    assert!(ok && stdout == "OK\n", "{stdout}");
}

#[test]
fn allow_swallow_exempts_validates_warns_and_strips_on_emit() {
    let valid_src = r#"
fn may_fail() -> Result<i32, String> { Ok(1) }

#[no_swallow]
mod domain {
    use super::may_fail;

    #[allow_swallow = "best-effort fallback when cache misses"]
    pub fn cached_value() -> i32 {
        may_fail().unwrap_or(0)
    }
}

#[no_swallow]
#[allow_swallow = "intentional probe"]
fn probe() -> Option<i32> {
    may_fail().ok()
}

fn main() {
    let _ = domain::cached_value();
    let _ = probe();
}
"#;
    let dir = write("allow_swallow_valid", valid_src);
    let (ok, stdout, _) = rsfx(&dir, &["check", "main.rsfx"]);
    assert!(ok && stdout == "OK\n", "{stdout}");

    // `emit-rust` strips both `#[no_swallow]` and `#[allow_swallow = "..."]`.
    let (ok, emitted, stderr) = rsfx(&dir, &["emit-rust", "main.rsfx"]);
    assert!(ok && stderr.is_empty(), "{stderr}");
    assert!(!emitted.contains("no_swallow"), "{emitted}");
    assert!(!emitted.contains("allow_swallow"), "{emitted}");

    // Empty and malformed `#[allow_swallow]` produce E0409.
    let bad_src = r#"
fn may_fail() -> Result<i32, String> { Ok(1) }

#[no_swallow]
mod domain {
    use super::may_fail;

    #[allow_swallow = ""]
    pub fn empty_reason() -> i32 { may_fail().unwrap_or(0) }

    #[allow_swallow = "   "]
    pub fn blank_reason() -> i32 { may_fail().unwrap_or(0) }

    #[allow_swallow]
    pub fn bare_attr() -> i32 { may_fail().unwrap_or(0) }

    #[allow_swallow = 42]
    pub fn int_attr() -> i32 { may_fail().unwrap_or(0) }
}

fn main() {}
"#;
    let dir = write("allow_swallow_bad", bad_src);
    let (ok, stdout, _) = rsfx(&dir, &["check", "main.rsfx"]);
    assert!(!ok, "{stdout}");
    for name in ["empty_reason", "blank_reason", "bare_attr", "int_attr"] {
        assert!(
            stdout
                .lines()
                .any(|l| l.contains("error[E0409]") && l.contains(name)),
            "expected E0409 for {name}, got:\n{stdout}"
        );
    }

    // Out-of-scope, duplicate, and stale `#[allow_swallow]` produce W0403 without failing `check`.
    let warn_src = r#"
fn may_fail() -> Result<i32, String> { Ok(1) }

#[allow_swallow = "outside any no_swallow scope"]
pub fn outside_scope() -> i32 {
    may_fail().unwrap_or(0)
}

#[no_swallow]
mod domain {
    use super::may_fail;

    #[allow_swallow = "first reason"]
    #[allow_swallow = "second reason"]
    pub fn duplicated() -> i32 {
        may_fail().unwrap_or(0)
    }

    #[allow_swallow = "stale exemption"]
    pub fn stale() -> Result<i32, String> {
        let v = may_fail()?;
        Ok(v)
    }
}

fn main() {}
"#;
    let dir = write("allow_swallow_warn", warn_src);
    let (ok, stdout, _) = rsfx(&dir, &["check", "main.rsfx"]);
    assert!(ok, "{stdout}");
    for name in ["outside_scope", "duplicated", "stale"] {
        assert!(
            stdout
                .lines()
                .any(|l| l.contains("warning[W0403]") && l.contains(name)),
            "expected W0403 for {name}, got:\n{stdout}"
        );
    }
    assert!(stdout.ends_with("OK\n"), "{stdout}");
}

#[test]
fn inner_attributes_are_not_treated_as_outer_no_swallow_or_allow_swallow() {
    let src = r#"
fn may_fail() -> Result<i32, String> { Ok(1) }

fn inner_no_swallow() -> i32 {
    #![no_swallow]
    may_fail().unwrap_or(0)
}

#[no_swallow]
fn inner_allow_swallow() -> i32 {
    #![allow_swallow = "inner does not exempt"]
    may_fail().unwrap_or(0)
}

fn main() {}
"#;
    let dir = write("inner_attrs", src);
    let (ok, stdout, _) = rsfx(&dir, &["check", "main.rsfx"]);
    assert!(!ok, "{stdout}");
    // `inner_no_swallow` is NOT in a `#[no_swallow]` scope, so no E0408 for it.
    assert!(
        !stdout
            .lines()
            .any(|l| l.contains("error[E0408]") && l.contains("inner_no_swallow")),
        "{stdout}"
    );
    // `inner_allow_swallow` is NOT exempted by `#![allow_swallow = "..."]`, so E0408 fires.
    assert!(
        stdout
            .lines()
            .any(|l| l.contains("error[E0408]") && l.contains("inner_allow_swallow")),
        "{stdout}"
    );
}

/// Each function of `src` that swallows an error, as `(name, line)`; the line is the one marked
/// with `// HIT <name>`.
fn marked_lines(src: &str) -> Vec<(String, usize)> {
    src.lines()
        .enumerate()
        .filter_map(|(i, l)| {
            let (_, name) = l.split_once("// HIT ")?;
            Some((name.trim().to_string(), i + 1))
        })
        .collect()
}

#[test]
fn reports_each_reachable_fallback_at_its_own_line() {
    let src = r#"
fn may_fail() -> Result<i32, String> { Ok(1) }
fn may_fail_tuple() -> Result<i32, (i32, i32)> { Ok(1) }

#[no_swallow]
mod tricky {
    use super::{may_fail, may_fail_tuple};

    pub fn loop_break() -> i32 {
        match may_fail() {
            Ok(v) => v,
            Err(_) => { loop { break; } 0 } // HIT loop_break
        }
    }

    pub fn loop_break_value() -> i32 {
        match may_fail() {
            Ok(v) => v,
            Err(_) => loop { break 0; }, // HIT loop_break_value
        }
    }

    pub fn loop_break_or_panic(done: bool) -> i32 {
        match may_fail() {
            Ok(v) => v,
            Err(_) => { loop { if done { break; } panic!("x"); } 0 } // HIT loop_break_or_panic
        }
    }

    pub fn labeled_break() -> i32 {
        match may_fail() {
            Ok(v) => v,
            Err(_) => { 'a: loop { loop { break 'a; } } 0 } // HIT labeled_break
        }
    }

    pub fn labeled_block() -> i32 {
        match may_fail() {
            Ok(v) => v,
            Err(_) => 'a: { break 'a 0; } // HIT labeled_block
        }
    }

    pub fn return_before_panic(cond: bool) -> i32 {
        match may_fail() {
            Ok(v) => v,
            Err(_) => { if cond { return 0; } panic!("fatal"); } // HIT return_before_panic
        }
    }

    pub fn return_in_for() -> i32 {
        match may_fail() {
            Ok(v) => v,
            Err(_) => { for _i in 0..3 { return 0; } panic!("fatal"); } // HIT return_in_for
        }
    }

    pub fn return_in_let_else(o: Option<i32>) -> i32 {
        match may_fail() {
            Ok(v) => v,
            Err(_) => { let Some(_v) = o else { return 0 }; panic!("fatal"); } // HIT return_in_let_else
        }
    }

    pub fn typed_let_wild() {
        let _: Result<i32, String> = ext::call(); // HIT typed_let_wild
    }

    pub fn typed_let_named() {
        let _x: Result<i32, String> = ext::call(); // HIT typed_let_named
    }

    pub fn else_if_without_else(cond: bool) {
        if let Ok(_v) = may_fail() { // HIT else_if_without_else
        } else if cond {
        }
    }

    pub fn tuple_err() -> i32 {
        match may_fail_tuple() {
            Ok(v) => v,
            Err((_, _)) => 0, // HIT tuple_err
        }
    }

    pub fn or_pattern() -> i32 {
        match may_fail() {
            Ok(0) | Err(_) => 0, // HIT or_pattern
            Ok(v) => v,
        }
    }
}

fn main() {}
"#;
    let dir = write("reachable_fallbacks", src);
    let (ok, stdout, _) = rsfx(&dir, &["check", "main.rsfx"]);
    assert!(!ok, "{stdout}");
    let hits = marked_lines(src);
    for (name, line) in &hits {
        let place = format!("error[E0408] main.rsfx:{line}: function `{name}`");
        assert!(stdout.contains(&place), "no `{place}` in:\n{stdout}");
    }
    assert_eq!(
        stdout.matches("error[E0408]").count(),
        hits.len(),
        "{stdout}"
    );
}

#[test]
fn accepts_arms_that_always_diverge_and_known_custom_enums() {
    let src = r#"
fn may_fail() -> Result<i32, String> { Ok(1) }

enum MyEnum { Ok(i32), Err(i32) }

#[no_swallow]
mod strict {
    use super::may_fail;

    pub fn loop_that_panics(skip: bool) -> i32 {
        match may_fail() {
            Ok(v) => v,
            Err(_) => loop { if skip { continue; } panic!("x"); },
        }
    }

    pub fn break_inside_then_panic() -> i32 {
        match may_fail() {
            Ok(v) => v,
            Err(_) => { loop { break; } panic!("x"); }
        }
    }

    pub fn break_of_the_outer_loop() -> i32 {
        let mut n = 0;
        loop {
            match may_fail() {
                Ok(v) => n += v,
                Err(_) => break,
            }
        }
        n
    }

    pub fn every_branch_is_err(cond: bool) -> Result<i32, String> {
        match may_fail() {
            Ok(v) => Ok(v),
            Err(_) => { if cond { return Err("a".to_string()); } Err("b".to_string()) }
        }
    }
}

#[no_swallow]
mod imported_custom {
    use super::MyEnum;
    use super::MyEnum::{Err, Ok};

    pub fn custom(x: MyEnum) -> i32 {
        match x {
            Ok(v) => v,
            Err(_) => 0,
        }
    }
}

fn main() {}
"#;
    let dir = write("diverging_arms", src);
    let (ok, stdout, _) = rsfx(&dir, &["check", "main.rsfx"]);
    assert!(ok && stdout == "OK\n", "{stdout}");
}

#[test]
fn allow_swallow_diagnostics_report_source_line_numbers() {
    let src = r#"
fn may_fail() -> Result<i32, String> { Ok(1) }

#[no_swallow]
mod domain {
    use super::may_fail;

    #[allow_swallow = ""]
    pub fn empty_reason() -> i32 { may_fail().unwrap_or(0) }

    #[allow_swallow = "stale"]
    pub fn stale() -> i32 { 0 }
}

fn main() {}
"#;
    let dir = write("allow_swallow_lines", src);
    let (_, stdout, _) = rsfx(&dir, &["check", "main.rsfx"]);
    assert!(stdout.contains("error[E0409] main.rsfx:8:"), "{stdout}");
    assert!(stdout.contains("warning[W0403] main.rsfx:11:"), "{stdout}");
}

#[test]
fn emit_strips_allow_swallow_next_to_ensures() {
    let src = r#"
fn may_fail() -> Result<i32, String> { Ok(1) }

#[no_swallow]
#[allow_swallow = "a missing value counts as zero"]
fn floor_at_zero() -> i32
    ensures result >= 0
{
    may_fail().unwrap_or(0).max(0)
}

fn main() {
    let _n = floor_at_zero();
}
"#;
    let dir = write("allow_swallow_ensures", src);
    let (ok, stdout, _) = rsfx(&dir, &["check", "main.rsfx"]);
    assert!(ok && stdout == "OK\n", "{stdout}");
    let (ok, emitted, stderr) = rsfx(&dir, &["emit-rust", "main.rsfx"]);
    assert!(ok && stderr.is_empty(), "{stderr}");
    assert!(emitted.contains("fn floor_at_zero"), "{emitted}");
    assert!(!emitted.contains("_swallow"), "{emitted}");
}

/// Checks a program and asserts that it has exactly the marked errors: `// HIT <function>`, with
/// ` by <macro>` if the message names one.
fn assert_marked(name: &str, src: &str) {
    let src = format!("fn save() -> Result<u32, String> {{ Ok(1) }}\n{src}\nfn main() {{}}\n");
    let dir = write(name, &src);
    let (_, stdout, _) = rsfx(&dir, &["check", "main.rsfx"]);
    let found: Vec<(usize, &str, Option<&str>)> = stdout
        .lines()
        .filter_map(|line| {
            let rest = line.strip_prefix("error[E0408] main.rsfx:")?;
            let (at, message) = rest.split_once(": function `")?;
            let (function, message) = message.split_once('`')?;
            let by = message.split_once(" (in the expansion of `");
            let by = by.map(|(_, by)| by.trim_end_matches("!`)"));
            Some((at.parse().unwrap(), function, by))
        })
        .collect();
    let marked = marked_lines(&src);
    let marked: Vec<(usize, &str, Option<&str>)> = marked
        .iter()
        .map(|(mark, line)| match mark.split_once(" by ") {
            Some((function, by)) => (*line, function, Some(by)),
            None => (*line, mark.as_str(), None),
        })
        .collect();
    assert_eq!(found, marked, "{src}\n{stdout}");
    assert_eq!(stdout.matches("E0408").count(), marked.len(), "{stdout}");
    assert!(!stdout.contains("W0403"), "{stdout}");
}

#[test]
fn the_code_of_a_macro_call_is_checked_where_it_is_called() {
    assert_marked(
        "macro_calls",
        r#"
macro_rules! try_save { () => { let _ = save(); }; }
macro_rules! through { () => { try_save!(); }; }
macro_rules! no_error { () => { save().ok() }; }
macro_rules! saved { () => { save() }; }
macro_rules! fail { () => { panic!("not saved") }; }

#[no_swallow]
fn store() {
    try_save!(); // HIT store by try_save
}

#[no_swallow]
fn nested() {
    through!(); // HIT nested by through
}

#[no_swallow]
fn method_of_result() -> Option<u32> {
    no_error!() // HIT method_of_result by no_error
}

#[no_swallow]
fn value() -> u32 {
    let result = saved!();
    result.unwrap_or(0) // HIT value
}

#[no_swallow]
fn or_panic() -> u32 {
    match save() {
        Ok(n) => n,
        Err(_) => fail!(),
    }
}

struct Store;
impl Store {
    #[no_swallow]
    fn method(&self) {
        try_save!(); // HIT method by try_save
    }
}

#[no_swallow]
mod strict {
    use super::save;

    pub trait Saves {
        fn provided(&self) {
            through!(); // HIT provided by through
        }
    }
}

#[no_swallow]
#[allow_swallow = "saved again later"]
fn allowed() {
    try_save!();
}
"#,
    );
}

/// It is reported once, on its own line, also if the macro uses it twice.
#[test]
fn an_argument_is_checked_as_the_macro_uses_it() {
    assert_marked(
        "macro_arguments",
        r#"
macro_rules! twice { ($e:expr) => { ($e, $e) }; }
macro_rules! first { ($a:expr, $b:expr) => { $a }; }
macro_rules! or_zero { ($e:expr, $p:pat) => { match $e { Ok(n) => n, $p => 0 } }; }
macro_rules! no_error { ($e:expr) => { $e.ok() }; }

#[no_swallow]
fn used_twice() -> (Option<u32>, Option<u32>) {
    twice!(save().ok()) // HIT used_twice
}

#[no_swallow]
fn value() -> u32 {
    first!(
        save()
            .unwrap_or(0), // HIT value
        save().unwrap_or(1)
    )
}

#[no_swallow]
fn pattern() -> u32 {
    or_zero!(
        save(),
        Err(_) // HIT pattern
    )
}

#[no_swallow]
fn inner_call() -> (Option<u32>, Option<u32>) {
    twice!(
        no_error!(save()) // HIT inner_call by no_error
    )
}
"#,
    );
}

/// Two functions of the same text are reported on their own lines.
#[test]
fn functions_with_the_same_body_have_their_own_lines() {
    assert_marked(
        "macro_same_text",
        "macro_rules! try_save { () => { let _ = save(); }; }\n\
         #[no_swallow]\nfn one() { try_save!(); } // HIT one by try_save\n\
         #[no_swallow]\nfn two() { try_save!(); } // HIT two by try_save",
    );
}

/// `saved()` returns a `Result` only as the function of the module: a call of the variable is none.
#[test]
fn a_name_in_a_macro_is_the_variable_that_rustc_resolves_it_to() {
    assert_marked(
        "macro_variables",
        r#"
fn saved() -> Result<u32, String> { save() }
macro_rules! two { (def) => { let saved = || Some(1u32); }; (get) => { saved() }; }
macro_rules! bind { ($n:ident) => { let $n = || Some(1u32); }; }

// Neither call sees a variable of the other.
#[no_swallow]
fn sibling() -> u32 {
    two!(def);
    two!(get).unwrap_or(0) // HIT sibling
}

// The macro sees the variable that is in scope where it is defined.
#[no_swallow]
fn outer() -> u32 {
    let saved = || Some(1u32);
    macro_rules! get { () => { saved() }; }
    let saved = 2u32;
    get!().unwrap_or(saved)
}

// A variable after the definition is none for it.
#[no_swallow]
fn later() -> u32 {
    macro_rules! get { () => { saved() }; }
    let saved = 2u32;
    get!().unwrap_or(saved) // HIT later
}

// A variable that is named by an argument is in scope after the call.
#[no_swallow]
fn bound() -> u32 {
    bind!(saved);
    saved().unwrap_or(0)
}
"#,
    );
}

/// The first rule of `inner!` does not match the fragment that `outer!` passes on.
#[test]
fn a_fragment_that_is_passed_on_is_matched_as_in_rustc() {
    assert_marked(
        "macro_fragment",
        r#"
macro_rules! inner { (1) => { save().ok() }; ($e:expr) => { Some($e) }; }
macro_rules! outer { ($e:expr) => { inner!($e) }; }

#[no_swallow]
fn fragment() -> Option<u32> {
    outer!(1)
}

#[no_swallow]
fn token() -> Option<u32> {
    inner!(1) // HIT token by inner
}
"#,
    );
}

/// What the call generates is not known, or not for certain. The code around such a call in the code
/// of another macro is checked.
#[test]
fn a_call_that_is_not_expanded_for_certain_is_no_error() {
    assert_marked(
        "macro_uncertain",
        r#"
mod other {
    macro_rules! elsewhere { ($e:expr) => { let _ = $e; }; }
}
macro_rules! no_rule { (a) => { let _ = save(); }; }
macro_rules! calls_elsewhere { ($e:expr) => { let _ = $e; elsewhere!($e); }; }

#[no_swallow]
fn does_not_match() {
    no_rule!(b);
}

#[no_swallow]
fn by_name_only() {
    elsewhere!(save());
}

#[no_swallow]
fn in_a_macro() {
    calls_elsewhere!(save()); // HIT in_a_macro by calls_elsewhere
}
"#,
    );
}

/// `std::vec!` counts as a call that may be one of the `vec!` of the program.
#[test]
fn the_code_around_a_call_that_is_not_certain_is_checked() {
    assert_marked(
        "macro_around_uncertain",
        r#"
macro_rules! vec { ($e:expr) => { [$e] }; }
macro_rules! m { () => { { let _ = save(); std::vec![1u32] } }; }

#[no_swallow]
fn f() -> Vec<u32> {
    m!() // HIT f by m
}
"#,
    );
}

/// Each macro leaves the function, but its call stays in the body, so that this is not known.
#[test]
fn an_err_arm_with_a_call_that_stays_is_not_reported() {
    let call = |rules: &str, call: &str| {
        format!(
            "{rules}\n#[no_swallow]\nfn f() -> u32 {{\n    match save() {{\n        Ok(n) => n,\n        Err(_) => {call},\n    }}\n}}"
        )
    };
    let nested = "macro_rules! deep { () => { panic!(\"no\") }; (a $($t:tt)*) => { Some(deep!($($t)*)).unwrap_or(0) }; }";
    let renamed = "macro_rules! exit { () => { std::process::exit(1) }; }\nuse exit as leave;";
    // It is not known which names such a `use` imports.
    let uncertain = "macro_rules! imp { ($p:path) => { use $p; }; }\n\
                     macro_rules! fail { () => { panic!(\"no\") }; }\n\
                     mod n { #[allow(unused)] pub(crate) fn z() {} }\n\
                     imp!(crate::n::z);";
    let deep = format!("deep!({})", "a ".repeat(40));
    assert_marked("macro_exit_nested", &call(nested, &deep));
    assert_marked("macro_exit_renamed", &call(renamed, "leave!()"));
    assert_marked("macro_exit_uncertain", &call(uncertain, "fail!()"));
    assert_marked("macro_exit_block", &call(uncertain, "{ fail!(); }"));
    // The opt-out may be necessary.
    let allowed = call(renamed, "leave!()");
    let allowed = allowed.replace(
        "#[no_swallow]",
        "#[no_swallow]\n#[allow_swallow = \"it exits\"]",
    );
    assert_marked("macro_exit_allowed", &allowed);
}

/// A macro of the standard library goes on, also where a `use` may import any name.
#[test]
fn an_err_arm_that_only_prints_is_reported() {
    let print = "\
#[no_swallow]
fn f() {
    match save() {
        Ok(_) => {}
        Err(_) => println!(\"not saved\"), // HIT f
    }
}
";
    assert_marked("macro_print", print);
    let import = "macro_rules! imp { ($p:path) => { use $p; }; }\n\
                  mod n { #[allow(unused)] pub(crate) fn z() {} }\n\
                  imp!(crate::n::z);\n";
    assert_marked("macro_print_use", &format!("{import}{print}"));
}
