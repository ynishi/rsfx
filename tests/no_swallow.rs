//! Integration tests for `#[no_swallow]` (`E0408`) and `#[allow_swallow = "..."]`
//! (`E0409` / `W0403`), including module inheritance across files, all 5 swallow patterns,
//! `Option` non-false-positives, inner-attribute handling, and `emit-rust` attribute stripping.

use std::fmt::Write;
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

/// A module with a function for each of the methods that discard an error and each way to write the
/// call: as a method of `receiver`, and through each of `paths` with `first` as the argument that
/// the receiver is there. With `is_marked`, each function is marked as one with an error.
fn module_of_calls(
    module: &str,
    items: &str,
    receiver: &str,
    first: &str,
    paths: &[&str],
    is_marked: bool,
) -> String {
    let methods = [
        ("ok", ""),
        ("unwrap_or", "0"),
        ("unwrap_or_default", ""),
        ("unwrap_or_else", "|_| 0"),
    ];
    let mut text = format!("#[no_swallow]\nmod {module} {{\n{items}\n");
    for (method, args) in methods {
        let after = match args {
            "" => String::new(),
            args => format!(", {args}"),
        };
        let through = paths
            .iter()
            .map(|path| format!("{path}::{method}({first}{after})"));
        let calls = std::iter::once(format!("{receiver}.{method}({args})")).chain(through);
        for (at, call) in calls.enumerate() {
            let name = format!("{module}_{method}_{at}");
            let mark = match is_marked {
                true => format!(" // HIT {name}"),
                false => String::new(),
            };
            writeln!(text, "    pub fn {name}() {{ {call}; }}{mark}").unwrap();
        }
    }
    text + "}\n"
}

/// The function that is called tells whether an error is discarded, however the call is written. A
/// `Result` of another crate is taken for the one of the standard library, and one that the program
/// declares is not.
#[test]
fn a_result_is_told_by_what_the_call_leads_to() {
    let load = |of: &str| format!("    fn load() -> {of} {{ loop {{}} }}");
    let of_std = module_of_calls(
        "of_std",
        &format!(
            "    type Saved = std::result::Result<u32, u32>;\n    \
             use std::result::Result as Renamed;\n{}",
            load("Result<u32, u32>")
        ),
        "load()",
        "load()",
        &[
            "Result",
            "std::result::Result",
            "core::result::Result",
            "Saved",
            "Renamed",
            "<Result<u32, u32>>",
            "<(Result<u32, u32>)>",
            "<((std::result::Result<_, _>))>",
            "<(Saved)>",
        ],
        true,
    );
    // Its path is one into a module whose functions have an effect.
    let of_the_threads = module_of_calls(
        "of_the_threads",
        &format!(
            "    use std::thread;\n    use std::thread::Result as Joined;\n    \
             type Saved = std::thread::Result<u32>;\n{}",
            load("std::thread::Result<u32>")
        ),
        "load()",
        "load()",
        &[
            "std::thread::Result",
            "thread::Result",
            "Joined",
            "Saved",
            "Result",
            "<std::thread::Result<u32>>",
        ],
        true,
    );
    let of_a_use_of_the_threads = module_of_calls(
        "of_a_use_of_the_threads",
        &format!(
            "    use std::thread::Result;\n{}",
            load("std::thread::Result<u32>")
        ),
        "load()",
        "load()",
        &["Result", "<Result<u32>>"],
        true,
    );
    let of_a_glob_of_the_threads = module_of_calls(
        "of_a_glob_of_the_threads",
        &format!(
            "    use std::thread::*;\n{}",
            load("std::thread::Result<u32>")
        ),
        "load()",
        "load()",
        &["Result"],
        true,
    );
    let of_an_alias = module_of_calls(
        "of_an_alias",
        &format!("    type Saved = Result<u32, u32>;\n{}", load("Saved")),
        "load()",
        "load()",
        &["Saved", "Result", "std::result::Result", "<Saved>"],
        true,
    );
    let of_another_crate = module_of_calls(
        "of_another_crate",
        &format!(
            "    type Saved = anyhow::Result<u32>;\n{}",
            load("anyhow::Result<u32>")
        ),
        "load()",
        "load()",
        &[
            "anyhow::Result",
            "Result",
            "std::result::Result",
            "Saved",
            "<anyhow::Result<u32>>",
            "<Result<u32, _>>",
        ],
        true,
    );
    let of_a_use = module_of_calls(
        "of_a_use",
        &format!(
            "    use anyhow::Result;\n    use anyhow::Result as Renamed;\n{}",
            load("Result<u32>")
        ),
        "load()",
        "load()",
        &[
            "Result",
            "anyhow::Result",
            "std::result::Result",
            "Renamed",
            "<Result<u32>>",
        ],
        true,
    );
    let of_a_glob = module_of_calls(
        "of_a_glob",
        &format!("    use anyhow::*;\n{}", load("Result<u32>")),
        "load()",
        "load()",
        &["Result", "std::result::Result", "<Result<u32>>"],
        true,
    );
    let of_a_deref_target = module_of_calls(
        "of_a_deref_target",
        &format!(
            "    pub struct Held(Result<u32, u32>);\n    \
             impl std::ops::Deref for Held {{\n        \
             type Target = Result<u32, u32>;\n        \
             fn deref(&self) -> &Result<u32, u32> {{ &self.0 }}\n    \
             }}\n{}",
            load("Held")
        ),
        "load()",
        "*load()",
        &["Result", "std::result::Result", "<Result<u32, u32>>"],
        true,
    );
    let of_the_program = module_of_calls(
        "of_the_program",
        "    pub struct Result;\n    \
         impl Result {\n        \
         pub fn ok(self) {}\n        \
         pub fn unwrap_or(self, _other: u32) {}\n        \
         pub fn unwrap_or_default(self) {}\n        \
         pub fn unwrap_or_else(self, _other: fn(u32) -> u32) {}\n    \
         }\n    \
         type Saved = Result;\n    \
         use self::Result as Renamed;\n    \
         fn load() -> Result { Result }",
        "load()",
        "load()",
        &["Result", "Saved", "Renamed", "<Result>"],
        false,
    );
    let src = [
        of_std,
        of_the_threads,
        of_a_use_of_the_threads,
        of_a_glob_of_the_threads,
        of_an_alias,
        of_another_crate,
        of_a_use,
        of_a_glob,
        of_a_deref_target,
        of_the_program,
    ]
    .concat();
    assert_marked("written_calls", &src);
}

/// A method of a trait of the program or of a `Deref` target gives the type that is discarded, and a
/// method of the program that has the name of one of `Result` discards nothing.
#[test]
fn the_function_that_is_called_may_be_behind_a_trait_or_a_deref() {
    let src = r#"
type Saved = Result<u32, String>;

pub struct Store;
pub trait Saves { fn save(&self) -> Result<u32, String> { Ok(1) } }
impl Saves for Store {}

pub enum Outcome { Ok(u32), Err(u32) }
pub trait Reports { fn report(&self) -> Outcome { Outcome::Ok(1) } }
impl Reports for Store {}

pub struct Disk;
impl Disk { pub fn write(&self) -> Result<u32, String> { Ok(1) } }
pub struct Cache(Disk);
impl std::ops::Deref for Cache { type Target = Disk; fn deref(&self) -> &Disk { &self.0 } }

// Only this `Result` has an `ok` of the program.
pub trait Peek { fn ok(&self) -> u32; }
impl Peek for Result<u8, u8> { fn ok(&self) -> u32 { 0 } }

pub trait Lossy { fn lossy(self) -> Option<u32>; }

pub struct Doc;
impl other::Okay for Doc {}

#[no_swallow]
mod strict {
    use super::{Cache, Doc, Lossy, Saved, Saves, Store};
    use other::Okay;

    impl Lossy for Result<u32, u32> {
        fn lossy(self) -> Option<u32> { Self::ok(self) } // HIT lossy
    }

    pub fn through_an_alias() { Saved::ok(super::save()); } // HIT through_an_alias
    pub fn default_let(s: Store) { let _ = s.save(); } // HIT default_let
    pub fn default_match(s: Store) -> u32 { match s.save() { Ok(v) => v, _ => 0 } } // HIT default_match
    pub fn default_ok(s: Store) { s.save().ok(); } // HIT default_ok
    pub fn behind_let(c: Cache) { let _ = c.write(); } // HIT behind_let
    pub fn behind_match(c: Cache) -> u32 { match c.write() { Ok(v) => v, _ => 0 } } // HIT behind_match
    pub fn behind_ok(c: Cache) { c.write().ok(); } // HIT behind_ok

    // The method of the `Result` comes before that of the trait.
    pub fn of_the_value(r: Result<u8, u8>) { r.ok(); } // HIT of_the_value
    // That of the trait is called.
    pub fn of_the_reference(r: &Result<u8, u8>) -> u32 { r.ok() }
    // It is not known whether the reference is a `&mut`.
    pub fn of_either(all: Vec<Result<u8, u8>>) { for r in all.iter() { r.ok(); } } // HIT of_either

    pub fn of_a_type_of_the_body() {
        struct Page(Doc);
        impl std::ops::Deref for Page { type Target = Doc; fn deref(&self) -> &Doc { &self.0 } }
        Page(Doc).ok();
    }

    pub fn passed_to_an_iterator(all: Vec<Result<u32, u32>>) -> Vec<u32> {
        all.into_iter().filter_map(Result::ok).collect()
    }

    // The value is of an `enum` of the program, whose variants have the names.
    pub mod of_outcomes {
        use super::super::Outcome::{Err, Ok};
        use super::super::{Reports, Store};

        pub fn not_a_result(s: Store) -> u32 { match s.report() { Ok(v) => v, Err(_) => 0 } }
    }
}
"#;
    assert_marked("behind_traits_and_deref", src);
}

/// The type may have a method of the name from a trait, which is not certain, so what it
/// dereferences to is not looked at.
#[test]
fn a_method_that_a_trait_may_give_comes_before_the_deref_target() {
    let src = r#"
pub struct Outer(Result<u32, u32>);
impl std::ops::Deref for Outer {
    type Target = Result<u32, u32>;
    fn deref(&self) -> &Result<u32, u32> { &self.0 }
}

pub trait ByBound { fn unwrap_or(&self, other: u32) -> u32 { other } }
impl<T: Send> ByBound for T {}

pub trait InConst { fn ok(&self) {} }
const _: () = { impl InConst for Outer {} };

pub trait InFn { fn unwrap_or_else(&self, _other: fn(u32) -> u32) {} }
pub fn elsewhere() { impl InFn for Outer {} }

pub mod hidden {
    pub trait Unnamed { fn unwrap_or_default(&self) {} }
    impl Unnamed for super::Outer {}
}

#[no_swallow]
mod strict {
    use super::hidden::Unnamed as _;
    use super::{ByBound, InConst, InFn, Outer};

    pub fn by_a_bound(x: Outer) { x.unwrap_or(0); }
    pub fn by_an_impl_in_a_const(x: Outer) { x.ok(); }
    pub fn by_an_impl_in_a_fn(x: Outer) { x.unwrap_or_else(|_| 0); }
    pub fn by_a_use_without_a_name(x: Outer) { x.unwrap_or_default(); }

    // Shows that the program is checked.
    pub fn of_a_result() { super::save().ok(); } // HIT of_a_result
}
"#;
    assert_marked("before_the_deref_target", src);
}

/// A trait of the program with methods of the names of those that discard an error. An `impl` of it
/// takes `&self`, so it does not come before the methods of a `Result` that is a value.
const SAME_NAMES: &str = "
    pub trait Same {
        fn ok(&self) -> u32;
        fn unwrap_or(&self, other: u32) -> u32;
        fn unwrap_or_default(&self) -> u32;
        fn unwrap_or_else(&self, other: fn(u32) -> u32) -> u32;
        fn map_err(&self, other: fn(u32) -> u32) -> u32;
    }";

/// The members of an `impl` of [`SAME_NAMES`].
const OF_SAME_NAMES: &str = "{
        fn ok(&self) -> u32 { 1 }
        fn unwrap_or(&self, other: u32) -> u32 { other }
        fn unwrap_or_default(&self) -> u32 { 1 }
        fn unwrap_or_else(&self, other: fn(u32) -> u32) -> u32 { other(1) }
        fn map_err(&self, other: fn(u32) -> u32) -> u32 { other(1) }
    }";

/// That a trait of the program has a method of the name does not tell that a `Result` of another
/// crate has none: it is still taken for the one of the standard library.
#[test]
fn a_result_of_another_crate_has_its_own_methods_beside_those_of_a_trait() {
    // The `impl` is for the type itself, or for the one of the standard library.
    let modules = [
        ("of_its_own", "impl<T> Same for Result<T>"),
        ("of_std", "impl Same for std::result::Result<u32, u32>"),
    ];
    let src = modules.map(|(module, header)| {
        let items = format!(
            "    use anyhow::Result;\n{SAME_NAMES}\n    {header} {OF_SAME_NAMES}\n    \
             fn load() -> Result<u32> {{ loop {{}} }}\n    \
             pub fn {module}_chain() {{ load().map_err(|_| 0).ok(); }} // HIT {module}_chain"
        );
        let paths = ["Result", "anyhow::Result", "<Result<u32>>"];
        module_of_calls(module, &items, "load()", "load()", &paths, true)
    });
    assert_marked("beside_a_trait", &src.concat());
    // The `impl` for a reference comes first, and so does one that the path names.
    let src = format!(
        "#[no_swallow]\nmod strict {{\n    use anyhow::Result;\n{SAME_NAMES}\n    \
         impl<T> Same for Result<T> {OF_SAME_NAMES}\n\
         pub fn by_ref_ok(r: &Result<u32>) {{ r.ok(); }}\n\
         pub fn by_ref_unwrap_or(r: &Result<u32>) {{ r.unwrap_or(0); }}\n\
         pub fn by_ref_unwrap_or_default(r: &Result<u32>) {{ r.unwrap_or_default(); }}\n\
         pub fn by_ref_unwrap_or_else(r: &Result<u32>) {{ r.unwrap_or_else(|_| 0); }}\n\
         pub fn by_trait(r: &Result<u32>) {{ Same::ok(r); }}\n\
         pub fn by_qualified_trait(r: &Result<u32>) {{ <Result<u32> as Same>::ok(r); }}\n\
         pub fn by_value(r: Result<u32>) {{ r.ok(); }} // HIT by_value\n}}\n"
    );
    assert_marked("before_the_result", &src);
}

/// A macro that is not expanded declares the `Result`, and the program has a struct of this name in
/// another module: it is not known which of the types it is.
#[test]
fn a_result_that_may_be_one_of_the_program_is_judged_as_one_of_std() {
    let calls = |items: &str| {
        let load = "    use super::made::Result;\n    fn load() -> Result<u32> { loop {} }";
        let of_calls = module_of_calls(
            "strict",
            load,
            "load()",
            "load()",
            &["Result", "super::made::Result"],
            true,
        );
        format!(
            "mod made {{ other::result! {{}} }}\n\
             mod parse {{ pub struct Result; {items} }}\n{of_calls}"
        )
    };
    let methods = "impl Result { pub fn ok(self) {} pub fn unwrap_or(self, _other: u32) {} }";
    assert_marked("same_name_without_methods", &calls(""));
    assert_marked("same_name_with_methods", &calls(methods));
}

/// Each configuration is one program, and the struct is in one of the two.
#[test]
fn a_result_of_the_program_in_another_configuration_is_not_called() {
    let src = r#"
#[cfg(not(unix))] pub struct Result;
#[cfg(not(unix))] impl Result { pub fn ok(self) {} pub fn unwrap_or(self, _other: u32) {} }

#[no_swallow] fn by_path() { Result::ok(save()); } // HIT by_path
#[no_swallow] fn by_method() { save().unwrap_or(0); } // HIT by_method
"#;
    assert_marked("cfg_own_result", src);
}

/// Whether a type of a body has a method of the name from a trait of another crate is not known. What
/// it dereferences to is still looked at, as long as that is declared in the body.
#[test]
fn a_type_of_a_body_that_may_have_the_method_is_judged_by_its_deref_target() {
    let held = |name: &str, target: &str| {
        format!(
            "struct {name}({target}); impl std::ops::Deref for {name} {{ \
             type Target = {target}; fn deref(&self) -> &{target} {{ &self.0 }} }}"
        )
    };
    let fmt = "{ fn fmt(&self, _: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { Ok(()) } }";
    let page = held("Page", "Result<u32, u8>");
    let book = held("Book", "Page");
    let src = format!(
        r#"
pub {module}
impl std::fmt::LowerHex for Shown {fmt}
pub {marked}
impl other::Marker for Marked {{}}
pub {named}
impl other::LowerHex for Named {{}}
pub {reading}
impl other::Read for Reading {{}}
#[derive(Debug)]
pub {copied}
impl Clone for Copied {{ fn clone(&self) -> Self {{ loop {{}} }} }}

pub trait ByBound {{ fn unwrap_or_default(&self) {{}} }}
impl<T: Into<u32>> ByBound for T {{}}

#[no_swallow]
mod strict {{
    use super::{{ByBound, Copied, Marked, Named, Reading, Shown}};
    use other::{{LowerHex, Mark, Marker, Read}};
    use std::process::Termination;

    pub fn by_a_trait() {{ {page} impl Marker for Page {{}} Page(Ok(1)).ok(); }} // HIT by_a_trait
    pub fn by_a_derive() {{ #[derive(Mark)] {page} Page(Ok(1)).unwrap_or(0); }} // HIT by_a_derive
    pub fn by_a_trait_of_std() {{ {page} impl Termination for Page {{ fn report(self) -> std::process::ExitCode {{ loop {{}} }} }} Page(Ok(1)).ok(); }} // HIT by_a_trait_of_std
    pub fn by_a_trait_of_fmt() {{ {page} impl std::fmt::LowerHex for Page {fmt} Page(Ok(1)).unwrap_or_else(|_| 0); }} // HIT by_a_trait_of_fmt
    pub fn by_a_bound() {{ {page} Page(Ok(1)).unwrap_or_default(); }} // HIT by_a_bound
    pub fn twice() {{ {page} {book} impl Marker for Book {{}} Book(Page(Ok(1))).ok(); }} // HIT twice

    // The trait is known to have no such method, or that is not known for a type of a module.
    pub fn of_a_module(x: Shown) {{ x.ok(); }} // HIT of_a_module
    pub fn of_a_module_marked(x: Marked) {{ x.ok(); }}
    pub fn of_a_module_by_the_name_only(x: Named) {{ x.ok(); }}
    pub fn of_a_module_by_a_common_name(x: Reading) {{ x.ok(); }}
    pub fn of_a_module_by_the_prelude(x: Copied) {{ x.ok(); }} // HIT of_a_module_by_the_prelude
    pub fn behind_a_type_of_a_module() {{ {behind} impl Marker for Cover {{}} Cover(super::shown()).ok(); }}
}}
pub fn shown() -> Shown {{ loop {{}} }}
"#,
        module = held("Shown", "Result<u32, u8>"),
        marked = held("Marked", "Result<u32, u8>"),
        named = held("Named", "Result<u32, u8>"),
        reading = held("Reading", "Result<u32, u8>"),
        copied = held("Copied", "Result<u32, u8>"),
        behind = held("Cover", "Shown"),
    );
    assert_marked("unsure_types_of_a_body", &src);
}

/// Where the type of the receiver is not known, `.ok()` and an `.unwrap_or_else(..)` with a closure
/// that takes the error are reported, whether or not the program has methods of these names. Where
/// its outer part is known, nothing is.
#[test]
fn a_receiver_of_an_unknown_type_is_judged_by_what_is_written() {
    let calls = r#"
#[no_swallow]
mod strict {
    pub fn unknown_ok() { other::load().ok(); } // HIT unknown_ok
    pub fn unknown_unwrap_or() { other::load().unwrap_or(0); }
    pub fn unknown_unwrap_or_default() { other::load().unwrap_or_default(); }
    pub fn unknown_unwrap_or_else() { other::load().unwrap_or_else(|_| 0); } // HIT unknown_unwrap_or_else
    pub fn unknown_without_the_error() { other::load().unwrap_or_else(|| 0); }

    // Of what a `Box` holds, nothing is known.
    pub fn boxed_ok() { let held: Box<_> = other::load(); held.ok(); }
    pub fn boxed_unwrap_or() { let held: Box<_> = other::load(); held.unwrap_or(0); }
    pub fn boxed_unwrap_or_default() { let held: Box<_> = other::load(); held.unwrap_or_default(); }
    pub fn boxed_unwrap_or_else() { let held: Box<_> = other::load(); held.unwrap_or_else(|_| 0); }

    // What a derive of another crate makes a type dereference to is not known.
    pub fn lost_ok() { #[derive(other::Wrapper)] struct Page; Page.ok(); } // HIT lost_ok
    pub fn lost_unwrap_or() { #[derive(other::Wrapper)] struct Page; Page.unwrap_or(0); }
    pub fn lost_unwrap_or_default() { #[derive(other::Wrapper)] struct Page; Page.unwrap_or_default(); }
    pub fn lost_unwrap_or_else() { #[derive(other::Wrapper)] struct Page; Page.unwrap_or_else(|_| 0); } // HIT lost_unwrap_or_else

    // The macro has the name of a trait that is in scope and may have the method.
    pub mod in_scope {
        use other::Wrapper;

        pub fn seen_ok() { #[derive(Wrapper)] struct Page; Page.ok(); } // HIT seen_ok
        pub fn seen_unwrap_or() { #[derive(Wrapper)] struct Page; Page.unwrap_or(0); }
        pub fn seen_unwrap_or_default() { #[derive(Wrapper)] struct Page; Page.unwrap_or_default(); }
        pub fn seen_unwrap_or_else() { #[derive(Wrapper)] struct Page; Page.unwrap_or_else(|_| 0); } // HIT seen_unwrap_or_else
    }
}
"#;
    assert_marked("unknown_receivers", calls);
    let own = "
pub struct Own;
impl Own {
    pub fn ok(&self) {}
    pub fn unwrap_or(&self, _other: u32) {}
    pub fn unwrap_or_default(&self) {}
    pub fn unwrap_or_else(&self, _other: fn(u32) -> u32) {}
}
";
    assert_marked("unknown_receivers_by_name", &format!("{own}{calls}"));
}
