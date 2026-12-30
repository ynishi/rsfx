//! `covers`: `rsfx test` fails when no passing case satisfies it, `check` type-checks it, and
//! nothing else uses it.

use std::path::{Path, PathBuf};
use std::process::Command;

fn write(name: &str, files: &[(&str, &str)]) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("covers")
        .join(name);
    std::fs::create_dir_all(&dir).unwrap();
    for (file, text) in files {
        std::fs::write(dir.join(file), text).unwrap();
    }
    dir
}

/// Returns whether the command succeeded, and its stdout followed by its stderr.
fn rsfx(dir: &Path, command: &str, args: &[&str]) -> (bool, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .current_dir(dir)
        .args(["--work-dir", "work", command, "main.rsfx"])
        .args(args)
        .output()
        .unwrap();
    (
        out.status.success(),
        String::from_utf8([out.stdout, out.stderr].concat()).unwrap(),
    )
}

/// Like [`rsfx`], for a single-file program.
fn run_on_program(name: &str, command: &str, program: &str) -> (bool, String) {
    rsfx(&write(name, &[("main.rsfx", program)]), command, &[])
}

/// Returns the test result line of this function.
fn result_line<'a>(text: &'a str, function: &str) -> &'a str {
    let is_for_function = |line: &&str| line.split(' ').nth(1) == Some(function);
    text.lines()
        .find(is_for_function)
        .unwrap_or_else(|| panic!("{function}: {text}"))
}

/// Returns the number of cases that satisfied the condition, as given in a test result line.
fn satisfied_count(line: &str, expr: &str) -> usize {
    let marker = format!("`{expr}` in ");
    let (_, after) = line
        .split_once(&marker)
        .unwrap_or_else(|| panic!("{expr}: {line}"));
    let digits: String = after.chars().take_while(char::is_ascii_digit).collect();
    digits.parse().unwrap()
}

#[test]
fn cases_that_satisfy_each_covers_are_counted() {
    let program = r#"
pub fn half(n: u64) -> Result<u64, String>
    ensures result.is_err() || n % 2 == 0
    covers result.is_ok()
    covers result.is_err(), n > 5
{
    if n % 2 == 1 { return Err(n.to_string()); }
    Ok(n / 2)
}
pub fn only(n: u64) -> u64 covers n > 5 { n }
pub fn plain(n: u64) -> u64 ensures result == n { n }
fn main() {}
"#;
    let dir = write("met", &[("main.rsfx", program)]);
    let (ok, text) = rsfx(&dir, "test", &[]);
    assert!(ok, "{text}");
    let half = result_line(&text, "half");
    assert!(
        half.starts_with("PASS half (1000 cases, base_seed=1); covered `result.is_ok()` in ")
            && half.contains(" cases, `result.is_err()` in ")
            && half.contains(", `n > 5` in "),
        "{text}"
    );
    assert_eq!(
        satisfied_count(half, "result.is_ok()") + satisfied_count(half, "result.is_err()"),
        1000,
        "{text}"
    );
    // `covers` is not a contract: a function with nothing else still gets only a smoke check.
    assert!(
        result_line(&text, "only").starts_with(
            "SMOKE only (1000 cases, base_seed=1; no contract asserted); covered `n > 5` in "
        ),
        "{text}"
    );
    // The line of a function without `covers` is unchanged.
    assert_eq!(
        result_line(&text, "plain"),
        "PASS plain (1000 cases, base_seed=1)"
    );
    assert!(
        text.ends_with("2 PROPERTY TEST(S) PASSED, 1 SMOKE CHECK(S) PASSED\n"),
        "{text}"
    );
    // The output is deterministic.
    assert_eq!(rsfx(&dir, "test", &[]), (ok, text));
}

#[test]
fn a_covers_that_no_case_satisfies_is_a_failure() {
    let program = r#"
pub fn never(n: u64) -> Result<u64, String>
    covers result.is_ok()
    covers result.is_err()
{
    Err(n.to_string())
}
fn main() {}
"#;
    let dir = write("unmet", &[("main.rsfx", program)]);
    let runs: [(&[&str], usize); 2] = [(&[], 1000), (&["--cases", "10"], 10)];
    for (args, cases) in runs {
        let (ok, text) = rsfx(&dir, "test", args);
        let expected = format!(
            "UNCOVERED never ({cases} cases, base_seed=1): no case met `covers result.is_ok()` (line 3); it returned `Err` in every case\nFAIL never\n"
        );
        assert_eq!((ok, text), (false, expected));
    }
    let several = "pub fn two(n: u64) -> u64\n    covers n > 5 && n < 5, result == n\n    covers result > n\n{ n }\nfn main() {}\n";
    let (ok, text) = run_on_program("unmet_several", "test", several);
    assert_eq!(
        (ok, text.as_str()),
        (
            false,
            "UNCOVERED two (1000 cases, base_seed=1): no case met `covers n > 5 && n < 5` (line 2), `covers result > n` (line 3)\nFAIL two\n"
        )
    );
}

#[test]
fn covers_sees_the_same_bindings_as_ensures() {
    let program = r#"
#[derive(Clone)]
pub struct Count(u64);
impl Count {
    pub fn new(n: u64) -> Self { Count(n) }
    pub fn value(&self) -> u64 covers self.0 == 0, result > 0 { self.0 }
    pub fn set(&mut self, n: u64) covers self.0 == 7 { let _ = n; self.0 = 7; }
    pub fn taken(self) -> u64 covers self.0 == result { self.0 }
}
fn long(all: Vec<u64>) -> usize covers all.is_empty(), result > 0 { all.into_iter().count() }
const fn half(n: u64) -> u64 covers result > 2 { n / 2 }
const fn less(n: u64) -> u64 ensures result <= n covers n == 0 { n / 2 }
fn down(n: u64) -> u64 covers result == 0 { if n == 0 || n > 9 { 0 } else { down(n - 1) } }
fn main() {}
"#;
    let (ok, text) = run_on_program("shapes", "test", program);
    assert!(ok, "{text}");
    let value = result_line(&text, "Count::value");
    assert_eq!(
        satisfied_count(value, "self.0 == 0") + satisfied_count(value, "result > 0"),
        1000,
        "{text}"
    );
    let long = result_line(&text, "long");
    assert_eq!(
        satisfied_count(long, "all.is_empty()") + satisfied_count(long, "result > 0"),
        1000,
        "{text}"
    );
    for (function, expr) in [
        // The referent of a `&mut` has the value that the function left in it.
        ("Count::set", "self.0 == 7"),
        ("Count::taken", "self.0 == result"),
        // Counted once per case, however often the function recurses.
        ("down", "result == 0"),
    ] {
        assert_eq!(
            satisfied_count(result_line(&text, function), expr),
            1000,
            "{text}"
        );
    }
    assert!(
        satisfied_count(result_line(&text, "half"), "result > 2") > 0,
        "{text}"
    );
    let less = result_line(&text, "less");
    assert!(
        less.starts_with("PASS less (1000 cases, base_seed=1); covered `n == 0` in "),
        "{text}"
    );
}

#[test]
fn only_passing_cases_of_a_property_count() {
    let program = r#"
#[property(cases = 50)]
fn holds(n: u64) -> bool covers n > 5 { n == n }
#[property(cases = 50)]
fn quiet(n: u64) covers n > 5 { let _ = n; }
#[property(cases = 50)]
fn sometimes(n: u64) -> Option<bool> covers n < 500 {
    if n < 500 { return None; }
    Some(true)
}
fn main() {}
"#;
    let (ok, text) = run_on_program("properties", "test", program);
    assert!(!ok, "{text}");
    assert!(
        result_line(&text, "holds")
            .starts_with("PASS holds (50 cases, base_seed=1); covered `n > 5` in "),
        "{text}"
    );
    assert!(
        result_line(&text, "quiet").starts_with(
            "SMOKE quiet (50 cases, base_seed=1; no contract asserted); covered `n > 5` in "
        ),
        "{text}"
    );
    // Only discarded cases satisfied it.
    let sometimes = result_line(&text, "sometimes");
    assert!(
        sometimes.starts_with("UNCOVERED sometimes (")
            && sometimes.contains("no case met `covers n < 500` (line 7)"),
        "{text}"
    );
}

#[test]
fn a_function_with_no_accepted_input_is_not_tested() {
    let program = r#"
fn narrow(n: u64) -> u64 requires n == 123_456_789_012 && n % 2 == 1 covers result == n { n }
fn kept(n: u64) -> u64 ensures result == n { n }
fn main() {}
"#;
    let (ok, text) = run_on_program("never_tried", "test", program);
    assert!(
        !ok && text.contains("NOT TESTED narrow: no generated input satisfies its `requires`")
            && text.contains("FAIL narrow\n")
            && text.contains("PASS kept (1000 cases"),
        "{text}"
    );
}

#[test]
fn a_panicking_expression_does_not_satisfy_covers() {
    let program = r#"
fn picky(n: u64) -> u64
    covers 10 / n > 0
{ n }
fn broken(n: u64) -> u64
    covers n.checked_div(0).unwrap() == result
{ n }
fn twice(n: u64) -> u64
    covers n % 2 == 0 || n.checked_div(0).unwrap() == 1
{ if n % 2 == 1 { twice(n - 1) } else { n } }
fn main() {}
"#;
    let (ok, text) = run_on_program("panics", "test", program);
    assert!(!ok, "{text}");
    let picky = result_line(&text, "picky");
    assert!(
        satisfied_count(picky, "10 / n > 0") > 0 && picky.contains(" cases (it panicked in "),
        "{text}"
    );
    // If one call satisfies it and another panics, the case counts only as panicked.
    let twice = result_line(&text, "twice");
    let expr = "n % 2 == 0 || n.checked_div(0).unwrap() == 1";
    let (_, panicked) = twice.split_once("(it panicked in ").unwrap();
    let panicked: usize = panicked.trim_end_matches(')').parse().unwrap();
    assert!(
        panicked > 0 && satisfied_count(twice, expr) + panicked == 1000,
        "{text}"
    );
    assert_eq!(
        result_line(&text, "broken"),
        "UNCOVERED broken (1000 cases, base_seed=1): no case met `covers n.checked_div(0).unwrap() == result` (line 6) (it panicked in 1000)"
    );
}

#[test]
fn a_counterexample_is_reported_before_uncovered_conditions() {
    let program =
        "fn wrong(n: u64) -> u64 ensures result > n covers n > 5 && n < 5 { n }\nfn main() {}\n";
    let (ok, text) = run_on_program("counterexample", "test", program);
    assert!(
        !ok && text.contains("FAILED wrong (")
            && text.contains("rsfx ensures failed: result > n")
            && !text.contains("UNCOVERED"),
        "{text}"
    );
}

#[test]
fn functions_with_the_same_name_are_distinguished() {
    // Each uncovered function satisfies its `covers` in no case and calls one that does. It is on
    // the same line of another file, on another line, or on the same line of the same file.
    let main = r#"mod shelf;
mod inner {
    pub fn f(n: u64) -> u64 covers result == 2 { let _ = n; 2 }
}
pub struct A(u64);
pub struct B(u64);
pub struct G<T>(T);
impl G<u8> {
    pub fn two(n: u64) -> u64 covers result == 2 { let _ = n; 2 }
}
impl G<u16> {
    pub fn two(n: u64) -> u64 covers result == 2 { G::<u8>::two(n) + 1 }
}
impl A {
    pub fn new(n: u64) -> Self { A(n) }
    pub fn g(&self) -> u64 covers result == 2 { 2 } } impl B { pub fn new(n: u64) -> Self { B(n) } pub fn g(&self) -> u64 covers result == 2 { A(self.0).g() + 1 } } fn g(n: u64) -> u64 covers result == 2 { A(n).g() + 2 }
#[cfg(test)]
mod tests {
    fn f(n: u64) -> u64 covers result == 2 { super::inner::f(n) + 1 }
}
fn main() {}
"#;
    let shelf = "\n\npub fn f(n: u64) -> u64 covers result == 2 { crate::inner::f(n) + 1 }\n";
    let dir = write("modules", &[("main.rsfx", main), ("shelf.rsfx", shelf)]);
    let (ok, text) = rsfx(&dir, "test", &[]);
    assert!(!ok, "{text}");
    for function in ["inner::f", "A::g"] {
        assert_eq!(
            satisfied_count(result_line(&text, function), "result == 2"),
            1000,
            "{text}"
        );
    }
    // Two `impl` blocks of one type: only the line distinguishes these.
    assert_eq!(
        satisfied_count(result_line(&text, "G::two"), "result == 2"),
        1000,
        "{text}"
    );
    assert_eq!(text.matches("UNCOVERED G::two (").count(), 1, "{text}");
    for function in ["shelf::f", "tests::f", "B::g", "g"] {
        assert!(
            result_line(&text, function).starts_with(&format!("UNCOVERED {function} (")),
            "{text}"
        );
    }
}

#[test]
fn covers_is_compiled_only_into_tests() {
    let program = r#"
pub fn plain(n: u64) -> u64
    covers n > 9
{
    n
}
pub fn half(n: u64) -> u64
    ensures result <= n
    covers result > 2
{
    plain(n) / 2
}
fn main() {}
"#;
    let without = program
        .replace("    covers n > 9\n", "\n")
        .replace("    covers result > 2\n", "\n");
    for command in ["emit-rust", "emit-verus"] {
        let with = run_on_program(&format!("with_{command}"), command, program);
        assert!(with.0 && !with.1.contains("covers"), "{}", with.1);
        assert_eq!(
            with,
            run_on_program(&format!("without_{command}"), command, &without)
        );
    }
    let alone = "pub fn plain(n: u64) -> u64\n    covers n > 9\n{\n    n\n}\n";
    let (_, rust) = run_on_program("emitted_alone", "emit-rust", alone);
    insta::assert_snapshot!(rust, @r"
    // Generated by rsfx compiler
    #![allow(non_snake_case, clippy::blocks_in_conditions, clippy::borrow_deref_ref)]
    pub fn plain(n: u64) -> u64 {
        n
    }
    ");
}

#[test]
fn check_type_checks_covers_as_rust() {
    let wrong = "fn a(n: u64) -> u64\n    covers resutl == n\n{ n }\nfn b(n: u64) -> u64\n    covers n\n{ n }\nfn main() {}\n";
    let (ok, text) = run_on_program("wrong", "check", wrong);
    for diagnostic in ["error[E0425] main.rsfx:2: ", "error[E0308] main.rsfx:5: "] {
        assert!(!ok && text.contains(diagnostic), "{text}");
    }
    let mut_borrow = "struct A(u64);\ntrait T { fn f(&mut self) -> &mut u64; }\nimpl T for A {\n    fn f(&mut self) -> &mut u64\n        covers *result < 9\n    { &mut self.0 }\n}\nimpl A { fn f(&mut self) -> &mut u64 covers *result < 9 { &mut self.0 } }\nfn main() {}\n";
    let (ok, text) = run_on_program("lends", "check", mut_borrow);
    assert!(
        !ok && text.contains("error[E0113] main.rsfx:5: ")
            && text.contains("where its `covers` cannot be checked")
            && text.lines().count() == 1,
        "{text}"
    );
}

#[test]
fn a_vacuous_covers_is_warned() {
    let program = "fn a(n: u64) -> u64\n    covers true\n    covers false\n    covers 1 == 1\n{ n }\n#[property]\nfn p(n: u64) -> bool\n    covers result\n{ n == n }\n#[property]\nfn q(n: u64) -> u64\n    covers result > 5\n{ n }\n#[property]\nfn o(n: u64) -> Option<bool>\n    covers result == Some(true)\n{ Some(n == n) }\nfn main() {}\n";
    let (ok, text) = run_on_program("vacuous", "check", program);
    assert!(ok && text.ends_with("OK\n"), "{text}");
    for warning in [
        "warning[W0401] main.rsfx:2: vacuous `covers` contract on function `a`: it is always `true`",
        "warning[W0401] main.rsfx:3: vacuous `covers` contract on function `a`: it is always `false`, so no test case can satisfy it",
        "warning[W0401] main.rsfx:4: vacuous `covers` contract on function `a`: it does not reference any parameter, `self`, or `result`",
        "warning[W0401] main.rsfx:8: vacuous `covers` contract on function `p`: it only references `result`, which is `true` in every passing test case",
        "warning[W0401] main.rsfx:16: vacuous `covers` contract on function `o`: it only references `result`, which is `true` in every passing test case",
    ] {
        assert!(
            text.lines().any(|line| line == warning),
            "{warning}: {text}"
        );
    }
    assert_eq!(text.matches("W0401").count(), 5, "{text}");
}

#[test]
fn covers_does_not_satisfy_require_contracts() {
    let program = r#"
#[require_contracts]
mod domain {
    pub fn only(n: u64) -> u64 covers n > 5 { n }
    pub fn both(n: u64) -> u64 ensures result == n covers n > 5 { n }
    #[no_contract = "it gives what it is given"]
    pub fn said(n: u64) -> u64 covers n > 5 { n }
}
fn main() {}
"#;
    let (ok, text) = run_on_program("no_contract", "check", program);
    assert!(
        !ok && text.contains("error[E0403] main.rsfx:4: ")
            && text.contains("must declare at least one `requires` or `ensures` contract")
            && text.matches("E0403").count() == 1
            && !text.contains("W0402"),
        "{text}"
    );
}

#[test]
fn covers_remains_usable_as_an_identifier() {
    let program = r#"
pub struct Span(u64);
impl Span {
    pub fn new(n: u64) -> Self { Span(n) }
    fn covers(&self, n: u64) -> bool { n <= self.0 }
    fn recovers(&self, n: u64) -> bool { n <= self.0 }
}
fn covers(n: u64) -> bool { n < 10 }
fn discovers(n: u64) -> bool { n < 10 }
fn a(s: &Span) -> u64 ensures s.covers(result) { s.0 }
fn b(n: u64) -> bool ensures result == covers(n) { n < 10 }
fn c(n: u64) -> bool ensures result == discovers(n) { n < 10 }
fn d(s: &Span) -> u64 ensures s.recovers(result) { s.0 }
fn e(covers: u64) -> u64 ensures result == covers { covers }
fn f(covers: u64) -> u64
    ensures result == covers,
        covers / 2 <= result,
        covers < 10 || result >= 10
{ covers }
fn g(n: u64) -> bool
    ensures result == (n < 10),
        covers(n) == result
{ n < 10 }
fn h(covers: u8) -> u64
    ensures result < 256,
        covers as u64 == result
{ u64::from(covers) }
fn i(covers: [u8; 2]) -> u8
    ensures result < 255 || result == 255,
        covers[0] == result
{ covers[0] }
fn j(covers: bool) -> bool
    ensures result == covers,
        !result || covers
{ covers }
fn k(covers: bool) -> bool
    requires covers || !covers,
        covers
{ covers }
fn l(covers: bool) -> bool
    requires covers || !covers,
        covers
    ensures result
{ covers }
fn m(covers: bool) -> bool
    ensures result || !result,
        covers || !covers,
        !covers || result, covers // the argument
    requires covers
{ covers }
fn o(covers: bool) -> bool
    requires covers || !covers,
        covers
    with {}
    ensures result
{ covers }
fn p(covers: bool) -> bool
    ensures result == covers
    requires covers || !covers,
        covers // the argument
        /* of `p` */
{ covers }
fn main() {}
"#;
    let dir = write("names", &[("main.rsfx", program)]);
    let (ok, text) = rsfx(&dir, "check", &[]);
    assert_eq!((ok, text.as_str()), (true, "OK\n"));
    let (ok, text) = rsfx(&dir, "test", &[]);
    assert!(
        ok && text.ends_with("ALL 14 PROPERTY TEST(S) PASSED\n") && !text.contains("covered"),
        "{text}"
    );
}

#[test]
fn a_covers_clause_is_recognized_after_any_preceding_syntax() {
    let program = r#"
fn a(n: u64) -> Option<u32>
    ensures result != None::<u32>
    covers n > 5
{ let _ = n; Some(1) }
fn b(n: u64) -> u64
    ensures result == n,
    covers (n > 5)
{ n }
fn c(n: u64) -> u64
where
    u64: Copy,
    covers n > 5
{ n }
fn d(n: &u64) -> Vec<u64>
    covers *n > 5
    ensures result.len() == 1 // the one
    covers result[0] > 5
{ vec![*n] }
fn e(n: u64) covers n > 5 { let _ = n; }
fn f(n: u64) where u64: Copy, covers n > 5 { let _ = n; }
fn g(n: u64) -> u64 covers(n > 5) { n }
fn h(n: u64) -> u64 covers /* c */ n > 5 { n }
fn i(n: u64) -> u64 ensures result == n covers /* c */ (n > 5) { n }
fn j(covers: u64) -> u64 ensures result == covers covers covers > 5 { covers }
fn k(n: u64) -> u64 ensures result == n, covers -1 < 0 && n > 5 { n }
fn main() {}
"#;
    let (ok, text) = run_on_program("clauses", "test", program);
    assert!(ok, "{text}");
    for (function, expr) in [
        ("a", "n > 5"),
        ("b", "(n > 5)"),
        ("c", "n > 5"),
        ("d", "*n > 5"),
        ("d", "result[0] > 5"),
        ("e", "n > 5"),
        ("f", "n > 5"),
        ("g", "(n > 5)"),
        ("h", "n > 5"),
        ("i", "(n > 5)"),
        ("j", "covers > 5"),
        ("k", "-1 < 0 && n > 5"),
    ] {
        assert!(
            satisfied_count(result_line(&text, function), expr) > 0,
            "{text}"
        );
    }
}

#[test]
fn program_lints_do_not_fire_on_generated_code() {
    let program = "#![deny(warnings, unused_parens)]\npub fn a(n: u64) -> u64\n    covers (n > 5)\n{ n }\npub trait T { fn t(&self, n: u64) -> u64; }\npub struct A;\nimpl T for A { fn t(&self, n: u64) -> u64 covers (n > 5) { n } }\nfn main() { let _ = (a(1), A.t(1)); }\n";
    let (ok, text) = run_on_program("lints", "check", program);
    assert_eq!((ok, text.as_str()), (true, "OK\n"));
    let (ok, text) = run_on_program("lints_test", "test", program);
    assert!(
        ok && satisfied_count(result_line(&text, "a"), "(n > 5)") > 0,
        "{text}"
    );
}

#[test]
fn covers_after_a_plus_is_part_of_the_type() {
    let program = "pub trait covers {}\npub struct A;\nimpl covers for A {}\npub fn a(n: u64) -> Box<dyn Send + covers> { let _ = n; todo!() }\npub fn b(n: u64) -> impl Copy + covers covers n > 5 { let _ = n; C }\n#[derive(Clone, Copy)]\npub struct C;\nimpl covers for C {}\nfn main() {}\n";
    let (_, text) = run_on_program("plus", "emit-rust", program);
    assert!(
        text.contains("-> impl Copy + covers {") && !text.contains("n > 5"),
        "{text}"
    );
}
