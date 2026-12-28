//! `covers`: `rsfx test` fails where no passing case meets it, `check` reads it, and nothing else
//! sees it.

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

/// Whether the command went well, and what it said.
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

/// The same for a program of one file.
fn said_of(name: &str, command: &str, program: &str) -> (bool, String) {
    rsfx(&write(name, &[("main.rsfx", program)]), command, &[])
}

/// The line that says how the test of this function went.
fn line_of<'a>(text: &'a str, function: &str) -> &'a str {
    let is_of = |line: &&str| line.split(' ').nth(1) == Some(function);
    text.lines()
        .find(is_of)
        .unwrap_or_else(|| panic!("{function}: {text}"))
}

/// How many cases met the condition, as the line of a test says it.
fn met(line: &str, expr: &str) -> usize {
    let said = format!("`{expr}` in ");
    let (_, behind) = line
        .split_once(&said)
        .unwrap_or_else(|| panic!("{expr}: {line}"));
    let digits: String = behind.chars().take_while(char::is_ascii_digit).collect();
    digits.parse().unwrap()
}

#[test]
fn what_is_met_is_counted() {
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
    let half = line_of(&text, "half");
    assert!(
        half.starts_with("PASS half (1000 cases, base_seed=1); covered `result.is_ok()` in ")
            && half.contains(" cases, `result.is_err()` in ")
            && half.contains(", `n > 5` in "),
        "{text}"
    );
    assert_eq!(
        met(half, "result.is_ok()") + met(half, "result.is_err()"),
        1000,
        "{text}"
    );
    // It is no contract: what has nothing else is a smoke check still.
    assert!(
        line_of(&text, "only").starts_with(
            "SMOKE only (1000 cases, base_seed=1; no contract asserted); covered `n > 5` in "
        ),
        "{text}"
    );
    // The line of a function without one is as it was.
    assert_eq!(
        line_of(&text, "plain"),
        "PASS plain (1000 cases, base_seed=1)"
    );
    assert!(
        text.ends_with("2 PROPERTY TEST(S) PASSED, 1 SMOKE CHECK(S) PASSED\n"),
        "{text}"
    );
    // The same each time.
    assert_eq!(rsfx(&dir, "test", &[]), (ok, text));
}

#[test]
fn what_no_case_meets_is_a_failure() {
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
        let said = format!(
            "UNCOVERED never ({cases} cases, base_seed=1): no case met `covers result.is_ok()` (line 3); it gave `Err` each time\nFAIL never\n"
        );
        assert_eq!((ok, text), (false, said));
    }
    let several = "pub fn two(n: u64) -> u64\n    covers n > 5 && n < 5, result == n\n    covers result > n\n{ n }\nfn main() {}\n";
    let (ok, text) = said_of("unmet_several", "test", several);
    assert_eq!(
        (ok, text.as_str()),
        (
            false,
            "UNCOVERED two (1000 cases, base_seed=1): no case met `covers n > 5 && n < 5` (line 2), `covers result > n` (line 3)\nFAIL two\n"
        )
    );
}

#[test]
fn it_sees_what_an_ensures_sees() {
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
    let (ok, text) = said_of("shapes", "test", program);
    assert!(ok, "{text}");
    let value = line_of(&text, "Count::value");
    assert_eq!(
        met(value, "self.0 == 0") + met(value, "result > 0"),
        1000,
        "{text}"
    );
    let long = line_of(&text, "long");
    assert_eq!(
        met(long, "all.is_empty()") + met(long, "result > 0"),
        1000,
        "{text}"
    );
    for (function, expr) in [
        // What is behind a `&mut` is as the function left it.
        ("Count::set", "self.0 == 7"),
        ("Count::taken", "self.0 == result"),
        // Once for each case, however often the function called itself.
        ("down", "result == 0"),
    ] {
        assert_eq!(met(line_of(&text, function), expr), 1000, "{text}");
    }
    assert!(met(line_of(&text, "half"), "result > 2") > 0, "{text}");
    let less = line_of(&text, "less");
    assert!(
        less.starts_with("PASS less (1000 cases, base_seed=1); covered `n == 0` in "),
        "{text}"
    );
}

#[test]
fn of_a_property_the_cases_that_pass_count() {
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
    let (ok, text) = said_of("properties", "test", program);
    assert!(!ok, "{text}");
    assert!(
        line_of(&text, "holds")
            .starts_with("PASS holds (50 cases, base_seed=1); covered `n > 5` in "),
        "{text}"
    );
    assert!(
        line_of(&text, "quiet").starts_with(
            "SMOKE quiet (50 cases, base_seed=1; no contract asserted); covered `n > 5` in "
        ),
        "{text}"
    );
    // It was met only where the property said nothing.
    let sometimes = line_of(&text, "sometimes");
    assert!(
        sometimes.starts_with("UNCOVERED sometimes (")
            && sometimes.contains("no case met `covers n < 500` (line 7)"),
        "{text}"
    );
}

#[test]
fn what_is_never_tried_is_not_met() {
    let program = r#"
fn narrow(n: u64) -> u64 requires n == 123_456_789_012 && n % 2 == 1 covers result == n { n }
fn kept(n: u64) -> u64 ensures result == n { n }
fn main() {}
"#;
    let (ok, text) = said_of("never_tried", "test", program);
    assert!(
        !ok && text
            .contains("NOT TESTED narrow: none of the inputs generated meets its `requires`")
            && text.contains("FAIL narrow\n")
            && text.contains("PASS kept (1000 cases"),
        "{text}"
    );
}

#[test]
fn an_expression_that_panics_is_not_met() {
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
    let (ok, text) = said_of("panics", "test", program);
    assert!(!ok, "{text}");
    let picky = line_of(&text, "picky");
    assert!(
        met(picky, "10 / n > 0") > 0 && picky.contains(" cases (it panicked in "),
        "{text}"
    );
    // Where one call met it and another panicked, the case is counted as panicked, and only so.
    let twice = line_of(&text, "twice");
    let expr = "n % 2 == 0 || n.checked_div(0).unwrap() == 1";
    let (_, broke) = twice.split_once("(it panicked in ").unwrap();
    let broke: usize = broke.trim_end_matches(')').parse().unwrap();
    assert!(broke > 0 && met(twice, expr) + broke == 1000, "{text}");
    assert_eq!(
        line_of(&text, "broken"),
        "UNCOVERED broken (1000 cases, base_seed=1): no case met `covers n.checked_div(0).unwrap() == result` (line 6) (it panicked in 1000)"
    );
}

#[test]
fn a_counterexample_comes_first() {
    let program =
        "fn wrong(n: u64) -> u64 ensures result > n covers n > 5 && n < 5 { n }\nfn main() {}\n";
    let (ok, text) = said_of("counterexample", "test", program);
    assert!(
        !ok && text.contains("FAILED wrong (")
            && text.contains("rsfx ensures failed: result > n")
            && !text.contains("UNCOVERED"),
        "{text}"
    );
}

#[test]
fn functions_of_one_name_are_told_apart() {
    // The one of `shelf` is met by no case of its own, and calls one that is: it stands on the
    // same line of another file, on another line, or on the same line of the same file.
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
        assert_eq!(met(line_of(&text, function), "result == 2"), 1000, "{text}");
    }
    // Two `impl` blocks of one type: only the line tells these apart.
    assert_eq!(met(line_of(&text, "G::two"), "result == 2"), 1000, "{text}");
    assert_eq!(text.matches("UNCOVERED G::two (").count(), 1, "{text}");
    for function in ["shelf::f", "tests::f", "B::g", "g"] {
        assert!(
            line_of(&text, function).starts_with(&format!("UNCOVERED {function} (")),
            "{text}"
        );
    }
}

#[test]
fn only_a_test_has_it_in_its_code() {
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
        let with = said_of(&format!("with_{command}"), command, program);
        assert!(with.0 && !with.1.contains("covers"), "{}", with.1);
        assert_eq!(
            with,
            said_of(&format!("without_{command}"), command, &without)
        );
    }
    let alone = "pub fn plain(n: u64) -> u64\n    covers n > 9\n{\n    n\n}\n";
    let (_, rust) = said_of("emitted_alone", "emit-rust", alone);
    insta::assert_snapshot!(rust, @r"
    // Generated by rsfx compiler
    #![allow(non_snake_case, clippy::blocks_in_conditions, clippy::borrow_deref_ref)]
    pub fn plain(n: u64) -> u64 {
        n
    }
    ");
}

#[test]
fn check_reads_it_as_rust() {
    let wrong = "fn a(n: u64) -> u64\n    covers resutl == n\n{ n }\nfn b(n: u64) -> u64\n    covers n\n{ n }\nfn main() {}\n";
    let (ok, text) = said_of("wrong", "check", wrong);
    for said in ["error[E0425] main.rsfx:2: ", "error[E0308] main.rsfx:5: "] {
        assert!(!ok && text.contains(said), "{text}");
    }
    let lends = "struct A(u64);\ntrait T { fn f(&mut self) -> &mut u64; }\nimpl T for A {\n    fn f(&mut self) -> &mut u64\n        covers *result < 9\n    { &mut self.0 }\n}\nimpl A { fn f(&mut self) -> &mut u64 covers *result < 9 { &mut self.0 } }\nfn main() {}\n";
    let (ok, text) = said_of("lends", "check", lends);
    assert!(
        !ok && text.contains("error[E0113] main.rsfx:5: ")
            && text.contains("where its `covers` cannot be held to")
            && text.lines().count() == 1,
        "{text}"
    );
}

#[test]
fn one_that_says_nothing_is_warned_of() {
    let program = "fn a(n: u64) -> u64\n    covers true\n    covers false\n    covers 1 == 1\n{ n }\n#[property]\nfn p(n: u64) -> bool\n    covers result\n{ n == n }\n#[property]\nfn q(n: u64) -> u64\n    covers result > 5\n{ n }\n#[property]\nfn o(n: u64) -> Option<bool>\n    covers result == Some(true)\n{ Some(n == n) }\nfn main() {}\n";
    let (ok, text) = said_of("vacuous", "check", program);
    assert!(ok && text.ends_with("OK\n"), "{text}");
    for said in [
        "warning[W0401] main.rsfx:2: vacuous `covers` contract on function `a`: it is always `true`",
        "warning[W0401] main.rsfx:3: vacuous `covers` contract on function `a`: it is always `false`, so no case can meet it",
        "warning[W0401] main.rsfx:4: vacuous `covers` contract on function `a`: it does not reference any parameter, `self`, or `result`",
        "warning[W0401] main.rsfx:8: vacuous `covers` contract on function `p`: it only references `result`, which says `true` in each case that passes",
        "warning[W0401] main.rsfx:16: vacuous `covers` contract on function `o`: it only references `result`, which says `true` in each case that passes",
    ] {
        assert!(text.lines().any(|line| line == said), "{said}: {text}");
    }
    assert_eq!(text.matches("W0401").count(), 5, "{text}");
}

#[test]
fn it_is_no_contract_of_a_public_function() {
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
    let (ok, text) = said_of("no_contract", "check", program);
    assert!(
        !ok && text.contains("error[E0403] main.rsfx:4: ")
            && text.contains("must declare at least one `requires` or `ensures` contract")
            && text.matches("E0403").count() == 1
            && !text.contains("W0402"),
        "{text}"
    );
}

#[test]
fn the_word_stays_a_name_of_the_program() {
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
fn a_clause_starts_where_the_text_before_it_ends() {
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
    let (ok, text) = said_of("clauses", "test", program);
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
        assert!(met(line_of(&text, function), expr) > 0, "{text}");
    }
}

#[test]
fn a_lint_of_the_program_does_not_speak_of_what_is_made() {
    let program = "#![deny(warnings, unused_parens)]\npub fn a(n: u64) -> u64\n    covers (n > 5)\n{ n }\npub trait T { fn t(&self, n: u64) -> u64; }\npub struct A;\nimpl T for A { fn t(&self, n: u64) -> u64 covers (n > 5) { n } }\nfn main() { let _ = (a(1), A.t(1)); }\n";
    let (ok, text) = said_of("lints", "check", program);
    assert_eq!((ok, text.as_str()), (true, "OK\n"));
    let (ok, text) = said_of("lints_test", "test", program);
    assert!(ok && met(line_of(&text, "a"), "(n > 5)") > 0, "{text}");
}

#[test]
fn a_type_that_ends_in_a_plus_is_not_whole() {
    let program = "pub trait covers {}\npub struct A;\nimpl covers for A {}\npub fn a(n: u64) -> Box<dyn Send + covers> { let _ = n; todo!() }\npub fn b(n: u64) -> impl Copy + covers covers n > 5 { let _ = n; C }\n#[derive(Clone, Copy)]\npub struct C;\nimpl covers for C {}\nfn main() {}\n";
    let (_, text) = said_of("plus", "emit-rust", program);
    assert!(
        text.contains("-> impl Copy + covers {") && !text.contains("n > 5"),
        "{text}"
    );
}
