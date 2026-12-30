//! `ensures` is ordinary Rust: `check` type-checks it, a debug build asserts it, and `rsfx test`
//! property-tests it.

use std::path::{Path, PathBuf};
use std::process::Command;

fn write(name: &str, text: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("contracts")
        .join(name);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("main.rsfx"), text).unwrap();
    dir
}

fn rsfx(dir: &Path, command: &str) -> (bool, String) {
    let args = ["--work-dir", "work", command, "main.rsfx"];
    let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .current_dir(dir)
        .args(args)
        .output()
        .unwrap();
    (
        out.status.success(),
        String::from_utf8([out.stdout, out.stderr].concat()).unwrap(),
    )
}

/// Functions of every shape, all of which satisfy their contracts.
const SHAPES: &str = r##"
use std::fmt::Debug;
#[effect]
trait Clock { fn now(&self) -> u64; }
struct Fixed;
impl Clock for Fixed {
    fn now(&self) -> u64 ensures result == 7 { 7 }
}
#[derive(Clone, Debug, PartialEq)]
struct Bag { all: Vec<u64> }
impl Bag {
    const MOST: usize = 9;
    /// Said of it.
    pub fn new(all: Vec<u64>) -> Self
        ensures result.all == all && all.len() == result.all.len()
    { Self { all } }
    fn add(&mut self, n: u64) -> usize
        ensures result == self.all.len() && self.all.last() == Some(&n)
    { self.all.push(n); self.all.len() }
    fn first(&self) -> Option<&u64> ensures result == self.all.first() {
        let one = self.all.first()?;
        return Some(one);
    }
    fn into_all(self) -> Vec<u64> ensures result == self.all { self.all }
    fn more(mut self, (n, by): (u64, u64)) -> Self
        ensures result.all.len() == self.all.len() + 1 && result.all.last() == Some(&(n * by))
    { self.all.push(n * by); self }
    fn r#type() -> usize ensures result <= Self::MOST { 3 }
}
trait Size { fn size(&self) -> u64; fn grown(self, by: Vec<u64>) -> Vec<u64>; }
impl Size for Bag {
    fn size(&self) -> u64 ensures result == self.all.len() as u64 { if self.all.is_empty() { return 0; } self.all.len() as u64 }
    fn grown(mut self, mut by: Vec<u64>) -> Vec<u64>
        ensures result.len() == self.all.len() + by.len()
    { self.all.append(&mut by); self.all }
}
struct Of<T>(T);
impl<T: Clone + PartialEq> Of<T> {
    fn same(&self, other: T) -> bool where T: Debug ensures result == (self.0 == other) { self.0 == other }
}
fn made<T: Default + PartialEq, const N: usize>(_: [u8; N]) -> (T, usize)
    ensures result.0 == T::default() && result.1 == N
{ (T::default(), N) }
fn longer<'a>(a: &'a str, b: &'a str) -> &'a str
    ensures result.len() >= a.len()
    ensures result.len() >= b.len()
{ if a.len() > b.len() { a } else { b } }
fn evens(all: &[u64]) -> impl Iterator<Item = u64> + '_ requires all.len() < 99 ensures true { all.iter().copied().filter(|n| n % 2 == 0) }
fn later(by: u64) -> u64 with { Clock } ensures result >= by { let mut at = Clock::now(); at += by; at }
fn doubled(mut n: u64) -> u64
    requires n < 1000
    ensures result == n * 2
{ n *= 2; n }
const fn half(n: u64) -> u64 ensures (0..=n).contains(&result) { n / 2 }
const HALF: u64 = half(9);
unsafe fn risky(n: u64) -> u64 ensures result == n { n }
async fn soon(n: Vec<u64>) -> usize ensures result == n.len() { n.len() }
fn apart((a, b): (u64, u64)) -> u64 requires a < b ensures result == b - a { b - a }
fn nothing(all: &mut Vec<u64>) ensures all.is_empty() { all.clear(); }
fn apply(f: impl Fn(u64) -> u64, n: u64) -> u64 ensures result >= n { f(n) + n }
fn main() with { Console } {
    using Clock = Fixed;
    let mut bag = Bag::new(vec![1, 2]);
    assert_eq!(bag.add(3), 3);
    assert_eq!(bag.first(), Some(&1));
    assert_eq!(bag.clone().more((2, 4)).into_all(), [1, 2, 3, 8]);
    assert_eq!((bag.size(), bag.clone().grown(vec![1]).len(), Bag::r#type()), (3, 4, 3));
    assert!(Of("a").same("a"));
    assert_eq!(made::<u64, 2>([0; 2]), (0, 2));
    assert_eq!(longer("ab", "a"), "ab");
    assert_eq!(evens(&[1, 2, 4]).count(), 2);
    assert_eq!((later(1), doubled(4), half(4), HALF), (8, 8, 2, 4));
    assert_eq!(unsafe { risky(3) }, 3);
    assert_eq!(apart((1, 3)), 2);
    let _ = soon(vec![1]);
    let mut all = vec![1];
    nothing(&mut all);
    assert_eq!(apply(|n| n + 1, 2), 5);
    println!("all kept");
}
"##;

#[test]
fn functions_of_every_shape_satisfy_their_ensures() {
    let dir = write("shapes", SHAPES);
    assert_eq!(
        rsfx(&dir, "check"),
        (
            true,
            "warning[W0401] main.rsfx:48: vacuous `ensures` contract on function `evens`: it is always `true`\nOK\n"
                .to_string()
        )
    );
    assert_eq!(
        rsfx(&dir, "run"),
        (
            true,
            "all kept\nwarning[W0401] main.rsfx:48: vacuous `ensures` contract on function `evens`: it is always `true`\n"
                .to_string()
        )
    );
    // Without debug assertions the check is compiled out, and it requires no trait bounds of the
    // types.
    let emitted = Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .current_dir(&dir)
        .args(["--work-dir", "work", "emit-rust", "main.rsfx"])
        .output()
        .unwrap();
    let code = String::from_utf8(emitted.stdout).unwrap();
    let stderr = String::from_utf8(emitted.stderr).unwrap();
    assert!(emitted.status.success(), "{stderr}");
    assert!(stderr.contains("warning[W0401]"), "{stderr}");
    std::fs::write(dir.join("release.rs"), &code).unwrap();
    let args = [
        "--edition=2024",
        "-Awarnings",
        "-O",
        "release.rs",
        "-o",
        "release",
    ];
    let out = Command::new("rustc")
        .current_dir(&dir)
        .args(args)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let needle = b"rsfx ensures failed";
    assert!(
        !std::fs::read(dir.join("release"))
            .unwrap()
            .windows(needle.len())
            .any(|text| text == needle)
    );
}

#[test]
fn a_violated_ensures_fails_at_run_time() {
    for (name, function, call, condition) in [
        (
            "fn",
            "fn f(n: u64) -> u64 ensures result > n { n }",
            "f(3)",
            "result > n",
        ),
        (
            "method",
            "struct A(u64); impl A { fn f(&self) -> u64 ensures result != self.0 { self.0 } }",
            "A(1).f()",
            "result != self.0",
        ),
        (
            "moved",
            "fn f(v: Vec<u64>) -> usize ensures result == v.len() { v.len() + 1 }",
            "f(vec![1])",
            "result == v.len()",
        ),
        (
            "trait",
            "struct A; trait T { fn f(&self) -> u64; } impl T for A { fn f(&self) -> u64 ensures result == 1 { return 2; } }",
            "A.f()",
            "result == 1",
        ),
        (
            "early",
            "fn f(n: u64) -> u64 ensures result > 0 { if n == 0 { return 0; } n }",
            "f(0)",
            "result > 0",
        ),
    ] {
        let dir = write(
            &format!("broken-{name}"),
            &format!("{function}\nfn main() {{ let _ = {call}; }}\n"),
        );
        let (ok, text) = rsfx(&dir, "run");
        assert!(
            !ok && text.contains(&format!("rsfx ensures failed: {condition}")),
            "{name}: {text}"
        );
    }
}

#[test]
fn check_type_checks_ensures_as_rust() {
    let wrong = "fn a(n: u64) -> u64\n    ensures resutl == n\n{ n }\nfn b(n: u64) -> u64\n    ensures result == \"x\"\n{ n }\nfn c(n: u64) -> u64\n    ensures result\n{ n }\nfn main() {}\n";
    let (ok, text) = rsfx(&write("wrong", wrong), "check");
    for diagnostic in [
        "error[E0425] main.rsfx:2: ",
        "error[E0308] main.rsfx:5: ",
        "error[E0308] main.rsfx:8: ",
    ] {
        assert!(!ok && text.contains(diagnostic), "{text}");
    }
    // An `ensures` may not use an effect, and neither may a `requires`.
    let effectful =
        "fn a(n: u64) -> u64\n    ensures std::fs::exists(\"x\").is_ok()\n{ n }\nfn main() {}\n";
    let (ok, text) = rsfx(&write("loud", effectful), "check");
    assert!(!ok && text.contains("error[E0101] main.rsfx:2: "), "{text}");
    let mut_borrow = "struct A(u64);\ntrait T { fn f(&mut self) -> &mut u64; }\nimpl T for A {\n    fn f(&mut self) -> &mut u64\n        ensures *result < 9\n    { &mut self.0 }\n}\nimpl A { fn f(&mut self) -> &mut u64 ensures *result < 9 { &mut self.0 } }\nfn main() {}\n";
    let (ok, text) = rsfx(&write("lends", mut_borrow), "check");
    assert!(
        !ok && text.contains("error[E0113] main.rsfx:5: ") && text.lines().count() == 1,
        "{text}"
    );
    // An unresolved type is reported once.
    let missing_type = "fn a() -> Missing ensures true { loop {} }\nfn main() {}\n";
    let (_, text) = rsfx(&write("twice", missing_type), "check");
    assert_eq!(
        text.lines().filter(|l| l.starts_with("error[")).count(),
        1,
        "{text}"
    );
    assert!(text.contains("warning[W0401] main.rsfx:1:"), "{text}");
}

#[test]
fn rsfx_test_property_tests_ensures_without_a_property_attribute() {
    let program = r#"
pub struct Own(u64);
fn holds(all: &[u64], name: &str, n: &u64) -> usize ensures result >= all.len() { let _ = n; all.len() + name.len() }
fn kept(all: Vec<(u64, bool)>) -> usize ensures result == all.len() { all.len() }
const fn half(n: u64) -> u64 ensures result <= n { n / 2 }
fn own(o: &Own) -> u64 ensures result == 1 { let _ = o; 1 }
fn writes(n: u64) -> u64 with { FS } ensures result == n { let _ = std::fs::write("must-not-be-there", "x"); n }
fn narrow(n: u64) -> u64 requires n == 123_456_789_012 && n % 2 == 1 ensures result == n { n }
fn silent(n: u64) -> u64 { n }
fn main() {}
"#;
    let dir = write("unasked", program);
    let (ok, text) = rsfx(&dir, "test");
    for line in [
        "PASS holds (1000 cases",
        "PASS kept (1000 cases",
        "PASS half (1000 cases",
        "SKIPPED own: cannot generate a value of type `Own`: its fields are private, and it has no constructor",
        "SKIPPED writes: it has the effect `FS`, for which there is no mock",
        "SKIPPED narrow: no generated input satisfies its `requires`",
        "3 PROPERTY TEST(S) PASSED, 3 SKIPPED",
    ] {
        assert!(text.contains(line), "{line}: {text}");
    }
    assert!(ok && !text.contains("silent"), "{text}");
    assert!(!dir.join("must-not-be-there").exists());
    for function in [
        "fn sum(all: &[u64]) -> u64 ensures all.iter().all(|n| result >= *n) { all.iter().fold(0, |a, b| a.wrapping_add(*b)) }",
        "const fn half(n: u64) -> u64 ensures result < n { n / 2 }",
        "fn text(name: &str) -> String ensures result.len() == name.len() { name.trim_matches('a').to_string() }",
    ] {
        let (ok, text) = rsfx(
            &write("unasked-fails", &format!("{function}\nfn main() {{}}\n")),
            "test",
        );
        assert!(
            !ok && text.contains("minimal counterexample") && text.contains("ensures failed"),
            "{function}: {text}"
        );
    }
}

#[test]
fn an_identifier_ending_in_a_clause_keyword_is_not_split() {
    let src = r#"
fn it_ensures(n: usize) -> bool { n < 100 }

pub fn after_a(x: &str) -> usize
    requires x.starts_with("a") || x.is_empty()
    ensures it_ensures(result) || x.ends_with("a")
{
    x.len()
}

fn main() {}
"#;
    let dir = write("words_of_clauses", src);
    let (ok, output) = rsfx(&dir, "check");
    assert!(ok && output == "OK\n", "{output}");
    let (ok, output) = rsfx(&dir, "test");
    assert!(ok && output.contains("PASS after_a"), "{output}");
}
