//! `rsfx test` generates values of the program's own types as the program constructs them: through
//! their constructors, or from their fields where the fields are public.

use std::path::Path;
use std::process::Command;

fn run_test(name: &str, program: &str) -> (bool, String) {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("own-types")
        .join(name);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("main.rsfx"),
        format!("{program}\nfn main() {{}}\n"),
    )
    .unwrap();
    let args = ["--work-dir", "work", "test", "main.rsfx"];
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

const TYPES: &str = r##"
mod ids {
    // No `Clone` and no `Debug`: a value is made again where it is needed again.
    pub struct Percent(u8);
    impl Percent {
        pub fn new(n: u8) -> Option<Self> { Self::fits(n).then(|| Self(n)) }
        fn fits(n: u8) -> bool { n <= 100 }
        fn raw(n: u8) -> Self { Self(n) }
        pub fn get(&self) -> u8 ensures result <= 100 { self.0 }
        pub fn add(&mut self, by: &Percent) ensures self.0 <= 100 { self.0 = (self.0 + by.0).min(100); }
        pub fn into_rest(self) -> Percent ensures result.0 == 100 - self.0 { Self::raw(100 - self.0) }
    }
    impl Clone for Percent { fn clone(&self) -> Self { Self(self.0) } }
    #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub struct Digest(String);
    impl Digest {
        pub fn new(text: impl Into<String>) -> Result<Self, String> {
            let text = text.into();
            let is_hex = text.len() == 64 && text.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b));
            if is_hex { Ok(Self(text)) } else { Err(text) }
        }
        pub fn short(&self) -> &str ensures result.len() == 10 { &self.0[..10] }
    }
    pub struct Even(u64);
    impl Even {
        pub fn new(n: u64) -> Self requires n % 2 == 0 { Self(n) }
        pub fn half(&self) -> u64 requires self.0 > 9 ensures result * 2 == self.0 { self.0 / 2 }
    }
    macro_rules! id { ($name:ident) => {
        pub struct $name(u64);
        impl $name { pub fn new(n: u64) -> Self { assert!(n > 0, "from one"); Self(n) } pub fn get(&self) -> u64 { self.0 } }
    }; }
    id!(TaskNo);
}
mod tasks {
    use std::collections::{BTreeMap, HashSet};
    use crate::ids::{self, Digest, Percent as Done};
    pub enum State { Open, Held { why: String, by: Option<Box<State>> }, Closed(Done) }
    pub type All = Vec<Task>;
    pub struct Task { pub no: ids::TaskNo, pub state: State, pub files: BTreeMap<String, Digest>, pub seen: HashSet<Digest>, pub sub: All }
    #[derive(Default, Clone)]
    pub struct Counts { open: usize }
    impl Counts {
        pub fn of(all: &[Task], most: &mut u8, name: &'static str) -> Self { let _ = (most, name); Self { open: open(all) } }
        pub fn is_none(self) -> bool ensures result == (self.open == 0) { self.open == 0 }
    }
    pub fn open(all: &[Task]) -> usize ensures result <= all.len() {
        all.iter().filter(|task| matches!(task.state, State::Open)).count()
    }
    fn numbered(task: &Task) -> u64 ensures result > 0 { task.no.get() }
    fn deep(state: &State) -> u64 ensures result < 100 {
        match state { State::Held { by: Some(by), .. } => 1 + deep(by), _ => 0 }
    }
    fn first<'a>(all: &'a All, (at, or): (usize, &'static str)) -> &'a str
        requires at < all.len()
        ensures !result.is_empty() || or.is_empty()
    { all[at].files.keys().next().map(|name| name.as_str()).filter(|name| !name.is_empty()).unwrap_or(or) }
}
"##;

#[test]
fn generates_own_types_through_their_constructors() {
    let (ok, text) = run_test("made", TYPES);
    for name in [
        "ids::Percent::get",
        "ids::Percent::add",
        "ids::Percent::into_rest",
        "ids::Digest::short",
        "ids::Even::half",
        "tasks::Counts::is_none",
        "tasks::open",
        "tasks::numbered",
        "tasks::deep",
        "tasks::first",
    ] {
        assert!(
            text.contains(&format!("PASS {name} (1000 cases")),
            "{name}: {text}"
        );
    }
    assert!(
        ok && text.contains("ALL 10 PROPERTY TEST(S) PASSED"),
        "{text}"
    );
}

#[test]
fn counterexample_shows_how_values_were_constructed() {
    for (name, function, expected) in [
        (
            "ctor",
            "fn f(p: &ids::Percent) -> u8 ensures result < 40 { p.get() }",
            "p=Percent::new(40)",
        ),
        (
            "macro",
            "fn f(no: ids::TaskNo) -> u64 ensures result != 1 { no.get() }",
            "no=TaskNo::new(1)",
        ),
        (
            "enum",
            "fn f(s: tasks::State) -> bool ensures result { !matches!(s, tasks::State::Held { by: Some(_), .. }) }",
            "s=State::Held { why: \"\", by: Some(State::Open) }",
        ),
        (
            "same",
            "fn f(a: ids::Digest, all: Vec<ids::Digest>) -> bool ensures !result { all.contains(&a) }",
            "a=Digest::new(\"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\"), all=[Digest::new(\"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\")])",
        ),
        (
            "method",
            "struct A { n: u64 }\nimpl A { fn f(&mut self, by: u8) ensures self.n < 1000 { self.n = self.n.saturating_add(by.into()); } }",
            "self=A { n: ",
        ),
        (
            "list",
            "struct A(u64, bool);\nfn f(all: &[A]) -> usize ensures result < 2 { all.iter().filter(|a| a.1).count() }",
            "all=[A(0, true), A(0, true)]",
        ),
    ] {
        let (ok, text) = run_test(name, &format!("{TYPES}\n{function}"));
        assert!(
            !ok && text.contains("minimal counterexample") && text.contains(expected),
            "{name}: {text}"
        );
    }
}

#[test]
fn generates_states_reachable_only_through_methods() {
    let bag = r#"
pub struct Bag { all: Vec<u64>, name: Option<String> }
impl Bag {
    pub fn new() -> Self { Self { all: Vec::new(), name: None } }
    pub fn put(&mut self, n: u64) -> usize { assert!(n < 1000); self.all.push(n); self.all.len() }
    pub fn named(self, name: &str) -> Option<Self> { (name.len() > 2).then(|| Self { name: Some(name.to_string()), ..self }) }
    fn spoil(&mut self) { self.all = vec![5000]; }
    pub fn most(&self) -> u64 ensures result < 1000 { self.all.iter().copied().max().unwrap_or(0) }
"#;
    let (ok, text) = run_test("steps", &format!("{bag}}}"));
    assert!(ok && text.contains("PASS Bag::most (1000 cases"), "{text}");
    for (name, method, expected) in [
        (
            "put",
            "fn few(&self) -> usize ensures result < 2 { self.all.len() }",
            "self=Bag::put(Bag::put(Bag::new(), 0), 0))",
        ),
        (
            "named",
            "fn none(&self) -> bool ensures result { self.name.is_none() }",
            "self=Bag::named(Bag::new(), \"aaa\"))",
        ),
        (
            "lines",
            "fn lines(text: &str) -> usize ensures result < 2 { text.lines().count() }",
            "text=\"\\na\")",
        ),
    ] {
        let (ok, text) = run_test(name, &format!("{bag}{method} }}"));
        assert!(
            !ok && text.contains(&format!("minimal counterexample: {expected}")),
            "{name}: {text}"
        );
    }
}

#[test]
fn generates_function_arguments() {
    let program = r#"
pub struct Opaque(pub u64);
pub struct Page { id: u64, text: String }
impl Page {
    pub fn new(text: &str, hash: impl Fn(&[u8]) -> u64) -> Self { Self { id: hash(text.as_bytes()), text: text.to_string() } }
    pub fn same(&self, hash: &dyn Fn(&[u8]) -> u64) -> bool ensures result == (self.id == hash(self.text.as_bytes())) { self.id == hash(self.text.as_bytes()) }
}
fn twice(n: u8, f: impl Fn(u8, &str) -> Option<u8> + Sync) -> bool ensures result { f(n, "a") == f(n, "a") }
fn bounded(n: u8, f: impl Fn(u8) -> u8) -> u8 requires f(n) < 9 ensures result < 9 { f(n) }
fn kept(all: Vec<u8>, mut keep: impl FnMut(&u8) -> bool) -> usize ensures result <= all.len() { all.into_iter().filter(|n| keep(n)).count() }
fn hidden(one: Opaque, once: impl FnOnce(&Opaque, &mut Vec<u8>)) -> u8 ensures result == 0 { once(&one, &mut Vec::new()); 0 }
fn lends(f: impl Fn(&str) -> &str) ensures true { f("a"); }
fn lends_mut(f: impl Fn(&mut u64) -> &mut u64) ensures true { let mut x = 1; f(&mut x); }
"#;
    let (ok, text) = run_test("functions", program);
    for name in ["Page::same", "twice", "bounded", "kept", "hidden"] {
        assert!(
            text.contains(&format!("PASS {name} (1000 cases")),
            "{name}: {text}"
        );
    }
    assert!(
        text.contains("SMOKE lends (1000 cases, base_seed=1; no contract asserted)"),
        "lends: {text}"
    );
    assert!(
        ok && text.contains("SKIPPED lends_mut: cannot generate a value of type `&mut u64`"),
        "{text}"
    );
    // A generated function may return different values for different arguments, and is shown in its
    // simplest form.
    for (name, function, expected) in [
        (
            "differs",
            "fn differs(f: impl Fn(u8) -> u8) -> bool ensures result { f(1) == f(2) }",
            "f=|..| /* a different value for other arguments */",
        ),
        (
            "small",
            "fn small(f: impl Fn(u8) -> u8) -> u8 ensures result < 9 { f(1) }",
            "f=|..| 9",
        ),
        (
            "page",
            "fn page(p: Page) -> u64 ensures result != 1 { p.id }",
            "p=Page::new(\"\", |..| 1)",
        ),
    ] {
        let (ok, text) = run_test(name, &format!("{program}{function}"));
        assert!(
            !ok && text.contains(&format!("minimal counterexample: {expected}")),
            "{name}: {text}"
        );
    }
}

#[test]
fn substitutes_concrete_types_for_type_parameters() {
    let program = r#"
use std::collections::BTreeMap;
use std::fmt::{Debug, Display};
#[derive(Clone, Debug)]
pub struct Page<T> { items: Vec<T>, total: usize }
impl<U> Page<U> {
    pub fn whole(items: Vec<U>) -> Page<U> { Page { total: items.len(), items } }
    pub fn first(&self) -> Option<&U> ensures result.is_some() == (self.total > 0) { self.items.first() }
}
impl<T: Ord> Page<T> { pub fn sorted(mut items: Vec<T>) -> Self { items.sort(); Self { total: 99, items } } }
impl Page<bool> { pub fn odd() -> Self { Self { total: 77, items: Vec::new() } } }
#[derive(Clone, Copy)]
pub struct Line<'a> { pub text: &'a str, pub marks: &'a [u8], pub of: Option<&'a Name> }
#[derive(Clone)]
pub struct Name(String);
impl Name { pub fn new<E>(text: &str, ask: impl FnOnce(&str) -> Result<bool, E>) -> Result<Self, E> { ask(text)?; Ok(Self(format!("n{text}"))) } }
pub struct Reader<'a, K> { line: Line<'a>, key: K, more: BTreeMap<K, Line<'a>> }
impl<'a, K: Ord> Reader<'a, K> {
    pub fn new(line: Line<'a>, key: K) -> Self { Self { line, key, more: BTreeMap::new() } }
    pub fn name(&self) -> Option<&'a str> ensures result.is_none_or(|name| name.starts_with('n')) { self.line.of.map(|name| name.0.as_str()) }
}
pub struct Secret<'a>(&'a [u8]);
impl<'a> Secret<'a> {
    pub fn new(bytes: &'a [u8]) -> Result<Self, usize> { if bytes.len() < 8 { Err(bytes.len()) } else { Ok(Self(bytes)) } }
    pub fn ends(&self) -> (u8, u8) ensures result.0 == self.0[0] { (self.0[0], self.0[7]) }
}
pub enum Tree<T> { Leaf, Node(Box<Tree<T>>, T, Box<Tree<T>>) }
pub struct Grid<const N: usize>(pub [u8; N]);
fn depth<T>(tree: &Tree<T>) -> usize ensures result < 50 { match tree { Tree::Leaf => 0, Tree::Node(a, _, b) => 1 + depth(a).max(depth(b)) } }
fn page(page: Page<Name>, line: &Line) -> usize ensures result == page.total { let _ = line; page.items.len() }
fn picked<T: Clone + Debug, F>(all: &[T], keep: F) -> Vec<T> where F: Fn(&T) -> bool, T: PartialEq ensures result.len() <= all.len() { all.iter().filter(|one| keep(one)).cloned().collect() }
fn made<T: Default + PartialEq>(n: u64) -> T requires T::default() == T::default() ensures result == T::default() { let _ = n; T::default() }
fn long<'a>(a: Option<&'a str>, b: Option<&Name>) -> usize ensures result <= 100 { a.map_or(0, str::len) + b.map_or(0, |b| b.0.len()) }
fn grid<const N: usize>(all: Grid<N>, some: [u8; N]) -> usize requires N > 2 ensures result == N { let _ = some; all.0.len() }
fn said(a: impl Display + Clone, b: &impl Into<String>) -> String ensures !result.is_empty() { let _ = b; format!("{a}!") }
"#;
    let (ok, text) = run_test("generic", program);
    for name in [
        "Page::first",
        "Reader::name",
        "Secret::ends",
        "depth",
        "page",
        "picked",
        "made",
        "long",
        "grid",
        "said",
    ] {
        assert!(
            text.contains(&format!("PASS {name} (1000 cases")),
            "{name}: {text}"
        );
    }
    assert!(ok, "{text}");
    let last = "fn last(r: &Reader<'_, u8>, p: Page<char>) -> bool ensures result { r.line.marks.len() + p.total < 2 }";
    let (ok, text) = run_test("generic-fails", &format!("{program}{last}"));
    let expected =
        "r=Reader::new(Line { text: \"\", marks: [0], of: None }, 0), p=Page::whole(['a']))";
    assert!(
        !ok && text.contains(&format!("minimal counterexample: {expected}")),
        "{text}"
    );
}

#[test]
fn generates_128_bit_integers_in_every_position() {
    let program = r#"
pub struct Money { pub amount: u128, pub change: i128 }
pub struct Id(u128);
impl Id {
    pub fn new(n: u128) -> Self { Id(n) }
    pub fn get(&self) -> u128 { self.0 }
}
pub struct Delta(i128);
impl Delta {
    pub fn new(n: i128) -> Self { Delta(n) }
    pub fn get(&self) -> i128 { self.0 }
}
fn field(m: Money) -> bool ensures result { m.amount <= u64::MAX as u128 }
fn signed_field(m: Money) -> bool ensures result { m.change >= i64::MIN as i128 }
fn argument(id: Id) -> bool ensures result { id.get() <= u64::MAX as u128 }
fn signed_argument(by: Delta) -> bool ensures result { by.get() >= i64::MIN as i128 }
fn optional(one: Option<u128>) -> bool ensures result { !matches!(one, Some(n) if n > u64::MAX as u128) }
fn signed_optional(one: Option<i128>) -> bool ensures result { !matches!(one, Some(n) if n < i64::MIN as i128) }
fn list(all: Vec<u128>) -> bool ensures result { all.iter().all(|n| *n <= u64::MAX as u128) }
fn signed_list(all: Vec<i128>) -> bool ensures result { all.iter().all(|n| *n >= i64::MIN as i128) }
"#;
    let (ok, text) = run_test("wide-integers", program);
    for expected in [
        "m=Money { amount: 18446744073709551616, change: 0 }",
        "m=Money { amount: 0, change: -9223372036854775809 }",
        "id=Id::new(18446744073709551616)",
        "by=Delta::new(-9223372036854775809)",
        "one=Some(18446744073709551616)",
        "one=Some(-9223372036854775809)",
        "all=[18446744073709551616]",
        "all=[-9223372036854775809]",
    ] {
        assert!(
            !ok && text.contains(&format!("minimal counterexample: {expected})")),
            "{expected}: {text}"
        );
    }
    assert!(!text.contains("SKIPPED"), "{text}");
}

#[test]
fn type_that_cannot_be_constructed_is_reported() {
    let program = r#"
pub struct Closed(u64);
pub struct Holds { pub closed: Closed }
pub struct Endless { pub next: Box<Endless> }
pub struct Lent<'a>(pub &'a mut u64);
pub struct Never(u64);
impl Never { pub fn new(n: u64) -> Option<Self> { let _ = n; None } }
pub enum Any { Plain(u64), Closed(Closed) }
fn a(_: &Holds) ensures true {}
fn b(_: Endless) ensures true {}
fn c(_: Lent<'_>) ensures true {}
fn d(_: Never) ensures true {}
fn e(_: Box<dyn Send>) ensures true {}
fn f(_: Any) ensures true {}
unsafe fn g(_: u64) ensures true {}
fn h(n: u64) -> bool ensures result == (n > 5) { n > 5 }
"#;
    let (ok, text) = run_test("none", program);
    for expected in [
        "SKIPPED a: cannot generate a value of type `Holds`: it requires a `Closed`",
        "SKIPPED b: cannot generate a value of type `Endless`: it is recursive and has no base case",
        "SKIPPED c: cannot generate a value of type `Lent`: constructor `Lent` takes a `&'static mut u64`",
        "SKIPPED d: every constructor call of `Never` failed on the generated inputs",
        "SKIPPED e: cannot generate a value of type `dyn Send`",
        "SMOKE f (1000 cases",
        "SKIPPED g: it is `unsafe`",
        // A `bool` return value is not a verdict unless the function is a `#[property]`.
        "PASS h (1000 cases",
    ] {
        assert!(text.contains(expected), "{expected}: {text}");
    }
    assert!(ok, "{text}");
}

#[test]
fn result_aliases_and_ref_returning_functions_are_generated() {
    let program = r#"
mod fake_anyhow {
    #[derive(Debug)]
    pub struct Error;
    pub type Result<T> = std::result::Result<T, Error>;
}

pub struct Tag(String);
impl Tag {
    pub fn parse(s: &str) -> fake_anyhow::Result<Self> {
        if s.is_empty() { Err(fake_anyhow::Error) } else { Ok(Self(s.to_string())) }
    }
    pub fn len(&self) -> usize ensures result > 0 { self.0.len() }
}

fn with_io_result(r: &std::io::Result<u64>) -> bool ensures result == r.is_ok() { r.is_ok() }
fn with_result_fn(x: u64, f: &impl Fn(u64) -> fake_anyhow::Result<u64>) -> bool
    ensures result == f(x).is_ok()
{
    f(x).is_ok()
}
fn with_str_ref_fn<'a>(x: u64, f: &impl Fn(u64) -> &'a str) -> usize
    ensures result == f(x).len()
{
    f(x).len()
}
fn with_slice_ref_fn<'a>(x: u64, f: &impl Fn(u64) -> &'a [u8]) -> usize
    ensures result == f(x).len()
{
    f(x).len()
}
fn with_val_ref_fn<'a>(x: u64, f: &impl Fn(u64) -> &'a u64) -> u64
    ensures result == *f(x)
{
    *f(x)
}
"#;
    let (ok, text) = run_test("result-and-ref-fn", program);
    for name in [
        "Tag::len",
        "with_io_result",
        "with_result_fn",
        "with_str_ref_fn",
        "with_slice_ref_fn",
        "with_val_ref_fn",
    ] {
        assert!(
            text.contains(&format!("PASS {name} (1000 cases")),
            "{name}: {text}"
        );
    }
    assert!(ok, "{text}");
}
