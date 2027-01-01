//! Function bodies that are hard to rewrite as text: the generated code is checked, compiled by
//! `rustc`, and run.

use std::path::Path;
use std::process::{Command, Output};

const PROGRAM: &str = r##"
#[effect]
trait Store {
    fn put(&mut self, text: &str) -> usize;
    fn len(&self) -> usize;
}
#[effect]
trait Clock { fn now(&self) -> u64; }

struct MemStore { all: Vec<String> }
impl MemStore {
    pub fn new() -> MemStore { MemStore { all: Vec::new() } }
}
impl Store for MemStore {
    fn put(&mut self, text: &str) -> usize { self.all.push(text.to_string()); self.all.len() }
    fn len(&self) -> usize { self.all.len() }
}
struct Fixed;
impl Clock for Fixed { fn now(&self) -> u64 { 7 } }

struct Eager;
struct Plain;
impl Eager {
    fn step(&self) -> u64 with { Clock } { Clock::now() }
}
impl Plain {
    fn step(&self) -> u64 { 1 }
}

fn put_twice(text: &str) -> usize with { mut Store } {
    Store::put(text); // Store::put("in a comment")
    Store::put(
        text, // a comment, with a comma
    )
}

fn each<F: Fn() -> u64>(count: u64, tag: F, mut step: impl FnMut(u64) -> usize) -> usize
    with { mut Store }
{
    let mut last = 0;
    for at in 0..count {
        last = step(at + tag());
    }
    last
}

fn is_open(c: char) -> bool { c == '{' || c == '"' || c == '\'' }

fn main() with { Console } {
    using mut Store = MemStore::new();
    using Clock = Fixed;
    let raw = r#"using Store = "{" Store::put("#;
    let n = put_twice(raw);
    let m = each(3, || 10, with |at| {
        put_twice(&format!("枝{at}"))
    });
    let steps = (Eager.step(), Plain.step());
    println!("{n} {m} {} {steps:?} {}", Store::len(), is_open('{'));
}
"##;

#[test]
fn hard_bodies_compile_and_run() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("lowering");
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("hard.rsfx");
    std::fs::write(&file, PROGRAM).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .arg("--work-dir")
        .arg(&dir)
        .arg("run")
        .arg(&file)
        .output()
        .unwrap();
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "2 8 8 (7, 1) true\n",
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

const GENERIC_CLOSURES_PROGRAM: &str = r##"
#[effect]
trait Clock { fn now(&self) -> u64; }

#[effect]
trait Store {
    fn put(&mut self, value: u64) -> usize;
    fn len(&self) -> usize;
}

struct FixedClock(u64);
impl Clock for FixedClock {
    fn now(&self) -> u64 { self.0 }
}

struct MemStore { values: Vec<u64> }
impl Store for MemStore {
    fn put(&mut self, value: u64) -> usize {
        self.values.push(value);
        self.values.len()
    }
    fn len(&self) -> usize { self.values.len() }
}

// Inline generic `F: Fn` bound
fn run_inline<F: Fn() -> u64>(f: F) -> u64 with { Clock } {
    f() + Clock::now()
}

// `where` clause generic `F: FnMut` bound + pure closure mixed with effectful closure
fn run_where<F, G>(times: u64, tag: G, mut step: F) -> usize
where
    G: Fn() -> u64,
    F: FnMut(u64) -> usize,
with { Clock, mut Store }
{
    let mut last = 0;
    for i in 0..times {
        last = step(i + tag());
    }
    last
}

// Generic `F: FnOnce` bound
fn run_once<F: FnOnce(u64) -> usize>(seed: u64, f: F) -> usize with { mut Store } {
    f(seed)
}

fn main() with { Console } {
    using Clock = FixedClock(10);
    using mut Store = MemStore { values: Vec::new() };

    let a = run_inline(with || Clock::now() + 5);
    let b = run_inline(|| 3);
    let c = run_where(2, || 100, with |n| Store::put(n + Clock::now()));
    let d = run_once(42, with |n| Store::put(n));
    println!("{a} {b} {c} {d} {}", Store::len());
}
"##;

#[test]
fn generic_fn_closures_compile_and_run() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("lowering_generic_fn");
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("generic_closures.rsfx");
    std::fs::write(&file, GENERIC_CLOSURES_PROGRAM).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .arg("--work-dir")
        .arg(&dir)
        .arg("run")
        .arg(&file)
        .output()
        .unwrap();
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "25 13 2 3 3\n",
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

const EFFECT_TRAIT_DEFAULT_METHOD_PROGRAM: &str = r##"
#[effect]
trait Clock { fn now(&self) -> u64; }

#[effect]
trait Store {
    fn put(&mut self, value: u64) -> usize;
    fn put_now(&mut self, delta: u64) -> usize with { Clock } {
        let ts = Clock::now() + delta;
        self.put(ts)
    }
    fn last(&self) -> u64;
}

struct FixedClock(u64);
impl Clock for FixedClock {
    fn now(&self) -> u64 { self.0 }
}

struct MemStore { values: Vec<u64> }
impl Store for MemStore {
    fn put(&mut self, value: u64) -> usize {
        self.values.push(value);
        self.values.len()
    }
    fn last(&self) -> u64 {
        self.values.last().copied().unwrap_or(0)
    }
}

fn record_two() -> (usize, u64) with { Clock, mut Store } {
    let n = Store::put_now(5);
    (n, Store::last())
}

fn main() with { Console } {
    using Clock = FixedClock(100);
    using mut Store = MemStore { values: Vec::new() };
    let (n, v) = record_two();
    println!("{n} {v}");
}
"##;

#[test]
fn effect_trait_default_method_compiles_and_runs() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("lowering_effect_default_method");
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("effect_default.rsfx");
    std::fs::write(&file, EFFECT_TRAIT_DEFAULT_METHOD_PROGRAM).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .arg("--work-dir")
        .arg(&dir)
        .arg("run")
        .arg(&file)
        .output()
        .unwrap();
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "1 105\n",
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

/// Returns the output of `rsfx <command>` on a program.
fn rsfx(name: &str, command: &str, program: &str) -> Output {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("main.rsfx");
    std::fs::write(&file, program).unwrap();
    Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .current_dir(&dir)
        .args(["--work-dir", "work", command, "main.rsfx"])
        .output()
        .unwrap()
}

/// Returns the Rust generated for a program that `rsfx check` accepts.
fn emitted(name: &str, program: &str) -> String {
    let stdout_of = |command: &str| {
        let out = rsfx(name, command, program);
        assert!(
            out.status.success(),
            "{command}: {}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8(out.stdout).unwrap()
    };
    stdout_of("check");
    stdout_of("emit-rust")
}

/// Asserts that `doc` appears exactly once and that the next line starts with `next`.
fn assert_precedes(rust: &str, doc: &str, next: &str) {
    let lines: Vec<&str> = rust.lines().map(str::trim).collect();
    let matches: Vec<usize> = (0..lines.len()).filter(|i| lines[*i] == doc).collect();
    assert_eq!(matches.len(), 1, "{doc}: {rust}");
    assert!(lines[matches[0] + 1].starts_with(next), "{doc}: {rust}");
}

const MEMBER_DOCS_PROGRAM: &str = r##"
pub struct Counter(u8);

impl Counter {
    /// The largest value.
    pub const MAX: u8 = 9;

    /** The smallest value. */
    pub const MIN: u8 = 0;

    /// The step.

    // between the doc and the attribute
    #[allow(dead_code)]
    const STEP: u8 = 1;

    /**
     * The current value,
     * as it is.
     */
    pub fn get(&self) -> u8 {
        self.0
    }

    /// The next one.
    // between the doc and the attribute
    #[inline]
    /// Said behind the attribute.

    #[must_use]
    pub fn next(&self) -> u8 {
        self.0 + Self::STEP
    }

    //// four slashes
    /*** three stars */
    /**/
    pub fn previous(&self) -> u8 {
        self.0 - Self::STEP
    }
}

fn main() {}
"##;

#[test]
fn doc_comments_of_members_precede_them() {
    let rust = emitted("member_docs", MEMBER_DOCS_PROGRAM);
    for expected in [
        "/// The largest value.\npub const MAX: u8 = 9;\n",
        "/** The smallest value. */\npub const MIN: u8 = 0;\n",
        "/// The step.\n#[allow(dead_code)]\n    const STEP: u8 = 1;\n",
        "/**\n     * The current value,\n     * as it is.\n     */\npub fn get(&self) -> u8 {\n",
        "/// The next one.\n/// Said behind the attribute.\n#[inline]\n#[must_use]\npub fn next(&self) -> u8 {\n",
    ] {
        assert!(rust.contains(expected), "{expected}: {rust}");
    }
    for comment in ["four slashes", "three stars", "/**/"] {
        assert!(!rust.contains(comment), "{comment}: {rust}");
    }
    insta::assert_snapshot!(rust);
}

const CONTRACT_DOCS_PROGRAM: &str = r##"
#[effect]
trait Clock { fn now(&self) -> u64; }

pub struct Meter(u64);

impl Meter {
    /// With a clock.
    pub fn at(&self) -> u64 with { Clock } { self.0 + Clock::now() }

    /// Above nothing.
    pub fn above(&self, n: u64) -> u64
        requires n > 0
    {
        n + self.0
    }

    /// Never less.
    pub fn grown(&self) -> u64
        ensures result >= 1
    {
        self.0.max(1)
    }

    /// Known when compiled.
    pub const fn one() -> u64
        ensures result == 1
    {
        1
    }
}

pub trait Size {
    type Unit;
    fn size(&self) -> Self::Unit;
}

impl Size for Meter {
    /// What it is counted in.
    type Unit = u64;

    /// Never nothing.
    fn size(&self) -> Self::Unit
        ensures result > 0
    {
        self.0.max(1)
    }
}

fn main() {}
"##;

#[test]
fn doc_comments_are_emitted_only_on_the_public_function() {
    let rust = emitted("contract_docs", CONTRACT_DOCS_PROGRAM);
    assert_precedes(&rust, "/// With a clock.", "pub fn at(");
    assert_precedes(&rust, "/// Above nothing.", "pub fn above(");
    assert_precedes(&rust, "/// Never less.", "pub fn grown(");
    assert_precedes(&rust, "/// Known when compiled.", "pub const fn one(");
    assert_precedes(&rust, "/// What it is counted in.", "type Unit = u64;");
    assert_precedes(&rust, "/// Never nothing.", "fn size(");
    insta::assert_snapshot!(rust);
}

const ITEM_DOCS_PROGRAM: &str = r##"/*! The file. */

/** A struct. */
pub struct Plain;

/** An enum. */
pub enum Kind { One }

/** A trait. */
pub trait Shape { fn sides(&self) -> u8; }

/** A proof. */
#[linear]
struct Proof;

/** A function. */
fn f() {}

/** An impl. */
impl Plain {}

/** A module. */
mod inner {
    /*! Inside the module. */
}

/** A constant. */
const ONE: u8 = 1;

fn main() {}
"##;

#[test]
fn block_doc_comments_of_items_are_kept() {
    let rust = emitted("item_docs", ITEM_DOCS_PROGRAM);
    // After the inner attribute of every generated file, and before the first item.
    let at_top = "clippy::borrow_deref_ref)]\n/*! The file. */\n";
    assert!(rust.contains(at_top), "{rust}");
    assert_precedes(&rust, "/** A struct. */", "pub struct Plain;");
    assert_precedes(&rust, "/** An enum. */", "pub enum Kind");
    assert_precedes(&rust, "/** A trait. */", "pub trait Shape");
    assert_precedes(&rust, "/** A proof. */", "struct Proof;");
    assert_precedes(&rust, "/** A function. */", "fn f()");
    assert_precedes(&rust, "/** An impl. */", "impl Plain");
    assert_precedes(&rust, "/** A module. */", "mod inner");
    assert_precedes(&rust, "/** A constant. */", "const ONE");
    assert_eq!(rust.matches("/*! Inside the module. */").count(), 1);
    insta::assert_snapshot!(rust);
}

const IMPL_INNER_DOCS_PROGRAM: &str = r##"
pub struct A;
pub struct B;

impl A {
    //! What `A` does,
    //! said inside.

    /// One.
    pub fn one(&self) -> u8 { 1 }
}

impl B {
    /*! What `B` does. */
    pub const TWO: u8 = 2;
}

fn main() {}
"##;

#[test]
fn inner_doc_comments_of_an_impl_follow_its_opening_brace() {
    let rust = emitted("impl_inner_docs", IMPL_INNER_DOCS_PROGRAM);
    for expected in [
        "impl A {\n//! What `A` does,\n//! said inside.\n",
        "impl B {\n/*! What `B` does. */\n",
    ] {
        assert!(rust.contains(expected), "{expected}: {rust}");
    }
    insta::assert_snapshot!(rust);
}

const ATTRIBUTES_IN_DOCS_PROGRAM: &str = r##"
pub struct Code(u8);

/**
Said of it:
#[no_alloc]
#[property]
*/
pub fn text(n: u8) -> String {
    n.to_string()
}

impl Code {
    /**
    #[no_alloc]
    #[property]
    */
    pub fn text(&self) -> String {
        self.0.to_string()
    }
}

fn main() {}
"##;

#[test]
fn a_doc_comment_line_is_not_an_attribute() {
    let rust = emitted("attributes_in_docs", ATTRIBUTES_IN_DOCS_PROGRAM);
    for attr in ["#[no_alloc]", "#[property]"] {
        let lines = rust.lines().filter(|line| line.trim() == attr);
        assert_eq!(lines.count(), 2, "{attr}: {rust}");
    }
    insta::assert_snapshot!(rust);
}

const DOCS_BEHIND_EFFECT_PROGRAM: &str = r##"
#[effect]
/// A clock.
/** That counts. */
trait Clock {
    fn now(&self) -> u64;
}

fn main() {}
"##;

#[test]
fn doc_comments_after_the_effect_attribute_are_kept() {
    let rust = emitted("docs_behind_effect", DOCS_BEHIND_EFFECT_PROGRAM);
    let expected = "/// A clock.\n/** That counts. */\ntrait Clock {\n";
    assert!(rust.contains(expected), "{rust}");
    insta::assert_snapshot!(rust);
}

const MARKS_PROGRAM: &str = r##"
#[effect]
trait Store {
    fn put(&mut self, n: u64);
}

#[effect]
trait Door {
    /// Opens it.
    #[transition(Closed -> Open)]
    fn open(&mut self);
}

/// A store for tests.
#[mock(Store)]
struct Kept(Vec<u64>);

impl Store for Kept {
    fn put(&mut self, n: u64) {
        self.0.push(n);
    }
}

/// A proof.
#[linear]
struct Proof;

#[linear]
struct Bare;

/// Its ports.
#[effect]
struct Ports<'a, S: Store + ?Sized> { store: &'a S }

fn main() {}
"##;

#[test]
fn a_removed_rsfx_attribute_leaves_no_blank_line() {
    let rust = emitted("marks", MARKS_PROGRAM);
    let has_blank_line = rust
        .lines()
        .any(|line| !line.is_empty() && line.trim().is_empty());
    assert!(!has_blank_line, "{rust}");
    assert_precedes(&rust, "/// Opens it.", "fn open(");
    assert_precedes(&rust, "/// A store for tests.", "struct Kept(");
    assert_precedes(&rust, "/// A proof.", "struct Proof;");
    assert_precedes(&rust, "/// Its ports.", "struct Ports");
    insta::assert_snapshot!(rust);
}

#[test]
fn an_empty_line_after_an_rsfx_attribute_is_not_generated() {
    let program = r##"
#[effect]
trait Store {
    fn put(&mut self, n: u64);
}

#[effect]
trait Door {
    /// Opens it.
    #[transition(Closed -> Open)]

    fn open(&mut self);
}

/// A store for tests.
#[mock(Store)]

struct Kept(Vec<u64>);

/// A proof.
#[linear]


struct Proof;

/// Its ports.
#[effect]

struct Ports<'a, S: Store + ?Sized> { store: &'a S }

/// Not of a mark.
#[derive(Debug)]

struct Plain;

fn main() {}
"##;
    let rust = emitted("empty_behind_mark", program);
    assert_precedes(&rust, "/// Opens it.", "fn open(");
    assert_precedes(&rust, "/// A store for tests.", "struct Kept(");
    assert_precedes(&rust, "/// A proof.", "struct Proof;");
    assert_precedes(&rust, "/// Its ports.", "struct Ports");
    let plain = "/// Not of a mark.\n#[derive(Debug)]\n\nstruct Plain;\n";
    assert!(rust.contains(plain), "{rust}");
}

#[test]
fn an_rsfx_attribute_on_the_line_of_its_item_leaves_no_leading_blanks() {
    let program = r##"
#[effect]
trait Store {
    fn put(&mut self, n: u64);
}

#[effect]
trait Door {
    /// Opens it.
    #[transition(Closed -> Open)] fn open(&mut self);
}

/// A store for tests.
#[mock(Store)] struct Kept(Vec<u64>);

/// A pass.
#[linear] pub struct Pass;

/// A proof.
#[linear(
    or_error
)] struct Proof;

/// Its ports.
#[effect] struct Ports<'a, S: Store + ?Sized> { store: &'a S }

fn main() {}
"##;
    let rust = emitted("mark_on_the_line", program);
    for expected in [
        "/// Opens it.\nfn open(&mut self);\n",
        "/// A store for tests.\nstruct Kept(Vec<u64>);\n",
        "/// A pass.\npub struct Pass;\n",
        "/// A proof.\nstruct Proof;\n",
        "/// Its ports.\nstruct Ports<",
    ] {
        assert!(rust.contains(expected), "{expected}: {rust}");
    }
}

const MARK_IN_A_DOC_PROGRAM: &str = r##"
#[derive(Debug)]
/// Not the mark: #[linear]
#[linear]
struct Token;

fn main() {}
"##;

#[test]
fn only_the_attribute_is_removed_and_not_its_name_in_a_doc_comment() {
    let rust = emitted("mark_in_a_doc", MARK_IN_A_DOC_PROGRAM);
    let expected = "#[derive(Debug)]\n/// Not the mark: #[linear]\nstruct Token;\n";
    assert!(rust.contains(expected), "{rust}");
    insta::assert_snapshot!(rust);
}

const BODY_INNER_DOCS_PROGRAM: &str = r##"
pub fn plain() -> u8 {
    //! Nothing is asked of it.
    1
}

pub fn asked(n: u8) -> u8
    requires n > 0
{
    //! Asked.
    n
}

pub fn promised(n: u8) -> u8
    ensures result >= n
{
    /*! Promised. */
    n
}

pub const fn known() -> u8
    ensures result == 1
{
    //! Known.
    1
}

fn main() {}
"##;

#[test]
fn inner_doc_comments_of_a_body_follow_the_opening_brace_of_the_public_function() {
    let rust = emitted("body_inner_docs", BODY_INNER_DOCS_PROGRAM);
    let lines: Vec<&str> = rust.lines().collect();
    for (doc, signature) in [
        ("//! Nothing is asked of it.", "pub fn plain("),
        ("//! Asked.", "pub fn asked("),
        ("/*! Promised. */", "pub fn promised("),
        ("//! Known.", "pub const fn known("),
    ] {
        assert_eq!(rust.matches(doc).count(), 1, "{doc}: {rust}");
        let at = lines.iter().position(|line| line.trim() == doc).unwrap();
        let before = lines[at - 1];
        assert!(
            before.starts_with(signature) && before.ends_with('{'),
            "{doc}: {rust}"
        );
    }
    insta::assert_snapshot!(rust);
}

#[test]
fn derive_names_in_doc_comments_are_not_derives() {
    let program = r##"
/// Neither `Clone` nor `Copy`.
#[linear]
struct Once;

#[derive(Debug)]
/// Not a `Clone`.
#[linear]
struct Twice;

fn main() {}
"##;
    emitted("derive_in_a_doc", program);
    let program = "#[linear]\n#[derive(Clone)]\nstruct A;\n#[linear]\n#[cfg_attr(all(), derive(Clone))]\nstruct B;\nfn main() {}\n";
    let out = rsfx("derive_copied", "check", program);
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(!out.status.success(), "{text}");
    for line in [1, 4] {
        let diagnostic = format!("error[E0202] main.rsfx:{line}: ");
        assert!(text.contains(&diagnostic), "{diagnostic}: {text}");
    }
}

const BODY_INNER_ATTRS_PROGRAM: &str = r##"
pub fn plain() {
    #![allow(unused_variables)]
    let spare = 1;
}

pub fn half(n: u64) -> u64
    requires n > 1
{
    //! Before.
    #![allow(
        unused_variables
    )]
    //! Between.
    # ! [must_use]
    /*! Behind. */
    let spare = 1;
    n / 2
}

#[inline]
pub fn promised(n: u64) -> u64
    requires n > 1
    ensures result <= n
{
    #![deny(unused_variables)]
    #![cfg_attr(all(), expect(unused_mut, reason = "a, b"), inline)]
    #![must_use]
    let mut one = n;
    one
}

pub fn _spare(n: u64) -> u64
    ensures result == n
{
    #![deny(non_snake_case)]
    n
}

pub fn spare(n: u64) -> u64
    ensures result == n
{
    n
}

#[deny(missing_docs)]
/// Known.
pub const fn known() -> u8
    ensures result == 1
{
    #![allow(unused_variables)]
    let spare = 0;
    1
}

pub struct Pair(u64);
pub trait First {
    fn first(&self) -> u64;
}
impl First for Pair {
    fn first(&self) -> u64
        ensures result == self.0
    {
        #![allow(unused_variables)]
        let spare = 1;
        self.0
    }
}
"##;

#[test]
fn inner_attributes_of_a_body_apply_to_the_function() {
    let out = rsfx("body_inner_attrs_check", "check", BODY_INNER_ATTRS_PROGRAM);
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success(), "{text}");
    insta::assert_snapshot!(emitted("body_inner_attrs", BODY_INNER_ATTRS_PROGRAM));
}

#[test]
fn inner_attributes_apply_to_the_body_of_a_function_with_a_contract() {
    let program = r##"
fn line(n: u32) -> u32
    requires n > 0
    ensures result > 0
{
    #![track_caller]
    std::panic::Location::caller().line()
}

fn main() with { Console } {
    let (one, two) = (line(1), line(1)); let three =
        line(1);
    println!("{} {}", two - one, three - two);
}
"##;
    let out = rsfx("caller", "run", program);
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success(), "{text}");
    assert_eq!(text, "0 1\n");

    let denied = "fn f(n: u64) -> u64\n    ensures result == n\n{\n    #![deny(\n        unused_variables\n    )]\n    let spare = 1;\n    n\n}\nfn main() { f(1); }\n";
    let out = rsfx("denied", "check", denied);
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(!out.status.success(), "{text}");
    assert!(
        text.contains("main.rsfx:7: unused variable: `spare`"),
        "{text}"
    );

    // `expect` must stay active on the body (not downgraded to `allow`), for both fn and const fn.
    for (name, head) in [
        ("fn", "fn f(n: u64) -> u64"),
        ("const", "const fn f(n: u64) -> u64"),
    ] {
        let unfulfilled = format!(
            "#[deny(unfulfilled_lint_expectations)]\n{head}\n    ensures result == n\n{{\n    #![expect(unused_variables)]\n    n\n}}\nfn main() {{ let _ = f(1); }}\n"
        );
        let out = rsfx(&format!("expect_unfulfilled_{name}"), "check", &unfulfilled);
        let text = String::from_utf8_lossy(&out.stdout);
        assert!(!out.status.success(), "{name}: {text}");
        assert!(
            text.contains("unfulfilled_lint_expectations"),
            "{name}: {text}"
        );

        let fulfilled = format!(
            "#[deny(unfulfilled_lint_expectations)]\n{head}\n    ensures result == n\n{{\n    #![expect(unused_variables)]\n    let spare = 1;\n    n\n}}\nfn main() {{ let _ = f(1); }}\n"
        );
        let out = rsfx(&format!("expect_fulfilled_{name}"), "check", &fulfilled);
        let text = String::from_utf8_lossy(&out.stdout);
        assert!(out.status.success(), "{name}: {text}");
    }

    // Inner `#![no_alloc]` is not a valid rsfx outer attribute and must not be silently accepted.
    let inner_no_alloc = "pub fn f() -> u64 {\n    #![no_alloc]\n    1\n}\nfn main() {}\n";
    let out = rsfx("inner_no_alloc", "check", inner_no_alloc);
    assert!(
        !out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stdout)
    );

    // `#![doc = "..."]` stays ordered with `//!` inner doc comments.
    let doc_order =
        "pub fn f() {\n    //! first\n    #![doc = \"second\"]\n    //! third\n}\nfn main() {}\n";
    let generated = emitted("inner_doc_attr_order", doc_order);
    let first = generated.find("//! first").unwrap();
    let second = generated.find("#![doc = \"second\"]").unwrap();
    let third = generated.find("//! third").unwrap();
    assert!(first < second && second < third, "{generated}");
}

#[cfg(target_arch = "x86_64")]
#[test]
fn inner_target_feature_applies_to_the_body_of_a_function_with_a_contract() {
    let program = r##"
use std::arch::x86_64::{__m256i, _mm256_add_epi32};
pub fn twice(a: __m256i) -> __m256i
    requires true
    ensures true
{
    #![target_feature(enable = "avx2")]
    _mm256_add_epi32(a, a)
}
fn main() {}
"##;
    let out = rsfx("target_feature", "check", program);
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success(), "{text}");
}

const PASSED_THROUGH_NO_CONTRACT_PROGRAM: &str = r#"
#[require_contracts]
mod strict {
    pub struct S;

    /// Called from C.
    #[no_contract = "called from C"]
    pub extern "C" fn exempt(x: i32) -> i32 { x }

    #[no_contract = "on the same line"] pub extern "C" fn same_line() {}

    impl S {
        #[inline]
        #[no_contract = "a reason over \
                         two lines"]
        pub extern "C" fn method() {}
    }

    pub fn id(x: u64) -> u64
        ensures result == x
    {
        x
    }
}

trait Plain {
    #[no_contract = "out of scope"]
    fn provided(&self) {}
}

#[effect]
trait Port {
    fn get(&self) -> u8;

    #[no_contract = "out of scope"]
    fn twice(&self) -> u8 {
        2
    }
}

fn main() {}
"#;

#[test]
fn no_contract_is_left_out_of_passed_through_rust() {
    let name = "passed_through_no_contract";
    let rust = emitted(name, PASSED_THROUGH_NO_CONTRACT_PROGRAM);
    assert!(!rust.contains("no_contract"), "{rust}");
    assert!(!rust.contains("two lines"), "{rust}");
    assert_precedes(&rust, "/// Called from C.", "pub extern \"C\" fn exempt");
    assert_precedes(&rust, "#[inline]", "pub extern \"C\" fn method");

    let verus = rsfx(name, "emit-verus", PASSED_THROUGH_NO_CONTRACT_PROGRAM);
    let verus = String::from_utf8(verus.stdout).unwrap();
    assert!(
        verus.contains("fn id") && !verus.contains("no_contract"),
        "{verus}"
    );

    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    let built = Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .current_dir(&dir)
        .args(["--work-dir", "work", "build", "main.rsfx", "-o", "built"])
        .output()
        .unwrap();
    assert!(
        built.status.success(),
        "{}{}",
        String::from_utf8_lossy(&built.stdout),
        String::from_utf8_lossy(&built.stderr)
    );

    // The errors of `rustc` behind the attributes keep their lines.
    let wrong = PASSED_THROUGH_NO_CONTRACT_PROGRAM.replace("fn main() {}", "fn main() { 1u8 }");
    let line = 1 + wrong.lines().position(|line| line.contains("1u8")).unwrap();
    let out = rsfx(name, "check", &wrong);
    let said = String::from_utf8_lossy(&out.stdout);
    assert!(
        said.contains(&format!("error[E0308] main.rsfx:{line}: ")),
        "{said}"
    );
}

const PASSED_THROUGH_ALLOW_PROGRAM: &str = r#"
trait Go {
    fn go(&self);
}

struct Job;

impl Go for Job {
    /// Goes.
    #[allow_swallow = "a reason over \
                       two lines"]
    fn go(&self) {}
}

trait Plain {
    #[allow_wildcard_match = "on the same line"] fn same_line(&self) {}
}

fn main() {}
"#;

#[test]
fn allow_attributes_are_left_out_of_passed_through_rust() {
    let name = "passed_through_allow";
    let rust = emitted(name, PASSED_THROUGH_ALLOW_PROGRAM);
    assert!(!rust.contains("allow_swallow"), "{rust}");
    assert!(!rust.contains("allow_wildcard_match"), "{rust}");
    assert!(!rust.contains("two lines"), "{rust}");
    assert_precedes(&rust, "/// Goes.", "fn go");

    // The errors of `rustc` behind the attributes keep their lines.
    let wrong = PASSED_THROUGH_ALLOW_PROGRAM.replace("fn main() {}", "fn main() { 1u8 }");
    let line = 1 + wrong.lines().position(|line| line.contains("1u8")).unwrap();
    let out = rsfx(name, "check", &wrong);
    let said = String::from_utf8_lossy(&out.stdout);
    assert!(
        said.contains(&format!("error[E0308] main.rsfx:{line}: ")),
        "{said}"
    );
}

const NO_CONTRACT_WITHOUT_BODY_PROGRAM: &str = r#"
trait Plain {
    /// Declared.
    #[no_contract = "a reason over \
                     two lines"]
    fn declared(&self);
    #[no_contract = "on the same line"] fn same_line(&self);
}

#[effect]
trait Port {
    #[no_contract = "no body"]
    fn get(&self) -> u8;
}

unsafe extern "C" {
    #[no_contract = "no body"]
    fn getpid() -> i32;
    #[no_contract = "no body"]
    safe fn abs(x: i32) -> i32;
}

fn main() {}
"#;

#[test]
fn no_contract_of_a_function_without_a_body_is_left_out() {
    let name = "no_contract_without_body";
    let rust = emitted(name, NO_CONTRACT_WITHOUT_BODY_PROGRAM);
    assert!(!rust.contains("no_contract"), "{rust}");
    assert!(!rust.contains("two lines"), "{rust}");
    assert_precedes(&rust, "/// Declared.", "fn declared");

    // The errors of `rustc` behind the attributes keep their lines.
    let wrong = NO_CONTRACT_WITHOUT_BODY_PROGRAM.replace("fn main() {}", "fn main() { 1u8 }");
    let line = 1 + wrong.lines().position(|line| line.contains("1u8")).unwrap();
    let out = rsfx(name, "check", &wrong);
    let said = String::from_utf8_lossy(&out.stdout);
    assert!(
        said.contains(&format!("error[E0308] main.rsfx:{line}: ")),
        "{said}"
    );
}
