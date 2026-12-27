//! Bodies that are hard to edit as text: they are checked, compiled by `rustc`, and run.

use std::path::Path;
use std::process::Command;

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
