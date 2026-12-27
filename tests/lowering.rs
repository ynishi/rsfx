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
