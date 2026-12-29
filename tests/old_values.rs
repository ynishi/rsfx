//! `old(..)` in a contract is the value from before the call: what it is found from, how often and
//! when, where it cannot stand (`E0414`), and what stays of the program.

use std::path::{Path, PathBuf};
use std::process::Command;

fn write(name: &str, program: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("old_values")
        .join(name);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("main.rsfx"), program).unwrap();
    dir
}

/// Whether the command went well, and what it said.
fn said_of(name: &str, command: &str, program: &str) -> (bool, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .current_dir(write(name, program))
        .args(["--work-dir", "work", command, "main.rsfx"])
        .output()
        .unwrap();
    (
        out.status.success(),
        String::from_utf8([out.stdout, out.stderr].concat()).unwrap(),
    )
}

const BUMP: &str = "pub fn bump(n: &mut u32)
    requires *n < 10
    ensures *n == old(*n) + 1
{
    *n += 1;
}
fn main() {}
";

const FINISH: &str = "pub struct Findings { pub all: Vec<u32> }

pub fn finish(findings: Findings) -> Result<(), Findings>
    ensures result.is_ok() == old(findings.all.is_empty())
{
    if findings.all.is_empty() { Ok(()) } else { Err(findings) }
}
fn main() {}
";

#[test]
fn what_changed_and_what_went_away_can_be_spoken_of() {
    for (name, program) in [("bump", BUMP), ("finish", FINISH)] {
        assert_eq!(
            said_of(name, "check", program),
            (true, "OK\n".to_string()),
            "{name}"
        );
        let (ok, text) = said_of(name, "test", program);
        assert!(ok && text.contains(&format!("PASS {name} (")), "{text}");
    }
    let (ok, text) = said_of("bump_wrong", "test", &BUMP.replace("+= 1", "+= 2"));
    assert!(
        !ok && text.contains("rsfx ensures failed: *n == old(*n) + 1"),
        "{text}"
    );
}

/// The documentation shows it.
#[test]
fn the_example_holds() {
    let example = include_str!("../examples/old_values.rsfx");
    assert_eq!(
        said_of("example", "run", example),
        (true, "2 [3, 1]\nfalse\n".to_string())
    );
    let (ok, text) = said_of("example", "test", example);
    assert!(
        ok && text.contains("ALL 3 PROPERTY TEST(S) PASSED"),
        "{text}"
    );
}

#[test]
fn a_covers_may_speak_of_it() {
    let program = "pub fn step(n: &mut u32)\n    covers *n != old(*n)\n{\n    if *n < 5 { *n += 1; }\n}\nfn main() {}\n";
    assert_eq!(
        said_of("covers", "check", program),
        (true, "OK\n".to_string())
    );
    let (ok, text) = said_of("covers", "test", program);
    assert!(ok && text.contains("covered `*n != old(*n)` in "), "{text}");
    let (ok, text) = said_of("covers_never", "test", &program.replace("+= 1", "+= 0"));
    assert!(
        !ok && text.contains("no case met `covers *n != old(*n)` (line 2)"),
        "{text}"
    );
}

/// Every shape of a function. `seen` tells how often what is in an `old(..)` was asked for.
const SHAPES: &str = r##"
use std::cell::Cell;
use std::panic::{AssertUnwindSafe, catch_unwind};

fn seen(by: &Cell<u32>, n: u32) -> u32 { by.set(by.get() + 1); n }

/// There is no `Clone`.
struct Own { all: Vec<u32> }

fn named(n: &mut u32, by: &Cell<u32>)
    requires *n < 10
    ensures *n == old(seen(by, *n)) + 1
{ *n += 1; }
unsafe fn risky(n: &mut u32, by: &Cell<u32>)
    requires *n < 10
    ensures *n == old(seen(by, *n)) + 1
{ *n += 1; }
async fn soon(n: &mut u32, by: &Cell<u32>)
    requires *n < 10
    ensures *n == old(seen(by, *n)) + 1
{ *n += 1; }
fn apart((own, more): (Own, u32), n: &mut u32, by: &Cell<u32>) -> Own
    requires more < 10
    ensures result.all.len() == old(own.all.len()) + 1
    ensures *n == old(seen(by, *n)) + 1
{
    let mut own = own;
    own.all.push(more);
    *n += 1;
    own
}
async fn both((a, b): (u32, u32), _: u32, n: &mut u32, by: &Cell<u32>) -> u32
    requires a < 10
    ensures result == old(seen(by, a)) + b && *n == old(*n) + 1
{ *n += 1; a + b }
const fn half(n: u32, by: &Cell<u32>) -> u32
    requires n < 10
    ensures result <= old(seen(by, n))
{ let _ = by; n / 2 }
const fn sum((a, b): (u32, u32), by: &Cell<u32>) -> u32
    requires a < 10
    ensures result == old(seen(by, a)) + b
{ let _ = by; a + b }
trait Step { fn step(&mut self, more: u32, by: &Cell<u32>) -> u32; }
struct Walk { at: u32, log: Vec<u32> }
impl Step for Walk {
    fn step(&mut self, more: u32, by: &Cell<u32>) -> u32
        requires more < 10
        ensures self.at == old(seen(by, self.at)) + more && self.log.len() == old(self.log.len()) + 1
    { let _ = by; self.log.push(more); self.at += more; self.at }
}
struct Of<T>(Vec<T>);
impl<T> Of<T> {
    fn put(&mut self, one: T, by: &Cell<u32>)
        requires self.0.len() < 1
        ensures self.0.len() == old(seen(by, self.0.len() as u32)) as usize + 1
    { let _ = by; self.0.push(one); }
    fn finish(self) -> usize ensures result == old(self.0.len()) { self.0.len() }
}

fn swap(a: &mut u32, b: &mut u32) ensures *a == old(*b) && *b == old(*a) { std::mem::swap(a, b); }
fn next(n: &mut u32) -> Option<u32>
    ensures matches!(result, Some(k) if k == old(*n))
{ let was = *n; *n += 1; Some(was) }
fn below(all: &[u32], n: &mut u32)
    requires all.iter().all(|one| *one >= *n)
    ensures all.iter().all(|one| *one >= old(*n))
{ *n += 9; }
fn comma(n: &mut u32) ensures *n == old(*n,) + 1 { *n += 1; }
fn tight(n: &mut u32) ensures *n as u64 == old(*n)as u64 { let _ = n; }

fn ready<T>(one: impl Future<Output = T>) -> T {
    let mut one = std::pin::pin!(one);
    let mut context = std::task::Context::from_waker(std::task::Waker::noop());
    match one.as_mut().poll(&mut context) {
        std::task::Poll::Ready(value) => value,
        std::task::Poll::Pending => unreachable!(),
    }
}

/// Whether it came to its end, and how often it asked.
fn count(run: impl FnOnce(&Cell<u32>)) -> (bool, u32) {
    let by = Cell::new(0);
    let ok = catch_unwind(AssertUnwindSafe(|| run(&by))).is_ok();
    (ok, by.get())
}

fn main() with { Console } {
    let own = || Own { all: vec![1] };
    let walk = || Walk { at: 1, log: Vec::new() };
    let holds = [
        count(|by| named(&mut 1, by)),
        count(|by| unsafe { risky(&mut 1, by) }),
        count(|by| ready(soon(&mut 1, by))),
        count(|by| { let _ = apart((own(), 2), &mut 1, by); }),
        count(|by| { let _ = ready(both((1, 2), 3, &mut 1, by)); }),
        count(|by| { let _ = __rsfx_checked_half(4, by); }),
        count(|by| { let _ = __rsfx_checked_sum((1, 2), by); }),
        count(|by| { let _ = walk().step(2, by); }),
        count(|by| Of(Vec::new()).put("a", by)),
    ];
    println!("{holds:?}");
    let refused = [
        count(|by| named(&mut 10, by)),
        count(|by| unsafe { risky(&mut 10, by) }),
        count(|by| ready(soon(&mut 10, by))),
        count(|by| { let _ = apart((own(), 10), &mut 1, by); }),
        count(|by| { let _ = ready(both((10, 2), 3, &mut 1, by)); }),
        count(|by| { let _ = __rsfx_checked_half(10, by); }),
        count(|by| { let _ = __rsfx_checked_sum((10, 2), by); }),
        count(|by| { let _ = walk().step(10, by); }),
        count(|by| Of(vec!["a"]).put("b", by)),
    ];
    println!("{refused:?}");
    let (mut a, mut b) = (1, 2);
    swap(&mut a, &mut b);
    let was = next(&mut a);
    below(&[5], &mut b);
    comma(&mut b);
    tight(&mut b);
    println!("{a} {was:?} {b} {}", Of(vec!["a"]).finish());
}
"##;

#[test]
fn in_every_shape_it_is_found_once_and_behind_the_requires() {
    let (ok, text) = said_of("shapes", "check", SHAPES);
    assert!(ok, "{text}");
    let (ok, text) = said_of("shapes", "run", SHAPES);
    let all = |one: &str| format!("[{}]\n", [one; 9].join(", "));
    let printed = format!("{}{}3 Some(2) 11 1\n", all("(true, 1)"), all("(false, 0)"));
    assert!(ok && text.contains(&printed), "{text}");
}

/// Where its body is a closure, it is no other than that of a function.
#[test]
fn a_body_may_give_away_what_it_was_lent() {
    let program = "fn all((a, _): (u32, u32), v: &mut Vec<u32>)
    ensures v.len() == old(v.len()) && v.iter().all(|one| *one >= a)
{
    #![allow(clippy::explicit_iter_loop)]
    for one in v { *one += a; }
}
fn both((n, more, _): (&mut u32, u32, String), mut m: &mut u32)
    ensures *n == old(*n) + more && *m == old(*m) + more
{
    let to = n;
    *to += more;
    let from = m;
    m = from;
    *m += more;
}
trait Step { fn step(&mut self, n: &mut u32); }
struct Walk(u32);
impl Step for Walk {
    fn step(&mut self, n: &mut u32) ensures *n == old(*n) + self.0 { let to = n; *to += self.0; }
}
fn main() with { Console } {
    let (mut v, mut n, mut m) = (vec![1, 2], 1, 2);
    all((3, 0), &mut v);
    both((&mut n, 2, String::new()), &mut m);
    Walk(5).step(&mut n);
    println!(\"{v:?} {n} {m}\");
}
";
    let (ok, text) = said_of("given_away", "run", program);
    assert!(ok && text.contains("[4, 5] 8 4\n"), "{text}");
    let (ok, text) = said_of("given_away", "check", program);
    assert!(ok, "{text}");
    let wrong = program.replace("*m += more", "*m += 1");
    let (ok, text) = said_of("given_away_wrong", "run", &wrong);
    assert!(
        !ok && text.contains("rsfx ensures failed: *n == old(*n) + more"),
        "{text}"
    );
}

#[test]
fn the_lines_behind_it_are_said_where_they_stand() {
    let program = "fn f(n: &mut u32)\n    ensures *n == old(\n        *n\n    ) + 1\n        && \"x\"\n{ *n += 1; }\nfn g(n: &mut u32)\n    ensures *n == old(\n        missing\n    )\n{ *n += 0; }\nfn main() {}\n";
    let (ok, text) = said_of("lines", "check", program);
    for said in ["error[E0308] main.rsfx:5: ", "error[E0425] main.rsfx:9: "] {
        assert!(!ok && text.contains(said), "{said}: {text}");
    }
}

#[test]
fn one_that_stands_for_nothing_is_refused() {
    let of_n = "speaks of `n`, which the contract itself binds: give it another name there";
    for (name, clause, contract, why) in [
        (
            "in_requires",
            "requires",
            "*n == old(*n)",
            "stands in a `requires`, which is looked at when the function is entered: write what is in it",
        ),
        (
            "not_one",
            "ensures",
            "old(*n, 1) == 1",
            "takes one expression",
        ),
        (
            "of_result",
            "ensures",
            "old(result).is_none()",
            "speaks of `result`, which is not there before the call",
        ),
        (
            "in_another",
            "covers",
            "old(old(*n)) == 1",
            "stands in another one, which is from before the call already",
        ),
        (
            "of_match",
            "ensures",
            "(match result { Some(n) => n == old(n), None => false })",
            of_n,
        ),
        (
            "of_matches",
            "ensures",
            "matches!(result, Some(n) if n == old(n))",
            of_n,
        ),
        (
            "of_closure",
            "ensures",
            "result.iter().all(|n| *n == old(*n))",
            of_n,
        ),
        (
            "in_macro",
            "ensures",
            "either!(*n => old(*n))",
            "stands in `either!`, whose arguments rsfx cannot read: take it out of the macro",
        ),
    ] {
        let program = format!(
            "macro_rules! either {{ ($a:expr => $b:expr) => {{ $a == $b }}; }}\nfn f(n: &mut u32) -> Option<u32>\n    {clause} {contract}\n{{ Some(*n) }}\nfn main() {{}}\n"
        );
        let said = format!(
            "error[E0414] main.rsfx:3: `old(..)` in the `{clause}` of function `f` {why}\n"
        );
        assert_eq!(
            said_of(name, "check", &program),
            (false, said),
            "{contract}"
        );
    }
}

/// Its body is a closure in it, which cannot give away what it borrows of the function.
#[test]
fn what_lends_and_takes_an_argument_apart_is_refused() {
    let apart = "fn f<'a>((n, by): (&'a mut u32, u32)) -> &'a mut u32\n    ensures *result == old(*n) + by\n{ *n += by; n }\nfn main() {}\n";
    let said = "error[E0113] main.rsfx:2: `f` lends something to be changed and takes an argument apart in its head, where the `old(..)` of its `ensures` cannot be held to; let it take the argument by a name\n";
    assert_eq!(
        said_of("lends_apart", "check", apart),
        (false, said.to_string())
    );
    let by_name = "fn f(all: &mut (u32, u32)) -> &mut u32\n    ensures *result == old(all.0) + 1\n{ all.0 += 1; &mut all.0 }\nfn main() {}\n";
    let (ok, text) = said_of("lends_by_name", "check", by_name);
    assert!(ok, "{text}");
}

#[test]
fn an_old_of_the_program_is_called_as_before() {
    for (name, program, contract) in [
        (
            "function",
            "fn old(n: u32) -> u32 { n + 1 }\nfn f(n: u32) -> u32 ensures CONTRACT { n + 1 }\n",
            "result == old(n)",
        ),
        (
            "used",
            "mod past { pub fn old(n: u32) -> u32 { n + 1 } }\nmod now {\n    use super::past::old;\n    pub fn f(n: u32) -> u32 ensures CONTRACT { n + 1 }\n}\n",
            "result == old(n)",
        ),
        (
            "made",
            "macro_rules! make { ($name:ident) => { fn $name(n: u32) -> u32 { n + 1 } }; }\nmake!(old);\nfn f(n: u32) -> u32 ensures CONTRACT { n + 1 }\n",
            "result == old(n)",
        ),
        (
            "static",
            "fn twice(n: u32) -> u32 { n * 2 }\nstatic old: fn(u32) -> u32 = twice;\nfn f(n: u32) -> u32 ensures CONTRACT { n * 2 }\n",
            "result == old(n)",
        ),
        (
            "argument",
            "fn f(old: fn(u32) -> u32, n: u32) -> u32 ensures CONTRACT { old(n) }\n",
            "result == old(n)",
        ),
        (
            "closure",
            "fn f(n: u32) -> u32 ensures CONTRACT { n }\n",
            "[u32::count_ones].iter().all(|old| old(n) <= 32) && result == n",
        ),
        (
            "field",
            "struct S { old: u32 }\nimpl S { fn old(&self) -> u32 { self.old } }\nfn f(s: &S) -> u32 ensures CONTRACT { s.old }\n",
            "result == s.old && result == s.old()",
        ),
    ] {
        let program = format!("{}fn main() {{}}\n", program.replace("CONTRACT", contract));
        let (ok, text) = said_of(name, "check", &program);
        assert!(ok, "{name}: {text}");
        let (ok, rust) = said_of(name, "emit-rust", &program);
        assert!(
            ok && rust.contains(&format!(
                "    assert!({contract}, \"{{}}\", \"rsfx ensures failed: {contract}\");\n"
            )),
            "{name}: {rust}"
        );
        assert!(!rust.contains("__rsfx_old"), "{name}: {rust}");
    }
}

#[test]
fn what_is_in_it_is_looked_at_like_any_contract() {
    let effect = "#[effect]\ntrait Clock { fn now(&self) -> u64; }\nfn f() -> u64 with { Clock }\n    ensures result >= old(Clock::now())\n{ Clock::now() }\nfn main() {}\n";
    let (ok, text) = said_of("effect", "check", effect);
    assert!(!ok && text.contains("error[E0101] main.rsfx:4: "), "{text}");
    let sealed = "mod model { pub struct Note { pub raw: u32 } }\n#[seal_fields(Note::raw)]\nmod policy { use super::model::Note; pub fn of(note: &Note) -> u32 { note.raw } }\nmod other {\n    use super::model::Note;\n    pub fn f(note: &mut Note)\n        ensures old(note.raw) == 1\n    { let _ = note; }\n}\nfn main() {}\n";
    let (ok, text) = said_of("sealed", "check", sealed);
    assert!(!ok && text.contains("error[E0412] main.rsfx:7: "), "{text}");
}

#[test]
fn each_shape_is_written_so() {
    for (name, program) in [
        ("arguments_by_name", BUMP),
        (
            "an_argument_taken_apart",
            "fn apart((a, more): (u32, u32), n: &mut u32) -> u32\n    requires a < 10\n    ensures *n == old(*n) + more, result == old(a)\n{\n    *n += more;\n    a\n}\nfn main() {}\n",
        ),
        (
            "a_method_of_a_trait",
            "trait Step { fn step(&mut self, more: u32) -> u32; }\nstruct Walk { at: u32 }\nimpl Step for Walk {\n    fn step(&mut self, more: u32) -> u32\n        ensures self.at == old(self.at) + more\n    {\n        self.at += more;\n        self.at\n    }\n}\nfn main() {}\n",
        ),
        (
            "a_const_fn",
            "const fn half(n: u32) -> u32\n    requires n < 10\n    ensures result <= old(n)\n{\n    n / 2\n}\nfn main() {}\n",
        ),
        (
            "a_const_fn_that_takes_an_argument_apart",
            "const fn sum((a, b): (u32, u32)) -> u32\n    requires a < 10\n    ensures result == old(a) + b\n{\n    a + b\n}\nfn main() {}\n",
        ),
    ] {
        let (ok, text) = said_of(name, "check", program);
        assert!(ok, "{name}: {text}");
        let (ok, rust) = said_of(name, "emit-rust", program);
        assert!(ok, "{name}: {rust}");
        insta::assert_snapshot!(name, rust);
    }
}
