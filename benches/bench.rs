//! Benchmarks, run by `just bench`. Criterion does the measuring and the
//! statistics; a timing loop written by hand is not a benchmark here.
//!
//! They measure the checks of `rsfx check`, from the source text to the
//! diagnostics, without `rustc`, which takes most of the time of a command.
//! `cargo bench -- macro_calls` runs one group.

use std::fmt::Write;
use std::hint::black_box;

use criterion::{BenchmarkId, Criterion, criterion_group, criterion_main};

// `rsfx` is a binary without a library, so the checks are compiled into the benchmark. Cargo also
// compiles their unit tests, without the test functions.
#[allow(dead_code, unused_imports)]
#[path = "../src/domain/mod.rs"]
mod domain;

use domain::cfg_ways::Package;
use domain::judged::{CheckResult, judge};
use domain::{effect_names, old, parser};

/// Checks a program in a thread of its own. `proc_macro2` keeps the positions of every text that a
/// thread has parsed, so in one thread, a benchmark would depend on those that ran before it. The
/// command checks one program.
fn check(source: &str) -> CheckResult {
    std::thread::scope(|scope| {
        let thread = std::thread::Builder::new().stack_size(STACK);
        let checked = thread.spawn_scoped(scope, || check_in_thread(source));
        checked
            .expect("a thread starts")
            .join()
            .expect("the check does not panic")
    })
}

/// The size of the stack of the main thread on Linux.
const STACK: usize = 8 << 20;

/// Checks a program in one file, one configuration after the other.
fn check_in_thread(source: &str) -> CheckResult {
    let mut program = parser::read_source(source).expect("the program of a benchmark parses");
    effect_names::resolve(&mut program);
    old::resolve(&mut program);
    judge(&program, &Package::default(), &|all, check| {
        all.into_iter().map(check).collect()
    })
}

/// Programs as they are written: what most users see.
fn examples(c: &mut Criterion) {
    let mut group = c.benchmark_group("examples");
    for (name, source) in [
        (
            "order_domain",
            include_str!("../examples/order_domain.rsfx"),
        ),
        (
            "mocked_store",
            include_str!("../examples/mocked_store.rsfx"),
        ),
        (
            "strict_rules",
            include_str!("../examples/strict_rules.rsfx"),
        ),
    ] {
        group.bench_function(name, |b| b.iter(|| check(black_box(source))));
    }
    group.finish();
}

/// A function with the attribute `rule` that calls macros of the program `calls` times. `rules`
/// defines `m`.
fn calling(rule: &str, rules: &str, calls: usize) -> String {
    repeating(rule, rules, calls, |at| format!("m!(n, {at})"))
}

/// A function that adds up `calls` calls. `call` returns the one of this number.
fn repeating(rule: &str, rules: &str, calls: usize, call: impl Fn(usize) -> String) -> String {
    let mut source = format!("{rules}\n{rule}\nfn total(n: u64) -> u64 {{\n    let mut t = n;\n");
    for at in 0..calls {
        writeln!(source, "    t += {};", call(at)).expect("a String takes any text");
    }
    source.push_str("    t\n}\n\nfn main() {}\n");
    source
}

const NO_ALLOC: &str = "#[no_alloc]";

const FLAT: &str = "macro_rules! m { ($a:expr, $b:expr) => {{ let x = $a; x + $b }}; }";
const NESTED: &str = "macro_rules! low { ($a:expr) => {{ let y = $a; y * 2 }}; }\n\
                      macro_rules! m { ($a:expr, $b:expr) => { low!($a) + low!($b) }; }";

/// Many calls in one body.
fn macro_calls(c: &mut Criterion) {
    let mut group = c.benchmark_group("macro_calls");
    let with_cfg = "macro_rules! m { ($a:expr, $b:expr) => {{ \
                    #[cfg(unix)] let x = $a; #[cfg(not(unix))] let x = $b; x + $b }}; }";
    for (name, rules) in [("flat", FLAT), ("nested", NESTED), ("with_cfg", with_cfg)] {
        for calls in [20, 200] {
            let source = calling(NO_ALLOC, rules, calls);
            let id = BenchmarkId::new(name, calls);
            group.bench_with_input(id, &source, |b, source| b.iter(|| check(black_box(source))));
        }
    }
    group.finish();
}

/// Many calls by a method and by a path in one body under `#[no_alloc]`, which asks what each of
/// them leads to.
fn no_alloc_calls(c: &mut Criterion) {
    let mut group = c.benchmark_group("no_alloc_calls");
    let items = "#[derive(Clone)]\nstruct S { n: u64 }\n\
                 impl S {\n    fn add(&self, a: u64) -> u64 { a + self.n }\n}\n\
                 trait Twice { fn twice(&self, a: u64) -> u64 { a * 2 } }\nimpl Twice for S {}\n\
                 const ONE: S = S { n: 1 };";
    for calls in [20, 200] {
        let source = repeating(NO_ALLOC, items, calls, |at| match at % 4 {
            0 => format!("ONE.add({at})"),
            1 => format!("S::add(&ONE, {at})"),
            2 => format!("ONE.twice({at})"),
            _ => format!("Clone::clone(&ONE).add({at})"),
        });
        let id = BenchmarkId::new("calls", calls);
        group.bench_with_input(id, &source, |b, source| b.iter(|| check(black_box(source))));
    }
    group.finish();
}

/// Calls of macros, and of functions and methods, under the two rules that read the body with the
/// code of the macros in it.
fn expanded_body(c: &mut Criterion) {
    let mut group = c.benchmark_group("expanded_body");
    let rule = "#[no_swallow]\n#[no_wildcard_match]";
    for (name, rules) in [("flat", FLAT), ("nested", NESTED)] {
        for calls in [20, 200] {
            let source = calling(rule, rules, calls);
            let id = BenchmarkId::new(name, calls);
            group.bench_with_input(id, &source, |b, source| b.iter(|| check(black_box(source))));
        }
    }
    let items = "struct S;\nimpl S {\n    fn add(&self, a: u64) -> u64 { a }\n}\n\
                 fn id(a: u64) -> u64 { a }";
    for calls in [20, 200] {
        let source = repeating(rule, items, calls, |at| format!("S.add(id({at}))"));
        let id = BenchmarkId::new("calls", calls);
        group.bench_with_input(id, &source, |b, source| b.iter(|| check(black_box(source))));
    }
    group.finish();
}

/// Many calls in one body under `#[seal_fields]`, which reads a field of the value of each.
fn sealed_fields(c: &mut Criterion) {
    let mut group = c.benchmark_group("sealed_fields");
    let items = "mod ast {\n    pub struct Attr { pub text: u64 }\n    \
                 pub struct Note { pub text: u64 }\n}\n\
                 #[seal_fields(crate::ast::Attr::text)]\nmod classifier {}\n\
                 struct S;\nimpl S {\n    fn own(&self) -> ast::Note { ast::Note { text: 0 } }\n}\n\
                 trait Given { fn given(&self) -> ast::Note { ast::Note { text: 0 } } }\n\
                 impl Given for S {}";
    for calls in [20, 200] {
        let source = repeating("", items, calls, |at| match at % 2 {
            0 => "S.own().text".to_string(),
            _ => "S.given().text".to_string(),
        });
        let id = BenchmarkId::new("calls", calls);
        group.bench_with_input(id, &source, |b, source| b.iter(|| check(black_box(source))));
    }
    group.finish();
}

/// Calls that stay, as their code is nested too deeply, each with a method call in the text of its
/// own, under the rule that reads these texts for what is constructed.
fn owned_calls(c: &mut Criterion) {
    let mut group = c.benchmark_group("owned_calls");
    let (open, close) = ("(".repeat(70), ")".repeat(70));
    let rules = format!(
        "#[owns(Root, Part)]\nmod owning {{\n    pub struct Part;\n    \
         pub struct Root {{ pub part: Part }}\n}}\n\
         struct S;\nimpl S {{\n    fn add(&self, a: u64) -> u64 {{ a }}\n}}\n\
         macro_rules! m {{ ($a:expr) => {{ {open}S.add($a){close} }}; }}"
    );
    for calls in [20, 200] {
        let source = repeating("", &rules, calls, |at| format!("m!({at})"));
        let id = BenchmarkId::new("deep", calls);
        group.bench_with_input(id, &source, |b, source| b.iter(|| check(black_box(source))));
    }
    group.finish();
}

/// Many calls with a `#[cfg(..)]` in their arguments.
fn macro_arguments(c: &mut Criterion) {
    let mut group = c.benchmark_group("macro_arguments");
    let rules = "macro_rules! m { ($a:expr) => { $a + 1 }; }";
    let arg = "{ #[cfg(unix)] let x = n; #[cfg(not(unix))] let x = 2; x + ";
    for (name, before, behind) in [
        ("standard", "u64::from(matches!(", ", 1))"),
        ("own", "m!(", ")"),
    ] {
        for calls in [20, 200] {
            let call = |at: usize| format!("{before}{arg}{at} }}{behind}");
            let source = repeating(NO_ALLOC, rules, calls, call);
            let id = BenchmarkId::new(name, calls);
            group.bench_with_input(id, &source, |b, source| b.iter(|| check(black_box(source))));
        }
    }
    group.finish();
}

/// One call of a macro that calls itself for each of its arguments.
fn recursive_macro(c: &mut Criterion) {
    let mut group = c.benchmark_group("recursive_macro");
    group.sample_size(20);
    let plain = "$h + m!($($t)*)";
    let blocks = "{ let n = $h; fn f() {} f(); n + m!($($t)*) }";
    for (name, step) in [("plain", plain), ("blocks", blocks)] {
        for depth in [10, 30, 100] {
            let source = format!(
                "macro_rules! m {{ () => {{ 0usize }}; ($h:tt $($t:tt)*) => {{ {step} }}; }}\n\
                 #[no_alloc]\nfn total() -> usize {{ m!({}) }}\n\nfn main() {{}}\n",
                "1 ".repeat(depth)
            );
            let id = BenchmarkId::new(name, depth);
            group.bench_with_input(id, &source, |b, source| b.iter(|| check(black_box(source))));
        }
    }
    group.finish();
}

/// A macro in a module that calls itself twice without end: `rustc` rejects it, and `rsfx` must
/// come to an end.
fn endless_macro(c: &mut Criterion) {
    let mut group = c.benchmark_group("endless_macro");
    group.sample_size(10);
    let source = "macro_rules! m { ($($t:tt)*) => { m!($($t)* a); m!($($t)* b); }; }\n\
                  m!();\n\nfn main() {}\n";
    group.bench_function("module", |b| b.iter(|| check(black_box(source))));
    group.finish();
}

criterion_group!(
    benches,
    examples,
    macro_calls,
    no_alloc_calls,
    expanded_body,
    sealed_fields,
    owned_calls,
    macro_arguments,
    recursive_macro,
    endless_macro
);
criterion_main!(benches);
