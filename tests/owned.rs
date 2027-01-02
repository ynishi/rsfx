//! `#[owns(..)]`: which code constructs a value of an owned type outside of its module (`E0405`),
//! and which types an aggregate contains (`E0406`).

use std::path::Path;
use std::process::Command;

/// Runs `rsfx check` on `src`. Returns whether it succeeds, and its output.
fn check(name: &str, src: &str) -> (bool, String) {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("owned")
        .join(name);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("main.rsfx"), src).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .current_dir(dir)
        .args(["--work-dir", "work", "check", "main.rsfx"])
        .output()
        .unwrap();
    let text = [out.stdout, out.stderr].concat();
    (out.status.success(), String::from_utf8(text).unwrap())
}

/// The lines of `output` that report an error.
fn errors(output: &str) -> Vec<&str> {
    let lines = output.lines();
    lines.filter(|line| line.starts_with("error[")).collect()
}

/// An aggregate with a type of each form. `Order` is its root.
const ORDER: &str = r#"#[owns(Order, Item, Status, Mark, Line)]
mod order {
    pub struct Order { pub items: Vec<Item>, pub status: Status, pub mark: Mark, pub line: Line }
    pub struct Item { pub quantity: u32 }
    #[derive(PartialEq, Debug)]
    pub struct Mark;
    pub struct Line(pub u32);
    #[derive(PartialEq, Debug)]
    pub enum Status { Open, Paid(u32), Sent { at: u32 } }
    impl Item {
        pub fn new(quantity: u32) -> Item { Item { quantity } }
        pub fn double(x: u32) -> u32 { x * 2 }
    }
    pub fn item() -> Item { Item { quantity: 1 } }
    pub fn status() -> Status { Status::Open }
    pub fn mark() -> Mark { Mark }
    pub fn line() -> Line { Line(1) }
}
macro_rules! id { ($e:expr) => { $e }; }
macro_rules! again { ($e:expr) => { id!($e) }; }
macro_rules! item { ($q:expr) => { order::Item { quantity: $q } }; }
macro_rules! open { () => { order::Status::Open }; }
macro_rules! open_again { () => { open!() }; }
macro_rules! same { ($a:expr, $b:expr) => { $a == $b }; }
macro_rules! pattern { ($p:pat) => { $p }; }
macro_rules! is { ($e:expr, $p:pat) => { match $e { $p => true, _ => false } }; }
macro_rules! is_again { ($e:expr, $p:pat) => { is!($e, $p) }; }
macro_rules! skip { ($($t:tt)*) => {}; }
"#;

/// The program with this code after [`ORDER`], on one line.
fn after_order(code: &str) -> String {
    format!("{ORDER}{code}\nfn main() {{}}\n")
}

/// Asserts that each piece of code after [`ORDER`] has one error, `E0405`, on its line.
fn assert_constructs(cases: &[(&str, &str)]) {
    let line = ORDER.lines().count() + 1;
    let start = format!("error[E0405] main.rsfx:{line}: ");
    for (name, code) in cases {
        let (_, output) = check(name, &after_order(code));
        let found = errors(&output);
        assert!(
            found.len() == 1 && found[0].starts_with(&start),
            "{name}: {code}\n{output}"
        );
    }
}

fn assert_accepted(cases: &[(&str, &str)]) {
    for (name, code) in cases {
        let (ok, output) = check(name, &after_order(code));
        assert!(ok, "{name}: {code}\n{output}");
    }
}

#[test]
fn every_kind_of_code_is_checked() {
    assert_constructs(&[
        ("fn", "fn f() { let _ = order::Item { quantity: 1 }; }"),
        (
            "extern-fn",
            "extern \"C\" fn f() { let _ = order::Item { quantity: 1 }; }",
        ),
        (
            "trait-impl",
            "struct P; impl Default for P { fn default() -> Self { let _ = order::Item { quantity: 1 }; P } }",
        ),
        (
            "trait-default",
            "trait T { fn f() { let _ = order::Item { quantity: 1 }; } }",
        ),
        (
            "const",
            "const I: order::Item = order::Item { quantity: 1 };",
        ),
        (
            "static",
            "static I: order::Item = order::Item { quantity: 1 };",
        ),
        (
            "assoc-const",
            "struct P; impl P { const I: order::Item = order::Item { quantity: 1 }; fn f(&self) {} }",
        ),
        (
            "trait-const",
            "trait T { const I: order::Item = order::Item { quantity: 1 }; }",
        ),
        (
            "inner-fn",
            "fn f() { fn g() -> order::Item { order::Item { quantity: 1 } } let _ = g(); }",
        ),
        // Once, and not again with the function.
        (
            "requires",
            "fn f(q: u32) -> u32 requires (order::Item { quantity: q }).quantity > 0 { q }",
        ),
        (
            "ensures",
            "fn f(q: u32) -> u32 ensures result == (order::Item { quantity: q }).quantity { q }",
        ),
    ]);
}

#[test]
fn a_value_is_constructed_in_every_form_of_expression() {
    assert_constructs(&[
        (
            "tuple",
            "fn f() { let _ = (order::Item { quantity: 1 }, 1); }",
        ),
        ("array", "fn f() { let _ = [order::Item { quantity: 1 }]; }"),
        (
            "vec",
            "fn f() { let _ = vec![order::Item { quantity: 1 }]; }",
        ),
        (
            "format",
            "fn f() -> String { format!(\"{n}\", n = order::Item { quantity: 1 }.quantity) }",
        ),
        (
            "matched",
            "fn f() -> bool { matches!(order::Line(1), order::Line(_)) }",
        ),
        (
            "loop",
            "fn f() { loop { let _ = order::Item { quantity: 1 }; } }",
        ),
        (
            "assign",
            "fn f() { let mut a = order::item(); a = order::Item { quantity: 1 }; let _ = a; }",
        ),
        (
            "unsafe",
            "fn f() { unsafe { let _ = order::Item { quantity: 1 }; } }",
        ),
        (
            "closure",
            "fn f() { let g = || order::Line(1); let _ = g(); }",
        ),
        (
            "guard",
            "fn f(n: u32) -> u32 { match n { x if order::Line(x).0 > 1 => 1, _ => 2 } }",
        ),
        (
            "rest",
            "fn f() -> order::Item { order::Item { ..order::item() } }",
        ),
        (
            "operand",
            "fn f() -> bool { order::status() == order::Status::Paid(1) }",
        ),
        // The unit variant is passed on, and not only compared.
        (
            "passed-unit",
            "fn g(s: order::Status) -> bool { s == order::status() } fn f() -> bool { g(order::Status::Open) }",
        ),
    ]);
}

#[test]
fn every_form_of_a_type_is_constructed_by_its_path() {
    assert_constructs(&[
        ("tuple-struct", "fn f() -> order::Line { order::Line(1) }"),
        ("unit-struct", "fn f() -> order::Mark { order::Mark }"),
        (
            "constructor",
            "fn f() -> Option<order::Line> { Some(1).map(order::Line) }",
        ),
        (
            "variant-constructor",
            "fn f() -> Option<order::Status> { Some(1).map(order::Status::Paid) }",
        ),
        (
            "variant-unit",
            "fn f() -> order::Status { order::Status::Open }",
        ),
        (
            "variant-tuple",
            "fn f() -> order::Status { order::Status::Paid(1) }",
        ),
        (
            "variant-struct",
            "fn f() -> order::Status { order::Status::Sent { at: 1 } }",
        ),
        (
            "self-literal",
            "trait N { fn n() -> Self; } impl N for order::Item { fn n() -> Self { Self { quantity: 1 } } }",
        ),
        (
            "self-variant",
            "trait N { fn n() -> Self; } impl N for order::Status { fn n() -> Self { Self::Open } }",
        ),
        (
            "self-const",
            "impl order::Item { pub const ZERO: Self = Self { quantity: 0 }; pub fn n(&self) -> u32 { 1 } }",
        ),
        (
            "self-extern",
            "impl order::Item { pub extern \"C\" fn zero() -> Self { Self { quantity: 0 } } pub fn n(&self) -> u32 { 1 } }",
        ),
        (
            "self-in-body",
            "fn f() { trait N { fn n() -> Self; } impl N for order::Item { fn n() -> Self { Self { quantity: 1 } } } }",
        ),
    ]);
}

#[test]
fn a_type_is_told_by_its_declaration() {
    assert_constructs(&[
        (
            "use-as",
            "use order::Item as Row; fn f() -> Row { Row { quantity: 1 } }",
        ),
        (
            "glob",
            "use order::*; fn f() -> Item { Item { quantity: 1 } }",
        ),
        (
            "type-alias",
            "type Row = order::Item; fn f() -> Row { Row { quantity: 1 } }",
        ),
        (
            "type-alias-in-body",
            "fn f() { type Row = order::Item; let _ = Row { quantity: 1 }; }",
        ),
        (
            "enum-alias",
            "type S = order::Status; fn f() -> S { S::Open }",
        ),
        (
            "variant-by-glob",
            "use order::Status::*; fn f() -> order::Status { Paid(1) }",
        ),
        (
            "use-in-block",
            "mod menu { pub struct Item { pub quantity: u32 } } use menu::Item; fn f() { { use order::Item; let _ = Item { quantity: 1 }; } let _ = Item { quantity: 1 }; }",
        ),
    ]);
    assert_accepted(&[
        (
            "other-module",
            "mod menu { pub struct Item { pub label: u32 } pub fn f() -> Item { Item { label: 1 } } }",
        ),
        (
            "other-variant",
            "enum Token { Item(u32), End } fn f() -> Token { Token::Item(1) }",
        ),
        (
            "other-variant-struct",
            "enum Token { Item { n: u32 }, End } fn f() -> Token { Token::Item { n: 1 } }",
        ),
        (
            "body-type",
            "use order::*; fn f() -> u32 { struct Item { q: u32 } let i = Item { q: 1 }; i.q } fn g(l: Line) {}",
        ),
        (
            "block-use",
            "mod menu { pub struct Item { pub label: u32 } } use order::*; fn f() -> u32 { use menu::Item; let i = Item { label: 1 }; i.label } fn g(l: Line) {}",
        ),
        (
            "own-shadows-glob",
            "mod own { use crate::order::Status::*; pub struct Open; pub fn f() -> Open { Open } pub fn g(s: crate::order::Status) -> bool { matches!(s, Paid(_)) } }",
        ),
    ]);
}

#[test]
fn what_does_not_construct_a_value_is_accepted() {
    assert_accepted(&[
        (
            "let",
            "fn f() -> u32 { let order::Item { quantity } = order::item(); quantity }",
        ),
        (
            "match",
            "fn f() -> u32 { match order::status() { order::Status::Open => 0, order::Status::Paid(n) => n, order::Status::Sent { at } => at } }",
        ),
        (
            "if-let",
            "fn f() -> u32 { if let order::Status::Paid(n) = order::status() { n } else { 0 } }",
        ),
        (
            "param",
            "fn f(order::Item { quantity }: order::Item) -> u32 { quantity }",
        ),
        (
            "closure-param",
            "fn f() -> u32 { let g = |order::Item { quantity }: order::Item| quantity; g(order::item()) }",
        ),
        (
            "assignee",
            "fn f() -> u32 { let q; let r; order::Item { quantity: q } = order::item(); (order::Line(r), _) = (order::line(), 1); q + r }",
        ),
        (
            "matches",
            "fn f() -> bool { matches!(order::status(), order::Status::Paid(_)) }",
        ),
        ("module-fn", "fn f() -> order::Item { order::item() }"),
        (
            "type-fns",
            "fn f() -> u32 { let _ = order::Item::new(1); order::Item::double(1) }",
        ),
        (
            "root",
            "fn f() -> order::Order { order::Order { items: Vec::new(), status: order::status(), mark: order::mark(), line: order::line() } }",
        ),
        (
            "compared",
            "fn f() -> bool { order::status() == order::Status::Open || order::Mark != order::mark() }",
        ),
        (
            "compared-ref",
            "fn f(s: &order::Status) -> bool { s == &order::Status::Open }",
        ),
    ]);
}

/// `assert_eq!` and the like compare their first two arguments, as `==` does.
#[test]
fn a_value_that_an_assertion_compares_is_not_constructed() {
    assert_accepted(&[
        (
            "assert-eq",
            "fn f() { assert_eq!(order::status(), order::Status::Open); assert_eq!(order::Mark == order::mark(), true, \"{}\", 1); }",
        ),
        (
            "assert-ne-ref",
            "fn f() { assert_ne!(&order::Status::Open, &order::status()); }",
        ),
        (
            "debug-assert",
            "fn f() { debug_assert_eq!(order::status(), order::Status::Open, \"m\"); debug_assert_ne!(order::status(), order::Status::Open); }",
        ),
        (
            "assert-eq-macro",
            "fn f() { assert_eq!(order::status(), open!()); }",
        ),
    ]);
    assert_constructs(&[
        (
            "assert-eq-made",
            "fn f() { assert_eq!(order::line().0, order::Line(1).0); }",
        ),
        (
            "assert-eq-variant",
            "fn f() { assert_eq!(order::status(), order::Status::Paid(1)); }",
        ),
        (
            "assert-eq-message",
            "fn f() { assert_eq!(1, 1, \"{:?}\", order::Status::Open); }",
        ),
        (
            "assert-value",
            "fn g(s: order::Status) -> bool { s == order::status() } fn f() { assert!(g(order::Status::Open)); }",
        ),
        (
            "own-assert-eq",
            "macro_rules! assert_eq { ($a:expr, $b:expr) => { let _ = ($a, $b); }; } fn f() { assert_eq!(1, order::Status::Open); }",
        ),
    ]);
    // It is judged by its expansion, which compares.
    assert_accepted(&[(
        "own-assert-eq-compares",
        "macro_rules! assert_eq { ($m:expr, $n:expr, $a:expr) => { let _ = $a == order::status(); }; } fn f() { assert_eq!(1, 2, order::Status::Open); }",
    )]);
}

/// An array length, a `const` argument and a discriminant are code, wherever the type is.
#[test]
fn code_in_types_and_discriminants_is_checked() {
    assert_constructs(&[
        (
            "type-return",
            "extern \"C\" fn f() -> &'static [u8; { let _ = order::Line(1); 1 }] { &[0] }",
        ),
        (
            "type-param",
            "fn f(a: [u8; { let _ = order::Line(1); 1 }]) {}",
        ),
        (
            "type-extern",
            "extern \"C\" fn f(a: &[u8; { let _ = order::Line(1); 1 }]) {}",
        ),
        (
            "type-method",
            "struct P; impl P { fn f(&self, a: [u8; { let _ = order::Line(1); 1 }]) {} }",
        ),
        (
            "type-trait-method",
            "trait T { fn f(a: [u8; { let _ = order::Line(1); 1 }]); }",
        ),
        (
            "type-trait-impl",
            "trait T { fn f(a: [u8; 1]); } struct P; impl T for P { fn f(a: [u8; { let _ = order::Line(1); 1 }]) {} }",
        ),
        (
            "type-field",
            "struct P { a: [u8; { let _ = order::Line(1); 1 }] }",
        ),
        (
            "type-alias-length",
            "type A = [u8; { let _ = order::Line(1); 1 }];",
        ),
        (
            "type-const",
            "const A: [u8; { let _ = order::Line(1); 1 }] = [0];",
        ),
        (
            "type-assoc-const",
            "struct P; impl P { const A: [u8; { let _ = order::Line(1); 1 }] = [0]; fn f(&self) {} }",
        ),
        (
            "type-const-argument",
            "struct W<const N: usize>; fn f(w: W<{ order::Line(1).0 as usize }>) {}",
        ),
        (
            "type-impl-header",
            "struct W<const N: usize>; trait T {} macro_rules! make { () => { impl T for W<{ order::Line(1).0 as usize }> {} }; } make!();",
        ),
        ("discriminant", "enum E { A = order::Line(1).0 as isize }"),
        (
            "discriminant-in-body",
            "fn f() { enum E { A = order::Line(1).0 as isize } }",
        ),
        (
            "type-of-let",
            "fn f() { let a: [u8; { let _ = order::Line(1); 1 }] = [0]; }",
        ),
        (
            "type-impl-trait-in-body",
            "fn f() { trait T<const N: u32> {} struct P; impl T<{ order::Line(1).0 }> for P {} }",
        ),
        (
            "type-supertrait-in-body",
            "fn f() { trait T<const N: u32> {} trait U: T<{ order::Line(1).0 }> {} }",
        ),
        (
            "type-argument-of-call",
            "fn c<const N: u32>() {} fn f() { c::<{ order::Line(1).0 }>(); }",
        ),
        (
            "type-argument-of-method",
            "struct P; impl P { fn c<const N: u32>(&self) {} } fn f(p: P) { p.c::<{ order::Line(1).0 }>(); }",
        ),
        (
            "type-macro-length",
            "macro_rules! n { () => { { let _ = order::Line(1); 1 } }; } struct P { a: [u8; n!()] }",
        ),
        (
            "type-in-expansion",
            "macro_rules! make { () => { struct P { a: [u8; { let _ = order::Line(1); 1 }] } }; } make!();",
        ),
    ]);
    assert_accepted(&[(
        "type-plain",
        "const N: usize = 2; struct W<const M: usize>; enum E { A = 1, B = N as isize } struct P { a: [u8; N], w: W<{ N + 1 }> }",
    )]);
}

/// The value of a `static` of `thread_local!` is that of a `static`.
#[test]
fn the_values_of_thread_locals_are_checked() {
    assert_constructs(&[
        (
            "thread-local-module",
            "thread_local! { static L: order::Line = order::Line(1); }",
        ),
        (
            "thread-local-body",
            "fn f() { thread_local! { static L: order::Line = order::Line(1); } }",
        ),
        (
            "thread-local-path",
            "std::thread_local! { static L: order::Line = order::Line(1) }",
        ),
        (
            "thread-local-const",
            "thread_local! { static L: order::Line = const { order::Line(1) }; }",
        ),
        (
            "thread-local-inside",
            "use std::cell::RefCell; thread_local! { static L: RefCell<order::Line> = RefCell::new(order::Line(1)); }",
        ),
        (
            "thread-local-second",
            "thread_local! { static K: u8 = 1; pub static L: order::Line = order::Line(1); }",
        ),
        (
            "thread-local-macro-value",
            "thread_local! { static L: order::Line = id!(order::Line(1)); }",
        ),
        (
            "thread-local-from-macro",
            "macro_rules! l { ($e:expr) => { thread_local! { static L: order::Line = $e; } }; } fn f() { l!(order::Line(1)); }",
        ),
        (
            "thread-local-from-macro-in-module",
            "macro_rules! l { () => { thread_local! { static L: order::Line = order::Line(1); } }; } l!();",
        ),
        // One of the program that keeps its arguments.
        (
            "thread-local-own-kept",
            "macro_rules! thread_local { ($($t:tt)*) => { $($t)* }; } fn f() { thread_local! { static L: order::Line = order::Line(1); } }",
        ),
    ]);
    assert_accepted(&[
        (
            "thread-local-new",
            "thread_local! { static L: order::Item = order::Item::new(1); }",
        ),
        (
            "thread-local-new-in-body",
            "fn f() { thread_local! { static L: order::Item = order::Item::new(1); } }",
        ),
        (
            "thread-local-own-dropped",
            "macro_rules! thread_local { ($($t:tt)*) => {}; } fn f() { thread_local! { static L: order::Line = order::Line(1); } }",
        ),
    ]);
    let inside = "#[owns(Order, Line)]\nmod order {\n    pub struct Order(pub Line);\n    pub struct Line(pub u32);\n    \
                  thread_local! { static L: Line = Line(1); }\n    \
                  pub fn f() { thread_local! { static L: Line = Line(1); } }\n}\nfn main() {}\n";
    let (is_ok, output) = check("thread-local-owner", inside);
    assert!(is_ok && errors(&output).is_empty(), "{output}");
}

/// What a macro does with its arguments may be unknown, and which of its rules applies.
#[test]
fn code_whose_use_is_unknown_is_not_reported() {
    let is_reported = |name: &str, code: &str| {
        let (_, output) = check(name, &after_order(code));
        output.contains("error[E0405]")
    };
    // More calls inside one another than are expanded.
    let deep = |count: usize| {
        format!(
            "macro_rules! deep {{ () => {{ order::Line(1) }}; (x $($r:tt)*) => {{ deep!($($r)*) }}; }} fn f() {{ let _ = deep!({}); }}",
            "x ".repeat(count)
        )
    };
    assert!(is_reported("unknown-expanded", &deep(3)));
    assert!(!is_reported("unknown-not-expanded", &deep(140)));
    for (name, code) in [
        (
            "unknown-pattern",
            "fn f() { other::assert_matches!(order::item(), order::Item { quantity: 1 }); }",
        ),
        ("unknown-value", "fn f() { other::run!(order::Line(1)); }"),
        // It is not the one of the standard library, and none of its rules matches.
        (
            "unknown-thread-local",
            "macro_rules! thread_local { (x) => {}; } fn f() { thread_local! { static L: order::Line = order::Line(1); } }",
        ),
        (
            "unknown-block",
            "fn f() { other::run!({ order::Line(1) }); }",
        ),
        (
            "unknown-by-use",
            "use other::vec; fn f() { let _ = vec![order::Line(1)]; }",
        ),
    ] {
        assert!(!is_reported(name, code), "{name}: {code}");
    }
}

/// The code that a macro generates is checked as if it were written at the call.
#[test]
fn a_macro_constructs_a_value_at_its_call() {
    assert_constructs(&[
        ("macro", "fn f() -> order::Item { item!(1) }"),
        ("macro-arg", "fn f() -> order::Line { id!(order::Line(1)) }"),
        (
            "macro-arg-twice",
            "macro_rules! twice { ($e:expr) => { ($e, $e) }; } fn f() { let _ = twice!(order::Line(1)); }",
        ),
        (
            "macro-arg-of-arg",
            "fn f() -> order::Line { id!(id!(order::Line(1))) }",
        ),
        (
            "macro-arg-passed-on",
            "fn f() -> order::Line { again!(order::Line(1)) }",
        ),
        ("macro-in-vec", "fn f() { let _ = vec![item!(1)]; }"),
        (
            "macro-statement",
            "macro_rules! run { ($e:expr) => { let _ = $e; }; } fn f() { run!(order::Line(1)); }",
        ),
        (
            "macro-with-vec",
            "macro_rules! all { ($e:expr) => { vec![$e] }; } fn f() { let _ = all!(order::Line(1)); }",
        ),
        (
            "macro-item",
            "macro_rules! make { () => { fn g() -> order::Line { order::Line(1) } }; } fn f() { make!(); }",
        ),
        (
            "macro-of-body",
            "fn f() -> order::Line { macro_rules! line { () => { order::Line(1) }; } line!() }",
        ),
        (
            "macro-self",
            "macro_rules! own { () => { Self { quantity: 1 } }; } trait N { fn n() -> Self; } impl N for order::Item { fn n() -> Self { own!() } }",
        ),
        ("macro-unit", "fn f() -> order::Status { open_again!() }"),
        (
            "macro-pattern-and-value",
            "fn f() -> order::Status { match order::status() { open!() => open!(), s => s } }",
        ),
        (
            "macro-ignores-args",
            "macro_rules! mk { ($($x:tt)*) => { order::Item { quantity: 1 } }; } fn f() -> order::Item { mk!(a) }",
        ),
    ]);
}

/// A call in generated code is equal to an earlier one, which constructs no value where it is.
#[test]
fn equal_calls_in_generated_code_are_told_apart_by_their_place() {
    assert_constructs(&[
        (
            "nested-pattern-and-value",
            "macro_rules! kept { () => { match order::status() { open!() => open!(), s => s } }; } fn f() -> order::Status { kept!() }",
        ),
        (
            "nested-self",
            "macro_rules! own { () => { Self { quantity: 1 } }; } macro_rules! both { () => { struct P { quantity: u32 } trait N { fn n() -> Self; } impl N for P { fn n() -> Self { own!() } } impl N for order::Item { fn n() -> Self { own!() } } }; } fn f() { both!(); }",
        ),
    ]);
}

#[test]
fn a_macro_that_does_not_construct_a_value_is_accepted() {
    assert_accepted(&[
        (
            "macro-as-pattern",
            "fn f() -> bool { match order::status() { open!() => true, pattern!(order::Status::Paid(_)) => false, _ => false } }",
        ),
        (
            "macro-as-pattern-nested",
            "fn f() -> bool { match order::status() { open_again!() => true, _ => false } }",
        ),
        (
            "macro-with-pattern",
            "fn f() -> bool { is!(order::status(), order::Status::Paid(_)) }",
        ),
        (
            "macro-with-pattern-passed-on",
            "fn f() -> bool { is_again!(order::status(), order::Status::Paid(_)) }",
        ),
        (
            "macro-with-macro-pattern",
            "fn f() -> bool { is_again!(order::status(), open!()) }",
        ),
        (
            "macro-that-drops",
            "fn f() { skip!(order::Item { quantity: 1 }); skip!({ order::Line(1) }); }",
        ),
        (
            "macro-compared",
            "fn f() -> bool { same!(order::status(), order::Status::Open) || order::status() == open_again!() }",
        ),
        (
            "stringify",
            "fn f() -> &'static str { stringify!(order::Item { quantity: 1 }) } fn g() -> &'static str { stringify!({ order::Line(1) }) }",
        ),
    ]);
}

#[test]
fn the_message_names_the_code_and_the_modules_that_own_the_type() {
    let message = |name: &str, src: &str| {
        let (_, output) = check(name, src);
        let found = errors(&output);
        assert_eq!(found.len(), 1, "{output}");
        found[0].to_string()
    };
    let value = after_order("const I: order::Item = order::Item { quantity: 1 };");
    let value = message("message-value", &value);
    assert!(
        value.ends_with(
            "the value of `I` constructs owned type `Item` outside its owning module `order`"
        ),
        "{value}"
    );
    let function = message("message-fn", &after_order("fn f() { order::Line(1); }"));
    assert!(
        function.ends_with(
            "function `f` constructs owned type `Line` outside its owning module `order`"
        ),
        "{function}"
    );
}

/// The line is that of the code in an argument, and else that of the call, whose macro is named.
#[test]
fn the_message_names_the_macro_with_the_code_in_its_rules() {
    let src = after_order(
        "macro_rules! twice { ($e:expr) => { ($e, $e) }; }
macro_rules! low { () => { order::Line(1) }; }
macro_rules! through { () => { low!() }; }
fn in_the_rules() {
    let _ = item!(1); // HIT item
    let _ = through!(); // HIT through
    let _ = id!(low!()); // HIT low
    macro_rules! own { () => { order::Line(1) }; }
    let _ = own!(); // HIT own
}
fn in_an_argument() {
    let _ = twice!(
        order::Line(1) // HIT
    );
}
fn in_a_contract() -> u32
    ensures through!().0 == result // HIT through
{
    1
}",
    );
    let (_, output) = check("message-macro", &src);
    let found = errors(&output).into_iter().map(|line| {
        let (at, message) = line
            .split_once("main.rsfx:")
            .unwrap()
            .1
            .split_once(": ")
            .unwrap();
        let by = message.split_once(" (in the expansion of `");
        let by = by.map_or("", |(_, by)| by.trim_end_matches("!`)"));
        (at.parse::<usize>().unwrap(), by)
    });
    let mut found: Vec<(usize, &str)> = found.collect();
    found.sort_unstable();
    let marked = src.lines().enumerate().filter_map(|(at, line)| {
        let (_, by) = line.split_once("// HIT")?;
        Some((at + 1, by.trim()))
    });
    assert_eq!(found, marked.collect::<Vec<_>>(), "{output}");
}

/// Two modules may own types of one name, and one type.
#[test]
fn two_modules_own_types() {
    let same_name = |code: &str| {
        format!(
            "#[owns(Order, Item)]\nmod a {{ pub struct Order {{ pub items: Vec<Item> }} pub struct Item {{ pub q: u32 }} {code} }}\n#[owns(Cart, Item)]\nmod b {{ pub struct Cart {{ pub items: Vec<Item> }} pub struct Item {{ pub q: u32 }} pub fn mk() -> Item {{ Item {{ q: 1 }} }} }}\nfn main() {{}}\n"
        )
    };
    let own = same_name("pub fn mk() -> Item { Item { q: 1 } }");
    let (ok, output) = check("same-name-own", &own);
    assert!(ok, "{output}");
    let other = same_name("pub fn mk() -> crate::b::Item { crate::b::Item { q: 1 } }");
    let (_, output) = check("same-name-other", &other);
    let found = errors(&output);
    assert!(
        found.len() == 1 && found[0].ends_with("outside its owning module `b`"),
        "{output}"
    );

    let shared = |code: &str| {
        format!(
            "mod shared {{ pub struct Item {{ pub q: u32 }} }}\n#[owns(Order, Item)]\nmod a {{ use crate::shared::Item; pub struct Order {{ pub items: Vec<Item> }} pub fn mk() -> Item {{ Item {{ q: 1 }} }} }}\n#[owns(Cart, Item)]\nmod b {{ use crate::shared::Item; pub struct Cart {{ pub items: Vec<Item> }} pub fn mk() -> Item {{ Item {{ q: 1 }} }} }}\n{code}\nfn main() {{}}\n"
        )
    };
    let (ok, output) = check("shared", &shared(""));
    assert!(ok, "{output}");
    let (_, output) = check(
        "shared-outside",
        &shared("fn f() { let _ = shared::Item { q: 1 }; }"),
    );
    let found = errors(&output);
    assert!(
        found.len() == 1 && found[0].ends_with("outside its owning modules `a`, `b`"),
        "{output}"
    );
}

/// Which types a type contains is decided by their declarations, too.
#[test]
fn an_aggregate_contains_types_by_their_declaration() {
    for (name, src) in [
        (
            "root-named-alike",
            "mod menu { pub struct Cart { pub n: u32 } }\n#[owns(Cart, Line)]\nmod cart { pub struct Line { pub shown: crate::menu::Cart } pub struct Cart { pub lines: Vec<Line> } }\n",
        ),
        (
            "contained-by-alias",
            "#[owns(Cart, Line)]\nmod cart { type Row = Line; pub struct Line { pub n: u32 } pub struct Cart { pub lines: Vec<Row> } }\n",
        ),
        (
            "type-parameter",
            "#[owns(Cart, Line)]\nmod cart { pub struct Line<Cart> { pub n: Cart } pub struct Cart { pub lines: Vec<Line<u32>> } }\n",
        ),
    ] {
        let (ok, output) = check(name, &format!("{src}fn main() {{}}\n"));
        assert!(ok, "{name}: {output}");
    }
    let (_, output) = check(
        "contains-named-alike",
        "mod menu { pub struct Line { pub n: u32 } }\n#[owns(Cart, Line)]\nmod cart { pub struct Line { pub n: u32 } pub struct Cart { pub line: crate::menu::Line } }\nfn main() {}\n",
    );
    let found = errors(&output);
    assert!(
        found.len() == 1
            && found[0].starts_with("error[E0406]")
            && found[0].ends_with("found 2 (Cart, Line)"),
        "{output}"
    );
}

/// A contract and the body are two texts: the same position in them is not the same place.
#[test]
fn a_construction_in_a_contract_and_one_in_the_body_are_both_reported() {
    let code = "fn f() -> bool
    ensures order::Line(1).0 == 1 && result
{ order::Line(1).0 == 1 }";
    let first = ORDER.lines().count() + 1;
    let (_, output) = check("contract-and-body", &after_order(code));
    let mut found: Vec<&str> = errors(&output);
    found.sort_unstable();
    let starts = [first + 1, first + 2].map(|line| format!("error[E0405] main.rsfx:{line}: "));
    assert_eq!(found.len(), starts.len(), "{output}");
    for (line, start) in found.iter().zip(&starts) {
        assert!(line.starts_with(start), "{output}");
    }
}

/// Whether a name of one segment in a pattern is a variant or binds a variable follows from the type
/// of the value, here that which a call returns. The `match` is written in the body, and in the code
/// of a call that is nested too deeply to be put into the text with it.
#[test]
fn the_type_of_a_call_tells_a_variant_from_a_variable() {
    let arms = "{ Open => Open, other => other }";
    let (open, close) = ("(".repeat(70), ")".repeat(70));
    let deep = format!("macro_rules! deep {{ ($v:expr) => {{ {open}match $v {arms}{close} }}; }}");
    let now = "fn now(&self) -> order::Status { order::status() }";
    let default = format!("trait Now {{ {now} }}");
    let inner = format!("struct Inner; impl Inner {{ {now} }} struct Outer(Inner);");
    let deref = "impl std::ops::Deref for Outer { type Target = Inner; \
                 fn deref(&self) -> &Inner { &self.0 } }";
    // The items, the head of the function, what its body has before the `match`, and the value.
    let cases = [
        (
            "call-default",
            format!("{default} struct P; impl Now for P {{}}"),
            "fn f(p: P) -> order::Status",
            "",
            "p.now()",
        ),
        (
            "call-deref",
            format!("{inner} {deref}"),
            "fn f(p: Outer) -> order::Status",
            "",
            "p.now()",
        ),
        (
            "call-option",
            format!(
                "trait Now {{ fn now(&self) -> order::Status; }} impl Now for Option<u8> {{ {now} }}"
            ),
            "fn f(p: Option<u8>) -> order::Status",
            "",
            "p.now()",
        ),
        (
            "call-body-type",
            default.clone(),
            "fn f() -> order::Status",
            "struct Here; impl Now for Here {}",
            "Here.now()",
        ),
        (
            "call-effect",
            "#[effect] trait Store { fn current(&self) -> order::Status; }".to_string(),
            "fn f<S: Store>() -> order::Status with { S }",
            "",
            "S::current()",
        ),
        (
            "call-effect-super",
            "#[effect] trait Store { fn current(&self) -> order::Status; } \
             #[effect] trait Deep: Store { fn deep(&self) -> u8; }"
                .to_string(),
            "fn f<S: Deep>() -> order::Status with { S }",
            "",
            "S::current()",
        ),
        (
            "call-unknown-self",
            format!("{default} struct P; impl Now for P {{}}"),
            "fn f(p: P) -> order::Status",
            "let p = std::hint::black_box(p);",
            "Now::now(&p)",
        ),
    ];
    for (name, items, head, before, value) in &cases {
        let start = format!("use order::Status::*; {items}");
        let in_body = format!("{start} {head} {{ {before} match {value} {arms} }}");
        let in_text = format!("{start} {deep} {head} {{ {before} deep!({value}) }}");
        let in_text_name = format!("{name}-in-text");
        assert_constructs(&[(name, &in_body), (&in_text_name, &in_text)]);
    }

    // Code in a declaration, and a type that the text around a call declares: of the text with the
    // call, of the one around that, and where the type of a value is known only later.
    let wrap = |code: &str| format!("{open}{code}{close}");
    let macros = format!(
        "{deep} macro_rules! outer {{ ($v:expr) => {{ {} }}; }} \
         macro_rules! same {{ ($v:expr) => {{ {} }}; }} \
         macro_rules! whole {{ ($($t:tt)*) => {{ {} }}; }}",
        wrap("deep!($v)"),
        wrap("$v"),
        wrap("{ $($t)* }"),
    );
    let start = format!("use order::Status::*; {macros} {default} struct P; impl Now for P {{}}");
    let here = "struct Here; impl Now for Here {}";
    let in_fn = |body: &str| format!("fn g(p: P) -> order::Status {{ {body} }}");
    let of_match = in_fn(&format!("match p.now() {arms}"));
    let of_call = in_fn("deep!(p.now())");
    for (name, code) in [
        (
            "length",
            format!("struct L {{ a: [u8; {{ {of_match} 3 }}] }}"),
        ),
        (
            "length-in-text",
            format!("struct L {{ a: [u8; {{ {of_call} 3 }}] }}"),
        ),
        (
            "discriminant",
            format!("enum D {{ A = {{ {of_match} 3 }} }}"),
        ),
        (
            "declared-two-texts-out",
            format!("fn f() -> order::Status {{ whole!({here} outer!(Here.now())) }}"),
        ),
        (
            "declared-and-known-later",
            format!(
                "fn f() -> order::Status {{ whole!({here} let v = same!(Here); deep!(v.now())) }}"
            ),
        ),
    ] {
        assert_constructs(&[(name, &format!("{start} {code}"))]);
    }
}
