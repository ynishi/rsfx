//! The code that rsfx generates means the same in every module: a program may declare or import a
//! type, a function, a macro or a module with the name of one of the standard library.

use std::path::Path;
use std::process::Command;

/// Runs `command` on a program and returns whether it succeeds, and its output.
fn rsfx(name: &str, command: &str, program: &str) -> (bool, String) {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("generated_names")
        .join(name);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("main.rsfx"), program).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .current_dir(dir)
        .args(["--work-dir", "work", command, "main.rsfx"])
        .output()
        .unwrap();
    (
        out.status.success(),
        String::from_utf8([out.stdout, out.stderr].concat()).unwrap(),
    )
}

/// Asserts that `rsfx test` passes, and that its output has all of `expected`.
fn assert_tested(name: &str, program: &str, expected: &[&str]) {
    let (ok, text) = rsfx(name, "test", &format!("{program}\nfn main() {{}}\n"));
    for one in expected {
        assert!(text.contains(one), "{name}: {one}: {text}");
    }
    assert!(ok, "{name}: {text}");
}

/// A struct argument and a text argument.
const SMALL: &str = r#"
pub struct Point { pub x: u32 }
pub fn half(p: &Point) -> u32 ensures result <= p.x { p.x / 2 }
pub fn len(s: &str) -> usize ensures result == s.len() { s.len() }
"#;

#[test]
fn a_program_may_declare_any_name_of_the_standard_library() {
    for (name, declared) in [
        ("option", "pub enum Option<T> { Empty, Full(T) }"),
        ("vec", "pub struct Vec;"),
        ("string", "pub struct String;"),
        ("result", "pub type Result<T> = std::result::Result<T, u8>;"),
        ("box", "pub struct Box;"),
        ("ok", "pub fn Ok(n: u32) -> u32 { n }"),
        ("err", "pub fn Err(n: u32) -> u32 { n }"),
        ("some", "pub struct Some(pub u32);"),
        ("none", "pub const None: u32 = 1;"),
        ("std", "pub mod std {}"),
    ] {
        let all = "ALL 2 PROPERTY TEST(S) PASSED";
        let program = format!("{declared}{SMALL}");
        assert_tested(&format!("root_{name}"), &program, &["PASS half", all]);
        let program = format!("mod m {{ {program} }}");
        assert_tested(&format!("module_{name}"), &program, &["PASS m::half", all]);
    }
}

/// All the names at once, with every form of the generated code.
const EVERY_FORM: &str = r#"
pub enum Option<T> { Empty, Full(T) }
pub type Result<T> = ::std::result::Result<T, u8>;
pub struct Vec;
pub struct String;
pub struct Box;
pub fn Ok(n: u32) -> u32 { n }
pub fn Err(n: u32) -> u32 { n }
pub struct Some(pub u32);
pub const None: u32 = 1;

pub struct Point { pub x: u32, pub name: ::std::string::String }
pub enum Shape { Dot, At(Point), Named { text: ::std::string::String } }
pub struct Even(u32);
impl Even {
    pub fn new(n: u32) -> ::std::option::Option<Self> {
        if n % 2 == 0 { ::std::option::Option::Some(Even(n)) } else { ::std::option::Option::None }
    }
    pub fn half(&self) -> u32 ensures result * 2 == self.0 { self.0 / 2 }
}
pub struct Odd { n: u32 }
#[generator]
fn odd(n: u32) -> ::std::option::Option<Odd> {
    n.checked_mul(2).and_then(|n| n.checked_add(1)).map(|n| Odd { n })
}
pub struct Low { n: u32 }
#[generator]
fn low(n: u32) -> ::std::result::Result<Low, u8> {
    if n < 100 { ::std::result::Result::Ok(Low { n }) } else { ::std::result::Result::Err(1) }
}

pub fn point(p: &Point) -> u32 ensures result <= p.x { p.x / 2 }
pub fn shape(s: &Shape) -> u32 ensures result < 3 {
    match s { Shape::Dot => 0, Shape::At(_) => 1, Shape::Named { .. } => 2 }
}
pub fn text(s: &str) -> usize ensures result == s.len() { s.len() }
pub fn list(all: &[u32]) -> usize ensures result == all.len() { all.len() }
pub fn made(o: &Odd, l: &Low) -> u32 ensures result % 2 == 1 { let _ = l.n; o.n }
pub fn asked(n: u32, ask: impl Fn(u32) -> Result<u32>) -> u32 ensures result <= 1 {
    ask(n).is_ok() as u32
}
pub fn same<T: PartialEq + Copy>(a: T) -> u32 ensures result == 1 { (a == a) as u32 }

#[effect]
pub trait Clock { fn now(&self) -> u64; }
#[effect]
pub trait Draw { fn next_u64(&mut self) -> u64; }
#[effect]
pub trait Store { fn get(&self) -> u32; }
#[mock(Store)]
pub struct Fixed { pub n: u32 }
impl Store for Fixed { fn get(&self) -> u32 { self.n } }
pub fn timed() -> u64 with { Clock, mut Draw } ensures result <= 9 {
    (Clock::now() ^ Draw::next_u64()) % 9
}
pub fn stored() -> u32 with { Store } ensures result <= 9 { Store::get() % 9 }

#[property]
fn holds(n: u32) -> bool { n / 2 <= n }
pub fn covered(n: u32) -> u32 ensures result <= n covers result == 0 { n / 2 }
"#;

#[test]
fn every_form_of_the_generated_code_is_independent_of_the_names_in_scope() {
    let all = "ALL 12 PROPERTY TEST(S) PASSED";
    assert_tested(
        "every_form_root",
        EVERY_FORM,
        &[all, "covered `result == 0`"],
    );
    let program = format!("mod m {{ {EVERY_FORM} }}");
    assert_tested("every_form_module", &program, &[all, "PASS m::Even::half"]);
}

/// The type `Option` has to be the standard one here, and `Some` and `None` do not.
#[test]
fn a_property_that_returns_an_option_is_judged_whatever_some_and_none_are() {
    let program = r#"
mod m {
    pub struct Some(pub u32);
    pub const None: u32 = 1;
    #[property]
    fn kept(n: u32) -> Option<bool> {
        if n > 5 { Option::Some(n / 2 < n) } else { Option::None }
    }
}
"#;
    assert_tested("option_verdict", program, &["PASS m::kept"]);
}

#[test]
fn names_that_a_use_imports_do_not_change_the_generated_code() {
    let program = format!(
        "mod names {{ pub struct Option; pub struct Vec; pub fn Ok(n: u32) -> u32 {{ n }} }}\n\
         mod m {{ use crate::names::{{Ok, Option, Vec}}; {SMALL} }}"
    );
    let all = "ALL 2 PROPERTY TEST(S) PASSED";
    assert_tested("imported", &program, &[all]);
}

#[test]
fn macros_of_the_program_are_not_used_by_the_generated_code() {
    let mut program = String::new();
    for name in ["assert", "unreachable", "vec", "format"] {
        program.push_str(&format!(
            "macro_rules! {name} {{ ($($t:tt)*) => {{ compile_error!(\"mine\") }}; }}\n"
        ));
    }
    program.push_str(SMALL);
    // Its second pattern has an `else`.
    program.push_str(
        r#"
#[linear]
struct S { id: u64, k: K }
enum K { A(u64), B }
fn taken(x: Option<S>) -> u64 {
    match x { Some(S { id: 0, k: K::A(n) }) => n, Some(S { .. }) => 0, None => 0 }
}
"#,
    );
    let (ok, text) = rsfx("macros", "check", &format!("{program}\nfn main() {{}}\n"));
    assert!(ok, "{text}");
    assert_tested("macros", &program, &["ALL 2 PROPERTY TEST(S) PASSED"]);
}

#[test]
fn primitive_types_of_the_program_do_not_change_the_generated_code() {
    let program = r#"
mod m {
    #[allow(non_camel_case_types)]
    pub struct bool;
    #[allow(non_camel_case_types)]
    pub struct u64;
    pub fn half<T: Copy>(n: u32, _t: T) -> u32 ensures result <= n covers result == 1 { n / 2 }
}
"#;
    let (ok, text) = rsfx(
        "primitives",
        "check",
        &format!("{program}\nfn main() {{}}\n"),
    );
    assert!(ok, "{text}");
    assert_tested("primitives", program, &["PASS m::half"]);
}

#[test]
fn function_traits_and_a_usize_of_the_program_do_not_change_the_generated_code() {
    let program = r#"
mod m {
    pub trait Fn {}
    pub trait FnMut {}
    #[allow(non_camel_case_types)]
    pub struct usize;
    pub struct Point { pub x: u32 }
    pub fn owned(p: &Point, f: impl ::core::ops::Fn(u32) -> u32) -> u32 ensures result <= 9 { f(p.x) % 9 }
    pub fn shared(p: &Point, f: &dyn ::core::ops::Fn(u32) -> u32) -> u32 ensures result <= 9 { f(p.x) % 9 }
}
"#;
    let all = "ALL 2 PROPERTY TEST(S) PASSED";
    assert_tested("functions", program, &[all]);
}

#[test]
fn a_built_in_mock_handles_only_a_trait_that_returns_the_primitive_type() {
    let program = r#"
mod m {
    #[allow(non_camel_case_types)]
    pub struct u64;
    #[effect]
    pub trait Clock { fn now(&self) -> ::core::primitive::u64; }
    #[effect]
    pub trait Draw { fn next_u64(&mut self) -> ::core::primitive::u64; }
    pub fn timed() -> u32 with { Clock, mut Draw } ensures result <= 9 {
        ((Clock::now() ^ Draw::next_u64()) % 9) as u32
    }
}
"#;
    assert_tested("primitive_mock", program, &["PASS m::timed"]);
    let own = program.replace("::core::primitive::u64", "u64").replace(
        "((Clock::now() ^ Draw::next_u64()) % 9) as u32",
        "let _ = (Clock::now(), Draw::next_u64()); 1",
    );
    let skipped = "SKIPPED m::timed: it has the effect `Clock`, for which there is no mock";
    assert_tested(
        "own_mock",
        &format!("{own}{SMALL}"),
        &["PASS half", skipped],
    );
}

#[test]
fn a_function_may_have_the_name_of_a_former_variable_of_the_runner() {
    let program = r#"
mod m {
    pub fn case_seed(n: u32) -> u32 ensures result <= n { n / 2 }
    pub fn case_rng(n: u32) -> u32 ensures result <= n { n / 2 }
}
"#;
    let all = "ALL 2 PROPERTY TEST(S) PASSED";
    assert_tested("variables", program, &[all]);
}

#[test]
fn a_generator_may_have_the_name_of_a_variable_of_the_generated_code() {
    let program = r#"
mod m {
    pub struct Even { n: u32 }
    #[generator]
    fn __rsfx_ctor(n: u32) -> Even { Even { n: n / 2 * 2 } }
    pub fn half(even: &Even) -> u32 ensures result * 2 == even.n { even.n / 2 }
}
"#;
    assert_tested("generator", program, &["PASS m::half"]);
}

#[test]
fn contracts_of_a_no_std_library_are_checked() {
    let program = "#![no_std]\npub fn half(n: u32) -> u32 requires n < 9 ensures result <= n covers result == 1 { n / 2 }\n";
    let (ok, text) = rsfx("no_std", "check", program);
    assert!(ok, "{text}");
}

#[test]
fn lines_are_those_of_the_program() {
    let program = r#"
mod m {
    pub struct Vec;
    pub fn half(n: u32) -> u32
        ensures result <= n
        covers result > n
    { n / 2 }
}
fn main() {}
"#;
    let (ok, text) = rsfx("covers_line", "test", program);
    assert!(
        !ok && text.contains("no case met `covers result > n` (line 6)"),
        "{text}"
    );
    let wrong = program.replace("{ n / 2 }", "{ \"\" }");
    let (ok, text) = rsfx("error_line", "test", &wrong);
    assert!(!ok && text.contains("main.rsfx:7"), "{text}");
}

/// Here the lengths have to stay the same, so neither argument can be shrunk alone. A text would not
/// do: one that occurs in two arguments is shrunk in both whatever their types are.
#[test]
fn arguments_of_one_type_are_shrunk_together_however_it_is_written() {
    let program = "fn differ(x: &[u8], y: Vec<u8>) -> bool ensures result { x.len() != y.len() || x.len() < 3 }\nfn main() {}\n";
    let (ok, text) = rsfx("shrunk", "test", program);
    assert!(
        !ok && text.contains("minimal counterexample: x=[0, 0, 0], y=[0, 0, 0])"),
        "{text}"
    );
}

/// `Label::new` exists only for a `T` that is `Ord`: the types that `rsfx test` chooses are.
#[test]
fn a_chosen_type_argument_satisfies_the_bounds_of_a_constructor() {
    let program = r#"
use std::fmt::Display;
pub struct Label<T> { of: T }
impl<T: Ord> Label<T> { pub fn new(of: T) -> Self { Label { of } } }
pub fn shown<T: Display>(label: &Label<T>) -> usize ensures result >= 2 { format!("[{}]", label.of).len() }
pub fn held<T: Copy>(label: &Label<T>) -> usize ensures result == 1 { let _ = label.of; 1 }
"#;
    let all = "ALL 2 PROPERTY TEST(S) PASSED";
    assert_tested("chosen", program, &[all]);
}

#[test]
fn an_option_or_a_result_of_the_program_is_a_type_like_any_other() {
    let program = r#"
mod m {
    pub enum Option<T> { None, Some(T) }
    pub enum Result<T> { Good(T), Bad }
    pub fn returned(n: u32) -> Option<u32> ensures matches!(result, Option::Some(_)) { Option::Some(n) }
    #[property]
    fn no_verdict(n: u32) -> Option<bool> { Option::Some(n > 5) }
    pub struct S { n: u32 }
    impl S {
        pub fn new(n: u32) -> Option<Self> { Option::Some(S { n }) }
        pub fn of(n: u32) -> Self { S { n } }
        pub fn n(&self) -> u32 ensures result == self.n { self.n }
    }
    pub fn asked(n: u32, ask: impl Fn(u32) -> Result<u32>) -> u32 ensures result <= 1 {
        match ask(n) { Result::Good(_) => 1, Result::Bad => 0 }
    }
}
mod aliased {
    pub enum Maybe<T> { Nothing, Just(T) }
    pub type Option<T> = Maybe<T>;
    pub fn returned(n: u32) -> Option<u32> ensures matches!(result, Maybe::Just(_)) { Maybe::Just(n) }
}
"#;
    let expected = [
        "PASS m::returned",
        "SMOKE m::no_verdict",
        "PASS m::S::n",
        "PASS m::asked",
        "PASS aliased::returned",
    ];
    assert_tested("own_types", program, &expected);
}

#[test]
fn an_alias_of_the_standard_result_is_one() {
    let program = r#"
type Result<T> = std::result::Result<T, String>;
fn refused(n: u32) -> Result<u32> ensures result.is_err() { Err(n.to_string()) }
"#;
    let expected = "it returned `Err` in every case";
    assert_tested("standard_alias", program, &["PASS refused", expected]);
}

#[test]
fn an_alias_with_the_name_of_an_option_or_a_result_is_what_it_stands_for() {
    let program = r#"
mod number {
    type Result = u32;
    fn half(n: u32) -> Result ensures result <= n { n / 2 }
}
mod list {
    type Option<T> = Vec<T>;
    fn one(n: u32) -> Option<u32> ensures result.len() == 1 { vec![n] }
    pub struct P { n: u32 }
    impl P {
        pub fn all(n: u32) -> Option<P> { vec![P { n }] }
        pub fn new(n: u32) -> P { P { n } }
    }
    fn get(p: &P) -> u32 ensures result == p.n { p.n }
}
mod parameter {
    fn same<Result: Copy>(of: Result, n: u32) -> Result ensures n == n { of }
}
mod function {
    type Result<T> = Vec<T>;
    fn asked(n: u32, ask: impl Fn(u32) -> Result<u32>) -> bool ensures result { ask(n).len() < 1000 }
}
"#;
    let expected = [
        "PASS number::half",
        "PASS list::one",
        "PASS list::get",
        "PASS parameter::same",
        "SKIPPED function::asked",
    ];
    assert_tested("alias_of_another", program, &expected);
}

#[test]
fn an_option_or_a_result_is_one_under_any_name() {
    let program = r#"
type Outcome<T> = std::result::Result<T, String>;
type Swapped<E, T> = std::result::Result<T, E>;
fn refused(n: u32) -> Outcome<u32> ensures result.is_err() { Err(n.to_string()) }
fn unnamed(n: u32) -> std::fmt::Result ensures result.is_err() || n > 0 { Err(std::fmt::Error) }
pub struct P { n: u32 }
impl P { pub fn new(n: u32) -> Outcome<P> { Ok(P { n }) } }
fn p(of: &P) -> u32 ensures result == of.n { of.n }
pub struct Q { n: u32 }
impl Q { pub fn new(n: u32) -> Swapped<String, Self> { Ok(Q { n }) } }
fn q(of: &Q) -> u32 ensures result == of.n { of.n }
pub struct R { n: u32 }
type Made = Option<R>;
impl R { pub fn new(n: u32) -> Made { Some(R { n }) } }
fn r(of: &R) -> u32 ensures result == of.n { of.n }
fn asked(n: u32, ask: impl Fn(u32) -> Outcome<u32>) -> bool ensures result { ask(n).is_ok() }
"#;
    let refused = "PASS refused (1000 cases, base_seed=1); it returned `Err` in every case";
    let unnamed = "PASS unnamed (1000 cases, base_seed=1); it returned `Err` in every case";
    let expected = [
        refused,
        unnamed,
        "PASS p ",
        "PASS q ",
        "PASS r ",
        "PASS asked ",
    ];
    assert_tested("renamed", program, &expected);
}

#[test]
fn the_verdict_of_a_property_is_one_under_any_name() {
    for (name, returns, value) in [
        ("alias", "Maybe", "Some(n > 9)"),
        ("path", "std::option::Option<bool>", "Some(n > 9)"),
        ("alias_bool", "Holds", "n > 9"),
        ("path_bool", "::core::primitive::bool", "n > 9"),
    ] {
        let program = format!(
            "type Maybe = Option<bool>;\ntype Holds = bool;\n\
             #[property] fn wrong(n: u32) -> {returns} {{ {value} }}\nfn main() {{}}\n"
        );
        let (ok, text) = rsfx(&format!("verdict_{name}"), "test", &program);
        assert!(!ok && text.contains("FAILED wrong"), "{name}: {text}");
    }
    let program = r#"
mod m {
    #[allow(non_camel_case_types)]
    pub struct bool;
    #[property]
    fn no_verdict(_n: u32) -> bool { bool }
}
"#;
    assert_tested("verdict_own_bool", program, &["SMOKE m::no_verdict"]);
}

/// A value of a type behind a `type` with parameters cannot be generated, whatever its name.
#[test]
fn a_type_with_parameters_is_not_taken_for_the_standard_one_of_its_name() {
    for (name, alias) in [("option", "Option"), ("other", "Maybe")] {
        let program = format!(
            "pub enum Of<T> {{ A, B(T) }}\ntype {alias}<T> = Of<T>;\ntype Vec<T> = std::vec::Vec<T>;\n\
             fn f(x: {alias}<u32>) -> bool ensures result {{ matches!(x, Of::A | Of::B(_)) }}\n\
             fn g(x: Vec<u32>) -> usize ensures result == x.len() {{ x.len() }}"
        );
        let skipped = format!("SKIPPED f: cannot generate a value of type `{alias}<u32>`");
        assert_tested(&format!("generic_{name}"), &program, &["PASS g", &skipped]);
    }
}
