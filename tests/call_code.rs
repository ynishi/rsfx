//! The code of a macro call that does not fit into the text of a function body is checked as well
//! under `#[no_alloc]` (`E0404`) and `#[owns(..)]` (`E0405`): what it allocates and constructs is
//! the same as if it were written at the call.

use std::path::Path;
use std::process::Command;

/// Runs `rsfx check` on `src`, in which `LONG` is an expression that is too deep for the text of a
/// body. Returns the errors.
fn errors(name: &str, src: &str) -> Vec<String> {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("call_code")
        .join(name);
    std::fs::create_dir_all(&dir).unwrap();
    let src = src.replace("LONG", &"1u32 + ".repeat(70)) + "fn main() {}\n";
    std::fs::write(dir.join("main.rsfx"), src).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .current_dir(dir)
        .args(["--work-dir", "work", "check", "main.rsfx"])
        .output()
        .unwrap();
    let output = String::from_utf8([out.stdout, out.stderr].concat()).unwrap();
    let lines = output.lines().filter(|line| line.starts_with("error"));
    let errors: Vec<String> = lines.map(str::to_string).collect();
    assert_eq!(out.status.success(), errors.is_empty(), "{name}:\n{output}");
    errors
}

/// Asserts that `src` has these errors, each given by the code, the line, and how its line ends.
fn assert_errors(name: &str, src: &str, expected: &[(&str, usize, &str)]) {
    let found = errors(name, src);
    let is_expected = |(error, (code, line, end)): (&String, &(&str, usize, &str))| {
        error.starts_with(&format!("error[{code}] main.rsfx:{line}: ")) && error.ends_with(end)
    };
    let is_same = found.len() == expected.len() && found.iter().zip(expected).all(is_expected);
    assert!(is_same, "{name}: {expected:?}\n{found:#?}");
}

/// An aggregate. Its lines come before those of a program.
const SHOP: &str = "#[owns(Order, Line, Kind)]
mod shop {
    pub struct Order { pub line: Line, pub kind: Kind }
    pub struct Line(pub u32);
    #[derive(PartialEq)]
    pub enum Kind { One, Two }
}
";

#[test]
fn the_same_code_is_read_again_where_it_means_something_else() {
    // First the function of the macro, then that of the module.
    let scopes = "fn make() -> Vec<u32> { vec![1] }
macro_rules! one { ($e:expr) => { $e }; }
macro_rules! deep { ($e:expr) => {{
    let a = { fn make() -> [u32; 1] { [1] } let c = one!($e); };
    let b = one!($e);
    LONG 1
}}; }
#[no_alloc]
fn f() -> u32 { deep!(make()) }
";
    assert_errors("scopes", scopes, &[("E0404", 9, "`vec!` (main.rsfx:1)")]);

    // First a variable that the macro declares, then the function of the module.
    let variables = "fn make() -> Vec<u32> { vec![1] }
fn pure() -> [u32; 1] { [1] }
macro_rules! call { ($f:ident) => { $f() }; }
macro_rules! deep { ($f:ident) => {{
    let a = { let $f = pure; let c = call!($f); };
    let b = call!($f);
    LONG 1
}}; }
#[no_alloc]
fn f() -> u32 { deep!(make) }
";
    let end = "`vec!` (main.rsfx:1)";
    assert_errors("variables", variables, &[("E0404", 10, end)]);

    // First only compared, then a value.
    let uses = format!(
        "{SHOP}macro_rules! one {{ () => {{ shop::Kind::One }}; }}
macro_rules! deep {{ ($k:expr) => {{{{
    let a = $k == one!();
    let b = one!();
    LONG 1
}}}}; }}
fn f(k: shop::Kind) -> u32 {{ deep!(k) }}
"
    );
    assert_errors(
        "uses",
        &uses,
        &[("E0405", 14, "(in the expansion of `deep!`)")],
    );

    // `Self` is another type.
    let owners = "macro_rules! make { () => { Self::make() }; }
macro_rules! deep { () => {{
    struct Inner;
    impl Inner {
        fn make() -> u32 { 1 }
        fn f() { let b = make!(); }
    }
    let a = make!();
    LONG 1
}}; }
struct Outer;
impl Outer {
    fn make() -> Vec<u32> { vec![1] }
    #[no_alloc]
    fn f() -> u32 { deep!() }
}
";
    assert_errors(
        "owners",
        owners,
        &[("E0404", 15, "(in the expansion of `deep!`)")],
    );
}

#[test]
fn equal_calls_on_two_lines_are_both_reported() {
    let allocate = "macro_rules! make { () => { vec![1u32] }; }
macro_rules! deep { ($e:expr) => {{ LONG $e }}; }
#[no_alloc]
fn f() -> u32 {
    deep!({
        let a = make!();
        let b = make!();
        1u32
    })
}
";
    let end = "(in the expansion of `make!`)";
    assert_errors(
        "allocate",
        allocate,
        &[("E0404", 6, end), ("E0404", 7, end)],
    );
    let construct = format!(
        "{SHOP}macro_rules! make {{ () => {{ shop::Line(1) }}; }}
macro_rules! deep {{ ($e:expr) => {{{{ LONG $e }}}}; }}
fn f() -> u32 {{
    deep!({{
        let a = make!();
        let b = make!();
        1u32
    }})
}}
"
    );
    assert_errors(
        "construct",
        &construct,
        &[("E0405", 12, end), ("E0405", 13, end)],
    );
}

#[test]
fn a_method_is_found_by_the_type_that_a_call_makes() {
    let types = "struct Kept { n: u32 }
impl Kept { fn add(&mut self) { self.n = 1; } }
struct Grown { all: Option<Vec<u32>> }
impl Grown { fn add(&mut self) { self.all = Some(vec![1]); } }
macro_rules! kept { () => { Kept { n: 1 } }; }
macro_rules! grown { () => { Grown { all: None } }; }
macro_rules! low { ($e:expr) => { { let n = LONG 1; $e } }; }
";
    // The second call of a macro has the type of the first one, and so has a call whose code is too
    // deep for the text with the call.
    for (name, made) in [("here", "kept!()"), ("below", "low!(kept!())")] {
        let src = format!(
            "{types}macro_rules! deep {{ () => {{{{
    let mut a = {made};
    let mut b = {made};
    a.add();
    b.add();
    LONG 1
}}}}; }}
#[no_alloc]
fn f() -> u32 {{ deep!() }}
"
        );
        assert_errors(&format!("kept_{name}"), &src, &[]);
        let grown = src.replace("let mut b = kept", "let mut b = grown");
        let grown = grown.replace("let mut b = low!(kept", "let mut b = low!(grown");
        let end = "(in the expansion of `deep!`)";
        assert_errors(&format!("grown_{name}"), &grown, &[("E0404", 16, end)]);
    }
    // So has a variable that is passed in, and not the one of the same name in the macro.
    let passed = format!(
        "{types}macro_rules! deep {{ ($v:ident) => {{{{
    let mut all = Grown {{ all: None }};
    $v.add();
    LONG 1
}}}}; }}
#[no_alloc]
fn f(mut all: Kept) -> u32 {{ deep!(all) }}
"
    );
    assert_errors("passed", &passed, &[]);
}

#[test]
fn types_are_known_through_any_number_of_calls_in_a_row() {
    for steps in [3, 30] {
        let src = format!(
            "struct Kept {{ n: u32 }}
impl Kept {{ fn push(&mut self, n: u32) {{ self.n = n; }} fn same(self) -> Kept {{ self }} }}
macro_rules! low {{ ($e:expr) => {{ {{ let n = LONG 1; $e }} }}; }}
macro_rules! deep {{ () => {{{{
    let v = low!(Kept {{ n: 1 }});
    {}
    let mut w = v;
    w.push(1);
    LONG 1
}}}}; }}
#[no_alloc]
fn f() -> u32 {{ deep!() }}
",
            "let v = low!(v.same()); ".repeat(steps)
        );
        assert_errors(&format!("in_a_row_{steps}"), &src, &[]);
    }
}

/// The call of the macro follows the one that defines it, and the code of both is too deep.
#[test]
fn a_macro_that_a_call_defines_knows_the_variables_there() {
    let define = "fn make() -> Vec<u32> { vec![1] }
macro_rules! define { ($name:ident, $f:expr) => {
    macro_rules! $name { () => {{ let n = LONG 1; $f() }}; }
}; }
macro_rules! unexpanded { ($name:ident, $f:expr) => {
    let n = LONG 1;
    macro_rules! $name { ($e:expr_2021) => { $f() }; }
}; }
macro_rules! low { ($e:expr) => { { let n = LONG 1; $e } }; }
";
    let variable = "let make = || [1u32];";
    let end = "`vec!` (main.rsfx:1)";
    for (name, call) in [
        ("defined", "define!(go, make); let a = go!();"),
        ("unexpanded", "unexpanded!(go, make); let a = low!(go!(1));"),
    ] {
        for (place, before, after) in [("body", "", ""), ("macro", "deep!(", ")")] {
            let program = |variable: &str| {
                format!(
                    "{define}macro_rules! deep {{ ($($t:tt)*) => {{{{ let n = LONG 1; $($t)* }}}}; }}
#[no_alloc]
fn f() {{ {before}{variable} {call}{after} }}
"
                )
            };
            let name = format!("{name}_{place}");
            assert_errors(&name, &program(variable), &[]);
            // Without the variable, it is the function of the module.
            let name = format!("{name}_function");
            let found = errors(&name, &program(""));
            let is_found = found.len() == 1 && found[0].starts_with("error[E0404] main.rsfx:12: ");
            assert!(is_found && found[0].contains(end), "{name}: {found:#?}");
        }
    }
}

#[test]
fn code_is_found_behind_any_number_of_calls() {
    let steps = "a ".repeat(100);
    let chain = |end: &str| {
        format!(
            "{SHOP}fn make() -> Vec<u32> {{ vec![1] }}
macro_rules! deep {{
    () => {{ {{ let a = {end}; 1u32 }} }};
    (a $($t:tt)*) => {{ (1u32 + deep!($($t)*)) }};
}}
#[no_alloc]
fn f() -> u32 {{ deep!({steps}) }}
"
        )
    };
    let end = "(in the expansion of `deep!`)";
    assert_errors("chain_make", &chain("make()"), &[("E0404", 14, end)]);
    assert_errors("chain_line", &chain("shop::Line(1)"), &[("E0405", 14, end)]);
    assert_errors("chain_pure", &chain("1"), &[]);

    // The code doubles with each step.
    let doubled = |argument: &str| {
        let step = |n: usize| {
            format!(
                "    (@{} $e:expr) => {{{{ double!(@{n} $e) + double!(@{n} $e) }}}};\n",
                n + 1
            )
        };
        let steps: String = (0..10).map(step).collect();
        format!(
            "fn make() -> Vec<u32> {{ vec![1] }}
macro_rules! double {{\n{steps}    (@0 $e:expr) => {{ LONG {argument} }};
}}
#[no_alloc]
fn f() -> u32 {{ double!(@10 make().len() as u32) }}
"
        )
    };
    assert_errors("double_dropped", &doubled("1"), &[]);
    let end = "`vec!` (main.rsfx:1)";
    assert_errors("double_kept", &doubled("$e"), &[("E0404", 16, end)]);
}

#[test]
fn a_path_is_read_by_its_use() {
    let with = |value: &str| {
        format!(
            "fn make() -> Vec<u32> {{ vec![1] }}
fn take(make: fn() -> Vec<u32>) -> bool {{ true }}
#[no_alloc]
fn f(given: fn() -> Vec<u32>) -> bool {{ {value} }}
"
        )
    };
    let end = "`vec!` (main.rsfx:1)";
    assert_errors("compared", &with("given == make"), &[]);
    assert_errors("passed_on", &with("take(make)"), &[("E0404", 4, end)]);

    let owner = "macro_rules! deep { () => {{ let a = Self::make(); LONG 1 }}; }
struct S;
impl S {
    fn make() -> Vec<u32> { vec![1] }
    #[no_alloc]
    fn f() -> u32 { deep!() }
}
";
    let end = "(in the expansion of `deep!`)";
    assert_errors("self_of_the_call", owner, &[("E0404", 6, end)]);
}

/// How such a macro uses its code is not known, so nothing in it counts as a construction.
#[test]
fn the_rules_are_read_if_a_call_cannot_be_expanded() {
    // `rsfx` does not support `expr_2021`.
    let keep = |rule: &str, argument: &str| {
        format!(
            "{SHOP}fn make() -> Vec<u32> {{ vec![1] }}
macro_rules! keep {{ ($e:expr_2021) => {{ {{ {rule}; 1u32 }} }}; }}
macro_rules! id {{ ($e:expr) => {{ $e }}; }}
#[no_alloc]
fn f() -> u32 {{ keep!({argument}) }}
"
        )
    };
    let end = "(in the expansion of `keep!`)";
    let of_rule = [("E0404", 12, end)];
    assert_errors("rule", &keep("let a = make()", "1"), &of_rule);
    let of_argument = [("E0404", 12, "`vec!` (main.rsfx:8)")];
    assert_errors("argument", &keep("$e", "id!(make())"), &of_argument);
    assert_errors("rule_line", &keep("let a = shop::Line(1)", "1"), &[]);
    assert_errors("argument_line", &keep("$e", "id!(shop::Line(1))"), &[]);
}

#[test]
fn the_code_in_types_is_expanded() {
    let code = |macros: &str, length: &str| {
        format!("{SHOP}{macros}\nfn f(\n    a: u32,\n    b: [u8; {length}],\n) {{}}\n")
    };
    let one = "macro_rules! one { () => { { let line = shop::Line(1); 1 } }; }";
    let end = "(in the expansion of `one!`)";
    assert_errors("type", &code(one, "one!()"), &[("E0405", 9, end)]);
    let deep = one.replace("; 1 }", "; (LONG 1) as usize }");
    assert_errors("deep_type", &code(&deep, "one!()"), &[("E0405", 9, end)]);
    let dropped = "macro_rules! dropped { ($e:expr) => { 1 }; }";
    assert_errors("dropped", &code(dropped, "dropped!(shop::Line(1))"), &[]);
    let discriminant = format!("{SHOP}{one}\nenum E {{\n    A = one!(),\n}}\n");
    let found = errors("discriminant", &discriminant);
    assert!(found.len() == 1 && found[0].ends_with(end), "{found:#?}");
}
