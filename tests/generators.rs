//! `#[generator]` marks the function with which `rsfx test` constructs the values of a type: which
//! functions it accepts (`E0415`), what the generated values are, and that nothing of it is left in
//! the generated Rust.

use std::path::Path;
use std::process::Command;

/// Runs `command` on a program and returns whether it succeeds, and its output.
fn rsfx(name: &str, command: &str, program: &str) -> (bool, String) {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("generators")
        .join(name);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("main.rsfx"),
        format!("{program}\nfn main() {{}}\n"),
    )
    .unwrap();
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

/// The program with an empty line in the place of each `#[generator]` on a line of its own.
fn unmarked(program: &str) -> String {
    let lines = program.lines().map(|line| match line.trim() {
        "#[generator]" => "",
        _ => line,
    });
    lines.collect::<Vec<_>>().join("\n")
}

fn assert_all(text: &str, expected: &[&str]) {
    for one in expected {
        assert!(text.contains(one), "{one}: {text}");
    }
}

/// Only a `Ledger` creates a `Snapshot`.
const LEDGER: &str = r#"
pub mod ledger {
    pub struct Snapshot { total: u64 }
    pub struct Ledger { total: u64 }
    impl Ledger {
        pub fn new() -> Self { Ledger { total: 0 } }
        pub fn add(&mut self, amount: u32) { self.total += u64::from(amount); }
        pub fn snapshot(&self) -> Snapshot { Snapshot { total: self.total } }
    }
    pub fn doubled(of: &Snapshot) -> u64 ensures result >= of.total { of.total * 2 }
    #[generator]
    fn snapshot(amounts: Vec<u32>) -> Snapshot {
        let mut ledger = Ledger::new();
        amounts.into_iter().for_each(|amount| ledger.add(amount));
        ledger.snapshot()
    }
}
"#;

#[test]
fn a_type_that_only_another_type_creates_is_generated() {
    let (ok, text) = rsfx("ledger", "test", LEDGER);
    assert!(
        ok && text.contains("PASS ledger::doubled (1000 cases")
            && text.contains("ALL 1 PROPERTY TEST(S) PASSED"),
        "{text}"
    );
    let (ok, text) = rsfx("ledger-unmarked", "test", &unmarked(LEDGER));
    let why = "SKIPPED ledger::doubled: cannot generate a value of type `Snapshot`: its fields are private, and it has no constructor";
    assert!(!ok && text.contains(why), "{text}");
}

#[test]
fn a_seed_generates_the_same_values_on_every_run() {
    let wrong = LEDGER.replace("result >= of.total", "of.total < 77_000");
    let first = rsfx("again", "test", &wrong);
    assert!(
        !first.0
            && first
                .1
                .contains("minimal counterexample: of=snapshot([77000])"),
        "{}",
        first.1
    );
    assert_eq!(first, rsfx("again", "test", &wrong));
}

#[test]
fn the_generated_rust_does_not_contain_the_attribute() {
    let program = format!(
        "{LEDGER}pub struct Small {{ pub n: u8 }}\n#[generator]\npub fn small(n: u8) -> Small ensures result.n == n {{ Small {{ n }} }}"
    );
    for command in ["emit-rust", "emit-verus"] {
        let marked = rsfx("emitted", command, &program);
        assert!(
            marked.0 && marked.1.contains("fn small(n: u8)"),
            "{command}: {}",
            marked.1
        );
        assert!(!marked.1.contains("generator"), "{command}: {}", marked.1);
        // Not even the position of the code differs.
        assert_eq!(marked, rsfx("emitted", command, &unmarked(&program)));
    }
    let later = format!("{LEDGER}fn wrong() -> u64 {{ \"\" }}");
    let line = later.lines().count();
    let (ok, text) = rsfx("line", "check", &later);
    assert!(
        !ok && text.contains(&format!("error[E0308] main.rsfx:{line}: ")),
        "{text}"
    );
}

#[test]
fn an_attribute_with_another_name_is_left_to_rustc() {
    let other = LEDGER.replace("#[generator]", "#[generator_x]");
    let (ok, text) = rsfx("other", "check", &other);
    assert!(
        !ok && text.contains("cannot find attribute `generator_x`"),
        "{text}"
    );
    // A macro is given to rustc as it is written.
    let by_macro = "pub struct T(u64);\nmacro_rules! made { () => {\n#[generator]\nfn t(n: u64) -> T { T(n) }\n}; }\nmade!();";
    let (ok, text) = rsfx("by-macro", "check", by_macro);
    assert!(
        !ok && text.contains("cannot find attribute `generator`"),
        "{text}"
    );
    // The method would be `E0415` if it were written out, as the one next to it is.
    let methods = "pub struct T(u64);\nmacro_rules! made { () => { impl T {\n#[generator]\nfn any(n: u64) -> T { T(n) }\n} }; }\nmade!();\nimpl T {\n#[generator]\nfn t(n: u64) -> T { T(n) }\n}";
    let (ok, text) = rsfx("method-by-macro", "check", methods);
    assert!(!ok && text.contains("generator `t` cannot"), "{text}");
    assert_eq!(text.matches("E0415").count(), 1, "{text}");
}

#[test]
fn a_generator_may_be_test_code() {
    let program = r#"
mod kept {
    pub struct Snapshot { total: u64 }
    impl Snapshot { pub fn total(&self) -> u64 { self.total } }
    pub struct Store { total: u64 }
    impl Store { pub fn of(total: u64) -> Self { Store { total } } pub fn take(&self) -> Snapshot { Snapshot { total: self.total } } }
}
mod other {
    pub struct Count(u64);
    impl Count { pub fn get(&self) -> u64 { self.0 } }
    #[cfg(test)]
    use std::num::Wrapping;
    #[cfg(test)]
    #[generator]
    fn count(n: u32) -> Count { Count((Wrapping(u64::from(n)) * Wrapping(2)).0) }
}
fn total(of: &kept::Snapshot) -> u64 ensures result % 2 == 0 { of.total() }
fn count(of: &other::Count) -> u64 ensures result % 2 == 0 { of.get() }
#[cfg(test)]
mod tests {
    use crate::kept::{Snapshot, Store};
    #[generator]
    fn snapshot(n: u32) -> Snapshot { Store::of(u64::from(n) * 2).take() }
}
"#;
    assert_eq!(rsfx("tests", "check", program), (true, "OK\n".to_string()));
    let (ok, text) = rsfx("tests", "test", program);
    assert!(ok, "{text}");
    assert_all(&text, &["PASS total (1000 cases", "PASS count (1000 cases"]);

    // With an error in the test code, the constructor does not take the place of the generator.
    for (name, test_code) in [
        (
            "loud-module",
            "#[cfg(test)]\nmod tests { use super::T;\n#[generator]\nfn t(n: u64) -> T { println!(\"x\"); T(n) }\n}",
        ),
        (
            "loud-function",
            "#[cfg(test)]\n\n#[generator]\nfn t(n: u64) -> T { println!(\"x\"); T(n) }",
        ),
    ] {
        let program = format!(
            "pub struct T(u64);\nimpl T {{ pub fn new(n: u64) -> Self {{ T(n) }} }}\nfn f(t: &T) -> u64 ensures result == t.0 {{ t.0 }}\n{test_code}"
        );
        let (ok, text) = rsfx(name, "test", &program);
        assert!(
            !ok && text.contains("error[E0101] main.rsfx:") && !text.contains("PASS"),
            "{name}: {text}"
        );
    }
    let method = "pub struct T(u64);\nimpl T { pub fn new(n: u64) -> Self { T(n) } }\nfn f(t: &T) -> u64 ensures result == t.0 { t.0 }\n#[cfg(test)]\nimpl T {\n#[generator]\nfn any(n: u64) -> Self { T(n) } }";
    let (ok, text) = rsfx("test-method", "test", method);
    assert!(!ok && text.contains("error[E0415] main.rsfx:7: "), "{text}");
}

/// Checks that `check` reports exactly one `E0415`, with this line and message. rustc may report
/// the attribute, too.
fn assert_refused(name: &str, program: &str, line: usize, why: &str) {
    let (ok, text) = rsfx(name, "check", program);
    let expected = format!("error[E0415] main.rsfx:{line}: generator `t` cannot be used: {why}\n");
    assert!(
        !ok && text.contains(&expected) && text.matches("error[E0415]").count() == 1,
        "{name}: expected {expected}{text}"
    );
}

/// The type is declared on line 1, so the code starts on line 2.
const T: &str = "pub struct T(u64);\n";

#[test]
fn an_unusable_function_is_reported_and_a_usable_one_is_not() {
    let arguments = "`#[generator]` takes no arguments";
    let method = "it is a method: write it as a function of a module";
    for (at, (refused, line, why, accepted)) in [
        (
            "#[inline]\n#[generator(n)]\nfn t(n: u64) -> T { T(n) }",
            3,
            arguments,
            "#[inline]\n#[generator]\nfn t(n: u64) -> T { T(n) }",
        ),
        (
            "#[generator = \"n\"]\nfn t(n: u64) -> T { T(n) }",
            2,
            arguments,
            "/// Generated.\n#[ generator ]\nfn t(n: u64) -> T { T(n) }",
        ),
        (
            "#[generator()]\nfn t(n: u64) -> T { T(n) }",
            2,
            arguments,
            "#[generator]\nconst fn t(n: u64) -> T { T(n) }",
        ),
        (
            "impl T {\n#[generator]\nfn t(n: u64) -> T { T(n) }\n}",
            4,
            method,
            "impl T {\n\nfn t(n: u64) -> T { T(n) }\n}",
        ),
        (
            "trait Make { fn t(n: u64) -> T; }\nimpl Make for T {\n#[generator]\nfn t(n: u64) -> T { T(n) }\n}",
            5,
            method,
            "trait Make { fn t(n: u64) -> T; }\nimpl Make for T {\n\nfn t(n: u64) -> T { T(n) }\n}",
        ),
        (
            "trait Make {\n#[generator]\nfn t(n: u64) -> T { T(n) }\n}",
            4,
            method,
            "trait Make {\n\nfn t(n: u64) -> T { T(n) }\n}",
        ),
        (
            "trait Make {\n#[generator(n)]\nfn t(n: u64) -> T { T(n) }\n}",
            3,
            arguments,
            "trait Make {\n\nfn t(n: u64) -> T { T(n) }\n}",
        ),
        (
            "#[effect] trait Make {\n#[generator]\nfn t(&self, n: u64) -> T;\n}",
            4,
            method,
            "#[effect] trait Make {\n\nfn t(&self, n: u64) -> T;\n}",
        ),
        (
            "#[generator]\nfn t(n: u64) -> T with { Console } { println!(\"{n}\"); T(n) }",
            3,
            "it has the effect `Console`, and a generator can have none",
            "#[generator]\nfn t(n: u64) -> T with {} { T(n) }",
        ),
        (
            "#[generator]\nasync fn t(n: u64) -> T { T(n) }",
            3,
            "it is `async`",
            "#[generator]\npub fn t(n: u64) -> T { T(n) }",
        ),
        (
            "#[generator]\nunsafe fn t(n: u64) -> T { T(n) }",
            3,
            "it is `unsafe`",
            "#[generator]\nfn t(n: u64) -> T { unsafe { std::mem::transmute(n) } }",
        ),
        (
            "#[generator]\nfn t<N: Into<u64>>(n: N) -> T { T(n.into()) }",
            3,
            "it is generic",
            "#[generator]\nfn t<'a>(n: &'a u64) -> T { T(*n) }",
        ),
        (
            "#[generator]\nfn t<const N: u64>(n: [u64; 1]) -> T { T(n[0] + N) }",
            3,
            "it is generic",
            "#[generator]\nfn t(n: [u64; 1]) -> T { T(n[0]) }",
        ),
        (
            "#[generator]\nfn t(n: Option<&impl Clone>) -> T { let _ = n; T(1) }",
            3,
            "it is generic",
            "#[generator]\nfn t(n: &dyn Fn(u64) -> u64) -> T { T(n(1)) }",
        ),
    ]
    .into_iter()
    .enumerate()
    {
        assert_refused(&format!("refused-{at}"), &format!("{T}{refused}"), line, why);
        let (ok, text) = rsfx(
            &format!("accepted-{at}"),
            "check",
            &format!("{T}{accepted}"),
        );
        assert!(ok && text == "OK\n", "{accepted}: {text}");
    }
    // The effect of another name is reported as in any other function.
    let undeclared = format!("{T}#[generator]\nfn t(n: u64) -> T {{ println!(\"{{n}}\"); T(n) }}");
    let (ok, text) = rsfx("undeclared", "check", &undeclared);
    assert!(
        !ok && text.contains("error[E0101] ") && !text.contains("E0415"),
        "{text}"
    );
}

#[test]
fn a_return_type_without_a_type_of_the_program_is_reported() {
    let of_none = "and not a struct or an enum of the program, or an `Option` or a `Result` of one";
    for (at, (more, returns)) in [
        ("", "Vec<T>"),
        ("", "Box<T>"),
        ("", "&'static T"),
        ("", "(T, T)"),
        ("", "Option<Option<T>>"),
        ("", "Result<Option<T>, String>"),
        ("", "Option<u64>"),
        ("", "impl Sized"),
        ("", "()"),
        ("type Two = Vec<T>;", "Two"),
        ("type Two<X> = Option<Result<X, ()>>;", "Two<T>"),
    ]
    .into_iter()
    .enumerate()
    {
        let program = format!("{T}{more}\n#[generator]\nfn t() -> {returns} {{ loop {{}} }}");
        let why = format!("it returns `{returns}`, {of_none}");
        assert_refused(&format!("returns-{at}"), &program, 4, &why);
    }
    let nothing = format!("{T}#[generator]\nfn t() {{}}");
    assert_refused(
        "nothing",
        &nothing,
        3,
        &format!("it returns `()`, {of_none}"),
    );
}

#[test]
fn a_type_with_type_parameters_or_capabilities_is_reported() {
    let generic = "the type `Of` is generic";
    for (name, decl, returns, why) in [
        ("type", "struct Of<X>(X);", "Of<u32>", generic),
        (
            "const",
            "struct Of<const N: usize>([u8; N]);",
            "Of<3>",
            generic,
        ),
        ("default", "struct Of<X = u32>(X);", "Option<Of>", generic),
        (
            "capability",
            "#[effect] trait Log { fn log(&self); }\n#[effect] struct Of { log: Box<dyn Log> }",
            "Of",
            "`Of` holds capabilities",
        ),
    ] {
        let program = format!("{decl}\n#[generator]\nfn t() -> {returns} {{ loop {{}} }}");
        let line = program.lines().count();
        assert_refused(&format!("of-{name}"), &program, line, why);
    }
}

#[test]
fn a_type_has_at_most_one_generator_in_a_configuration() {
    let two = |first: &str, second: &str| {
        format!(
            "{T}mod a {{ use super::T;\n{first}\n#[generator]\npub fn first() -> T {{ T(1) }} }}\n{second}\n#[generator]\nfn t() -> Option<T> {{ Some(T(2)) }}\nfn f(t: &T) -> u64 ensures result > 0 {{ t.0 }}"
        )
    };
    let why = "`T` already has the generator `first` (main.rsfx:5), and a type can have only one";
    assert_refused("two", &two("", ""), 8, why);
    let apart = two("#[cfg(unix)]", "#[cfg(not(unix))]");
    assert_eq!(rsfx("apart", "check", &apart), (true, "OK\n".to_string()));
    let (ok, text) = rsfx("apart", "test", &apart);
    assert!(ok && text.contains("PASS f (1000 cases"), "{text}");
    // Both exist in one of the configurations.
    let (ok, text) = rsfx(
        "together",
        "check",
        &two("#[cfg(unix)]", "#[cfg(feature = \"more\")]"),
    );
    assert!(
        !ok && text.contains("error[E0415] main.rsfx:8: ") && text.contains(why),
        "{text}"
    );
    // A generator that cannot be used does not count.
    let unusable = format!(
        "{T}#[generator]\nasync fn t() -> T {{ T(1) }}\n#[generator]\nfn second() -> T {{ T(2) }}"
    );
    assert_refused("unusable-first", &unusable, 3, "it is `async`");
}

#[test]
fn the_type_is_found_through_options_results_and_aliases() {
    let forms = [
        ("use crate::types::T;", "T", "(MAKE)"),
        ("", "crate::types::T", "(MAKE)"),
        ("use crate::types::T;", "Option<T>", "Some(MAKE)"),
        (
            "use crate::types::T;",
            "std::option::Option<T>",
            "Some(MAKE)",
        ),
        ("use crate::types::T;", "Result<T, String>", "Ok(MAKE)"),
        ("use crate::types::T;", "std::io::Result<T>", "Ok(MAKE)"),
        (
            "use crate::types::T as Other;",
            "Option<Other>",
            "Some(MAKE)",
        ),
        ("use crate::types::*;", "Option<T>", "Some(MAKE)"),
        ("", "Option<crate::again::T>", "Some(MAKE)"),
        ("type Itself = crate::types::T;", "Itself", "(MAKE)"),
        (
            "type Itself = crate::types::T;",
            "Option<Itself>",
            "Some(MAKE)",
        ),
        (
            "type Made = Result<crate::types::T, String>;",
            "Made",
            "Ok(MAKE)",
        ),
        // In the alias, `T` is its parameter.
        (
            "use crate::types::T; use crate::far::Res;",
            "Res<T>",
            "Ok(MAKE)",
        ),
        (
            "type Or<E, X = crate::types::T> = Result<X, E>;",
            "Or<String>",
            "Ok(MAKE)",
        ),
        ("", "crate::by_macro::Maybe", "Some(MAKE)"),
    ];
    let mut program =
        "mod far { pub type Res<T> = Result<T, Wrong>; pub struct Wrong; }\n".to_string();
    let mut names = Vec::new();
    let (mut types, mut again, mut maybe) = (String::new(), String::new(), String::new());
    for (at, (uses, returns, body)) in forms.iter().enumerate() {
        // Each form has a type of its own.
        let named = |text: &str| {
            text.replace("types::T", &format!("types::T{at}"))
                .replace("again::T", &format!("again::T{at}"))
                .replace("<T>", &format!("<T{at}>"))
                .replace("<T, ", &format!("<T{at}, "))
                .replace("MAKE", &format!("crate::types::make{at}(n)"))
        };
        let returns = match *returns {
            "T" => format!("T{at}"),
            returns => named(returns),
        };
        types.push_str(&format!(
            "pub struct T{at}(u64); impl T{at} {{ pub fn get(&self) -> u64 {{ self.0 }} }}\npub fn make{at}(n: u32) -> T{at} {{ T{at}(u64::from(n) * 2) }}\n"
        ));
        again.push_str(&format!("pub use crate::types::T{at}; "));
        if returns.contains("Maybe") {
            maybe = format!("pub type Maybe = Option<crate::types::T{at}>;");
        }
        program.push_str(&format!(
            "mod g{at} {{ {}\n#[generator]\nfn make(n: u32) -> {returns} {{ {} }} }}\nfn f{at}(t: &types::T{at}) -> u64 ensures result % 2 == 0 {{ t.get() }}\n",
            named(uses),
            named(body),
        ));
        names.push(format!("PASS f{at} (1000 cases"));
    }
    program.push_str(&format!(
        "mod types {{\n{types}}}\nmod again {{ {again} }}\nmacro_rules! aliases {{ () => {{ pub mod by_macro {{ {maybe} }} }}; }}\naliases!();"
    ));
    let (ok, text) = rsfx("forms", "check", &program);
    assert!(ok, "{text}");
    let (ok, text) = rsfx("forms", "test", &program);
    for name in &names {
        assert!(text.contains(name), "{name}: {text}");
    }
    assert!(ok, "{text}");
}

/// The header of an `impl` allows neither an `impl Trait` nor a type of another crate without its
/// lifetime, and a return type allows both.
#[test]
fn the_error_of_a_result_may_be_any_type_that_a_return_type_allows() {
    let cow = ("std::borrow::Cow<str>", "std::borrow::Cow::Borrowed(s)");
    let hidden = ("impl std::fmt::Display", "s.len()");
    // `T` is `T<'a>` in the aliases if the type has a lifetime.
    let forms = [
        ("", "Result<T, E>", vec![cow, hidden]),
        (
            "use self::T as Other;",
            "Result<Other, E>",
            vec![cow, hidden],
        ),
        (
            "type Itself<'a> = T<'a>;",
            "Result<Itself, E>",
            vec![cow, hidden],
        ),
        (
            "type Res<X, Y> = Result<X, Y>;",
            "Res<T, E>",
            vec![cow, hidden],
        ),
        // The signature does not name `T`.
        ("type Res<'a, Y> = Result<T<'a>, Y>;", "Res<E>", vec![cow]),
        (
            "type Res<'a> = Result<T<'a>, std::borrow::Cow<'a, str>>;",
            "Res",
            vec![cow],
        ),
    ];
    let mut program = String::new();
    let mut names = Vec::new();
    for (uses, returns, errors) in &forms {
        for (error, value) in errors {
            for has_lifetime in [false, true] {
                let at = names.len();
                let (decl, get, make) = match has_lifetime {
                    true => ("pub struct T<'a>(&'a str);", "self.0.len()", "T(s)"),
                    false => ("pub struct T(usize);", "self.0", "T(s.len())"),
                };
                let of = if has_lifetime { "T<'_>" } else { "T" };
                let uses = match has_lifetime {
                    true => uses.to_string(),
                    // Only the last alias uses its lifetime for the error, too.
                    false => uses
                        .replace("T<'a>", "T")
                        .replace("Itself<'a>", "Itself")
                        .replace("Res<'a, Y>", "Res<Y>"),
                };
                let returns = returns.replace("E>", &format!("{error}>"));
                program.push_str(&format!(
                    "mod g{at} {{ {decl} impl {of} {{ pub fn get(&self) -> usize {{ {get} }} }}\n{uses}\n#[generator]\nfn t(s: &str) -> {returns} {{ if s.len() > 3 {{ Err({value}) }} else {{ Ok({make}) }} }} }}\nfn f{at}(t: &g{at}::{of}) -> usize ensures result <= 3 {{ t.get() }}\n"
                ));
                names.push(format!("PASS f{at} (1000 cases"));
            }
        }
    }
    let (ok, text) = rsfx("errors", "check", &program);
    assert!(ok, "{text}");
    let (ok, text) = rsfx("errors", "test", &program);
    for name in &names {
        assert!(text.contains(name), "{name}: {text}");
    }
    assert!(ok, "{text}");
}

#[test]
fn an_impl_trait_in_an_alias_that_contains_the_type_is_reported() {
    let returns = "Res<impl std::fmt::Display>";
    let program = |alias: &str, returns: &str| {
        format!(
            "{T}{alias}\n#[generator]\nfn t(n: u64) -> {returns} {{ if n > 5 {{ Err(n) }} else {{ Ok(T(n)) }} }}"
        )
    };
    let refused = program("type Res<E> = Result<T, E>;", returns);
    let why = format!(
        "it returns `{returns}`, an `impl Trait` in a `type` that contains `T`: write the `Option` or the `Result` itself"
    );
    assert_refused("impl-in-alias", &refused, 4, &why);
    // Without an `impl Trait`, the same alias is allowed.
    let accepted = program("type Res<E> = Result<T, E>;", "Res<u64>");
    let (ok, text) = rsfx("type-in-alias", "check", &accepted);
    assert!(ok, "{text}");
}

#[test]
fn a_type_with_a_lifetime_is_generated() {
    let program = r#"
mod views {
    pub struct View<'a>(&'a str);
    pub struct Line<'a> { text: &'a str }
    pub struct Name<'a>(&'a str);
    impl<'a> View<'a> { pub fn get(&self) -> &'a str { self.0 } }
    type Lines<'a> = Option<Line<'a>>;
    #[generator]
    fn view(of: &str) -> View<'_> { View(if of.is_empty() { "-" } else { of }) }
    // Both omit the lifetime.
    #[generator]
    fn line(text: &str) -> Lines { (!text.is_empty()).then_some(Line { text }) }
    #[generator]
    fn name<'a>(of: &'a str, _more: u8) -> Result<Name, &'a str> { if of.is_empty() { Err(of) } else { Ok(Name(of)) } }
    fn text(line: &Line<'_>, name: Name) -> usize ensures result > 1 { line.text.len() + name.0.len() }
}
fn shown(of: views::View<'_>) -> usize ensures result > 0 { of.get().len() }
"#;
    let (ok, text) = rsfx("lifetimes", "test", program);
    assert!(ok, "{text}");
    assert_all(
        &text,
        &["PASS shown (1000 cases", "PASS views::text (1000 cases"],
    );
}

#[test]
fn only_the_generator_constructs_values_of_its_type() {
    let program = r#"
#[effect] pub trait Read { fn read(&self) -> u64; }
pub struct Closed { n: u64 }
impl Closed { pub fn new(n: u64) -> Self { Closed { n } } pub fn bump(&mut self) { self.n += 1; } }
#[derive(Default)]
pub struct Zero { n: u64 }
pub struct Open { pub n: u64 }
pub enum Kind { Good, Bad(u64) }
#[mock(Read)]
pub struct Fixed(pub u64);
impl Read for Fixed { fn read(&self) -> u64 { self.0 } }
#[generator]
fn make_closed(n: u32) -> Closed { Closed { n: u64::from(n) * 2 } }
#[generator]
fn make_zero(n: u32) -> Zero { Zero { n: u64::from(n) + 1 } }
#[generator]
fn make_open(n: u32) -> Open { Open { n: u64::from(n) * 2 } }
#[generator]
fn make_kind() -> Kind { Kind::Good }
#[generator]
fn make_fixed() -> Fixed { Fixed(7) }

fn closed(one: &Closed) -> u64 ensures result % 2 == 0 { one.n }
fn zero(one: &Zero) -> u64 ensures result > 0 { one.n }
fn open(one: &Open) -> u64 ensures result % 2 == 0 { one.n }
fn kind(one: &Kind) -> bool ensures result { matches!(one, Kind::Good) }
fn mocked() -> u64 with { Read } ensures result == 7 { Read::read() }
"#;
    let names = ["closed", "zero", "open", "kind", "mocked"];
    let (ok, text) = rsfx("only", "test", program);
    for name in names {
        assert!(
            text.contains(&format!("PASS {name} (1000 cases")),
            "{name}: {text}"
        );
    }
    assert!(ok, "{text}");
    // Each property fails on a value that the program can construct in another way.
    let (_, text) = rsfx("only-unmarked", "test", &unmarked(program));
    for name in names {
        assert!(
            text.contains(&format!("FAILED {name} (seed=")),
            "{name}: {text}"
        );
    }
}

#[test]
fn a_generator_is_used_wherever_a_value_is_needed() {
    let program = r#"
mod even {
    pub struct Even(u64);
    impl Even {
        pub fn new(n: u64) -> Self { Even(n) }
        pub fn get(&self) -> u64 ensures result % 2 == 0 { self.0 }
    }
    #[generator]
    fn even(n: u32) -> Even { Even(u64::from(n) * 2) }
}
use even::Even;
pub struct Holds { pub one: Even }
pub struct Takes(u64);
impl Takes { pub fn new(one: &Even) -> Self { Takes(one.get()) } }
pub struct Made(u64);
#[generator]
fn made(one: Even, two: Takes) -> Made { Made(one.get() + two.0) }

fn field(of: Holds) -> u64 ensures result % 2 == 0 { of.one.get() }
fn argument(of: Takes) -> u64 ensures result % 2 == 0 { of.0 }
fn optional(of: Option<Even>) -> u64 ensures result % 2 == 0 { of.map_or(0, |one| one.get()) }
fn list(of: Vec<Even>) -> bool ensures result { of.iter().all(|one| one.get() % 2 == 0) }
fn boxed(of: (Box<Even>, u8)) -> u64 ensures result % 2 == 0 { of.0.get() }
fn returned(make: impl Fn(u8) -> Even) -> u64 ensures result % 2 == 0 { make(1).get() }
fn generated(of: Made) -> u64 ensures result % 2 == 0 { of.0 }
"#;
    let names = [
        "even::Even::get",
        "field",
        "argument",
        "optional",
        "list",
        "boxed",
        "returned",
        "generated",
    ];
    let (ok, text) = rsfx("places", "test", program);
    for name in names {
        assert!(
            text.contains(&format!("PASS {name} (1000 cases")),
            "{name}: {text}"
        );
    }
    assert!(ok, "{text}");
    let wrong = format!("{program}fn sums(of: Made) -> u64 ensures result < 6 {{ of.0 }}");
    let (ok, text) = rsfx("places-wrong", "test", &wrong);
    let shown = "of=made(even(0), Takes::new(even(3)))";
    let other = "of=made(even(3), Takes::new(even(0)))";
    assert!(
        !ok && (text.contains(shown) || text.contains(other)),
        "{text}"
    );
}

#[test]
fn the_arguments_are_named_in_the_module_of_the_generator() {
    // `Step` is another type where the generated type is declared. The names of the generators are
    // those of variables in the generated code.
    let program = r#"
mod walk {
    pub enum Step { Never(std::fs::File) }
    pub struct Walk { at: u64 }
    impl Walk { pub fn start() -> Walker { Walker(0) } pub fn at(&self) -> u64 { self.at } }
    pub struct Walker(u64);
    impl Walker { pub fn go(&mut self, by: u8) { self.0 += u64::from(by); } pub fn end(self) -> Walk { Walk { at: self.0 } } }
    pub struct Leaf(u8);
    impl Leaf { pub fn get(&self) -> u8 { self.0 } }
    #[generator]
    fn parts(n: u8) -> Leaf { Leaf(n % 9) }
}
mod tests {
    use crate::walk::Walk;
    enum Step { Go(u8), Stay }
    #[generator]
    fn tree(steps: Vec<Step>) -> Walk {
        let mut walker = Walk::start();
        for step in steps { match step { Step::Go(by) => walker.go(by), Step::Stay => {} } }
        walker.end()
    }
}
fn near(walk: &walk::Walk) -> u64 ensures result < 300 { walk.at() }
fn small(leaf: &walk::Leaf) -> u8 ensures result < 9 { leaf.get() }
"#;
    let (ok, text) = rsfx("scope", "test", program);
    assert!(
        !ok && text.contains("minimal counterexample: walk=tree([Step::Go("),
        "{text}"
    );
    assert!(text.contains("PASS small (1000 cases"), "{text}");
}

#[test]
fn a_type_in_a_macro_is_generated_by_a_generator_outside_it() {
    let program = r#"
macro_rules! declare { () => { pub mod inner {
    pub struct Hidden(u64);
    impl Hidden { pub fn get(&self) -> u64 { self.0 } }
    pub fn make(n: u32) -> Hidden { Hidden(u64::from(n) * 2) }
} }; }
declare!();
#[generator]
fn hidden(n: u32) -> inner::Hidden { inner::make(n) }
fn f(one: &inner::Hidden) -> u64 ensures result % 2 == 0 { one.get() }
"#;
    let (ok, text) = rsfx("in-macro", "test", program);
    assert!(ok && text.contains("PASS f (1000 cases"), "{text}");
    let (ok, text) = rsfx("in-macro-unmarked", "test", &unmarked(program));
    assert!(
        !ok && text.contains("SKIPPED f: cannot generate a value of type `inner::Hidden`"),
        "{text}"
    );
}

#[test]
fn a_generator_whose_arguments_cannot_be_generated_is_reported() {
    let program = r#"
pub struct Never { file: std::fs::File }
#[generator]
fn never(file: std::fs::File) -> Never { Never { file } }
fn a(_: &Never) ensures true {}
pub struct Endless(u64);
#[generator]
fn endless(of: Box<Endless>) -> Endless { Endless(of.0 + 1) }
fn b(_: &Endless) ensures true {}
pub struct Chain(u64);
#[generator]
fn chain(of: Option<Box<Chain>>, more: Vec<Chain>) -> Chain { Chain(1 + of.map_or(0, |of| of.0) + more.len() as u64) }
fn c(of: &Chain) -> u64 ensures result > 0 { of.0 }
"#;
    let (ok, text) = rsfx("unavailable", "test", program);
    assert!(ok, "{text}");
    assert_all(
        &text,
        &[
            "SKIPPED a: cannot generate a value of type `Never`: generator `never` takes a `std::fs::File`",
            "SKIPPED b: cannot generate a value of type `Endless`: it is recursive and has no base case",
            "PASS c (1000 cases",
        ],
    );
}

#[test]
fn a_call_that_returns_no_value_is_repeated_with_other_arguments() {
    let program = r#"
pub struct A(u8);
#[generator]
fn some(n: u8) -> Option<A> { (n < 100).then_some(A(n)) }
fn a(of: A) -> u8 ensures result < 100 { of.0 }
pub struct B(u8);
#[generator]
fn good(n: u8) -> Result<B, String> { if n < 100 { Ok(B(n)) } else { Err("large".into()) } }
fn b(of: B) -> u8 ensures result < 100 { of.0 }
pub struct C(u8);
#[generator]
fn panics(n: u8) -> C { assert!(n < 100); C(n) }
fn c(of: C) -> u8 ensures result < 100 { of.0 }
pub struct D(u8);
#[generator]
fn requires_small(n: u8) -> D requires n < 100 { D(n) }
fn d(of: D) -> u8 ensures result < 100 { of.0 }
pub struct E(u8);
impl E { pub fn new(n: u8) -> Self { E(n) } }
#[generator]
fn nothing(n: u8) -> Option<E> { let _ = n; None }
fn e(of: &E) -> u8 ensures result == of.0 { of.0 }
"#;
    let (ok, text) = rsfx("discarded", "test", program);
    assert!(ok, "{text}");
    assert_all(
        &text,
        &[
            "PASS a (1000 cases",
            "PASS b (1000 cases",
            "PASS c (1000 cases",
            "PASS d (1000 cases",
            "SKIPPED e: every call of generator `nothing` failed on the generated inputs",
        ],
    );
}

#[test]
fn a_list_argument_is_as_long_as_that_of_a_property() {
    let program = r#"
pub struct Steps { count: usize }
#[generator]
fn steps(all: Vec<u32>) -> Steps { Steps { count: all.len() } }
pub struct Plain(usize);
impl Plain { pub fn new(all: Vec<u32>) -> Self { Plain(all.len()) } }
pub struct Outer(usize, usize);
#[generator]
fn outer(plain: Plain, steps: Steps) -> Outer { Outer(plain.0, steps.count) }

fn long(of: Steps) -> usize ensures result <= 32 covers result >= 30 { of.count }
fn as_argument(of: Vec<u32>) -> usize ensures result <= 32 covers result >= 30 { of.len() }
// Nested values do not multiply their lengths.
fn of_constructor(of: Plain) -> usize ensures result < 5 { of.0 }
fn nested(of: Outer) -> usize ensures result < 5 { of.0.max(of.1) }
"#;
    let (ok, text) = rsfx("lengths", "test", program);
    assert!(ok, "{text}");
    assert_all(
        &text,
        &[
            "PASS long (1000 cases",
            "PASS as_argument (1000 cases",
            "PASS of_constructor (1000 cases",
            "PASS nested (1000 cases",
        ],
    );
    let short = "fn short(of: Steps) -> usize ensures result < 5 { of.count }";
    let (ok, text) = rsfx("lengths-short", "test", &format!("{program}{short}"));
    assert!(
        !ok && text.contains("minimal counterexample: of=steps([0, 0, 0, 0, 0])"),
        "{text}"
    );
}

#[test]
fn a_generator_with_a_contract_is_tested_itself() {
    let program = "pub struct T(u8);\n#[generator]\nfn t(n: u8) -> T ensures result.0 < 100 { T(n) }\nfn f(of: T) -> u8 ensures result < 100 { of.0 }";
    let (ok, text) = rsfx("contract", "test", program);
    assert!(!ok, "{text}");
    assert_all(
        &text,
        &[
            "FAILED t (seed=",
            "minimal counterexample: n=100): rsfx ensures failed: result.0 < 100",
            "PASS f (1000 cases",
        ],
    );
}

/// Checks the guide's example and the counterexample that the guide shows for it.
#[test]
fn custom_generator_example_passes_and_finds_a_seeded_bug() {
    let example = include_str!("../examples/custom_generator.rsfx");
    let (program, _) = example.split_once("\nfn main()").unwrap();
    let (ok, text) = rsfx("example", "test", program);
    assert!(
        ok && text.contains("PASS ledger::doubled (1000 cases"),
        "{text}"
    );
    let buggy = program.replace("of.total * 2", "of.total / 2");
    let (ok, text) = rsfx("example-wrong", "test", &buggy);
    let guide = include_str!("../site/content/docs/contracts-and-testing.md");
    let failure = guide
        .lines()
        .find(|line| line.starts_with("FAILED ledger::doubled "))
        .unwrap();
    assert!(!ok && text.contains(failure), "{failure}: {text}");
}
