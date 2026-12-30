//! Names in a function body are resolved by block scope: under `#[no_alloc]` (`E0404`), by the same
//! rules as in the check of effects (`E0101`), and in the code of the items of a body, by the same
//! rules as in the code of the items of a module.

use std::path::Path;
use std::process::Command;

/// Runs `rsfx check` on `src`. Returns whether it succeeds, its output, and the codes of the errors
/// and warnings in it.
fn check(name: &str, src: &str) -> (bool, String, Vec<String>) {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("body_names")
        .join(name);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("main.rsfx"), src).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .current_dir(dir)
        .args(["--work-dir", "work", "check", "main.rsfx"])
        .output()
        .unwrap();
    let output = String::from_utf8([out.stdout, out.stderr].concat()).unwrap();
    let codes = output.lines().filter_map(|line| {
        let rest = line
            .strip_prefix("error[")
            .or_else(|| line.strip_prefix("warning["))?;
        rest.split(']').next().map(str::to_string)
    });
    let codes = codes.collect();
    (out.status.success(), output, codes)
}

/// Why `src` is not checked as expected: it is to be accepted without a diagnostic, or `refused`
/// with errors of this code alone.
fn problem(name: &str, src: &str, refused: Option<&str>) -> Option<String> {
    let (ok, output, codes) = check(name, src);
    let is_expected = match refused {
        None => ok && codes.is_empty(),
        Some(code) => !ok && !codes.is_empty() && codes.iter().all(|one| one == code),
    };
    (!is_expected).then(|| format!("{name}: expected {refused:?}\n{src}\n{output}"))
}

/// A function `total` whose body names a function `sum`, for both checks. `WORK` is what `total`
/// may not do, and `WITH` declares it.
struct Case {
    name: &'static str,
    is_accepted: bool,
    module: &'static str,
    params: &'static str,
    body: &'static str,
}

const SUM: &str = "fn sum() -> usize WITH { WORK }";

const CASES: &[Case] = &[
    Case {
        name: "fn",
        is_accepted: true,
        module: SUM,
        params: "",
        body: "fn sum() -> usize { 3 } sum()",
    },
    Case {
        name: "fn-that-works",
        is_accepted: false,
        module: "",
        params: "",
        body: "fn sum() -> usize { WORK } sum()",
    },
    Case {
        name: "after-the-block",
        is_accepted: false,
        module: SUM,
        params: "",
        body: "{ fn sum() -> usize { 3 } sum(); } sum()",
    },
    Case {
        name: "mod",
        is_accepted: true,
        module: "mod c { pub fn sum() -> usize WITH { WORK } }",
        params: "",
        body: "mod c { pub fn sum() -> usize { 3 } } c::sum()",
    },
    Case {
        name: "self-path",
        is_accepted: false,
        module: SUM,
        params: "",
        body: "fn sum() -> usize { 3 } sum() + self::sum()",
    },
    Case {
        name: "inner-use",
        is_accepted: false,
        module: "mod m { pub fn sum() -> usize WITH { WORK } }",
        params: "",
        body: "fn sum() -> usize { 3 } { use m::sum; sum() }",
    },
    Case {
        name: "use-in-another-block",
        is_accepted: true,
        module: "mod m { pub fn sum() -> usize WITH { WORK } pub fn low() -> usize { 1 } }\nfn sum() -> usize { 3 }",
        params: "",
        body: "{ #[allow(unused_imports)] use m::{sum, low}; let _ = low(); } sum()",
    },
    Case {
        name: "closure",
        is_accepted: true,
        module: SUM,
        params: "",
        body: "let sum = || 3; sum()",
    },
    Case {
        name: "parameter",
        is_accepted: true,
        module: SUM,
        params: "sum: fn() -> usize",
        body: "sum()",
    },
    Case {
        name: "after-the-variable",
        is_accepted: false,
        module: SUM,
        params: "",
        body: "{ let sum = || 3usize; sum(); } sum()",
    },
    Case {
        name: "value-after-the-variable",
        is_accepted: false,
        module: "fn sum() -> usize WITH { WORK }\nfn run(f: fn() -> usize) -> usize { f() }",
        params: "",
        body: "{ let sum = 1; let _ = sum; } run(sum)",
    },
    Case {
        name: "super-path",
        is_accepted: false,
        module: SUM,
        params: "",
        body: "mod c { pub fn go() -> usize { super::sum() } } c::go()",
    },
    Case {
        name: "mod-does-not-see-the-block",
        is_accepted: false,
        module: SUM,
        params: "",
        body: "fn sum() -> usize { 3 } mod c { use super::sum; pub fn go() -> usize { sum() } } sum() + c::go()",
    },
    Case {
        name: "glob",
        is_accepted: false,
        module: "mod m { pub fn sum() -> usize WITH { WORK } }\n#[allow(dead_code)] fn sum() -> usize { 3 }",
        params: "",
        body: "use m::*; sum()",
    },
    Case {
        name: "glob-without-the-name",
        is_accepted: true,
        module: "mod m { pub fn other() -> usize { 1 } }\nfn sum() -> usize WITH { WORK }",
        params: "",
        body: "fn sum() -> usize { 3 } { use m::*; other() + sum() }",
    },
    Case {
        name: "pattern-some",
        is_accepted: true,
        module: SUM,
        params: "x: Option<usize>",
        body: "if let Some(sum) = x { sum + 1 } else { 0 }",
    },
    Case {
        name: "pattern-tuple",
        is_accepted: true,
        module: SUM,
        params: "",
        body: "let (a, sum) = (1usize, 2usize); a + sum",
    },
    Case {
        name: "pattern-of-a-closure",
        is_accepted: true,
        module: SUM,
        params: "",
        body: "let f = |a: usize, sum, b: usize| a + sum + b; f(1, 2usize, 3)",
    },
    Case {
        name: "pattern-of-an-arm",
        is_accepted: true,
        module: SUM,
        params: "x: Option<usize>",
        body: "match x { Some(sum) => sum + 1, None => 0 }",
    },
    Case {
        name: "pattern-struct",
        is_accepted: true,
        module: "struct P { sum: usize }\nfn sum() -> usize WITH { WORK }",
        params: "p: P",
        body: "let P { sum } = p; sum + 1",
    },
    Case {
        name: "macro-called-where-a-fn-hides",
        is_accepted: true,
        module: SUM,
        params: "",
        body: "macro_rules! call { () => { sum() }; } { fn sum() -> usize { 3 } call!() }",
    },
    Case {
        name: "macro-called-where-a-use-hides",
        is_accepted: false,
        module: "mod m { pub fn sum() -> usize WITH { WORK } }",
        params: "",
        body: "macro_rules! call { () => { sum() }; } { use m::sum; call!() }",
    },
    Case {
        name: "macro-called-in-both-places",
        is_accepted: false,
        module: SUM,
        params: "",
        body: "macro_rules! call { () => { sum() }; } { fn sum() -> usize { 3 } call!(); } call!()",
    },
];

#[test]
fn no_alloc_and_effects_resolve_the_names_of_a_body_alike() {
    let mut problems = Vec::new();
    for case in CASES {
        let Case {
            name,
            module,
            params,
            body,
            ..
        } = case;
        let write = |attr: &str, head: &str, with: &str, work: &str| {
            let src = format!(
                "{module}\n{attr}fn total({params}) -> usize {head}{{ {body} }}\nfn main() {{}}\n"
            );
            src.replace("WITH", with).replace("WORK", work)
        };
        let allocates = write("#[no_alloc]\n", "", "", "vec![1, 2].len()");
        let reads_clock = write(
            "",
            "with {} ",
            "with { Clock }",
            "let _ = std::time::Instant::now(); 2",
        );
        let refused = |code| (!case.is_accepted).then_some(code);
        problems.extend(problem(
            &format!("alloc-{name}"),
            &allocates,
            refused("E0404"),
        ));
        problems.extend(problem(
            &format!("effect-{name}"),
            &reads_clock,
            refused("E0101"),
        ));
    }
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}

/// Each program has the expected code of its errors (`None`: it is accepted) and its text.
fn assert_all(cases: &[(&str, Option<&str>, &str)]) {
    let problems: Vec<String> = cases
        .iter()
        .filter_map(|(name, refused, src)| {
            problem(name, &format!("{src}\nfn main() {{}}\n"), *refused)
        })
        .collect();
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}

const E0404: Option<&str> = Some("E0404");

#[test]
fn no_alloc_resolves_the_types_and_the_functions_of_a_body() {
    assert_all(&[
        (
            "renamed-in-another-block",
            None,
            "mod m { pub fn sum() -> usize { vec![1, 2].len() } }
fn sum() -> usize { 3 }
#[no_alloc] fn total() -> usize { { use m::sum as other; let _ = other as fn() -> usize; } sum() }",
        ),
        (
            "type-vec",
            None,
            "#[no_alloc] fn total() -> usize { struct Vec; impl Vec { fn new() -> Self { Vec } } let _ = Vec::new(); 1 }",
        ),
        (
            "type-function",
            None,
            "struct S; impl S { fn make() -> usize { vec![1].len() } }
#[no_alloc] fn total() -> usize { struct S; impl S { fn make() -> usize { 3 } } S::make() }",
        ),
        (
            "type-function-allocates",
            E0404,
            "#[no_alloc] fn total() -> usize { struct S; impl S { fn make() -> usize { vec![1].len() } } S::make() }",
        ),
        (
            "type-by-use",
            None,
            "#[no_alloc] fn total() -> usize { mod x { pub struct Box; impl Box { pub fn new(_: u32) -> usize { 1 } } } use x::Box; Box::new(1) }",
        ),
        (
            "through-a-caller",
            None,
            "fn sum() -> usize { vec![1, 2].len() }
fn mid() -> usize { fn sum() -> usize { 3 } sum() }
#[no_alloc] fn total() -> usize { mid() }",
        ),
        (
            "method",
            None,
            "struct S; impl S { fn get(&self) -> usize { vec![1].len() } }
#[no_alloc] fn total() -> usize { struct S; impl S { fn get(&self) -> usize { 3 } } let s = S; s.get() }",
        ),
        (
            "method-allocates",
            E0404,
            "#[no_alloc] fn total() -> usize { struct S; impl S { fn get(&self) -> usize { vec![1].len() } } let s = S; s.get() }",
        ),
        (
            "value-of-the-function",
            E0404,
            "fn sum() -> usize { vec![1, 2].len() }
#[no_alloc] fn total() -> usize { let f = sum; f() }",
        ),
        (
            "variable-as-callback",
            None,
            "fn sum() -> usize { vec![1, 2].len() }
#[no_alloc] fn t(x: Option<usize>) -> Option<usize> { let sum = |a: usize| a + 1; x.map(sum) }",
        ),
        (
            "self-in-an-impl",
            None,
            "struct T;
impl T {
    fn make() -> usize { vec![1].len() }
    #[no_alloc] fn t() -> usize { struct S; impl S { fn make() -> usize { 3 } fn go() -> usize { Self::make() } } S::go() }
}",
        ),
        (
            "default-method",
            E0404,
            "trait Mk { fn mk(&self) -> usize { vec![1].len() } }
#[no_alloc] fn t() -> usize { struct S; impl Mk for S {} let s = S; s.mk() }",
        ),
        (
            "default-method-annotated",
            E0404,
            "trait Mk { fn mk(&self) -> usize { vec![1].len() } }
#[no_alloc] fn t() -> usize { struct S; impl Mk for S {} let s: S = S; s.mk() }",
        ),
        (
            "default-method-by-path",
            E0404,
            "trait Mk { fn mk() -> usize { vec![1].len() } }
#[no_alloc] fn t() -> usize { struct S; impl Mk for S {} S::mk() }",
        ),
        (
            "default-method-on-self",
            E0404,
            "trait Mk { fn mk(&self) -> usize { vec![1].len() } }
#[no_alloc] fn t() -> usize { struct S; impl Mk for S {} impl S { fn go(&self) -> usize { self.mk() } } S.go() }",
        ),
        (
            "type-parameter",
            E0404,
            "trait Mk { fn make() -> usize; }
struct A; impl Mk for A { fn make() -> usize { vec![1].len() } }
#[no_alloc] fn total<T: Mk>() -> usize { T::make() }",
        ),
    ]);
}

#[test]
fn no_alloc_resolves_names_in_macro_calls() {
    let id = "macro_rules! id { ($($t:tt)*) => { $($t)* }; }";
    let sum = "fn sum() -> usize { vec![1, 2].len() }";
    let go = "fn go(f: usize) -> usize { f }";
    let argument = format!(
        "{id}\n{sum}\n#[no_alloc] fn total() -> usize {{ fn sum() -> usize {{ 3 }} id!(sum()) }}"
    );
    let let_in_block = format!(
        "macro_rules! on {{ ($a:expr => $b:block) => {{ if $a {{ $b }} else {{ 0 }} }}; }}\n{go}\n{sum}\n#[no_alloc] fn t() -> usize {{ on!(true => {{ let sum = 1usize; go(sum) }}) }}"
    );
    let let_in_tokens = format!(
        "{id}\n{go}\n{sum}\n#[no_alloc] fn t() -> usize {{ id! {{ let sum = 1usize; let r = go(sum); }} let _ = r; 1 }}"
    );
    assert_all(&[
        ("argument", None, &argument),
        (
            "at-the-call",
            None,
            "macro_rules! call { () => { sum() }; }
fn sum() -> usize { vec![1, 2].len() }
#[no_alloc] fn total() -> usize { fn sum() -> usize { 3 } call!() }",
        ),
        (
            "block-in-an-argument",
            None,
            "fn sum() -> usize { vec![1, 2].len() }
#[no_alloc] fn total() -> usize { assert!({ fn sum() -> usize { 3 } sum() } == 3); 1 }",
        ),
        (
            "after-the-block-in-an-argument",
            E0404,
            "fn sum() -> usize { vec![1, 2].len() }
#[no_alloc] fn total() -> usize { assert!({ fn sum() -> usize { 3 } sum() } == 3); sum() }",
        ),
        (
            "body-macro-named-format",
            None,
            "#[no_alloc] fn total() -> usize { macro_rules! format { () => { 3 }; } format!() }",
        ),
        (
            "body-macro-hides-module-macro",
            None,
            "macro_rules! buf { () => { vec![1].len() }; }
#[no_alloc] fn t() -> usize { macro_rules! buf { () => { 3 }; } buf!() }",
        ),
        (
            "variable-passed-as-a-value",
            None,
            "macro_rules! run { ($f:expr) => { { #[cfg(unix)] let r = go($f); #[cfg(not(unix))] let r = go($f); r } }; }
fn go(f: usize) -> usize { f }
fn sum() -> usize { vec![1, 2].len() }
#[no_alloc] fn t() -> usize { let sum = 1usize; run!(sum) }",
        ),
        (
            "variable-passed-and-called",
            None,
            "macro_rules! run { ($f:ident) => { { #[cfg(unix)] let r = $f(); #[cfg(not(unix))] let r = $f(); r } }; }
fn sum() -> usize { vec![1, 2].len() }
#[no_alloc] fn t() -> usize { let sum = || 1usize; run!(sum) }",
        ),
        (
            "named-argument",
            None,
            "fn sum() -> usize { vec![1, 2].len() }
#[no_alloc] fn t() -> usize { let sum = 1usize; assert!(sum > 0, \"{}{sum}\", 1, sum = sum); sum }",
        ),
        ("let-in-a-block-of-tokens", None, &let_in_block),
        ("let-in-tokens", None, &let_in_tokens),
    ]);
}

#[test]
fn no_alloc_finds_the_functions_of_a_type_of_a_body() {
    let mk = "trait Mk { fn mk(&self) -> usize { vec![1, 2].len() } }";
    let own = "trait Own { fn mk(&self) -> usize { 3 } fn two(&self) -> usize { self.mk() } } struct S; impl Own for S {}";
    let own_default =
        format!("{mk}\n#[no_alloc] fn t() -> usize {{ {own} let s: S = S; s.mk() + S.two() }}");
    let own_default_of_a_supertrait = format!(
        "{mk}\n#[no_alloc] fn t() -> usize {{ {own} trait Sub: Own {{ fn go(&self) -> usize {{ self.mk() }} }} impl Sub for S {{}} S.go() }}"
    );
    let default_beside_another_type = format!(
        "{mk}\n#[no_alloc] fn t() -> usize {{ struct S; impl Mk for S {{}} struct B; impl B {{ fn mk(&self) -> usize {{ 1 }} }} let b: B = B; let s: S = S; s.mk() + b.mk() }}"
    );
    let own_method_beside_another_type = format!(
        "{mk}\n#[no_alloc] fn t() -> usize {{ struct S; impl Mk for S {{}} let _ = S; struct B; impl B {{ fn mk(&self) -> usize {{ 1 }} }} let b: B = B; b.mk() }}"
    );
    let two_of_one_name = format!(
        "{mk}\n#[no_alloc] fn t() -> usize {{ {{ struct S; impl S {{ fn mk(&self) -> usize {{ 1 }} }} let s: S = S; s.mk(); }} struct S; impl Mk for S {{}} let s: S = S; s.mk() }}"
    );
    let trait_of_another_module = "mod a { pub trait Mk { fn mk(&self) -> usize { 3 } } }
mod b { pub trait Mk { fn mk(&self) -> usize { vec![1].len() } } }
#[no_alloc] fn t() -> usize { use a::Mk; struct S; impl Mk for S {} let s: S = S; s.mk() }";
    assert_all(&[
        ("default-of-a-body-trait", None, &own_default),
        (
            "default-of-a-body-supertrait",
            None,
            &own_default_of_a_supertrait,
        ),
        (
            "default-of-a-body-trait-by-path",
            None,
            "trait Mk { fn mk() -> usize { vec![1, 2].len() } }
#[no_alloc] fn t() -> usize { trait Own { fn mk() -> usize { 3 } } struct S; impl Own for S {} S::mk() }",
        ),
        (
            "to-string-beside-another-type",
            E0404,
            "#[no_alloc] fn t() -> usize { use std::fmt; struct S; impl fmt::Display for S { fn fmt(&self, _: &mut fmt::Formatter<'_>) -> fmt::Result { Ok(()) } } struct B; impl B { fn to_string(&self) -> usize { 1 } } let b: B = B; let s: S = S; s.to_string().len() + b.to_string() }",
        ),
        (
            "default-beside-another-type",
            E0404,
            &default_beside_another_type,
        ),
        (
            "own-method-beside-another-type",
            None,
            &own_method_beside_another_type,
        ),
        ("two-types-of-one-name", E0404, &two_of_one_name),
        ("trait-of-another-module", None, trait_of_another_module),
        (
            "blanket-impl-in-the-body",
            None,
            "trait Mk { fn mk(&self) -> usize { vec![1].len() } }
#[no_alloc] fn t() -> usize { trait Own { fn mk(&self) -> usize; } impl<T> Own for T { fn mk(&self) -> usize { 3 } } struct S; let s: S = S; s.mk() }",
        ),
        (
            "supertrait-of-a-module",
            E0404,
            "trait Mk { fn mk(&self) -> usize; }
struct A; impl Mk for A { fn mk(&self) -> usize { vec![1, 2].len() } }
#[no_alloc] fn t() -> usize { trait X: Mk { fn a(&self) -> usize { self.mk() } } impl X for A {} A.a() }",
        ),
        (
            "through-deref",
            E0404,
            "struct A; impl A { fn mk(&self) -> usize { vec![1, 2].len() } }
#[no_alloc] fn t() -> usize { struct S(A); impl std::ops::Deref for S { type Target = A; fn deref(&self) -> &A { &self.0 } } let s: S = S(A); s.mk() }",
        ),
        (
            "own-method-named-as-one-that-allocates",
            None,
            "#[no_alloc] fn t() -> usize { struct S; impl S { fn push(&self) -> usize { 3 } } let s: S = S; s.push() }",
        ),
        (
            "self-in-a-body-trait",
            None,
            "struct T;
impl T {
    fn make() -> usize { vec![1].len() }
    #[no_alloc] fn t() -> usize { trait X { fn make() -> usize { 3 } fn go() -> usize { Self::make() } } struct S; impl X for S {} S::go() }
}",
        ),
        (
            "blanket-impl-of-a-module",
            E0404,
            "trait Mk { fn mk(&self) -> usize; }
impl<T> Mk for T { fn mk(&self) -> usize { vec![1].len() } }
#[no_alloc] fn t() -> usize { struct S; let s: S = S; s.mk() }",
        ),
        (
            "alias-of-a-type-that-allocates",
            E0404,
            "#[no_alloc] fn t() -> usize { type V = Vec<u8>; V::new().len() }",
        ),
        (
            "parameter-in-a-contract",
            None,
            "fn sum() -> usize { vec![1, 2].len() }
fn go(a: usize, b: usize) -> usize { a + b }
#[no_alloc] fn t(sum: usize) -> usize requires go(1, sum) > 0 { sum }",
        ),
    ]);
}

/// A macro whose code depends on a `#[cfg(..)]`, so that the code that it generates is analyzed.
const RUN: &str = "macro_rules! run { ($f:expr) => { { #[cfg(unix)] let r = go($f); #[cfg(not(unix))] let r = go($f); r } }; }
fn go(f: usize) -> usize { f }
fn sum() -> usize { vec![1, 2].len() }";

#[test]
fn no_alloc_resolves_the_arguments_in_the_code_that_a_macro_generates() {
    let run = |params: &str, body: &str| {
        format!("{RUN}\n#[no_alloc] fn t({params}) -> usize {{ {body} }}")
    };
    assert_all(&[
        (
            "generated-let",
            None,
            &run("", "run!({ let sum = 1usize; go(sum) })"),
        ),
        (
            "generated-closure",
            None,
            &run("x: Option<usize>", "run!(x.map_or(0, |sum| go(sum)))"),
        ),
        (
            "generated-arm",
            None,
            &run(
                "x: Option<usize>",
                "run!(match x { Some(sum) => go(sum), None => 0 })",
            ),
        ),
        (
            "generated-after-the-let",
            E0404,
            &format!(
                "{}\nfn of(f: fn() -> usize) -> usize {{ f() }}",
                run("", "run!({ { let sum = 1usize; go(sum); } of(sum) })")
            ),
        ),
        (
            "generated-variable-of-the-definition",
            None,
            &run(
                "",
                "let sum = 1usize; macro_rules! own { () => { { #[cfg(unix)] let r = go(sum); #[cfg(not(unix))] let r = 0; r } }; } own!()",
            ),
        ),
        // `/ *p` without the space would start a comment.
        (
            "generated-division",
            E0404,
            "macro_rules! part { ($a:expr, $b:expr) => { { #[cfg(unix)] let r = $a /$b; #[cfg(not(unix))] let r = 0; r + sum() } }; }
fn sum() -> usize { vec![1, 2].len() }
#[no_alloc] fn t(p: &usize) -> usize { part!(6, *p) }",
        ),
        (
            "generated-division-of-an-excluded-part",
            None,
            "macro_rules! part { ($a:expr, $b:expr) => { { let r = $a /$b; #[cfg(any())] let r = vec![$a].len(); r } }; }
#[no_alloc] fn t(p: &usize) -> usize { part!(6, *p) }",
        ),
    ]);
}

#[test]
fn no_alloc_analyzes_a_macro_of_a_body_where_it_is_called() {
    let sum = "fn sum() -> usize { vec![1, 2].len() }";
    let m = "mod m { pub fn sum() -> usize { vec![1, 2].len() } }";
    let id = "macro_rules! id { ($($t:tt)*) => { $($t)* }; }";
    let call = "macro_rules! call { () => { sum() }; }";
    let total =
        |module: &str, body: &str| format!("{module}\n#[no_alloc] fn t() -> usize {{ {body} }}");
    let cases = [
        (
            "macro-not-called",
            None,
            total(sum, &format!("{call} fn f() {{}} f(); 1")),
        ),
        (
            "macro-variable-of-the-definition",
            None,
            total(
                &format!("{sum}\nfn go(f: usize) -> usize {{ f }}"),
                "let sum = 1usize; macro_rules! own { () => { go(sum) }; } { let _ = 1; own!() }",
            ),
        ),
        (
            "macro-variable-after-the-definition",
            E0404,
            total(sum, &format!("{call} let sum = || 3usize; sum() + call!()")),
        ),
        (
            "macro-calls-another",
            E0404,
            total(
                m,
                &format!(
                    "{call} macro_rules! top {{ () => {{ call!() }}; }} {{ use m::sum; top!() }}"
                ),
            ),
        ),
        (
            "macro-calls-another-in-its-own-block",
            E0404,
            total(
                m,
                &format!(
                    "{call} macro_rules! top {{ () => {{ {{ use m::sum; call!() }} }}; }} fn sum() -> usize {{ 3 }} sum() + top!()"
                ),
            ),
        ),
        (
            "macro-of-the-module-calls-one-of-the-body",
            E0404,
            total(
                &format!("{m}\nmacro_rules! top {{ () => {{ call!() }}; }}"),
                &format!("{call} {{ use m::sum; top!() }}"),
            ),
        ),
        (
            "macro-calls-itself",
            E0404,
            total(
                m,
                "macro_rules! own { (a) => { { use m::sum; own!(b) } }; (b) => { sum() }; } fn sum() -> usize { 3 } own!(b) + own!(a)",
            ),
        ),
        (
            "macro-calls-itself-without-end",
            None,
            total(
                "",
                "macro_rules! own { (a) => { { fn f() {} f(); own!(b) } }; (b) => { { fn g() {} g(); own!(a) } }; (c) => { 3 }; } own!(c)",
            ),
        ),
        (
            "macro-in-an-argument",
            E0404,
            total(
                &format!("{m}\n{id}"),
                &format!("{call} {{ use m::sum; id!(call!()) }}"),
            ),
        ),
        (
            "macro-in-an-argument-of-one-of-the-body",
            E0404,
            total(
                m,
                &format!(
                    "{call} macro_rules! own {{ ($e:expr) => {{ $e }}; }} {{ use m::sum; own!(call!()) }}"
                ),
            ),
        ),
        (
            "macro-by-a-metavariable",
            E0404,
            total(
                sum,
                &format!("{call} macro_rules! own {{ ($m:ident) => {{ $m!() }}; }} own!(call)"),
            ),
        ),
        (
            "macro-defined-again",
            None,
            total(
                sum,
                &format!("{call} {{ macro_rules! call {{ () => {{ 3 }}; }} call!() }}"),
            ),
        ),
        (
            "macro-after-the-block-that-defines-it-again",
            E0404,
            total(
                sum,
                &format!(
                    "{call} {{ macro_rules! call {{ () => {{ 3 }}; }} let _: usize = call!(); }} call!()"
                ),
            ),
        ),
        (
            "macro-that-defines-another",
            E0404,
            total(
                sum,
                "macro_rules! def { () => { macro_rules! made { () => { sum() }; } }; } def!(); made!()",
            ),
        ),
        (
            "macro-after-its-block",
            E0404,
            total(
                "macro_rules! buf { () => { vec![1].len() }; }",
                "{ macro_rules! buf { () => { 3 }; } let _: usize = buf!(); } buf!()",
            ),
        ),
        (
            "call-before-the-let-in-tokens",
            E0404,
            total(
                &format!("{id}\n{sum}"),
                "id! { let a = sum(); let sum = 1usize; let r = a + sum; } r",
            ),
        ),
        (
            "members-of-an-impl-in-tokens",
            E0404,
            total(
                &format!("{id}\n{sum}"),
                "id! { struct S; impl S { fn sum() -> usize { 3 } fn go() -> usize { sum() } } let r = S::go() + S::sum(); } r",
            ),
        ),
    ];
    let cases: Vec<(&str, Option<&str>, &str)> = cases
        .iter()
        .map(|(name, refused, src)| (*name, *refused, src.as_str()))
        .collect();
    assert_all(&cases);
}

#[test]
fn an_allocation_in_a_macro_of_a_body_is_reported_once() {
    let body =
        "macro_rules! buf { () => { vec![1].len() }; } { fn f() {} f(); buf!(); } buf!() + buf!()";
    let of_module = "macro_rules! made { () => { vec![1].len() }; }";
    let through =
        "macro_rules! buf { () => { made!() }; } { fn f() {} f(); buf!(); } buf!() + buf!()";
    for (name, module, body) in [("once", "", body), ("once-through", of_module, through)] {
        let src = format!("{module}\n#[no_alloc] fn t() -> usize {{ {body} }}\nfn main() {{}}\n");
        let (_, output, codes) = check(name, &src);
        assert_eq!(codes, ["E0404"], "{name}: {output}");
    }
}

#[test]
fn no_alloc_on_a_mod_holds_for_each_function() {
    let src = r#"
#[no_alloc]
mod hot {
    pub fn direct() -> usize { vec![1].len() }
    pub fn within() -> usize { fn sum() -> usize { vec![1].len() } sum() }
    pub fn clean() -> usize { fn sum() -> usize { 1 } sum() }
}
fn main() {}
"#;
    let (ok, output, codes) = check("mod", src);
    assert!(!ok, "{output}");
    assert_eq!(codes, ["E0404", "E0404"], "{output}");
}

/// The same `impl` in a module and in a body gives the same diagnostics.
#[test]
fn the_code_of_an_impl_in_a_body_is_checked_as_in_a_module() {
    struct Rule {
        name: &'static str,
        /// Around the `mod` with the `impl`, for `#[seal_fields(..)]`.
        outside: &'static str,
        attr: &'static str,
        inside: &'static str,
        /// `WITH` is the `with` clause, which only a function of a module has.
        member: &'static str,
        code: &'static str,
    }
    let rules = [
        Rule {
            name: "no-swallow",
            outside: "",
            attr: "#[no_swallow]",
            inside: "",
            member: "fn a(r: Result<i32, String>) -> i32 WITH { r.unwrap_or(0) }",
            code: "E0408",
        },
        Rule {
            name: "no-wildcard-match",
            outside: "",
            attr: "#[no_wildcard_match]",
            inside: "pub enum E { A, B }",
            member: "fn a(e: &E, n: u8) -> u8 WITH { match e { _ if n > 1 => 1, _ => 0 } }",
            code: "E0410",
        },
        Rule {
            name: "seal-fields",
            outside: "mod ast { pub struct Attr { pub text: String } }
#[seal_fields(Attr::text)]
mod classifier { use super::ast::Attr; pub fn len(a: &Attr) -> usize { a.text.len() } }",
            attr: "",
            inside: "use super::ast::Attr;",
            member: "fn a(a: &Attr) -> usize WITH { a.text.len() }",
            code: "E0412",
        },
        Rule {
            name: "effects",
            outside: "",
            attr: "",
            inside: "use std::fs::File; use std::io::Write;",
            member: "fn a(files: &mut Vec<File>) -> bool WITH { files[0].write_all(b\"x\").is_ok() }",
            code: "E0101",
        },
    ];
    for rule in rules {
        let Rule {
            name,
            outside,
            attr,
            inside,
            member,
            code,
        } = rule;
        let program = |items: String| {
            format!("{outside}\n{attr}\nmod low {{\n{inside}\n{items}\n}}\nfn main() {{}}\n")
        };
        let members = member.replace("WITH", "with {}");
        let in_module = program(format!("pub struct S;\nimpl S {{ {members} }}"));
        let members = member.replace("WITH", "");
        let in_body = program(format!(
            "pub fn f() with {{}} {{ struct S; impl S {{ {members} }} }}"
        ));
        for (place, src) in [("module", in_module), ("body", in_body)] {
            let (ok, output, codes) = check(&format!("{name}-{place}"), &src);
            assert!(!ok, "{name} in a {place}: {output}");
            assert_eq!(codes, [code], "{name} in a {place}: {output}");
        }
    }
}
