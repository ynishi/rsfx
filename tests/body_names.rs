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
        // The two types have one name, at one position of the contract and of the body.
        (
            "type-in-a-contract-and-in-the-body",
            E0404,
            "trait Mk { fn mk(&self) -> usize { vec![1].len() } }
#[no_alloc] fn t(n: usize) -> usize requires ({ struct S; impl Mk for S {} S.mk() }) <= n
{ ({ struct S; impl S { fn mk(&self) -> usize { 3 } } S.mk() }) + n }",
        ),
        (
            "type-in-the-body-as-in-a-contract",
            None,
            "#[no_alloc] fn t(n: usize) -> usize requires ({ struct S; impl S { fn mk(&self) -> usize { 3 } } S.mk() }) <= n
{ ({ struct S; impl S { fn mk(&self) -> usize { 3 } } S.mk() }) + n }",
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

/// The variables of two calls of one macro are different ones, and the rules of a macro of the body
/// see those where it is defined.
#[test]
fn no_alloc_tells_the_variables_of_the_calls_of_a_macro_apart() {
    let boxes = "fn boxes() -> usize { vec![1].len() }";
    let two = "macro_rules! two { (def) => { let boxes = || 1usize; }; (get) => { boxes() }; }";
    let sibling = format!("{boxes}\n{two}\n#[no_alloc] fn t() -> usize {{ two!(def); two!(get) }}");
    let outer = format!(
        "{boxes}\n#[no_alloc] fn t() -> usize {{ let boxes = || 1usize; macro_rules! g {{ () => {{ boxes() }}; }} let boxes = 2usize; let _ = boxes; g!() }}"
    );
    assert_all(&[
        ("variables-of-two-calls", E0404, &sibling),
        ("variable-where-the-macro-is-defined", None, &outer),
    ]);
}

/// As in rustc, `Self` in the rules of a macro is the type of the `impl` with the call.
#[test]
fn no_alloc_resolves_self_in_a_macro_as_at_its_call() {
    let program = |of_type: &str, of_module: &str| {
        format!(
            "macro_rules! begin {{ () => {{ Self::start() }}; }}
fn start() -> usize {{ {of_module} }}
struct Watch;
impl Watch {{
    fn start() -> usize {{ {of_type} }}
    #[no_alloc] fn through_a_macro() -> usize {{ begin!() }}
}}"
        )
    };
    let allocates = "vec![1].len()";
    assert_all(&[
        ("self-in-a-macro", E0404, &program(allocates, "1")),
        ("self-in-a-macro-not", None, &program("1", allocates)),
    ]);
}

#[test]
fn no_alloc_knows_the_type_of_the_value_of_a_macro() {
    let label = |text: &str| {
        format!(
            "#[derive(Clone)] struct Label {{ text: Option<{text}> }}
macro_rules! label {{ () => {{ Label {{ text: None }} }}; }}
#[no_alloc] fn of_a_macro() {{ let label = label!(); let _copy = label.clone(); }}"
        )
    };
    assert_all(&[
        ("value-of-a-macro", E0404, &label("Box<u8>")),
        ("value-of-a-macro-not", None, &label("u8")),
    ]);
}

/// The line is that of the code in an argument, and else that of the call, whose macro is named.
#[test]
fn an_allocation_names_the_macro_with_the_code_in_its_rules() {
    let src = "fn sum() -> usize { vec![1].len() }
macro_rules! buf { () => { vec![1].len() }; }
macro_rules! through { () => { buf!() }; }
macro_rules! call { () => { sum() }; }
macro_rules! twice { ($e:expr) => { $e + $e }; }
macro_rules! odd { (a) => { sum() }; }
#[no_alloc]
fn t() -> usize {
    buf!() // HIT buf
        + through!() // HIT through
        + call!() // HIT call
        + twice!(
            sum() // HIT
        )
        + twice!(buf!()) // HIT buf
        + odd!(b) // HIT odd
}
fn main() {}
";
    let (_, output, codes) = check("named-macros", src);
    let found = output.lines().filter_map(|line| {
        let (at, message) = line.split_once("main.rsfx:")?.1.split_once(": ")?;
        let by = message.split_once(" (in the expansion of `");
        let by = by.map_or("", |(_, by)| by.trim_end_matches("!`)"));
        Some((at.parse::<usize>().ok()?, by))
    });
    let mut found: Vec<(usize, &str)> = found.collect();
    found.sort_unstable();
    let marked = src.lines().enumerate().filter_map(|(at, line)| {
        let (_, by) = line.split_once("// HIT")?;
        Some((at + 1, by.trim()))
    });
    assert_eq!(found, marked.collect::<Vec<_>>(), "{output}");
    assert!(codes.iter().all(|code| code == "E0404"), "{output}");
}

/// In the text with the code of the other calls, the macro has another position than in the body as
/// written: what its rules name is still what it is where the macro is defined.
#[test]
fn no_alloc_reads_the_rules_of_a_macro_of_the_body_that_a_generated_call_does_not_match() {
    let program = |before: &str| {
        format!(
            "fn sum() -> usize {{ vec![1].len() }}
macro_rules! long {{ () => {{ let a_long_name = 1usize; let _ = a_long_name; }}; }}
#[no_alloc] fn t() -> usize {{ long!(); {before} macro_rules! own {{ (a) => {{ sum() }}; }} macro_rules! top {{ () => {{ own!(b) }}; }} top!() }}"
        )
    };
    let (_, output, codes) = check("rules-of-a-moved-macro", &program(""));
    assert_eq!(codes, ["E0404"], "{output}");
    // It is a variable there. `rustc` rejects the call.
    let (_, output, _) = check(
        "rules-of-a-moved-macro-variable",
        &program("let sum = || 1usize;"),
    );
    assert!(!output.contains("E0404"), "{output}");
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

/// The type of a value is known from the expression that makes it, so its methods are not mistaken
/// for those of another type with the same names.
#[test]
fn a_value_of_a_type_of_the_body_has_the_methods_of_that_type() {
    let e0408 = Some("E0408");
    let tick = "mod m { pub struct M; impl M { pub fn tick(&self) -> usize { vec![1].len() } } }";
    let hot = |body: &str| format!("{tick}\n#[no_alloc] fn hot() -> usize {{ {body} }}");
    let own = "fn tick(&self) -> usize { 1 }";
    let works = "fn tick(&self) -> usize { vec![1].len() }";
    let make = "trait Mk { fn mk(&self) { let _ = vec![1]; } }
macro_rules! one { () => {{ struct Label; impl Label { fn mk(&self) {} } fn f(l: &Label) { l.mk(); } f(&Label); }}; }
macro_rules! two { () => {{ struct Label; impl Mk for Label {} fn f(l: &Label) { l.mk(); } f(&Label); }}; }";
    let cases = [
        (
            "made-unit",
            None,
            hot(&format!("struct S; impl S {{ {own} }} let s = S; s.tick()")),
        ),
        (
            "made-unit-works",
            E0404,
            hot(&format!(
                "struct S; impl S {{ {works} }} let s = S; s.tick()"
            )),
        ),
        (
            "made-struct",
            None,
            hot(&format!(
                "struct S {{ n: u8 }} impl S {{ {own} }} let s = S {{ n: 1 }}; s.tick()"
            )),
        ),
        (
            "made-tuple",
            None,
            hot(&format!(
                "struct S(u8); impl S {{ {own} }} let s = S(1); s.tick()"
            )),
        ),
        (
            "made-by-a-constructor-as-value",
            None,
            hot(&format!(
                "struct S(u8); impl S {{ {own} }} Some(1).map(S).map_or(0, |s| s.tick())"
            )),
        ),
        (
            "made-variants",
            None,
            hot(&format!(
                "enum E {{ A, B(u8), C {{ n: u8 }} }} impl E {{ {own} }} use E::*; let (a, b, c, d) = (E::A, E::B(1), E::C {{ n: 1 }}, A); a.tick() + b.tick() + c.tick() + d.tick()"
            )),
        ),
        (
            "made-self",
            None,
            hot(&format!(
                "enum E {{ A, B }} impl E {{ {own} fn go() -> usize {{ let e = Self::A; e.tick() }} }} let _ = E::B; E::go()"
            )),
        ),
        (
            "made-in-a-mod-and-by-an-alias",
            None,
            hot(&format!(
                "mod c {{ pub struct S {{ pub n: u8 }} impl S {{ pub {own} }} }} type T = c::S; let (a, b) = (c::S {{ n: 1 }}, T {{ n: 1 }}); a.tick() + b.tick()"
            )),
        ),
        (
            "made-and-out-of-its-block",
            None,
            hot(&format!(
                "let s = {{ struct S; impl S {{ {own} }} S }}; s.tick()"
            )),
        ),
        (
            "made-effect",
            None,
            "static mut N: u32 = 0;
struct M; impl M { fn tick(&self) with { Static } { unsafe { N += 1; } } }
fn f() { struct L; impl L { fn tick(&self) {} } let l = L; l.tick(); }"
                .to_string(),
        ),
        (
            "made-ok",
            None,
            "#[no_swallow] fn f() -> usize { struct S { n: usize } impl S { fn ok(self) -> usize { self.n } } let s = S { n: 1 }; s.ok() }"
                .to_string(),
        ),
        (
            "made-result",
            e0408,
            "#[no_swallow] fn f(r: Result<u8, u8>) -> Option<u8> { struct S { r: Result<u8, u8> } let s = S { r }; s.r.ok() }"
                .to_string(),
        ),
        // The two types have one name, at one position of the code of two macros.
        (
            "made-in-two-pieces",
            E0404,
            format!("{make}\n#[no_alloc] fn hot() {{ one!(); two!(); }}"),
        ),
        (
            "made-in-one-piece",
            None,
            format!("{make}\n#[no_alloc] fn hot() {{ one!(); }}"),
        ),
    ];
    let cases: Vec<(&str, Option<&str>, &str)> = cases
        .iter()
        .map(|(name, refused, src)| (*name, *refused, src.as_str()))
        .collect();
    assert_all(&cases);
}

/// A method that a type of the body does not have is that of its `Deref` target, and no other one
/// of the name.
#[test]
fn a_method_behind_a_deref_of_a_type_of_the_body_is_that_of_the_target() {
    let (e0101, e0105) = (Some("E0101"), Some("E0105"));
    // `M::tick` has an effect, and `Calm::tick` has none.
    let src = |module: &str, body: &str| {
        format!(
            "static mut N: u32 = 0;
struct M;
impl M {{ fn tick(&self) with {{ Static }} {{ unsafe {{ N += 1; }} }} }}
struct Calm;
impl Calm {{ fn tick(&self) with {{}} {{}} }}
{module}
fn f() with {{}} {{ {body} }}"
        )
    };
    let deref_as = |of_trait: &str, ty: &str, target: &str| {
        format!(
            "struct {ty}({target}); impl {of_trait} for {ty} {{ type Target = {target}; fn deref(&self) -> &{target} {{ &self.0 }} }}"
        )
    };
    let deref = |ty: &str, target: &str| deref_as("std::ops::Deref", ty, target);
    let to_m = deref("L", "M");
    let to_calm = deref("L", "Calm");
    let own_trait = "trait Deref { type Target; fn deref(&self) -> &Self::Target; }";
    let of_use = deref_as("Deref", "L", "M");
    // Only the trait of the standard library gives `L` the methods of its target.
    let of_both = "struct L(M, Calm); impl Deref for L { type Target = M; fn deref(&self) -> &M { &self.0 } } impl std::ops::Deref for L { type Target = Calm; fn deref(&self) -> &Calm { &self.1 } }";
    let generic = "struct W<T>(T); impl<T> std::ops::Deref for W<T> { type Target = T; fn deref(&self) -> &T { &self.0 } }";
    let cases = [
        (
            "deref-made",
            e0101,
            src("", &format!("{to_m} let l = L(M); l.tick();")),
        ),
        (
            "deref-noted",
            e0101,
            src("", &format!("{to_m} let l: L = L(M); l.tick();")),
        ),
        (
            "deref-made-to-one-without-effect",
            None,
            src("", &format!("{to_calm} let l = L(Calm); l.tick();")),
        ),
        (
            "deref-noted-to-one-without-effect",
            None,
            src("", &format!("{to_calm} let l: L = L(Calm); l.tick();")),
        ),
        (
            "deref-beside-an-own-method",
            None,
            src(
                "",
                &format!("{to_m} impl L {{ fn tick(&self) {{}} }} let l = L(M); l.tick();"),
            ),
        ),
        (
            "deref-beside-an-own-function-that-is-no-method",
            e0101,
            src(
                "",
                &format!("{to_m} impl L {{ fn tick() {{}} }} L::tick(); let l = L(M); l.tick();"),
            ),
        ),
        (
            "deref-beside-a-default-method-of-the-module",
            None,
            src(
                "trait Tick { fn tick(&self) {} }",
                &format!("{to_m} impl Tick for L {{}} let l = L(M); l.tick();"),
            ),
        ),
        (
            "deref-to-another-type-of-the-body",
            None,
            src(
                "",
                &format!(
                    "struct K; impl K {{ fn tick(&self) {{}} }} {} let l = L(K); l.tick();",
                    deref("L", "K")
                ),
            ),
        ),
        (
            "deref-twice",
            e0101,
            src(
                "",
                &format!(
                    "{} {} let l = L(K(M)); l.tick();",
                    deref("K", "M"),
                    deref("L", "K")
                ),
            ),
        ),
        (
            "deref-twice-to-one-without-effect",
            None,
            src(
                "",
                &format!(
                    "{} {} let l = L(K(Calm)); l.tick();",
                    deref("K", "Calm"),
                    deref("L", "K")
                ),
            ),
        ),
        (
            "deref-by-a-use",
            e0101,
            src(
                "use std::ops::Deref;",
                &format!("{of_use} let l = L(M); l.tick();"),
            ),
        ),
        (
            "deref-by-a-use-of-the-body",
            e0101,
            src(
                "",
                &format!(
                    "use std::ops::Deref as D; {} let l = L(M); l.tick();",
                    deref_as("D", "L", "M")
                ),
            ),
        ),
        (
            "deref-of-an-own-trait-of-the-body",
            None,
            src(
                "",
                &format!("{own_trait} {of_both} let l = L(M, Calm); l.tick();"),
            ),
        ),
        (
            "deref-of-an-own-trait-of-the-module",
            None,
            src(
                own_trait,
                &format!("{of_both} let l = L(M, Calm); l.tick();"),
            ),
        ),
        (
            "deref-to-a-type-argument",
            e0101,
            src("", &format!("{generic} let w: W<M> = W(M); w.tick();")),
        ),
        (
            "deref-to-a-type-argument-without-effect",
            None,
            src(
                "",
                &format!("{generic} let w: W<Calm> = W(Calm); w.tick();"),
            ),
        ),
        // It is not known which type has the method, so it may be any of the name.
        (
            "deref-in-the-module-behind-one-in-the-body",
            e0105,
            src(
                &deref("K", "M"),
                &format!("{} let l: L = L(K(M)); l.tick();", deref("L", "K")),
            ),
        ),
        (
            "deref-to-a-type-argument-that-is-not-known",
            e0105,
            src("", &format!("{generic} let w = W(M); w.tick();")),
        ),
        (
            "alias-of-a-reference",
            e0105,
            src("", "type R<'a> = &'a M; let r: R = &M; r.tick();"),
        ),
        (
            "deref-in-the-code-of-a-macro",
            e0101,
            src(
                "macro_rules! id { ($($t:tt)*) => { $($t)* }; }",
                &format!("{to_m} let l = L(M); id! {{ l.tick(); }}"),
            ),
        ),
        (
            "deref-in-the-code-of-a-macro-to-one-without-effect",
            None,
            src(
                "macro_rules! id { ($($t:tt)*) => { $($t)* }; }",
                &format!("{to_calm} let l = L(Calm); id! {{ l.tick(); }}"),
            ),
        ),
    ];
    let cases: Vec<(&str, Option<&str>, &str)> = cases
        .iter()
        .map(|(name, refused, src)| (*name, *refused, src.as_str()))
        .collect();
    assert_all(&cases);
}

/// The declaration of a type whose clone allocates.
const LABEL: &str = "#[derive(Clone)] struct Label { text: Option<Box<u8>> }";

/// Declarations, and code of a `#[no_alloc]` function that clones a value of one of the types.
struct Cloned {
    name: &'static str,
    is_accepted: bool,
    items: &'static str,
    code: &'static str,
}

const CLONED: &[Cloned] = &[
    Cloned {
        name: "made",
        is_accepted: false,
        items: LABEL,
        code: "let l = Label { text: None }; let _o = l.clone();",
    },
    Cloned {
        name: "by-path",
        is_accepted: false,
        items: LABEL,
        code: "let l = Label { text: None }; let _o = Label::clone(&l);",
    },
    Cloned {
        name: "as-value",
        is_accepted: false,
        items: LABEL,
        code: "fn f(l: Option<&Label>) { let _o = l.map(Label::clone); } f(None);",
    },
    Cloned {
        name: "without-heap",
        is_accepted: true,
        items: "#[derive(Clone)] struct Label { text: u8 }",
        code: "let l = Label { text: 1 }; let _o = l.clone(); let _p = Label::clone(&l);",
    },
    Cloned {
        name: "noted",
        is_accepted: false,
        items: LABEL,
        code: "let l: Label = Label { text: None }; let _o = l.clone();",
    },
    Cloned {
        name: "parameter",
        is_accepted: false,
        items: LABEL,
        code: "fn f(l: &Label) { let _o = l.clone(); } f(&Label { text: None });",
    },
    Cloned {
        name: "returned",
        is_accepted: false,
        items: LABEL,
        code: "fn mk() -> Label { Label { text: None } } let _o = mk().clone();",
    },
    Cloned {
        name: "tuple",
        is_accepted: false,
        items: "#[derive(Clone)] struct L(Option<Box<u8>>);",
        code: "let l = L(None); let _o = l.clone();",
    },
    Cloned {
        name: "unit",
        is_accepted: true,
        items: "#[derive(Clone)] struct L;",
        code: "let l = L; let _o = l.clone();",
    },
    Cloned {
        name: "enum-named",
        is_accepted: false,
        items: "#[derive(Clone)] enum E { A(u8), B { v: Option<Box<u8>> } }",
        code: "let e = E::B { v: None }; let _o = e.clone(); let _ = E::A(1);",
    },
    Cloned {
        name: "enum-tuple",
        is_accepted: false,
        items: "#[derive(Clone)] enum E { A(u8), B(Option<Box<u8>>) }",
        code: "let e = E::A(1); let _o = e.clone(); let _ = E::B(None);",
    },
    Cloned {
        name: "enum-unit",
        is_accepted: false,
        items: "#[derive(Clone)] enum E { A, B(Option<Box<u8>>) }",
        code: "let e = E::A; let _o = e.clone(); let _ = E::B(None);",
    },
    Cloned {
        name: "enum-by-glob",
        is_accepted: false,
        items: "#[derive(Clone)] enum E { A, B(Option<Box<u8>>) } use E::*;",
        code: "let e = A; let _o = e.clone(); let _ = B(None);",
    },
    Cloned {
        name: "enum-without-heap",
        is_accepted: true,
        items: "#[derive(Clone)] enum E { A, B(u8) }",
        code: "let e = E::A; let _o = e.clone(); let _ = E::B(1);",
    },
    Cloned {
        name: "generic",
        is_accepted: false,
        items: "#[derive(Clone)] struct W<T> { v: T }",
        code: "fn f(w: &W<String>) { let _o = w.clone(); } let _ = f;",
    },
    Cloned {
        name: "generic-without-heap",
        is_accepted: true,
        items: "#[derive(Clone)] struct W<T> { v: T }",
        code: "fn f(w: &W<u8>) { let _o = w.clone(); } let _ = f;",
    },
    Cloned {
        name: "generic-of-another",
        is_accepted: false,
        items: "#[derive(Clone)] struct W<T> { v: T } #[derive(Clone)] struct L(String);",
        code: "fn f(w: &W<L>) { let _o = w.clone(); } let _ = f;",
    },
    // The type arguments decide what the fields are.
    Cloned {
        name: "generic-twice",
        is_accepted: false,
        items: "#[derive(Clone)] struct W<T> { v: T }",
        code: "fn f(p: &(W<u8>, W<String>)) { let _o = p.clone(); } let _ = f;",
    },
    Cloned {
        name: "generic-twice-without-heap",
        is_accepted: true,
        items: "#[derive(Clone)] struct W<T> { v: T }",
        code: "fn f(p: &(W<u8>, W<u16>, W<u8>)) { let _o = p.clone(); } let _ = f;",
    },
    Cloned {
        name: "nested",
        is_accepted: false,
        items: "#[derive(Clone)] struct L { v: Vec<u8> } #[derive(Clone)] struct Outer { l: L }",
        code: "fn f(o: &Outer) { let _o = o.clone(); } let _ = f;",
    },
    Cloned {
        name: "second-of-two",
        is_accepted: false,
        items: "#[derive(Clone)] struct A { n: u8 } #[derive(Clone)] struct B { s: String }",
        code: "fn f(p: &(A, B)) { let _o = p.clone(); } let _ = f;",
    },
    Cloned {
        name: "recursive",
        is_accepted: false,
        items: "#[derive(Clone)] struct N { next: Option<Box<N>> }",
        code: "let n = N { next: None }; let _o = n.clone();",
    },
    Cloned {
        name: "in-an-option",
        is_accepted: false,
        items: LABEL,
        code: "let o = Some(Label { text: None }); let _o = o.clone();",
    },
    Cloned {
        name: "in-an-array",
        is_accepted: false,
        items: LABEL,
        code: "let o = [Label { text: None }]; let _o = o.clone();",
    },
    Cloned {
        name: "option-cloned",
        is_accepted: false,
        items: LABEL,
        code: "let l = Label { text: None }; let o = Some(&l); let _o = o.cloned();",
    },
    Cloned {
        name: "shared",
        is_accepted: true,
        items: "#[derive(Clone)] struct L { s: std::rc::Rc<String> }",
        code: "fn f(l: &L) { let _o = l.clone(); } let _ = f;",
    },
    Cloned {
        name: "reference-in-it",
        is_accepted: true,
        items: "#[derive(Clone)] struct L<'a> { s: &'a String }",
        code: "fn f(l: &L<'_>) { let _o = l.clone(); } let _ = f;",
    },
    Cloned {
        name: "in-a-mod",
        is_accepted: false,
        items: "mod m { use std::string::String as S; #[derive(Clone)] pub struct L { pub s: S } }",
        code: "fn f(l: &m::L) { let _o = l.clone(); } let _ = f;",
    },
    Cloned {
        name: "by-an-alias",
        is_accepted: false,
        items: "#[derive(Clone)] struct Label { text: Option<Box<u8>> } type A = Label;",
        code: "let l = A { text: None }; let _o = l.clone();",
    },
    Cloned {
        name: "self-made",
        is_accepted: false,
        items: LABEL,
        code: "impl Label { fn f() { let l = Self { text: None }; let _o = l.clone(); } } Label::f();",
    },
    Cloned {
        name: "self-variant",
        is_accepted: false,
        items: "#[derive(Clone)] enum E { A, B(Option<Box<u8>>) }",
        code: "impl E { fn f() { let e = Self::A; let _o = e.clone(); let _ = Self::B(None); } } E::f();",
    },
    Cloned {
        name: "self-in-a-signature",
        is_accepted: false,
        items: LABEL,
        code: "impl Label { fn f(l: &Self) { let _o = l.clone(); } } Label::f(&Label { text: None });",
    },
    Cloned {
        name: "self-by-path",
        is_accepted: false,
        items: LABEL,
        code: "impl Label { fn f(&self) { let _o = Self::clone(self); } } Label { text: None }.f();",
    },
    Cloned {
        name: "derived-by-path",
        is_accepted: false,
        items: "#[derive(std::clone::Clone)] struct L { s: String }",
        code: "fn f(l: &L) { let _o = l.clone(); } let _ = f;",
    },
    Cloned {
        name: "derived-by-a-use",
        is_accepted: false,
        items: "use std::clone::Clone as C; #[derive(C)] struct L { s: String }",
        code: "fn f(l: &L) { let _o = l.clone(); } let _ = f;",
    },
    Cloned {
        name: "derived-under-a-cfg-attr",
        is_accepted: false,
        items: "#[cfg_attr(all(), derive(Clone))] struct L { s: String }",
        code: "fn f(l: &L) { let _o = l.clone(); } let _ = f;",
    },
    // `L` is not `Clone`, so this copies the reference.
    Cloned {
        name: "reference-to-one-without-clone",
        is_accepted: true,
        items: "#[derive(Debug)] struct L { s: String }",
        code: "fn f(l: &L) { let _o = l.clone(); } let _ = f;",
    },
    // A constructor that is not called is a function.
    Cloned {
        name: "constructor",
        is_accepted: true,
        items: "#[derive(Clone)] struct L(String);",
        code: "let mk = L; let _o = mk.clone();",
    },
    Cloned {
        name: "constructor-that-is-called",
        is_accepted: false,
        items: "#[derive(Clone)] struct L(String);",
        code: "fn f(s: Option<String>) { let l = s.map(L); let _o = l.clone(); } let _ = f;",
    },
    // An alias gives type arguments of its own.
    Cloned {
        name: "by-an-alias-with-arguments",
        is_accepted: false,
        items: "#[derive(Clone)] struct W<T>(T); type S = W<String>;",
        code: "fn f(w: &S) { let _o = w.clone(); } let _ = f;",
    },
    Cloned {
        name: "by-an-alias-with-arguments-without-heap",
        is_accepted: true,
        items: "#[derive(Clone)] struct W<T>(T); type S = W<u8>;",
        code: "fn f(w: &S) { let _o = w.clone(); } let _ = f;",
    },
    // A type parameter is no type of its name, with a bound or without one.
    Cloned {
        name: "parameter-named-as-a-type",
        is_accepted: true,
        items: "#[derive(Clone)] struct T(String); #[derive(Clone)] struct W<V>(V);",
        code: "fn f<T>(w: &W<T>, t: &T) { let _o = w.clone(); let _p = t.clone(); } let _ = f::<u8>;",
    },
    Cloned {
        name: "type-named-as-a-parameter",
        is_accepted: false,
        items: "#[derive(Clone)] struct T(String); #[derive(Clone)] struct W<V>(V);",
        code: "fn f(w: &W<T>) { let _o = w.clone(); } let _ = f;",
    },
    Cloned {
        name: "parameter-of-an-impl-named-as-a-type",
        is_accepted: true,
        items: "#[derive(Clone)] struct T(String); #[derive(Clone)] struct W<V>(V); trait Go { fn go(&self); }",
        code: "impl<T> Go for W<T> { fn go(&self) { let _o = self.clone(); } }",
    },
    Cloned {
        name: "type-of-an-impl-named-as-a-parameter",
        is_accepted: false,
        items: "#[derive(Clone)] struct T(String); #[derive(Clone)] struct W<V>(V); trait Go { fn go(&self); }",
        code: "impl Go for W<T> { fn go(&self) { let _o = self.clone(); } }",
    },
    // The annotation names another type than the value has: `L<u8>`, by a coercion of `&W<String>`.
    Cloned {
        name: "noted-as-the-deref-target",
        is_accepted: true,
        items: "#[derive(Clone)] struct L<T = u8>(T); struct W<T>(L, T); impl<T> std::ops::Deref for W<T> { type Target = L; fn deref(&self) -> &L { &self.0 } }",
        code: "fn f(w: &W<String>) { let l: &L = w; let _o = l.clone(); } let _ = f;",
    },
    Cloned {
        name: "noted-as-the-deref-target-with-heap",
        is_accepted: false,
        items: "#[derive(Clone)] struct L<T = u8>(T, String); struct W<T>(L, T); impl<T> std::ops::Deref for W<T> { type Target = L; fn deref(&self) -> &L { &self.0 } }",
        code: "fn f(w: &W<String>) { let l: &L = w; let _o = l.clone(); } let _ = f;",
    },
];

/// Where a type is declared changes neither whether its clone allocates nor what the message says.
#[test]
fn a_clone_allocates_alike_for_a_type_of_a_body_and_of_a_module() {
    let mut problems = Vec::new();
    for case in CLONED {
        let Cloned {
            name, items, code, ..
        } = case;
        let hot = |body: &str| format!("#[no_alloc]\nfn hot() {{ {body} }}\nfn main() {{}}\n");
        let in_module = format!("{items}\n{}", hot(code));
        let in_body = hot(&format!("{items} {code}"));
        let expected: &[&str] = if case.is_accepted { &[] } else { &["E0404"] };
        let mut messages = Vec::new();
        for (place, src) in [("module", in_module), ("body", in_body)] {
            let (ok, output, codes) = check(&format!("clone-{name}-{place}"), &src);
            if ok != case.is_accepted || codes != expected {
                problems.push(format!(
                    "{name} in a {place}: {expected:?}\n{src}\n{output}"
                ));
            }
            let errors = output.lines().filter(|line| line.starts_with("error["));
            // After the place.
            let texts = errors.filter_map(|line| line.split_once(": "));
            let texts: Vec<String> = texts.map(|(_, text)| text.to_string()).collect();
            messages.push(texts);
        }
        if messages[0] != messages[1] {
            problems.push(format!("{name}: {messages:#?}"));
        }
    }
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}

#[test]
fn the_message_of_a_clone_names_the_field_that_allocates() {
    let cases = [
        (
            "field",
            format!("{LABEL} let l = Label {{ text: None }}; let _o = l.clone();"),
            "`.clone()` of `Label.text: Box<u8>`",
        ),
        (
            "variant",
            "#[derive(Clone)] enum E { A, B(Option<Box<u8>>) } let e = E::A; let _o = e.clone(); let _ = E::B(None);"
                .to_string(),
            "`.clone()` of `E::B.0: Box<u8>`",
        ),
        (
            "type-of-the-body",
            "#[derive(Clone)] struct L; #[derive(Clone)] struct Outer { all: Vec<L> } fn f(o: &Outer) { let _o = o.clone(); } let _ = f;"
                .to_string(),
            "`.clone()` of `Outer.all: Vec<L>`",
        ),
    ];
    for (name, body, expected) in cases {
        let src = format!("#[no_alloc] fn hot() {{ {body} }}\nfn main() {{}}\n");
        let (_, output, codes) = check(&format!("clone-message-{name}"), &src);
        assert_eq!(codes, ["E0404"], "{name}: {output}");
        assert!(output.contains(expected), "{name}: {output}");
    }
}

/// A clone is that of the very type of the value, with the `impl` that the body has for it.
#[test]
fn a_clone_in_a_body_is_that_of_the_type_of_the_value() {
    let plain = "#[derive(Clone)] struct Label { text: u8 }";
    let heap = "#[derive(Clone)] struct Label { text: String }";
    let hot = |module: &str, body: &str| format!("{module}\n#[no_alloc] fn hot() {{ {body} }}");
    let row = "struct Row { s: Option<Box<u8>> }";
    let of_row = "impl Clone for Row { fn clone(&self) -> Self { Row { s: None } } }";
    let cloning = "macro_rules! one { () => {{ #[derive(Clone)] struct L(u8); fn f(l: &L) { let _o = l.clone(); } let _ = f; }}; }";
    let holding = "macro_rules! two { () => {{ #[derive(Clone)] struct L(String); fn f(_: &L) {} let _ = f; }}; }";
    let both = "macro_rules! two { () => {{ #[derive(Clone)] struct L(String); fn f(l: &L) { let _o = l.clone(); } let _ = f; }}; }";
    let mk = "macro_rules! mk { ($t:ty, $e:expr) => {{ #[derive(Clone)] struct Label { text: $t } let l = Label { text: $e }; let _o = l.clone(); }}; }";
    let cases = [
        (
            "clone-beside-one-of-the-module",
            None,
            hot(
                heap,
                &format!("{plain} let l = Label {{ text: 1 }}; let _o = l.clone();"),
            ),
        ),
        (
            "clone-beside-one-of-the-module-without-heap",
            E0404,
            hot(
                plain,
                &format!("{LABEL} let l = Label {{ text: None }}; let _o = l.clone();"),
            ),
        ),
        (
            "clone-beside-one-of-another-block",
            None,
            hot(
                "",
                &format!(
                    "{{ {LABEL} let _ = Label {{ text: None }}; }} {{ {plain} let l = Label {{ text: 1 }}; let _o = l.clone(); }}"
                ),
            ),
        ),
        (
            "clone-beside-one-of-another-block-without-heap",
            E0404,
            hot(
                "",
                &format!(
                    "{{ {LABEL} let l = Label {{ text: None }}; let _o = l.clone(); }} {{ {plain} let _ = Label {{ text: 1 }}; }}"
                ),
            ),
        ),
        (
            "clone-out-of-its-block",
            E0404,
            hot(
                "",
                &format!("let l = {{ {LABEL} Label {{ text: None }} }}; let _o = l.clone();"),
            ),
        ),
        (
            "clone-with-a-type-named-as-one-of-std",
            None,
            hot(
                "",
                "#[derive(Clone)] struct String(u8); #[derive(Clone)] struct L { s: String } let l = L { s: String(1) }; let _o = l.clone();",
            ),
        ),
        (
            "clone-with-a-field-of-the-module",
            E0404,
            hot(
                heap,
                "#[derive(Clone)] struct Outer { l: Label } fn f(o: &Outer) { let _o = o.clone(); } let _ = f;",
            ),
        ),
        (
            "clone-in-a-type-of-the-module",
            E0404,
            hot(
                "#[derive(Clone)] struct W<T> { v: T }",
                &format!("{LABEL} fn f(w: &W<Label>) {{ let _o = w.clone(); }} let _ = f;"),
            ),
        ),
        (
            "clone-of-itself-in-a-field",
            E0404,
            hot(
                "",
                "#[derive(Clone)] struct N { next: Option<Box<Self>> } let n = N { next: None }; let _o = n.clone();",
            ),
        ),
        // A type parameter is no type of its name.
        (
            "clone-with-a-parameter-named-as-a-type",
            None,
            hot(
                "#[derive(Clone)] struct T { v: String }",
                "#[derive(Clone)] struct W<T> { v: T } impl<T: Clone> W<T> { fn f(&self) { let _o = Self::clone(self); } } fn f(w: &W<u8>) { let _o = w.clone(); } let _ = f;",
            ),
        ),
        (
            "clone-with-an-associated-type-named-as-a-type",
            None,
            hot(
                "#[derive(Clone)] struct Item { v: String }",
                "#[derive(Clone)] struct W<T: Iterator> { v: Option<T::Item> } fn f(w: &W<std::ops::Range<u8>>) { let _o = w.clone(); } let _ = f;",
            ),
        ),
        // It is not known which type of the body it is.
        (
            "clone-by-an-alias-of-a-reference",
            None,
            hot(
                "",
                &format!(
                    "{LABEL} type R<'a> = &'a Label; fn f(l: R<'_>) {{ let _o = l.clone(); }} let _ = f;"
                ),
            ),
        ),
        (
            "clone-written",
            None,
            hot(
                "",
                &format!(
                    "{row} {of_row} let l = Row {{ s: None }}; let _o = l.clone(); let _p = Row::clone(&l);"
                ),
            ),
        ),
        (
            "clone-written-in-a-field",
            None,
            hot(
                "",
                &format!(
                    "{row} {of_row} #[derive(Clone)] struct O {{ l: Row }} let o = O {{ l: Row {{ s: None }} }}; let _o = o.clone();"
                ),
            ),
        ),
        (
            "clone-written-that-allocates",
            E0404,
            hot(
                "",
                "struct L { s: u8 } impl Clone for L { fn clone(&self) -> Self { let _ = vec![1]; L { s: 1 } } } let l = L { s: 1 }; let _o = l.clone();",
            ),
        ),
        (
            "clone-written-for-a-type-of-the-module",
            None,
            hot(
                row,
                &format!("{of_row} let l = Row {{ s: None }}; let _o = l.clone();"),
            ),
        ),
        (
            "clone-written-for-a-type-of-the-module-by-path",
            None,
            hot(
                row,
                &format!("{of_row} let l = Row {{ s: None }}; let _o = Row::clone(&l);"),
            ),
        ),
        (
            "clone-written-in-the-module",
            E0404,
            hot(
                "struct Row(u8); impl Clone for Row { fn clone(&self) -> Self { let _ = vec![1]; Row(1) } }",
                "#[derive(Clone)] struct O { l: Row } fn f(o: &O) { let _o = o.clone(); } let _ = f;",
            ),
        ),
        // The two types have one name, at one position of the code of two macros.
        (
            "clone-in-two-pieces",
            None,
            hot(&format!("{cloning}\n{holding}"), "two!(); one!();"),
        ),
        (
            "clone-in-two-pieces-that-allocates",
            E0404,
            hot(&format!("{cloning}\n{both}"), "one!(); two!();"),
        ),
        (
            "clone-in-one-macro-with-two-types",
            None,
            hot(mk, "mk!(u8, 1); mk!(u16, 1);"),
        ),
        (
            "clone-in-one-macro-with-two-types-that-allocates",
            E0404,
            hot(mk, "mk!(u8, 1); mk!(Option<Box<u8>>, None);"),
        ),
        (
            "clone-in-the-arguments-of-a-macro",
            E0404,
            hot(
                "macro_rules! id { ($e:expr) => { $e }; }",
                &format!("{LABEL} let l = Label {{ text: None }}; id!(l.clone());"),
            ),
        ),
    ];
    let cases: Vec<(&str, Option<&str>, &str)> = cases
        .iter()
        .map(|(name, refused, src)| (*name, *refused, src.as_str()))
        .collect();
    assert_all(&cases);
}

/// A type of a module that does not derive `Clone` may still have it, or lead to that of another
/// type.
#[test]
fn a_clone_through_a_type_of_a_module_that_derives_none_is_found() {
    let written = |of: &str| {
        format!("impl Clone for {of} {{ fn clone(&self) -> Self {{ L(self.0.to_vec()) }} }}")
    };
    let (of_alias, of_type) = (written("R"), written("L"));
    let by_reference = "fn hot(l: &L) { let _o = l.clone(); }";
    let deref = "impl std::ops::Deref for L { type Target = Vec<u8>; fn deref(&self) -> &Vec<u8> { &self.0 } }";
    let cases = [
        (
            "clone-by-an-alias-of-the-module",
            E0404,
            format!("struct L(Vec<u8>); type R = L; {of_alias}\n#[no_alloc] {by_reference}"),
        ),
        (
            "clone-in-a-constant",
            E0404,
            format!(
                "struct L(Vec<u8>); const _: () = {{ {of_type} }};\n#[no_alloc] {by_reference}"
            ),
        ),
        (
            "clone-by-a-renamed-type-in-a-constant",
            E0404,
            format!(
                "struct L(Vec<u8>); const _: () = {{ use L as R; {of_alias} }};\n#[no_alloc] {by_reference}"
            ),
        ),
        (
            "clone-by-two-names-in-a-body",
            E0404,
            format!(
                "struct L(Vec<u8>); fn g() {{ use L as Q; type R = Q; {of_alias} }}\n#[no_alloc] {by_reference}"
            ),
        ),
        (
            "clone-by-a-renamed-trait-in-a-body",
            E0404,
            format!(
                "struct L(Vec<u8>); fn g() {{ use std::clone::Clone as C; {} }}\n#[no_alloc] {by_reference}",
                of_type.replace("impl Clone", "impl C")
            ),
        ),
        (
            "clone-in-a-macro-that-a-body-calls",
            E0404,
            format!(
                "struct L(Vec<u8>); macro_rules! imp {{ ($t:ident) => {{ {} }}; }} fn g() {{ imp!(L); }}\n#[no_alloc] {by_reference}",
                written("$t")
            ),
        ),
        (
            "clone-in-the-arguments-of-a-macro-that-a-body-calls",
            E0404,
            format!(
                "struct L(Vec<u8>); macro_rules! id {{ ($($t:tt)*) => {{ $($t)* }}; }} fn g() {{ id! {{ {of_type} }} }}\n#[no_alloc] {by_reference}"
            ),
        ),
        (
            "clone-of-another-type-by-an-alias",
            None,
            format!(
                "struct L(Vec<u8>); struct M(Vec<u8>); fn g() {{ type R = M; {} }}\n#[no_alloc] {by_reference}",
                of_alias.replace("L(", "M(")
            ),
        ),
        (
            "clone-behind-a-deref",
            E0404,
            format!(
                "struct L(Vec<u8>); {deref}\n#[no_alloc] fn hot(l: L) {{ let _o = l.clone(); }}"
            ),
        ),
        (
            "clone-of-a-reference-beside-a-deref",
            None,
            format!("struct L(Vec<u8>); {deref}\n#[no_alloc] {by_reference}"),
        ),
    ];
    let cases: Vec<(&str, Option<&str>, &str)> = cases
        .iter()
        .map(|(name, refused, src)| (*name, *refused, src.as_str()))
        .collect();
    assert_all(&cases);
}

/// `.clone()` on an owned value of a type without `Clone` is that of its `Deref` target.
#[test]
fn a_clone_behind_a_deref_is_found_alike_in_a_body_and_in_a_module() {
    let deref = |name: &str, to: &str| {
        format!(
            "struct {name}({to}); impl std::ops::Deref for {name} {{ type Target = {to}; fn deref(&self) -> &{to} {{ &self.0 }} }}"
        )
    };
    let to_heap = deref("L", "Vec<u8>");
    let cases = [
        ("owned", E0404, to_heap.clone(), "l: L"),
        ("reference", None, to_heap.clone(), "l: &L"),
        (
            "twice",
            E0404,
            format!("{to_heap} {}", deref("N", "L")),
            "l: N",
        ),
        ("no-heap", None, deref("L", "std::rc::Rc<u8>"), "l: L"),
    ];
    let mut problems = Vec::new();
    for (name, refused, items, param) in cases {
        let code = format!("fn hot({param}) {{ let _o = l.clone(); }}");
        let in_module = format!("{items}\n#[no_alloc] {code}\nfn main() {{}}\n");
        let in_body = format!("#[no_alloc] fn outer() {{ {items} {code} }}\nfn main() {{}}\n");
        for (place, src) in [("module", in_module), ("body", in_body)] {
            problems.extend(problem(
                &format!("deref-clone-{name}-{place}"),
                &src,
                refused,
            ));
        }
    }
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}

/// What a body and its contract declare are apart, also at one position of the two texts.
#[test]
fn a_clone_in_a_contract_is_not_that_of_a_type_of_the_body() {
    let mut problems = Vec::new();
    for at in 0..8 {
        let pad = " ".repeat(at);
        for (name, of_contract, refused) in [("plain", "u8", None), ("heap", "Vec<u8>", E0404)] {
            let src = format!(
                "#[no_alloc] fn hot(n: u8) -> u8 requires ({{ #[derive(Clone)] struct L({of_contract}); fn g(l: &L) -> bool {{ let _o = l.clone(); true }} let _ = g; n > 0 }}) {{{pad}#[derive(Clone)] struct L(String); fn g(_: &L) {{}} let _ = g; n }}\nfn main() {{}}\n"
            );
            problems.extend(problem(
                &format!("clone-contract-{name}-{at}"),
                &src,
                refused,
            ));
        }
    }
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}

/// A type annotation adds nothing to an expression that makes a value.
#[test]
fn a_made_value_is_checked_as_with_an_annotation() {
    let seal = "#[seal_fields(Acc::sum)]
mod m { pub struct Acc { pub sum: u8 } }";
    let effect = "static mut N: u32 = 0;
struct M; impl M { fn tick(&self) with { Static } { unsafe { N += 1; } } }";
    // `NOTE` is the annotation, or nothing.
    let cases = [
        (
            "effect-of-a-module",
            Some("E0101"),
            format!("{effect}\nfn f() with {{}} {{ let s NOTE = M; s.tick(); }}"),
            ": M",
        ),
        (
            "effect",
            Some("E0101"),
            format!(
                "{effect}\nfn f() with {{}} {{ struct S; impl S {{ fn tick(&self) {{ unsafe {{ N += 1; }} }} }} let s NOTE = S; s.tick(); }}"
            ),
            ": S",
        ),
        (
            "swallow",
            Some("E0408"),
            "#[no_swallow] fn f() { struct S(u8); impl S { fn go(&self) -> Result<u8, u8> { Ok(1) } } let s NOTE = S(1); let _ = s.go(); let _ = s.go().ok(); }"
                .to_string(),
            ": S",
        ),
        (
            "wildcard-of-a-module",
            Some("E0410"),
            "enum E { A, B }
#[no_wildcard_match] fn f() -> u8 { let e NOTE = E::A; match e { E::A => 1, _ => 2 } }"
                .to_string(),
            ": E",
        ),
        (
            "wildcard",
            Some("E0410"),
            "#[no_wildcard_match] fn f() -> u8 { enum E { A, B } let e NOTE = E::A; match e { E::A => 1, _ => 2 } }"
                .to_string(),
            ": E",
        ),
        (
            "seal-of-a-module",
            Some("E0412"),
            format!("{seal}\nfn f() -> u8 {{ let a NOTE = m::Acc {{ sum: 1 }}; a.sum }}"),
            ": m::Acc",
        ),
        (
            "seal",
            None,
            format!(
                "{seal}\nfn f() -> u8 {{ struct L {{ sum: u8 }} let a NOTE = L {{ sum: 1 }}; a.sum }}"
            ),
            ": L",
        ),
    ];
    for (name, code, src, note) in cases {
        let codes = |place: &str, note: &str| {
            let src = format!("{}\nfn main() {{}}\n", src.replace("NOTE", note));
            check(&format!("note-{name}-{place}"), &src).2
        };
        let without = codes("without", "");
        assert_eq!(without, codes("with", note), "{name}");
        // `None`: there is no code.
        let expected: Vec<&str> = code.into_iter().collect();
        assert_eq!(without, expected, "{name}");
    }
}

/// The items and the code of a function body that has the effect of `M::tick`, or none.
fn with_ticks(module: &str, body: &str) -> String {
    format!(
        "static mut N: u32 = 0;
struct M;
impl M {{ fn tick(&self) with {{ Static }} {{ unsafe {{ N += 1; }} }} }}
{module}
fn f() with {{}} {{ {body} }}"
    )
}

/// `rsfx` does not know what an `impl` in the code of a macro is for. Where that may be `Deref`, a
/// method that a type of the body does not have may be any of its name.
#[test]
fn a_method_behind_a_deref_that_a_macro_implements_is_found() {
    let e0101 = Some("E0101");
    let deref = "macro_rules! d { ($l:ident, $m:ty) => { impl std::ops::Deref for $l { type Target = $m; fn deref(&self) -> &$m { &self.0 } } }; }";
    let id = "macro_rules! id { ($($t:tt)*) => { $($t)* }; }";
    let own = "macro_rules! own { ($l:ident) => { impl $l { fn tick(&self) {} } }; }";
    let made = "let l = L(M); l.tick();";
    let noted = "let l: L = L(M); l.tick();";
    let cloned = "struct C; impl C { fn clone(&self) with { Static } { unsafe { N += 1; } } }";
    let cases = [
        (
            "rules-made",
            e0101,
            with_ticks(deref, &format!("struct L(M); d!(L, M); {made}")),
        ),
        (
            "rules-noted",
            e0101,
            with_ticks(deref, &format!("struct L(M); d!(L, M); {noted}")),
        ),
        (
            "rules-of-the-body",
            e0101,
            with_ticks("", &format!("{deref} struct L(M); d!(L, M); {made}")),
        ),
        (
            "rules-behind-a-call",
            e0101,
            with_ticks(
                &format!("{deref} macro_rules! o {{ ($l:ident) => {{ d!($l, M); }}; }}"),
                &format!("struct L(M); o!(L); {made}"),
            ),
        ),
        (
            "rules-of-a-macro-that-an-argument-names",
            e0101,
            with_ticks(
                &format!(
                    "{deref} macro_rules! by {{ ($d:ident, $l:ident) => {{ $d!($l, M); }}; }}"
                ),
                &format!("struct L(M); by!(d, L); {made}"),
            ),
        ),
        (
            "arguments",
            e0101,
            with_ticks(
                id,
                &format!(
                    "struct L(M); id! {{ impl std::ops::Deref for L {{ type Target = M; fn deref(&self) -> &M {{ &self.0 }} }} }} {made}"
                ),
            ),
        ),
        (
            "derived",
            e0101,
            with_ticks(
                "",
                &format!("#[derive(derive_more::Deref)] struct L(M); {made}"),
            ),
        ),
        (
            "derived-by-a-trait-of-another-crate",
            e0101,
            with_ticks(
                "",
                &format!("#[cfg_attr(all(), derive(Debug, Shrinkwrap))] struct L(M); {made}"),
            ),
        ),
        (
            "attribute",
            e0101,
            with_ticks("", &format!("#[derivative(Deref)] struct L(M); {made}")),
        ),
        (
            "macro-of-another-crate-as-an-item",
            e0101,
            with_ticks("", &format!("struct L(M); foreign::wrap! {{ L }} {made}")),
        ),
        // The type has the method, or no macro can give it a `Deref`.
        (
            "own-method",
            None,
            with_ticks(
                deref,
                &format!("struct L(M); d!(L, M); impl L {{ fn tick(&self) {{}} }} {made}"),
            ),
        ),
        (
            "own-method-by-a-macro",
            None,
            with_ticks(own, "struct L; own!(L); let l = L; l.tick();"),
        ),
        (
            "own-method-by-a-macro-noted",
            None,
            with_ticks(own, "struct L; own!(L); let l: L = L; l.tick();"),
        ),
        (
            "own-method-by-a-macro-beside-those-of-std",
            None,
            with_ticks(
                own,
                "struct L; own!(L); thread_local! { static K: u8 = const { 1 }; } assert!(true); let l = L; l.tick();",
            ),
        ),
        (
            "own-method-by-a-macro-beside-one-that-is-not-called",
            None,
            with_ticks(
                own,
                &format!("{deref} struct L; own!(L); let l = L; l.tick();"),
            ),
        ),
        (
            "method-of-a-known-target",
            None,
            with_ticks(
                deref,
                "struct K; impl K { fn tick(&self) {} } struct Q(u8); d!(Q, u8); struct L(K); impl std::ops::Deref for L { type Target = K; fn deref(&self) -> &K { &self.0 } } let l = L(K); l.tick();",
            ),
        ),
        // A derived method is no method of the target.
        (
            "derived-clone",
            None,
            with_ticks(
                &format!("{cloned} {deref}"),
                "struct Q(u8); d!(Q, u8); #[derive(Clone)] struct L(u8); let l: L = L(1); let _o = l.clone();",
            ),
        ),
        (
            "derived-clone-beside-a-deref",
            None,
            with_ticks(
                &format!("{cloned} static K: C = C;"),
                "#[derive(Clone)] struct L(u8); impl std::ops::Deref for L { type Target = C; fn deref(&self) -> &C { &K } } let l: L = L(1); let _o = l.clone();",
            ),
        ),
    ];
    let problems = cases.iter().filter_map(|(name, refused, src)| {
        let src = format!("{src}\nfn main() {{}}\n");
        problem(&format!("macro-deref-{name}"), &src, *refused)
    });
    let problems: Vec<String> = problems.collect();
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}

/// A trait that a body names is the one of its path, and no other one of the name.
#[test]
fn a_method_of_a_trait_is_that_of_the_very_trait() {
    let e0101 = Some("E0101");
    let mk = "mod a { pub trait Mk { fn mk(&self) -> usize { vec![1].len() } } }
mod b { pub trait Mk { fn mk(&self) -> usize { 1 } } }";
    let both = format!(
        "{mk}\nstruct X; impl a::Mk for X {{ fn mk(&self) -> usize {{ vec![1].len() }} }} impl b::Mk for X {{ fn mk(&self) -> usize {{ 2 }} }}"
    );
    let count = "mod m { pub trait Iterator { fn count(&self) -> usize { vec![1].len() } } }";
    let next = "{ type Item = u8; fn next(&mut self) -> Option<u8> { None } }";
    let hot =
        |module: &str, body: &str| format!("{module}\n#[no_alloc] fn hot() -> usize {{ {body} }}");
    let dynamic =
        |of: &str| format!("trait Q: {of} {{}} fn g(q: &dyn Q) -> usize {{ q.mk() }} let _ = g; 1");
    // `M::tick` has an effect, and that of `a::Mk` and of `m::Iterator` has none.
    let ticks = "mod a { pub trait Mk { fn tick(&self) {} } } mod b { pub trait Mk {} } mod m { pub trait Iterator { fn tick(&self) {} } }";
    let behind = "struct L(M); impl std::ops::Deref for L { type Target = M; fn deref(&self) -> &M { &self.0 } }";
    let effect = |uses: &str, of: &str| {
        with_ticks(
            ticks,
            &format!("{uses} {behind} impl {of} let l = L(M); l.tick();"),
        )
    };
    let cases = [
        (
            "std",
            None,
            hot(
                count,
                &format!("struct S; impl std::iter::Iterator for S {next} let s = S; s.count()"),
            ),
        ),
        (
            "std-noted",
            None,
            hot(
                count,
                &format!("struct S; impl std::iter::Iterator for S {next} let s: S = S; s.count()"),
            ),
        ),
        (
            "prelude",
            None,
            hot(
                count,
                &format!("struct S; impl Iterator for S {next} let s = S; s.count()"),
            ),
        ),
        (
            "module",
            E0404,
            hot(
                count,
                "use m::Iterator; struct S; impl Iterator for S {} let s = S; s.count()",
            ),
        ),
        (
            "implemented",
            None,
            hot(
                mk,
                "use b::Mk; struct S; impl Mk for S {} let s = S; s.mk()",
            ),
        ),
        (
            "implemented-that-allocates",
            E0404,
            hot(
                mk,
                "use a::Mk; struct S; impl Mk for S {} let s = S; s.mk()",
            ),
        ),
        ("supertrait", None, hot(mk, &dynamic("b::Mk"))),
        (
            "supertrait-that-allocates",
            E0404,
            hot(mk, &dynamic("a::Mk")),
        ),
        ("supertrait-with-impls", None, hot(&both, &dynamic("b::Mk"))),
        (
            "supertrait-with-impls-that-allocates",
            E0404,
            hot(
                &both.replace("{ 2 }", "{ vec![2].len() }"),
                &dynamic("b::Mk"),
            ),
        ),
        (
            "supertrait-of-std-with-impls",
            E0404,
            hot(
                "struct X; impl Iterator for X { type Item = u8; fn next(&mut self) -> Option<u8> { let _ = vec![1]; None } }",
                "trait Q: Iterator<Item = u8> {} fn g(q: &mut dyn Q) { q.next(); } let _ = g; 1",
            ),
        ),
        (
            "effect-std",
            e0101,
            effect("", &format!("std::iter::Iterator for L {next}")),
        ),
        (
            "effect-prelude",
            e0101,
            effect("", &format!("Iterator for L {next}")),
        ),
        (
            "effect-module",
            None,
            effect("use m::Iterator;", "Iterator for L {}"),
        ),
        ("effect-implemented", e0101, effect("", "b::Mk for L {}")),
        (
            "effect-implemented-without",
            None,
            effect("use a::Mk;", "Mk for L {}"),
        ),
    ];
    let problems = cases.iter().filter_map(|(name, refused, src)| {
        let src = format!("{src}\nfn main() {{}}\n");
        problem(&format!("trait-{name}"), &src, *refused)
    });
    let problems: Vec<String> = problems.collect();
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}

/// The type arguments that an alias of the body gives are those of the type behind it.
#[test]
fn an_alias_of_a_body_gives_its_type_arguments() {
    let only_first = "#[derive(Clone)] struct W<A, B>(A, std::marker::PhantomData<B>);";
    let with_const = "#[derive(Clone)] struct W<const N: usize, A, B>(A, std::marker::PhantomData<B>); type L<const N: usize, T, U> = W<N, U, T>;";
    let swapped = format!("{only_first} type L<T, U> = W<U, T>;");
    let twice = format!("{only_first} type I<X, Y> = W<Y, X>; type L<T> = I<u8, T>;");
    let in_mod = "mod m { #[derive(Clone)] pub struct W<T>(pub T); pub type L<T> = W<Option<T>>; } use m::L as K;";
    let behind = format!("{only_first} type I<X, Y> = W<Y, X>;");
    let doubled: String = (1..13)
        .map(|n| format!("type A{n} = W<A{0}, A{0}>; ", n - 1))
        .collect();
    let doubled = format!("{only_first} type A0 = u8; {doubled}");
    // The declarations of the module and of the body, and the type of the value.
    let cases = [
        ("swapped", None, "", swapped.as_str(), "L<String, u8>"),
        ("swapped-heap", E0404, "", &swapped, "L<u8, String>"),
        ("twice", E0404, "", &twice, "L<String>"),
        ("twice-without-heap", None, "", &twice, "L<u8>"),
        ("const", None, "", with_const, "L<3, String, u8>"),
        ("const-heap", E0404, "", with_const, "L<3, u8, String>"),
        ("in-a-mod", E0404, "", in_mod, "m::L<String>"),
        ("in-a-mod-by-a-use", E0404, "", in_mod, "K<String>"),
        ("in-a-mod-without-heap", None, "", in_mod, "K<u8>"),
        (
            "of-the-module",
            E0404,
            only_first,
            "type L = W<String, u8>;",
            "L",
        ),
        (
            "of-the-module-without-heap",
            None,
            only_first,
            "type L = W<u8, String>;",
            "L",
        ),
        ("of-std", E0404, "", "type L = Option<String>;", "L"),
        ("of-std-without-heap", None, "", "type L = Option<u8>;", "L"),
        // What an alias of a module does with its arguments is not known.
        (
            "behind-one-of-the-module",
            None,
            &behind,
            "type L = I<String, u8>;",
            "L",
        ),
        ("doubled", None, "", &doubled, "A12"),
    ];
    let problems = cases.iter().filter_map(|(name, refused, module, items, ty)| {
        let src = format!(
            "{module}\n#[no_alloc] fn hot() {{ {items} fn g(l: &{ty}) {{ let _o = l.clone(); }} let _ = g; }}\nfn main() {{}}\n"
        );
        problem(&format!("alias-{name}"), &src, *refused)
    });
    let mut problems: Vec<String> = problems.collect();
    // The `Target` of an `impl` for an alias is that of the type behind it.
    let deref = "struct W<A, B>(A, B); type R<X, Y> = W<Y, X>; impl<X, Y> std::ops::Deref for R<X, Y> { type Target = X; fn deref(&self) -> &X { &self.1 } }";
    for (name, refused, ty) in [
        ("deref", Some("E0101"), "W<Calm, M>"),
        ("deref-without-effect", None, "W<M, Calm>"),
    ] {
        let src = with_ticks(
            "struct Calm; impl Calm { fn tick(&self) with {} {} }",
            &format!("{deref} fn g(w: &{ty}) {{ w.tick(); }} let _ = g;"),
        );
        let src = format!("{src}\nfn main() {{}}\n");
        problems.extend(problem(&format!("alias-{name}"), &src, refused));
    }
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}

/// An item of the body shadows a type parameter of the function around it, and a bound of a type
/// parameter is still known.
#[test]
fn a_type_parameter_is_in_scope_up_to_an_item_of_its_name() {
    let heap = "#[derive(Clone)] struct T(Option<Box<u8>>);";
    let mk = "trait Mk { fn mk(&self) { let _ = vec![1]; } } struct W<V>(V);";
    let cases = [
        (
            "param-shadowed-by-an-item",
            E0404,
            format!("#[no_alloc] fn hot<T>(_: T) {{ {heap} let t: T = T(None); let _o = t.clone(); }}"),
        ),
        (
            "param-of-the-function",
            None,
            format!("{heap}\n#[no_alloc] fn hot<T>(t: &T) {{ let _o = t.clone(); }}"),
        ),
        (
            "param-of-the-impl-around",
            None,
            format!("{heap} struct W<V>(V);\nimpl<T> W<T> {{ #[no_alloc] fn hot(t: &T) {{ let _o = t.clone(); }} }}"),
        ),
        (
            "param-with-an-associated-type",
            None,
            "#[derive(Clone)] struct Item(String);\n#[no_alloc] fn hot() { fn g<I: Iterator>(t: &I::Item) { let _o = t.clone(); } let _ = g::<std::ops::Range<u8>>; }"
                .to_string(),
        ),
        (
            "param-with-a-bound-in-an-impl",
            E0404,
            format!("{mk}\n#[no_alloc] fn hot() {{ impl<V: Mk> W<V> {{ fn go(&self) {{ self.0.mk(); }} }} }}"),
        ),
        // Some other type has a `clone` that allocates.
        (
            "param-beside-a-clone-of-another-type",
            None,
            "struct Z(u8); impl Clone for Z { fn clone(&self) -> Self { let _ = vec![1]; Z(1) } } struct W<V>(V); trait Go { fn go(&self); }\n#[no_alloc] fn hot() { impl<T: Copy> Go for W<T> { fn go(&self) { let _o = self.0.clone(); } } }"
                .to_string(),
        ),
    ];
    let cases: Vec<(&str, Option<&str>, &str)> = cases
        .iter()
        .map(|(name, refused, src)| (*name, *refused, src.as_str()))
        .collect();
    assert_all(&cases);
}

/// `.ok()` on a value of a type of the body is that of `Result`, if the type dereferences to one and
/// has no method of the name.
#[test]
fn an_error_behind_a_deref_of_a_type_of_the_body_is_not_swallowed() {
    let e0408 = Some("E0408");
    let deref = |target: &str| {
        format!(
            "struct L({target}); impl std::ops::Deref for L {{ type Target = {target}; fn deref(&self) -> &{target} {{ &self.0 }} }}"
        )
    };
    let result = deref("Result<u8, u8>");
    let own = "impl L { fn ok(&self) -> Option<u8> { None } }";
    let rules = "macro_rules! d { ($l:ident, $m:ty) => { impl std::ops::Deref for $l { type Target = $m; fn deref(&self) -> &$m { &self.0 } } }; }";
    // `NOTE` is the annotation, or nothing.
    let cases = [
        (
            "ok",
            e0408,
            "",
            format!("{result} let l NOTE = L(Ok(1)); let _o = l.ok();"),
        ),
        (
            "unwrap-or",
            e0408,
            "",
            format!("{result} let l NOTE = L(Ok(1)); let _o = l.unwrap_or(2);"),
        ),
        (
            "ok-by-a-macro",
            e0408,
            rules,
            "struct L(Result<u8, u8>); d!(L, Result<u8, u8>); let l NOTE = L(Ok(1)); let _o = l.ok();"
                .to_string(),
        ),
        (
            "own-ok",
            None,
            "",
            format!("{result} {own} let l NOTE = L(Ok(1)); let _o = l.ok();"),
        ),
        (
            "own-ok-of-a-trait",
            None,
            "trait K { fn ok(&self) -> Option<u8> { None } }",
            "struct L(u8); impl K for L {} let l NOTE = L(1); let _o = l.ok();".to_string(),
        ),
        (
            "option",
            None,
            "",
            format!(
                "{} let l NOTE = L(Some(1)); let _o = l.unwrap_or(2);",
                deref("Option<u8>")
            ),
        ),
        (
            "own-ok-by-an-alias-of-a-reference",
            None,
            "",
            format!("struct L(u8); {own} type R<'a> = &'a L; fn g(l: R<'_>) {{ let _o = l.ok(); }} let _x NOTE = L(1); let _ = g;"),
        ),
    ];
    let mut problems = Vec::new();
    for (name, refused, module, body) in cases {
        for (place, note) in [("made", ""), ("noted", ": L")] {
            let body = body.replace("NOTE", note);
            let src = format!("{module}\n#[no_swallow] fn f() {{ {body} }}\nfn main() {{}}\n");
            problems.extend(problem(&format!("swallow-{name}-{place}"), &src, refused));
        }
    }
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}
