//! The items that a macro call in a function body generates are in scope around the call, as if they
//! were written there. What a call that cannot be expanded generates is not known, which is the
//! warning `W0408`.

use std::path::Path;
use std::process::{Command, Output};

/// Runs `rsfx` with this command on `src`.
fn rsfx(command: &str, name: &str, src: &str) -> Output {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("generated_items")
        .join(name);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("main.rsfx"), src).unwrap();
    Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .current_dir(dir)
        .args(["--work-dir", "work", command, "main.rsfx"])
        .output()
        .unwrap()
}

/// The output of `rsfx check` on `src`, and the codes in it, each once.
fn check(name: &str, src: &str) -> (String, Vec<String>) {
    let out = rsfx("check", name, src);
    let output = String::from_utf8([out.stdout, out.stderr].concat()).unwrap();
    let codes = output.lines().filter_map(|line| {
        let rest = line
            .strip_prefix("error[")
            .or_else(|| line.strip_prefix("warning["))?;
        rest.split(']').next().map(str::to_string)
    });
    let mut codes: Vec<String> = codes.collect();
    codes.sort();
    codes.dedup();
    assert_eq!(
        out.status.success(),
        codes.iter().all(|code| code.starts_with('W')),
        "{name}: {output}"
    );
    (output, codes)
}

/// A function `now` that requires `Clock`.
const NOW: &str = "fn now() -> u32 with { Clock } { let _ = std::time::Instant::now(); 1 }\n";
/// A `mod m` with such a function.
const M: &str =
    "mod m { pub fn go() -> u32 with { Clock } { let _ = std::time::Instant::now(); 1 } }\n";
const ABS: &str = "unsafe extern \"C\" { safe fn abs(n: i32) -> i32; }";
/// A type with a method that requires `Clock`.
const TICKING: &str = "struct S;
impl S { fn tick(&self) -> u32 with { Clock } { let _ = std::time::Instant::now(); 1 } }
struct Calm;
impl Calm { fn tick(&self) -> u32 { 1 } }\n";
const MAKE: &str = "fn make() -> usize { vec![1].len() }\n";

/// Items that a call of `d!` generates, or that are written instead of the call.
struct Pair {
    name: &'static str,
    /// The code of the module.
    module: String,
    items: String,
    /// The function, in which `@` is the call.
    function: &'static str,
    /// The codes that both programs have.
    codes: &'static [&'static str],
}

fn pair(
    name: &'static str,
    codes: &'static [&'static str],
    module: impl Into<String>,
    items: impl Into<String>,
    function: &'static str,
) -> Pair {
    Pair {
        name,
        module: module.into(),
        items: items.into(),
        function,
        codes,
    }
}

fn assert_pairs(pairs: &[Pair]) {
    let mut wrong = Vec::new();
    for Pair {
        name,
        module,
        items,
        function,
        codes,
    } in pairs
    {
        let generated = format!(
            "{module}macro_rules! d {{ () => {{ {items} }}; }}\n{}\nfn main() {{}}\n",
            function.replace('@', "d!();")
        );
        let written = format!("{module}{}\nfn main() {{}}\n", function.replace('@', items));
        for (kind, src) in [("generated", generated), ("written", written)] {
            let (output, found) = check(&format!("{name}-{kind}"), &src);
            if found != *codes {
                wrong.push(format!(
                    "{name}, {kind}: expected {codes:?}\n{src}\n{output}"
                ));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Programs, each with all of its codes.
fn assert_codes(cases: &[(&str, &[&str], String)]) {
    let mut wrong = Vec::new();
    for (name, codes, src) in cases {
        let src = format!("{src}\nfn main() {{}}\n");
        let (output, found) = check(name, &src);
        if found != *codes {
            wrong.push(format!("{name}: expected {codes:?}\n{src}\n{output}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

const E0101: &[&str] = &["E0101"];
const E0404: &[&str] = &["E0404"];

#[test]
fn a_generated_item_requires_what_a_written_one_does() {
    assert_pairs(&[
        pair(
            "extern",
            E0101,
            "",
            ABS,
            "fn f(n: i32) -> i32 with {} { @ abs(n) }",
        ),
        pair(
            "extern-declared",
            &[],
            "",
            ABS,
            "fn f(n: i32) -> i32 with { Ffi } { @ abs(n) }",
        ),
        pair(
            "static-mut",
            E0101,
            "",
            "static mut N: u32 = 0;",
            "fn f() -> u32 with {} { @ unsafe { N } }",
        ),
        pair(
            "thread-local",
            E0101,
            "",
            "thread_local! { static N: std::cell::Cell<u32> = const { std::cell::Cell::new(0) }; }",
            "fn f() -> u32 with {} { @ N.get() }",
        ),
        pair(
            "use",
            E0101,
            M,
            "use m::go;",
            "fn f() -> u32 with {} { @ go() }",
        ),
        pair(
            "use-glob",
            E0101,
            M,
            "use m::*;",
            "fn f() -> u32 with {} { @ go() }",
        ),
        pair(
            "use-of-std",
            E0101,
            "",
            "use std::time::Instant as T;",
            "fn f() with {} { @ let _ = T::now(); }",
        ),
        pair(
            "alias",
            E0101,
            "",
            "type T = std::time::Instant;",
            "fn f() with {} { @ let _ = T::now(); }",
        ),
        pair(
            "mod",
            E0101,
            "",
            "mod c { unsafe extern \"C\" { pub safe fn abs(n: i32) -> i32; } }",
            "fn f(n: i32) -> i32 with {} { @ c::abs(n) }",
        ),
        pair(
            "before-the-call",
            E0101,
            "",
            ABS,
            "fn f(n: i32) -> i32 with {} { let r = abs(n); @ r }",
        ),
        pair(
            "in-an-inner-function",
            E0101,
            "",
            ABS,
            "fn f(n: i32) -> i32 with {} { fn g(n: i32) -> i32 { @ abs(n) } g(n) }",
        ),
        pair(
            "in-a-mod",
            E0101,
            "",
            ABS,
            "fn f(n: i32) -> i32 with {} { mod c { @ pub fn g(n: i32) -> i32 { abs(n) } } c::g(n) }",
        ),
        pair(
            "in-an-argument",
            E0101,
            "",
            ABS,
            "fn f(n: i32) with { Console } { println!(\"{}\", { @ abs(n) }); }",
        ),
        pair(
            "in-a-drop",
            E0101,
            "struct S;\n",
            ABS,
            "impl Drop for S { fn drop(&mut self) { @ let _ = abs(1); } }",
        ),
        pair(
            "alloc-use",
            E0404,
            "mod m { pub fn make() -> usize { vec![1].len() } }\n",
            "use m::make;",
            "#[no_alloc]\nfn f() -> usize { @ make() }",
        ),
        pair(
            "alloc-inside",
            E0404,
            "",
            "fn make() -> usize { vec![1].len() }",
            "#[no_alloc]\nfn f() -> usize { @ make() }",
        ),
        pair(
            "swallow",
            &["E0408"],
            "",
            "fn open() -> Result<u32, String> { Ok(1) }",
            "#[no_swallow]\nfn f() { @ let _ = open(); }",
        ),
        pair(
            "wildcard",
            &["E0410"],
            "",
            "enum E { A, B }",
            "#[no_wildcard_match]\nfn f() -> u32 { @ let e = E::A; match e { E::A => 1, _ => 2 } }",
        ),
        pair(
            "owned",
            &["E0405"],
            "#[owns(Ledger, Line)]\nmod led { pub struct Line(pub u8); pub struct Ledger { pub all: Vec<Line> } }\n",
            "use led::Line as One;",
            "fn f() { @ let _ = One(1); }",
        ),
    ]);
}

#[test]
fn a_generated_item_shadows_like_a_written_one() {
    const CALM: &str = "fn now() -> u32 { 1 }";
    let deref = |to: &str| {
        format!(
            "impl std::ops::Deref for L {{ type Target = {to}; fn deref(&self) -> &{to} {{ &self.0 }} }}"
        )
    };
    assert_pairs(&[
        pair(
            "shadow",
            &[],
            NOW,
            CALM,
            "fn f() -> u32 with {} { @ now() }",
        ),
        pair(
            "shadow-before-the-call",
            &[],
            NOW,
            CALM,
            "fn f() -> u32 with {} { let r = now(); @ r }",
        ),
        pair(
            "shadow-by-value",
            &[],
            NOW,
            CALM,
            "fn f() -> u32 with {} { @ None.unwrap_or_else(now) }",
        ),
        pair(
            "shadow-in-an-inner-block",
            &[],
            NOW,
            CALM,
            "fn f() -> u32 with {} { @ { let g = || now(); g() } }",
        ),
        pair(
            "shadow-in-an-argument",
            &[],
            NOW,
            CALM,
            "fn f() with { Console } { println!(\"{}\", { @ now() }); }",
        ),
        pair(
            "shadow-in-a-contract",
            &[],
            NOW,
            CALM,
            "fn f(n: u32) -> u32 with {} requires n == ({ @ now() }) { n }",
        ),
        pair(
            "shadow-in-a-const",
            &[],
            format!("static mut K: u32 = 0;\n{NOW}"),
            "const K: u32 = 1;",
            "fn f() -> u32 with {} { const C: u32 = { @ K }; C }",
        ),
        pair(
            "shadow-mod",
            &[],
            M.replace("mod m", "mod c"),
            "mod c { pub fn go() -> u32 { 1 } }",
            "fn f() -> u32 with {} { @ c::go() }",
        ),
        pair(
            "shadow-type",
            &[],
            TICKING,
            "struct S; impl S { fn tick(&self) -> u32 { 1 } }",
            "fn f() -> u32 with {} { @ let s: S = S; s.tick() }",
        ),
        pair(
            "shadow-type-in-a-mod",
            &[],
            TICKING,
            "mod c { pub struct S; impl S { pub fn tick(&self) -> u32 { 1 } } }",
            "fn f() -> u32 with {} { @ let s: c::S = c::S; s.tick() }",
        ),
        pair(
            "not-around-its-block",
            E0101,
            NOW,
            CALM,
            "fn f() -> u32 with {} { { @ let _ = now(); } now() }",
        ),
        pair(
            "not-in-a-mod-of-the-block",
            E0101,
            NOW,
            CALM,
            "fn f() -> u32 with {} { @ mod c { pub fn g() -> u32 { super::now() } } c::g() }",
        ),
        pair(
            "over-a-variable-of-an-outer-block",
            &[],
            NOW,
            CALM,
            "fn f() -> u32 with {} { let now = 5u32; { @ let _ = now(); } now }",
        ),
        pair(
            "under-a-variable-of-its-block",
            &[],
            NOW,
            "const K: u32 = 1;",
            "fn f() -> u32 with {} { @ let now = K; now }",
        ),
        pair(
            "alloc-shadow",
            &[],
            MAKE,
            "fn make() -> usize { 1 }",
            "#[no_alloc]\nfn f() -> usize { @ make() }",
        ),
        pair(
            "alloc-shadow-in-a-contract",
            &[],
            MAKE,
            "fn make() -> usize { 1 }",
            "#[no_alloc]\nfn f(n: usize) -> usize requires n == ({ @ make() }) { n }",
        ),
        pair(
            "alloc-type",
            &[],
            "",
            "struct Vec; impl Vec { fn with_capacity(n: usize) -> usize { n } }",
            "#[no_alloc]\nfn f() -> usize { @ Vec::with_capacity(1) }",
        ),
        pair(
            "swallow-shadow",
            &[],
            "fn open() -> Result<u32, String> { Ok(1) }\n",
            "fn open() -> u32 { 1 }",
            "#[no_swallow]\nfn f() { @ let _ = open(); }",
        ),
        pair(
            "linear-shadow",
            &[],
            "#[linear]\nstruct T { id: u32 }\nfn spend(t: T) { let T { id: _ } = t; }\n",
            "struct T { id: u32 }",
            "fn f() -> u32 { @ let t = T { id: 1 }; t.id + t.id }",
        ),
        pair(
            "owned-shadow",
            &[],
            "#[owns(Ledger, St)]\nmod led { pub enum St { Open } pub struct Ledger { pub all: Vec<St> } }\nuse led::St;\nfn g(_: St) {}\n",
            "enum St { Open }",
            "fn f() { @ let _ = St::Open; }",
        ),
        // A method that the type does not have is that of what it dereferences to.
        pair(
            "deref",
            E0101,
            TICKING,
            deref("S"),
            "fn f() -> u32 with {} { struct L(S); @ let l: L = L(S); l.tick() }",
        ),
        pair(
            "deref-in-a-mod",
            E0101,
            TICKING,
            "mod c { use crate::S; pub(super) struct L(pub(super) S); impl std::ops::Deref for L { type Target = S; fn deref(&self) -> &S { &self.0 } } }",
            "fn f() -> u32 with {} { @ let l: c::L = c::L(S); l.tick() }",
        ),
        pair(
            "deref-to-calm",
            &[],
            TICKING,
            deref("Calm"),
            "fn f() -> u32 with {} { struct L(Calm); @ let l: L = L(Calm); l.tick() }",
        ),
        pair(
            "own-method-over-deref",
            &[],
            TICKING,
            format!("impl L {{ fn tick(&self) -> u32 {{ 1 }} }} {}", deref("S")),
            "fn f() -> u32 with {} { struct L(S); @ let l: L = L(S); l.tick() }",
        ),
        pair(
            "cfg",
            &[],
            NOW,
            "#[cfg(unix)] fn now() -> u32 { 1 } #[cfg(not(unix))] fn now() -> u32 { 2 }",
            "fn f() -> u32 with {} { @ now() }",
        ),
        pair(
            "cfg-off",
            E0101,
            NOW,
            "#[cfg(any())] fn now() -> u32 { 1 }",
            "fn f() -> u32 with {} { @ now() }",
        ),
        pair(
            "cfg-of-the-call",
            E0101,
            NOW,
            CALM,
            "fn f() -> u32 with {} { #[cfg(any())] @ now() }",
        ),
    ]);
}

#[test]
fn a_call_generates_items_only_in_the_place_of_a_statement() {
    let d = |code: &str, rest: &str| format!("{NOW}macro_rules! d {{ {code} }}\n{rest}");
    let calm = "() => { fn now() -> u32 { 1 } };";
    assert_codes(&[
        (
            "braces",
            &[],
            d(calm, "fn f() -> u32 with {} { d! {} now() }"),
        ),
        (
            "at-the-end",
            &[],
            d(calm, "fn f() with {} { let _ = now(); d! {} }"),
        ),
        (
            "beside-a-variable",
            &[],
            d(
                "($v:ident) => { let $v = 1u32; fn now() -> u32 { 1 } };",
                "fn f() -> u32 with {} { d!(k); now() + k }",
            ),
        ),
        (
            "block-of-the-expansion",
            E0101,
            d(
                "() => { { fn now() -> u32 { 1 } let _ = now(); } };",
                "fn f() -> u32 with {} { d!(); now() }",
            ),
        ),
        (
            "expression",
            E0101,
            d(
                "() => { { fn now() -> u32 { 1 } now() } };",
                "fn f() -> u32 with {} { let n = d!(); n + now() }",
            ),
        ),
        (
            "method",
            &[],
            d(
                calm,
                "struct S;\nimpl S { fn f(&self) -> u32 with {} { d!(); now() } }",
            ),
        ),
        (
            "function-of-a-macro",
            &[],
            d(
                calm,
                "macro_rules! make { () => { fn f() -> u32 { d!(); now() } }; }\nmake!();",
            ),
        ),
        (
            "raw-name",
            &[],
            d(
                "() => { fn r#now() -> u32 { 1 } };",
                "fn f() -> u32 with {} { d!(); now() }",
            ),
        ),
    ]);
}

#[test]
fn a_generated_call_generates_items_in_the_same_place() {
    const LOW: &str = "macro_rules! low { ($n:ident) => { fn $n() -> u32 { 1 } }; }\n";
    assert_codes(&[
        (
            "nested",
            &[],
            format!(
                "{NOW}{LOW}macro_rules! d {{ () => {{ low!(now); }}; }}\nfn f() -> u32 with {{}} {{ d!(); now() }}"
            ),
        ),
        (
            "nested-at-the-end",
            &[],
            format!(
                "{NOW}{LOW}macro_rules! d {{ () => {{ low!(now) }}; }}\nfn f() -> u32 with {{}} {{ d!(); now() }}"
            ),
        ),
        (
            "nested-in-a-block",
            E0101,
            format!(
                "{NOW}{LOW}macro_rules! d {{ () => {{ {{ low!(now); }} }}; }}\nfn f() -> u32 with {{}} {{ d!(); now() }}"
            ),
        ),
        (
            "nested-extern",
            E0101,
            format!(
                "macro_rules! low {{ () => {{ {ABS} }}; }}\nmacro_rules! d {{ () => {{ low!(); }}; }}\nfn f(n: i32) -> i32 with {{}} {{ d!(); abs(n) }}"
            ),
        ),
        (
            "used-in-the-expansion",
            &[],
            format!(
                "{NOW}{LOW}macro_rules! d {{ () => {{ low!(now); let _ = now(); }}; }}\nfn f() with {{}} {{ d!(); }}"
            ),
        ),
        (
            "passed-macro",
            &[],
            format!(
                "{NOW}macro_rules! low {{ () => {{ fn now() -> u32 {{ 1 }} }}; }}\nmacro_rules! d {{ ($m:ident) => {{ $m!(); }}; }}\nfn f() -> u32 with {{}} {{ d!(low); now() }}"
            ),
        ),
        (
            "recursive",
            &[],
            format!(
                "{NOW}macro_rules! d {{ () => {{}}; ($n:ident $($r:tt)*) => {{ fn $n() -> u32 {{ 1 }} d!($($r)*); }}; }}\nfn f() -> u32 with {{}} {{ d!(a b now); a() + b() + now() }}"
            ),
        ),
        (
            "two-calls",
            &[],
            format!(
                "{NOW}mod m {{ pub fn now() -> u32 {{ 2 }} }}\nmacro_rules! a {{ () => {{ use self::m::now; }}; }}\nmacro_rules! b {{ () => {{ const K: u32 = 1; }}; }}\nfn f() -> u32 with {{}} {{ a!(); b!(); now() + K }}"
            ),
        ),
        (
            "crate-path",
            E0101,
            format!(
                "{NOW}macro_rules! d {{ () => {{ use $crate::now as go; }}; }}\nfn f() -> u32 with {{}} {{ d!(); go() }}"
            ),
        ),
        // The macro of a call is the one in scope there.
        (
            "macro-of-the-body",
            &[],
            format!(
                "{NOW}fn f() -> u32 with {{}} {{ macro_rules! d {{ () => {{ fn now() -> u32 {{ 1 }} }}; }} d!(); now() }}"
            ),
        ),
        (
            "generated-macro",
            &[],
            format!(
                "{NOW}macro_rules! a {{ () => {{ macro_rules! b {{ () => {{ fn now() -> u32 {{ 1 }} }}; }} }}; }}\nfn f() -> u32 with {{}} {{ a!(); b!(); now() }}"
            ),
        ),
        (
            "redefined",
            E0101,
            format!(
                "{NOW}fn f() -> u32 with {{}} {{ macro_rules! d {{ () => {{ fn other() -> u32 {{ 1 }} }}; }} d!(); #[allow(unused_macros)] macro_rules! d {{ () => {{ fn now() -> u32 {{ 1 }} }}; }} now() + other() }}"
            ),
        ),
        (
            "redefined-and-called",
            &[],
            format!(
                "{NOW}fn f() -> u32 with {{}} {{ macro_rules! d {{ () => {{ fn other() -> u32 {{ 1 }} }}; }} d!(); macro_rules! d {{ () => {{ fn now() -> u32 {{ 1 }} }}; }} d!(); now() + other() }}"
            ),
        ),
        (
            "call-in-an-argument",
            &[],
            format!(
                "{NOW}macro_rules! d {{ () => {{ fn now() -> u32 {{ 1 }} }}; }}\nmacro_rules! id {{ ($e:expr) => {{ $e }}; }}\nfn f() -> u32 with {{}} {{ id!({{ d!(); now() }}) }}"
            ),
        ),
    ]);
}

#[test]
fn a_call_in_the_place_of_a_member_generates_members() {
    let tick = "fn tick(&self) -> u32 { let _ = std::time::Instant::now(); 1 }";
    let d = |code: &str, rest: &str| format!("macro_rules! d {{ () => {{ {code} }}; }}\n{rest}");
    let of_s = "fn f() -> u32 with {} { struct S; impl S { d!(); } S.tick() }";
    assert_codes(&[
        (
            "member-of-an-extern-block",
            E0101,
            d(
                "safe fn abs(n: i32) -> i32;",
                "fn f(n: i32) -> i32 with {} { unsafe extern \"C\" { d!(); } abs(n) }",
            ),
        ),
        ("member-of-an-impl", E0101, d(tick, of_s)),
        (
            "calm-member-of-an-impl",
            &[],
            d("fn tick(&self) -> u32 { 1 }", of_s),
        ),
        (
            "member-of-a-trait",
            E0101,
            d(
                tick,
                "fn f() -> u32 with {} { struct S; trait T { d!(); } impl T for S {} S.tick() }",
            ),
        ),
        (
            "item-of-a-mod",
            E0101,
            d(
                "pub fn go() -> u32 { let _ = std::time::Instant::now(); 1 }",
                "fn f() -> u32 with {} { mod c { d!(); } c::go() }",
            ),
        ),
        (
            "item-of-a-mod-through-a-use",
            &[],
            format!(
                "{NOW}{}",
                d(
                    "pub fn now() -> u32 { 1 }",
                    "fn f() -> u32 with {} { mod c { d!(); } use c::now; now() }"
                )
            ),
        ),
        (
            "item-of-a-mod-through-a-glob",
            &[],
            format!(
                "{NOW}{}",
                d(
                    "pub fn now() -> u32 { 1 }",
                    "fn f() -> u32 with {} { mod c { d!(); } use c::*; now() }"
                )
            ),
        ),
        (
            "allocating-member",
            E0404,
            d(
                "fn tick(&self) -> usize { vec![1].len() }",
                "#[no_alloc]\nfn f() -> usize { struct S; impl S { d!(); } S.tick() }",
            ),
        ),
        // The member is that of the type, and not the default of the trait.
        (
            "member-over-a-default",
            &[],
            format!(
                "trait Mk {{ fn mk() -> usize {{ vec![1].len() }} }}\n{}",
                d(
                    "fn mk() -> usize { 1 }",
                    "#[no_alloc]\nfn f() -> usize { struct S; impl Mk for S { d!(); } S::mk() }"
                )
            ),
        ),
        (
            "target-of-a-deref",
            E0101,
            format!(
                "{TICKING}{}",
                d(
                    "type Target = S; fn deref(&self) -> &S { &self.0 }",
                    "fn f() -> u32 with {} { struct L(S); impl std::ops::Deref for L { d!(); } let l: L = L(S); l.tick() }"
                )
            ),
        ),
        (
            "member-of-a-trait-over-a-deref",
            &[],
            format!(
                "{TICKING}{}",
                d(
                    "fn tick(&self) -> u32 { 1 }",
                    "fn f() -> u32 with {} { struct L(S); trait T { d!(); } impl T for L {} impl std::ops::Deref for L { type Target = S; fn deref(&self) -> &S { &self.0 } } let l: L = L(S); l.tick() }"
                )
            ),
        ),
        // A member is in scope only by the name of its type.
        (
            "member-names-a-function",
            E0101,
            format!(
                "{NOW}{}",
                d(
                    "fn now() -> u32 { now() }",
                    "fn f() -> u32 with {} { struct S; impl S { d!(); } S::now() }"
                )
            ),
        ),
        // A handler is where the effect is performed.
        (
            "member-of-a-handler",
            &[],
            format!(
                "#[effect]\ntrait Tick {{ fn tick(&self) -> u32; }}\n{}",
                d(
                    tick,
                    "fn f() with {} { struct S; impl Tick for S { d!(); } }"
                )
            ),
        ),
        // No variable is in scope in the arguments.
        (
            "arguments-of-a-member",
            &[],
            format!(
                "{NOW}{}",
                "macro_rules! d { ($n:ident, $b:block) => { fn $n() -> u32 $b }; }\nfn f() -> u32 with {} { let go = 1u32; struct S; impl S { d!(go, { let now = || 1; now() }); } S::go() + go }"
            ),
        ),
        (
            "variable-in-the-arguments-of-a-member",
            &[],
            format!(
                "{MAKE}{}",
                "macro_rules! d { ($b:block) => { fn go() -> usize $b }; }\n#[no_alloc]\nfn f() -> usize { struct S; impl S { d!({ let make = || 1usize; make() }); } S::go() }"
            ),
        ),
        (
            "argument-of-a-member",
            E0101,
            format!(
                "{NOW}macro_rules! d {{ ($e:expr) => {{ fn go() -> u32 {{ $e }} }}; }}\nfn f() -> u32 with {{}} {{ let now = 1u32; struct S; impl S {{ d!(now()); }} S::go() + now }}"
            ),
        ),
    ]);
}

/// Two types of one name that two calls generate are two types.
/// The fields and the `Deref` target of a generated type decide what a clone of it and an error in
/// it are.
#[test]
fn a_generated_type_has_the_fields_and_the_target_of_a_written_one() {
    const E0408: &[&str] = &["E0408"];
    let result = "struct L(Result<u8, u8>); impl std::ops::Deref for L { type Target = Result<u8, u8>; fn deref(&self) -> &Result<u8, u8> { &self.0 } }";
    let heap = "struct L(Vec<u8>); impl std::ops::Deref for L { type Target = Vec<u8>; fn deref(&self) -> &Vec<u8> { &self.0 } }";
    assert_pairs(&[
        pair(
            "clone-struct",
            E0404,
            "",
            "#[derive(Clone)] struct L { text: Option<Box<u8>> }",
            "#[no_alloc] fn f() { @ let l = L { text: None }; let _o = l.clone(); }",
        ),
        pair(
            "clone-struct-ok",
            &[],
            "",
            "#[derive(Clone)] struct L { text: Option<u8> }",
            "#[no_alloc] fn f() { @ let l = L { text: None }; let _o = l.clone(); }",
        ),
        pair(
            "clone-enum",
            E0404,
            "",
            "#[derive(Clone)] enum E { A, B(Option<Box<u8>>) }",
            "#[no_alloc] fn f() { @ let e = E::A; let _o = e.clone(); let _ = E::B(None); }",
        ),
        pair(
            "clone-generic",
            E0404,
            "",
            "#[derive(Clone)] struct W<T>(T);",
            "#[no_alloc] fn f() { @ fn g(w: &W<String>) { let _o = w.clone(); } }",
        ),
        pair(
            "clone-generic-ok",
            &[],
            "",
            "#[derive(Clone)] struct W<T>(T);",
            "#[no_alloc] fn f() { @ fn g(w: &W<u8>) { let _o = w.clone(); } }",
        ),
        pair(
            "clone-by-a-generated-impl",
            &[],
            "struct Row(Vec<u8>);\n",
            "impl Clone for Row { fn clone(&self) -> Self { loop {} } }",
            "#[no_alloc] fn f(row: &Row) { @ let _o = row.clone(); }",
        ),
        pair(
            "clone-behind-a-deref",
            E0404,
            "",
            heap,
            "#[no_alloc] fn f() { @ fn g(l: L) { let _o = l.clone(); } }",
        ),
        pair(
            "clone-of-a-reference",
            &[],
            "",
            heap,
            "#[no_alloc] fn f() { @ fn g(l: &L) { let _o = l.clone(); } }",
        ),
        pair(
            "error-behind-a-deref",
            E0408,
            "",
            result,
            "#[no_swallow] fn f() { @ let l = L(Ok(1)); let _o = l.ok(); }",
        ),
    ]);
}

#[test]
fn generated_types_are_told_apart_by_their_call() {
    let mk = "trait Mk { fn mk() -> usize { vec![1].len() } }\n";
    assert_codes(&[
        (
            "two-types",
            E0404,
            format!(
                "{mk}macro_rules! d {{ ($n:ident) => {{ struct S; impl S {{ #[allow(dead_code)] fn $n() -> usize {{ 1 }} }} impl Mk for S {{}} }}; }}\n#[no_alloc]\nfn f() -> usize {{ {{ d!(mk); let _ = S::mk(); }} {{ d!(xx); S::mk() }} }}"
            ),
        ),
        (
            "written-and-generated-type",
            E0404,
            format!(
                "{mk}macro_rules! d {{ () => {{ struct S; impl Mk for S {{}} }}; }}\n#[no_alloc]\nfn f() -> usize {{ {{ struct S; impl S {{ fn mk() -> usize {{ 1 }} }} let _ = S::mk(); }} {{ d!(); S::mk() }} }}"
            ),
        ),
    ]);
}

/// The name of an item in the arguments of the call that declares it is no use of the item.
#[test]
fn a_name_that_the_call_declares_is_read_in_the_generated_code() {
    const COUNTER: &str = "macro_rules! d { ($n:ident) => { static mut $n: u32 = 0; }; }\n";
    const BUMP: &str =
        "macro_rules! d { ($n:ident) => { static mut $n: u32 = 0; unsafe { $n = 1; } }; }\n";
    const ID: &str = "macro_rules! id { ($b:block) => { $b }; }\n";
    assert_codes(&[
        ("declared-only", &[], format!("{COUNTER}fn f() with {{}} {{ d!(N); }}")),
        ("declared-and-used", E0101, format!("{COUNTER}fn f() -> u32 with {{}} {{ d!(N); unsafe {{ N }} }}")),
        ("used-in-the-code", E0101, format!("{BUMP}fn f() with {{}} {{ d!(N); }}")),
        ("used-in-an-argument", E0101, "macro_rules! d { ($n:ident, $e:expr) => { static mut $n: u32 = 0; let _ = $e; }; }\nfn f() with {} { d!(N, unsafe { N }); }".to_string()),
        ("declared-in-tokens", &[], "macro_rules! d { (static $n:ident) => { static mut $n: u32 = 0; }; }\nfn f() with {} { d!(static N); }".to_string()),
        ("declared-in-a-block-argument", &[], format!("{COUNTER}{ID}fn f() with {{}} {{ id!({{ d!(N); }}); }}")),
        ("used-in-a-block-argument", E0101, format!("{COUNTER}{ID}fn f() with {{}} {{ id!({{ d!(N); unsafe {{ N = 1; }} }}); }}")),
        ("used-in-the-code-in-a-block-argument", E0101, format!("{BUMP}{ID}fn f() with {{}} {{ id!({{ d!(N); }}); }}")),
        ("declared-foreign", &[], "macro_rules! d { ($n:ident) => { unsafe extern \"C\" { safe fn $n(n: i32) -> i32; } }; }\nfn f() with {} { d!(abs); }".to_string()),
        ("declared-foreign-member", &[], "macro_rules! d { ($n:ident) => { safe fn $n(n: i32) -> i32; }; }\nfn f() with {} { unsafe extern \"C\" { d!(abs); } }".to_string()),
        ("imported-only", &[], format!("{M}macro_rules! d {{ ($n:ident) => {{ #[allow(unused_imports)] use m::$n; }}; }}\nfn f() with {{}} {{ d!(go); }}")),
        ("imported-only-allocating", &[], "mod m { pub fn go() -> usize { vec![1].len() } }\nmacro_rules! d { ($n:ident) => { #[allow(unused_imports)] use m::$n; }; }\n#[no_alloc]\nfn f() { d!(go); }".to_string()),
        ("whole-item", &[], format!("{NOW}macro_rules! d {{ ($i:item) => {{ $i }}; }}\nfn f() -> u32 with {{}} {{ d!(fn now() -> u32 {{ 1 }}); now() }}")),
    ]);
}

const W0408: &[&str] = &["W0408"];
const BOTH: &[&str] = &["E0101", "W0408"];
/// Rules that rsfx cannot apply.
const LOST: &str = "macro_rules! d { ($e:expr_2021) => { fn now() -> u32 { $e } }; }\n";

/// The name of an item that is not known hides no error but its own, and is none.
#[test]
fn what_an_unexpanded_call_may_declare_is_not_checked() {
    assert_codes(&[
        ("lost", W0408, format!("{NOW}{LOST}fn f() -> u32 with {{}} {{ d!(1); now() }}")),
        ("lost-static", W0408, "macro_rules! d { ($e:expr_2021) => { static mut N: u32 = $e; }; }\nfn f() -> u32 with {} { d!(1); unsafe { N } }".to_string()),
        ("lost-use", W0408, format!("{NOW}mod m {{ pub fn now() -> u32 {{ 1 }} }}\nmacro_rules! d {{ ($e:expr_2021) => {{ use m::now; let _ = $e; }}; }}\nfn f() -> u32 with {{}} {{ d!(1); now() }}")),
        ("lost-name-of-the-arguments", W0408, format!("{NOW}macro_rules! d {{ ($n:ident, $e:expr_2021) => {{ fn $n() -> u32 {{ $e }} }}; }}\nfn f() -> u32 with {{}} {{ d!(now, 1); now() }}")),
        ("lost-in-a-called-macro", W0408, format!("{NOW}{}macro_rules! top {{ () => {{ d!(1); }}; }}\nfn f() -> u32 with {{}} {{ top!(); now() }}", LOST)),
        ("lost-macro-of-the-rules", W0408, format!("{NOW}macro_rules! low {{ () => {{ fn now() -> u32 {{ 1 }} }}; }}\nmacro_rules! d {{ ($e:expr_2021) => {{ low!(); let _ = $e; }}; }}\nfn f() -> u32 with {{}} {{ d!(1); now() }}")),
        ("lost-in-a-mod", W0408, format!("{}fn f() -> u32 with {{}} {{ mod c {{ d!(1); }} c::now() }}", LOST.replace("fn", "pub fn"))),
        ("lost-member", W0408, format!("{LOST}fn f() -> u32 with {{}} {{ struct S; impl S {{ d!(1); }} S::now() }}")),
        ("lost-in-an-argument", BOTH, format!("{LOST}fn f() with {{}} {{ println!(\"{{}}\", {{ d!(1); now() }}); }}")),
        ("lost-in-a-contract", W0408, format!("{NOW}{LOST}fn f(n: u32) -> u32 with {{}} requires n == ({{ d!(1); now() }}) {{ n }}")),
        ("lost-in-a-block-of-the-code", W0408, format!("{NOW}{LOST}macro_rules! top {{ () => {{ fn g() -> u32 {{ d!(1); now() }} }}; }}\nfn f() -> u32 with {{}} {{ top!(); g() }}")),
        // Every other name is still checked, and so are all the rules of the macro.
        ("lost-another-name", BOTH, format!("{NOW}{}fn f() -> u32 with {{}} {{ d!(1); now() + other() }}", LOST.replace("now", "other"))),
        ("lost-effect", BOTH, "macro_rules! d { ($e:expr_2021) => { fn go() -> u32 { let _ = std::time::Instant::now(); $e } }; }\nfn f() -> u32 with {} { d!(1); go() }".to_string()),
        ("lost-outside-its-block", BOTH, format!("{NOW}{LOST}fn f() -> u32 with {{}} {{ {{ d!(1); let _ = now(); }} now() }}")),
        ("lost-type-in-a-pointer", BOTH, "macro_rules! d { ($e:expr_2021) => { fn go() -> u32 { let _: Option<*const std::time::Instant> = None; $e } }; }\nfn f() with {} { d!(1); let _ = std::time::Instant::now(); let _ = go(); }".to_string()),
        ("lost-over-a-glob", W0408, format!("{}{LOST}fn f() -> u32 with {{}} {{ #[allow(unused_imports)] use m::*; d!(1); now() }}", M.replace("go", "now"))),
        // It does not shadow a variable, whose namespace is not known.
        ("lost-beside-a-variable", W0408, "#[linear]\nstruct T { id: u32 }\nfn make() -> T { T { id: 1 } }\nfn spend(t: T) { let T { id: _ } = t; }\nmacro_rules! d { ($e:expr_2021) => { mod go {} let _ = $e; }; }\nfn f() { let go = make(); { d!(1); spend(go); } }".to_string()),
    ]);
}

#[test]
fn a_call_that_generates_no_item_is_no_warning() {
    assert_codes(&[
        ("no-item", &[], "macro_rules! d { ($e:expr_2021) => { let _ = $e; }; }\nfn f() with {} { d!(1); }".to_string()),
        ("no-statement", &[], "macro_rules! d { ($e:expr_2021) => { $e + 1 }; }\nfn f() -> u32 with {} { let n = d!(1); n }".to_string()),
        ("quoted", &[], format!("{LOST}fn f() -> &'static str with {{}} {{ stringify!({{ d!(1); }}) }}")),
        // The macro of the other module is not in scope: this is the one of `std`.
        ("guessed", &[], "mod t { macro_rules! thread_local { (own) => { pub fn x() {} }; } thread_local!(own); }\nfn f() -> u32 with {} { thread_local! { static N: u32 = 1; } t::x(); 1 }".to_string()),
    ]);
}

#[test]
fn the_warning_has_the_line_and_the_macro_and_is_given_once() {
    let src = format!(
        "#[cfg(unix)] fn a() {{}}\n#[cfg(windows)] fn b() {{}}\n{LOST}macro_rules! top {{ () => {{ d!(1); }}; }}\n\
         fn f() -> u32 with {{}} {{\n    top!();\n    now()\n}}\n\
         fn g() -> u32 with {{}} {{\n    macro_rules! id {{ ($b:block) => {{ $b }}; }}\n    id!({{\n        d!(1);\n        now()\n    }})\n}}\nfn main() {{}}\n"
    );
    let (output, codes) = check("warned", &src);
    assert_eq!(codes, W0408, "{output}");
    assert_eq!(output.matches("warning[W0408]").count(), 2, "{output}");
    let why = "is not expanded, because the macro uses syntax that rsfx does not support: what uses an item that it generates is not checked";
    for expected in [
        format!("warning[W0408] main.rsfx:6: the call of `d!` {why} (in the expansion of `top!`)"),
        format!("warning[W0408] main.rsfx:12: the call of `d!` {why}\n"),
    ] {
        assert!(output.contains(&expected), "{expected}\n{output}");
    }
}

/// The limits are not those of a call in a module.
#[test]
fn the_warning_names_the_limits_of_a_call_in_a_body() {
    let deep = format!(
        "macro_rules! d {{ () => {{ fn go() {{}} }}; ($h:tt $($t:tt)*) => {{ d!($($t)*); }}; }}\nfn f() {{ d!({}); go() }}",
        "a ".repeat(140)
    );
    let names: String = (0..1001).map(|at| format!("a{at} ")).collect();
    let many = format!(
        "macro_rules! low {{ ($n:ident) => {{ fn $n() {{}} }}; }}\nmacro_rules! d {{ ($($n:ident)*) => {{ $(low!($n);)* }}; }}\nfn f() {{ d!({names}); a0() }}"
    );
    for (name, src, why) in [
        ("deep", deep, "macro calls are nested more than 128 deep"),
        ("many", many, "it leads to more than 1000 macro calls"),
    ] {
        let (output, _) = check(
            name,
            &format!("#![allow(dead_code)]\n{src}\nfn main() {{}}\n"),
        );
        let expected = format!("the call of `d!` is not expanded, because {why}: what uses");
        assert!(output.contains(&expected), "{name}: {output}");
        assert!(!output.contains("in the expansion of"), "{name}: {output}");
    }
}

/// A call in the place of an item that the expansion of the program left as it is.
#[test]
fn an_unexpanded_call_of_a_module_is_warned_about_once() {
    let src = "macro_rules! d { ($e:expr_2021) => { static mut N: u32 = $e; }; }\nd!(1);\nfn f() -> u32 with {} { unsafe { N } }\nfn main() {}\n";
    let (output, codes) = check("module", src);
    assert_eq!(codes, W0408, "{output}");
    assert_eq!(output.matches("warning[W0408]").count(), 1, "{output}");
}

#[test]
fn an_error_names_the_item_at_its_use_and_the_macro_for_its_code() {
    let src = "macro_rules! d { () => { unsafe extern \"C\" { safe fn abs(n: i32) -> i32; } }; }\n\
               macro_rules! t { () => { fn go() { let _ = std::time::Instant::now(); } }; }\n\
               fn f(n: i32) -> i32 with {} {\n    d!();\n    abs(n)\n}\n\
               fn g() with {} {\n    t!();\n    go()\n}\nfn main() {}\n";
    let (output, codes) = check("lines", src);
    assert_eq!(codes, E0101, "{output}");
    assert_eq!(output.matches("error[E0101]").count(), 2, "{output}");
    for expected in [
        "main.rsfx:5: function `f` calls function `abs` requiring effect `Ffi`",
        "main.rsfx:8: function `g` calls function `std::time::Instant::now` requiring effect `Clock`",
        "(in the expansion of `t!`)",
    ] {
        assert!(output.contains(expected), "{expected}\n{output}");
    }
}

/// `rustc` rejects such a macro, and `rsfx` comes to an end.
#[test]
fn a_macro_without_end_ends() {
    for (name, rules) in [
        ("endless", "macro_rules! d { () => { fn a() {} d!(); }; }"),
        (
            "endless-through-another",
            "macro_rules! low { () => { fn a() {} }; }\nmacro_rules! d { () => { low!(); d!(); }; }",
        ),
        (
            "endless-with-more-arguments",
            "macro_rules! d { ($($t:tt)*) => { fn a() {} d!($($t)* a); }; }",
        ),
        (
            "endless-with-more-arguments-in-a-block",
            "macro_rules! d { ($($t:tt)*) => { { fn a() {} d!($($t)* a); } }; }",
        ),
    ] {
        let src = format!("{rules}\nfn f() {{ d!(); }}\nfn main() {{}}\n");
        let out = rsfx("check", name, &src);
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
    }
}

/// More calls inside one another than `rsfx` expands, each in a block that declares an item. All the
/// rules are read then, also in the scope of what they declare.
#[test]
fn a_macro_that_calls_itself_too_often_ends() {
    let calls = "x ".repeat(200);
    // Each of the arms leads to each other one.
    let arms =
        (0..6).map(|n| format!("(@{n} $($t:tt)*) => {{ {{ fn a{n}() {{}} d!($($t)*); }} }}; "));
    let arms: String = arms.collect();
    let cases = [
        (
            "deep",
            W0408,
            "macro_rules! d { () => {}; (x $($t:tt)*) => { fn a() {} { d!($($t)*); } }; }".to_string(),
        ),
        (
            "deep-effect",
            BOTH,
            "macro_rules! d { () => { now(); }; (x $($t:tt)*) => { fn a() {} { d!($($t)*); } }; }".to_string(),
        ),
        // `y` is the import only in the block of the other arm.
        (
            "deep-import",
            BOTH,
            "fn y() -> u32 { 1 }\nmacro_rules! d { () => { y(); }; (x $($t:tt)*) => { { use now as y; d!($($t)*); } }; }".to_string(),
        ),
        (
            "deep-import-through-another",
            BOTH,
            "fn y() -> u32 { 1 }\nmacro_rules! low { () => { y(); }; }\n\
             macro_rules! d { () => { low!(); }; (x $($t:tt)*) => { { fn y() -> u32 { 1 } e!($($t)*); } }; }\n\
             macro_rules! e { () => { low!(); }; (x $($t:tt)*) => { { use now as y; d!($($t)*); } }; }".to_string(),
        ),
        (
            "deep-arms",
            BOTH,
            format!("macro_rules! d {{ () => {{ now(); }}; {arms}(x $($t:tt)*) => {{ d!($($t)*); }}; }}"),
        ),
    ];
    for (name, expected, rules) in cases {
        let src = format!(
            "#![recursion_limit = \"512\"]\n{NOW}{rules}\nfn f() with {{}} {{ d!({calls}); }}\nfn main() {{}}\n"
        );
        let (output, codes) = check(&format!("often-{name}"), &src);
        assert_eq!(codes, expected, "{name}: {output}");
    }
}

/// A generated function takes no capability, unlike the one of its name in the module.
#[test]
fn a_call_of_a_generated_function_passes_no_capability() {
    let src = "#[effect]\ntrait Store { fn put(&self, n: u32); }\n\
               fn put(n: u32) with { Store } { Store::put(n) }\n\
               macro_rules! d { () => { fn put(n: u32) -> u32 { n + 1 } }; }\n\
               fn f() -> u32 with {} {\n    d!();\n    put(1)\n}\n\
               fn main() with { Console } { println!(\"{}\", f()); }\n";
    let out = rsfx("run", "capability", src);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(String::from_utf8(out.stdout).unwrap().trim(), "2");
}
