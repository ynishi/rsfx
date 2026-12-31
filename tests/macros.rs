//! Integration tests for the program's own `macro_rules!`: the expansion of a call is checked as if
//! it were written at the call site.

use std::collections::BTreeSet;
use std::path::Path;
use std::process::Command;

/// Runs `rsfx check` on `src`. Returns whether it succeeds, and its output.
fn check(name: &str, src: &str) -> (bool, String) {
    run("check", name, src)
}

fn run(command: &str, name: &str, src: &str) -> (bool, String) {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("macros")
        .join(name);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("main.rsfx"), src).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .current_dir(dir)
        .args(["--work-dir", "work", command, "main.rsfx"])
        .output()
        .unwrap();
    let text = [out.stdout, out.stderr].concat();
    (out.status.success(), String::from_utf8(text).unwrap())
}

/// The error codes in `output`, sorted.
fn errors(output: &str) -> Vec<&str> {
    let mut codes: Vec<&str> = output
        .lines()
        .filter_map(|line| line.strip_prefix("error[")?.split(']').next())
        .collect();
    codes.sort_unstable();
    codes
}

/// The line numbers of the errors in `output`, sorted.
fn lines_of(output: &str) -> Vec<usize> {
    let mut lines: Vec<usize> = output
        .lines()
        .filter(|line| line.starts_with("error["))
        .map(|line| line.split(':').nth(1).unwrap().parse().unwrap())
        .collect();
    lines.sort_unstable();
    lines
}

/// The line numbers of the lines of `src` that end with `// SAID`.
fn marked(src: &str) -> Vec<usize> {
    let lines = src.lines().enumerate();
    lines
        .filter(|(_, line)| line.trim_end().ends_with("// SAID"))
        .map(|(at, _)| at + 1)
        .collect()
}

/// Checks `src` and asserts that each marked line has one error of `code` and that there is no other
/// error.
fn assert_errors_at(name: &str, src: &str, code: &str) -> String {
    let (ok, output) = check(name, src);
    let lines = marked(src);
    assert!(!lines.is_empty(), "nothing is marked: {name}");
    assert_eq!(errors(&output), vec![code; lines.len()], "{name}: {output}");
    assert_eq!(lines_of(&output), lines, "{name}: {output}");
    assert!(!ok, "{name}: {output}");
    output
}

fn accepted(name: &str, src: &str) {
    let (ok, output) = check(name, src);
    assert!(ok && errors(&output).is_empty(), "{name}: {output}");
}

/// A program in which `declare!(given)` expands to `item`; the rule of `declare!` has the matcher
/// `args`.
fn declared(args: &str, item: &str, given: &str) -> String {
    format!(
        "macro_rules! declare {{\n    ({args}) => {{\n        {item}\n    }};\n}}\ndeclare!({given});\n"
    )
}

fn expanded_from_macro(item: &str) -> String {
    declared("", item, "")
}

const COUNTS: &str = "std::sync::atomic::AtomicU64";
const ADD: &str = "fetch_add(1, std::sync::atomic::Ordering::SeqCst)";
const CLOCK: &str = "#[effect]\ntrait Tick { fn now(&self) -> u64; }\n";
const NOW: &str = "std::time::SystemTime::now().elapsed().map_or(0, |d| d.as_secs())";

/// Pairs of equivalent programs: one uses a macro, the other has its expansion written out.
fn pairs() -> Vec<(&'static str, String, String)> {
    let mut pairs = Vec::new();
    let mut pair =
        |name, with_macro: String, expanded: String| pairs.push((name, with_macro, expanded));

    // The items a macro generates, and the code that follows them.
    for (name, item, rest) in [
        (
            "static",
            format!("static COUNT: {COUNTS} = {COUNTS}::new(0);"),
            format!("fn f() -> u64 with {{}} {{ COUNT.{ADD} }}"),
        ),
        (
            "static-constant",
            "static N: u32 = 1;".to_string(),
            "fn f() -> u32 with {} { N }".to_string(),
        ),
        (
            "fn-prints",
            "fn say() { println!(\"x\"); }".to_string(),
            String::new(),
        ),
        (
            "fn-pure",
            "fn two() -> u32 { 2 }".to_string(),
            "fn f() -> u32 with {} { two() }".to_string(),
        ),
        (
            "mod-prints",
            "mod inner { pub fn say() { println!(\"x\"); } }".to_string(),
            String::new(),
        ),
        (
            "mod-extern",
            "mod c { unsafe extern \"C\" { pub safe fn abs(n: i32) -> i32; } }".to_string(),
            "fn f() -> i32 with {} { c::abs(1) }".to_string(),
        ),
        (
            "extern-fn",
            "unsafe extern \"C\" { fn abs(n: i32) -> i32; }".to_string(),
            "fn f() -> i32 with {} { unsafe { abs(1) } }".to_string(),
        ),
        (
            "use-std",
            "use std::time::SystemTime as Now;".to_string(),
            "fn f() with {} { let _ = Now::now(); }".to_string(),
        ),
        (
            "const-init",
            "const N: u32 = 1;\nstatic S: fn() = say;\nfn say() {}".to_string(),
            String::new(),
        ),
        (
            "thread-local",
            "thread_local! { static T: std::cell::Cell<u32> = std::cell::Cell::new(0); }"
                .to_string(),
            "fn f() -> u32 with {} { T.with(|t| t.get()) }".to_string(),
        ),
    ] {
        pair(
            name,
            format!("{}{rest}", expanded_from_macro(&item)),
            format!("{item}\n{rest}"),
        );
    }

    // A name passed to the macro.
    let counter = format!("static $n: {COUNTS} = {COUNTS}::new(0);");
    let hits = format!("static HITS: {COUNTS} = {COUNTS}::new(0);");
    for (name, rest) in [
        ("static-named-only", String::new()),
        (
            "static-named-used",
            format!("fn f() -> u64 with {{ Static }} {{ HITS.{ADD} }}"),
        ),
        (
            "static-named-bad",
            format!("fn f() -> u64 with {{}} {{ HITS.{ADD} }}"),
        ),
    ] {
        pair(
            name,
            format!("{}{rest}", declared("$n:ident", &counter, "HITS")),
            format!("{hits}\n{rest}"),
        );
    }
    let next = format!("{counter}\nfn next() -> u64 {{ $n.{ADD} }}");
    pair(
        "fn-uses-static",
        declared("$n:ident", &next, "HITS"),
        format!("{hits}\nfn next() -> u64 {{ HITS.{ADD} }}"),
    );

    // A type named by the macro argument.
    for (name, item, plain, rest) in [
        (
            "type-drop",
            "struct $n(u32);\nimpl Drop for $n { fn drop(&mut self) {} }",
            "struct Key(u32);\nimpl Drop for Key { fn drop(&mut self) {} }",
            "fn f() -> u32 with {} { let k = Key(1); k.0 }",
        ),
        (
            "type-method-named-as-std",
            "struct $n(u32);\nimpl $n { fn elapsed(&self) -> u32 { self.0 } }",
            "struct Key(u32);\nimpl Key { fn elapsed(&self) -> u32 { self.0 } }",
            "fn f(k: &Key) -> u32 with {} { k.elapsed() }",
        ),
    ] {
        pair(
            name,
            format!("{}{rest}", declared("$n:ident", item, "Key")),
            format!("{plain}\n{rest}"),
        );
    }

    let handler = format!("impl Tick for Sys {{ fn now(&self) -> u64 {{ {NOW} }} }}");
    let calls = "fn f() -> u64 with { Tick } { Tick::now() }";
    pair(
        "handler",
        format!(
            "{CLOCK}struct Sys;\n{}{calls}",
            expanded_from_macro(&handler)
        ),
        format!("{CLOCK}struct Sys;\n{handler}\n{calls}"),
    );

    let up = "mod low { macro_rules! up { () => { use crate::Tick; }; }\nup!();\n\
              pub fn f() -> u64 with { Tick } { Tick::now() } }";
    let expanded = "mod low { use crate::Tick;\npub fn f() -> u64 with { Tick } { Tick::now() } }";
    pair(
        "use-effect",
        format!("{CLOCK}{up}"),
        format!("{CLOCK}{expanded}"),
    );

    let near = "mod low { pub fn f() {} }\nuse low::f;\n#[deps()]\nmod app {\n    use super::*;\n";
    pair(
        "deps-near",
        format!(
            "{near}    macro_rules! make {{ ($n:ident) => {{ fn $n() {{}} }}; }}\n    make!(f);\n    pub fn a() {{ f(); }}\n}}"
        ),
        format!("{near}    fn f() {{}}\n    pub fn a() {{ f(); }}\n}}"),
    );

    let deps = "mod low { pub fn f() {} }\n#[deps()]\nmod app {\n";
    pair(
        "deps-made",
        format!(
            "{deps}    macro_rules! make {{ () => {{ pub fn a() {{ crate::low::f(); }} }}; }}\n    make!();\n}}"
        ),
        format!("{deps}    pub fn a() {{ crate::low::f(); }}\n}}"),
    );

    let inner = "macro_rules! inner { ($n:ident) => { static mut $n: u32 = 0; }; }\n\
                 macro_rules! outer { ($n:ident) => { inner!($n); }; }\nouter!(COUNT);\n";
    let read = "fn f() -> u32 with {} { unsafe { COUNT } }";
    pair(
        "nested-macro",
        format!("{inner}{read}"),
        format!("static mut COUNT: u32 = 0;\n{read}"),
    );

    let ceiling = "#[allow_effects()]\nmod app {\n";
    pair(
        "ceiling",
        format!(
            "{ceiling}    macro_rules! make {{ () => {{ pub fn say() {{ println!(\"x\"); }} }}; }}\n    make!();\n}}"
        ),
        format!("{ceiling}    pub fn say() {{ println!(\"x\"); }}\n}}"),
    );

    // A macro call in member position of a block.
    let port = "fn at(&self, t: &dyn Tick) -> u64 { t.now() }";
    for (name, before, head, members, rest) in [
        ("impl-port", CLOCK, "impl S", port, ""),
        (
            "trait-port",
            CLOCK,
            "trait At",
            "fn at(&self, t: &dyn Tick) -> u64;",
            "",
        ),
        (
            "impl-prints",
            "",
            "impl S",
            "fn say() { println!(\"x\"); }",
            "",
        ),
        (
            "trait-prints",
            "",
            "trait Say",
            "fn say() { println!(\"x\"); }",
            "",
        ),
        (
            "impl-allocates",
            "",
            "impl S",
            "fn all() -> Vec<u8> { vec![1u8] }",
            "#[no_alloc]\nfn f() { S::all(); }",
        ),
        (
            "extern-block",
            "",
            "unsafe extern \"C\"",
            "safe fn abs(n: i32) -> i32;",
            "fn f() -> i32 with {} { abs(1) }",
        ),
        // The caller resolves the method on the concrete type.
        (
            "handler-called",
            CLOCK,
            "impl Tick for S",
            "fn now(&self) -> u64 { 1 }",
            "fn f(s: &S) -> u64 with {} { s.now() }",
        ),
    ] {
        pair(
            name,
            format!(
                "{before}struct S;\nmacro_rules! m {{ () => {{ {members} }}; }}\n{head} {{ m!(); }}\n{rest}"
            ),
            format!("{before}struct S;\n{head} {{ {members} }}\n{rest}"),
        );
    }

    let read = "#[cfg(unix)]\nfn f() -> u32 with {} { unsafe { N } }";
    pair(
        "cfg-call",
        format!(
            "macro_rules! declare {{ () => {{ static mut N: u32 = 0; }}; }}\n#[cfg(unix)]\ndeclare!();\n{read}"
        ),
        format!("#[cfg(unix)]\nstatic mut N: u32 = 0;\n{read}"),
    );

    pairs
}

#[test]
fn macro_expansion_is_checked_like_handwritten_code() {
    let mut mismatches = Vec::new();
    for (name, with_macro, expanded) in pairs() {
        let (macro_ok, macro_output) = check(
            &format!("{name}-macro"),
            &format!("{with_macro}\n\nfn main() {{}}\n"),
        );
        let (ok, output) = check(
            &format!("{name}-written"),
            &format!("{expanded}\n\nfn main() {{}}\n"),
        );
        if (macro_ok, errors(&macro_output)) != (ok, errors(&output)) {
            mismatches.push(format!(
                "{name}\n--- with the macro:\n{macro_output}--- written out:\n{output}"
            ));
        }
    }
    assert!(mismatches.is_empty(), "{}", mismatches.join("\n"));
}

#[test]
fn diagnostic_in_an_expansion_is_reported_once_at_the_call_line() {
    let output = assert_errors_at(
        "said",
        r#"
macro_rules! declare {
    () => {
        fn say() {
            println!("x");
        }
    };
}

declare!(); // SAID

fn main() {}
"#,
        "E0101",
    );
    assert!(
        output.contains(" (in the expansion of `declare!`)"),
        "{output}"
    );
}

#[test]
fn multi_line_literal_does_not_shift_the_call_line() {
    assert_errors_at(
        "lines-effect",
        r#"
macro_rules! declare {
    () => {
        fn say() {
            let _ = "one
two
three";
            println!("x");
        }
    };
}

declare!(); // SAID

fn main() {}
"#,
        "E0101",
    );
    assert_errors_at(
        "lines-alloc",
        r#"
#[no_alloc]
mod low {
    macro_rules! declare {
        () => {
            pub fn held() {
                let _ = "one
two
three";
                let _ = vec![1u8];
            }
        };
    }

    declare!(); // SAID
}

fn main() {}
"#,
        "E0404",
    );
}

#[test]
fn macro_names_resolve_as_in_rustc() {
    accepted(
        "two-modules",
        r#"
mod a {
    macro_rules! make { () => { pub static N: u32 = 1; }; }
    make!();
    pub fn f() -> u32 with {} { N }
}
mod b {
    macro_rules! make { () => { pub static mut N: u32 = 1; }; }
    make!();
    pub fn f() -> u32 with { Static } { unsafe { N } }
}
fn main() { a::f(); }
"#,
    );
    assert_errors_at(
        "two-modules-hole",
        r#"
mod a {
    macro_rules! make { () => { pub static mut N: u32 = 1; }; }
    make!();
    pub fn f() -> u32 with {} { unsafe { N } } // SAID
}
mod b {
    macro_rules! make { () => { pub static N: u32 = 1; }; }
    make!();
}
fn main() { a::f(); }
"#,
        "E0101",
    );
    accepted(
        "inner-shadows",
        r#"
macro_rules! make { () => { pub static mut N: u32 = 1; }; }
mod a {
    macro_rules! make { () => { pub static N: u32 = 1; }; }
    make!();
    pub fn f() -> u32 with {} { N }
}
make!();
fn main() { a::f(); }
"#,
    );
    assert_errors_at(
        "macro-use-mod",
        r#"
#[macro_use]
mod m { macro_rules! make { () => { static mut N: u32 = 1; }; } }
make!();
fn f() -> u32 with {} { unsafe { N } } // SAID
fn main() {}
"#,
        "E0101",
    );
    assert_errors_at(
        "macro-use-later",
        r#"
macro_rules! make { () => { static N: u32 = 1; }; }
#[macro_use]
mod m { macro_rules! make { () => { static mut N: u32 = 2; }; } }
make!();
fn f() -> u32 with {} { unsafe { N } } // SAID
fn main() {}
"#,
        "E0101",
    );
    assert_errors_at(
        "defined-again",
        r#"
macro_rules! make { () => { static mut N: u32 = 1; }; }
make!();
macro_rules! make { () => { static M: u32 = 2; }; }
make!();
fn f() -> u32 with {} { unsafe { N } } // SAID
fn g() -> u32 with {} { M }
fn main() {}
"#,
        "E0101",
    );
}

#[test]
fn macro_call_in_a_body_resolves_from_its_module() {
    accepted(
        "expr-two-modules",
        r#"
mod a {
    macro_rules! say { () => { 1 }; }
    pub fn f() -> u32 with {} { say!() }
}
mod b {
    macro_rules! say { () => { println!("x") }; }
    pub fn f() with { Console } { say!() }
}
fn main() { a::f(); }
"#,
    );
    assert_errors_at(
        "expr-two-modules-hole",
        r#"
mod a {
    macro_rules! say { () => { println!("x") }; }
    pub fn f() with {} { say!() } // SAID
}
mod b {
    macro_rules! say { () => { 1 }; }
    pub fn f() -> u32 with {} { say!() }
}
fn main() { a::f(); }
"#,
        "E0101",
    );
}

#[test]
fn nested_macro_call_resolves_at_the_outer_call_site() {
    for (name, first, second) in [
        ("call-site-first", r#"println!("x")"#, "()"),
        ("call-site-second", "()", r#"println!("x")"#),
    ] {
        let marker = |rules: &str| if rules == "()" { "" } else { " // SAID" };
        let src = format!(
            "macro_rules! outer {{ () => {{ say!() }}; }}\n\
             mod a {{\n    macro_rules! say {{ () => {{ {first} }}; }}\n    pub fn f() with {{}} {{ outer!() }}{}\n}}\n\
             mod b {{\n    macro_rules! say {{ () => {{ {second} }}; }}\n    pub fn g() with {{}} {{ outer!() }}{}\n}}\n\
             fn main() {{}}\n",
            marker(first),
            marker(second),
        );
        assert_errors_at(name, &src, "E0101");
    }
}

#[test]
fn macro_defined_by_a_macro_is_expanded() {
    assert_errors_at(
        "made-prints",
        r#"
macro_rules! outer { () => { macro_rules! inner { () => { println!("x") }; } }; }
outer!();
fn f() with {} { inner!() } // SAID
fn main() {}
"#,
        "E0101",
    );
    assert_errors_at(
        "made-static",
        r#"
macro_rules! outer { () => { macro_rules! inner { () => { static mut N: u32 = 0; }; } }; }
outer!();
inner!();
fn f() -> u32 with {} { unsafe { N } } // SAID
fn main() {}
"#,
        "E0101",
    );
    assert_errors_at(
        "made-allocates",
        r#"
macro_rules! outer { () => { macro_rules! inner { () => { vec![1u8] }; } }; }
outer!();
#[no_alloc]
fn f() { let _ = inner!(); } // SAID
fn main() {}
"#,
        "E0404",
    );
}

#[test]
fn macro_defined_by_a_macro_resolves_from_other_modules() {
    let exporting_module = |rules: &str| {
        format!(
            "mod a {{\n    macro_rules! outer {{ () => {{ macro_rules! inner {{ () => {{ {rules} }}; }} pub(crate) use inner; }}; }}\n    outer!();\n}}\n"
        )
    };
    let prints = exporting_module("println!(\"x\")");
    assert_errors_at(
        "made-elsewhere-prints",
        &format!(
            "{prints}mod b {{ pub fn f() with {{}} {{ crate::a::inner!() }} }} // SAID\nfn main() {{}}\n"
        ),
        "E0101",
    );
    let allocates = exporting_module("vec![1u8]");
    assert_errors_at(
        "made-elsewhere-allocates",
        &format!(
            "{allocates}mod b {{\n    #[no_alloc]\n    pub fn f() {{ let _ = crate::a::inner!(); }} // SAID\n}}\nfn main() {{}}\n"
        ),
        "E0404",
    );
    let mutable_static = exporting_module("static mut N: u32 = 0;");
    let calls = "mod b {\n    crate::a::inner!();\n    pub fn f() -> u32 with {} { unsafe { N } } // SAID\n}\n";
    for (name, src) in [
        (
            "made-elsewhere-static",
            format!("{mutable_static}{calls}fn main() {{}}\n"),
        ),
        // The call precedes the macro call that defines the macro.
        (
            "made-later-static",
            format!("{calls}{mutable_static}fn main() {{}}\n"),
        ),
    ] {
        assert_errors_at(name, &src, "E0101");
    }
    // Without the `#[macro_use]`, the call would resolve to the last `say` of the program.
    assert_errors_at(
        "made-macro-use-mod",
        r#"
macro_rules! m { () => { #[macro_use] mod inner { macro_rules! say { () => { println!("x") }; } } }; }
m!();
fn f() with {} { say!() } // SAID
mod z { macro_rules! say { () => { () }; } }
fn main() {}
"#,
        "E0101",
    );
}

#[test]
fn macro_path_resolves_to_the_module_it_names_not_a_closer_definition() {
    assert_errors_at(
        "path-prints",
        r#"
mod b {
    macro_rules! say { () => { () }; }
    pub fn g() with {} { say!() }
    pub fn f() with {} { crate::a::say!() } // SAID
}
mod a { macro_rules! say { () => { println!("x") }; } pub(crate) use say; }
fn main() {}
"#,
        "E0101",
    );
    accepted(
        "path-quiet",
        r#"
mod b {
    macro_rules! say { () => { println!("x") }; }
    pub fn g() with { Console } { say!() }
    pub fn f() with {} { crate::a::say!() }
}
mod a { macro_rules! say { () => { () }; } pub(crate) use say; }
fn main() {}
"#,
    );
    assert_errors_at(
        "path-allocates",
        r#"
mod b {
    macro_rules! make { () => { () }; }
    pub fn g() { make!() }
    #[no_alloc]
    pub fn f() { let _ = crate::a::make!(); } // SAID
}
mod a { macro_rules! make { () => { vec![1u8] }; } pub(crate) use make; }
fn main() {}
"#,
        "E0404",
    );
    assert_errors_at(
        "path-makes",
        r#"
mod a { macro_rules! make { () => { static mut N: u32 = 1; }; } pub(crate) use make; }
mod b {
    macro_rules! make { () => { static M: u32 = 1; }; }
    make!();
    crate::a::make!();
    pub fn f() -> u32 with {} { unsafe { N } } // SAID
    pub fn g() -> u32 with {} { M }
}
fn main() {}
"#,
        "E0101",
    );
    assert_errors_at(
        "path-of-crate-in-rules",
        r#"
#[macro_export]
macro_rules! helper { () => { println!("x") }; }
#[macro_export]
macro_rules! log { () => { $crate::helper!() }; }
mod b {
    macro_rules! helper { () => { () }; }
    pub fn g() with {} { helper!() }
    pub fn f() with {} { log!() } // SAID
}
fn main() {}
"#,
        "E0101",
    );
    // A `#[macro_export]` macro is called through the crate root, wherever it is defined.
    assert_errors_at(
        "path-exported",
        r#"
mod a { #[macro_export] macro_rules! make { () => { static mut N: u32 = 1; }; } }
mod b {
    crate::make!();
    pub fn f() -> u32 with {} { unsafe { N } } // SAID
}
fn main() {}
"#,
        "E0101",
    );
}

#[test]
fn same_named_macros_called_by_the_rules_of_another_are_both_expanded() {
    assert_errors_at(
        "rules-of-both",
        r#"
mod a { macro_rules! say { () => { () }; } pub(crate) use say; }
mod b { macro_rules! say { () => { println!("x") }; } pub(crate) use say; }
macro_rules! both { () => { { crate::a::say!(); crate::b::say!(); } }; }
fn f() with {} { both!() } // SAID
fn main() {}
"#,
        "E0101",
    );
    assert_errors_at(
        "rules-of-both-allocate",
        r#"
mod a { macro_rules! say { () => { crate::b::say!() }; } pub(crate) use say; }
mod b { macro_rules! say { () => { vec![1u8] }; } pub(crate) use say; }
#[no_alloc]
fn f() { let _ = crate::a::say!(); } // SAID
fn main() {}
"#,
        "E0404",
    );
}

#[test]
fn module_rules_apply_to_a_mod_generated_by_a_macro() {
    assert_errors_at(
        "no-alloc-made-mod",
        r#"
#[no_alloc]
mod low {
    macro_rules! m { () => { pub mod inner { pub fn f() { let _ = vec![1u8]; } } }; }
    m!(); // SAID
}
fn main() {}
"#,
        "E0404",
    );
    assert_errors_at(
        "ceiling-made-mod",
        r#"
#[effect]
trait Tick { fn now(&self) -> u64; }
#[allow_effects()]
mod low {
    macro_rules! m { () => { pub mod inner { pub fn f(t: &dyn crate::Tick) -> u64 { t.now() } } }; }
    m!(); // SAID
}
fn main() {}
"#,
        "E0401",
    );
}

#[test]
fn macro_call_in_an_impl_is_expanded_by_the_matching_rule() {
    // Nothing uses the names that appear in the call and in the other rules.
    accepted(
        "in-impl-named-as-static",
        r#"
static hits: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
struct S { hits: u64 }
macro_rules! getter { ($n:ident) => { fn $n(&self) -> u64 { self.$n } }; }
impl S { getter!(hits); }
fn main() {}
"#,
    );
    accepted(
        "in-impl-other-rule",
        r#"
struct S;
macro_rules! m { (loud) => { fn say() { println!("x"); } }; (quiet) => { fn say() {} }; }
impl S { m!(quiet); }
fn main() {}
"#,
    );
}

#[test]
fn code_after_a_member_macro_call_keeps_its_line() {
    assert_errors_at(
        "in-trait-lines",
        r#"
macro_rules! m { ($e:literal) => { fn quiet() -> u32 { $e } }; }
trait Say {
    m!(
        1
    );
    fn loud() {
        println!("x"); // SAID
    }
}
fn main() {}
"#,
        "E0101",
    );
}

#[test]
fn each_macro_call_among_members_is_expanded_in_place() {
    assert_errors_at(
        "in-trait-two-calls",
        r#"
macro_rules! m { ($n:ident) => { fn $n() -> u32 { 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 } }; }
trait Say {
    m!(one);
    m!(two);
    fn loud() {
        println!("x"); // SAID
    }
    m!(three);
}
fn main() {}
"#,
        "E0101",
    );
}

#[test]
fn an_error_in_a_macro_generated_method_names_the_macro() {
    let output = assert_errors_at(
        "in-impl-named",
        r#"
struct S;
macro_rules! m { () => { fn say() { println!("x"); } }; }
impl S {
    m!(); // SAID
    fn n(&self) -> u32 ensures result == 1 { 1 }
}
fn main() {}
"#,
        "E0101",
    );
    assert!(output.contains(" (in the expansion of `m!`)"), "{output}");
}

#[test]
fn a_path_does_not_resolve_to_a_macro_defined_in_the_body() {
    assert_errors_at(
        "path-over-local",
        r#"
mod a { macro_rules! say { () => { println!("x") }; } pub(crate) use say; }
fn f() with {} {
    macro_rules! say { () => { () }; }
    say!();
    crate::a::say!(); // SAID
}
fn main() {}
"#,
        "E0101",
    );
}

#[test]
fn macro_generated_members_are_checked_for_no_alloc_and_ffi() {
    assert_errors_at(
        "in-impl-allocates",
        r#"
#[no_alloc]
mod low {
    pub struct S;
    macro_rules! m { () => { pub fn v() -> Vec<u8> { vec![1u8] } }; }
    impl S { m!(); } // SAID
}
fn main() {}
"#,
        "E0404",
    );
    let output = assert_errors_at(
        "in-extern",
        r#"
macro_rules! m { () => { safe fn abs(n: i32) -> i32; }; }
unsafe extern "C" { m!(); }
fn f() -> i32 with {} { abs(1) } // SAID
fn main() {}
"#,
        "E0101",
    );
    assert!(output.contains("`Ffi`"), "{output}");
}

#[test]
fn unexpanded_macro_call_in_an_effect_trait_is_not_the_operation_of_that_name() {
    // `rsfx` does not expand a macro with an `expr_2021` matcher: the call remains, and is analyzed as
    // one value named after the macro, not as the operation `say`.
    accepted(
        "in-effect-trait",
        r#"
#[effect]
trait Tick { fn now(&self) -> u64; }
macro_rules! say { ($e:expr_2021) => { fn other(&self) -> u64 { println!("x"); $e } }; }
#[effect]
trait Shout {
    say!(1);
    fn say(&self) -> u64 with { Tick } { Tick::now() }
}
fn main() {}
"#,
    );
}

#[test]
fn macro_call_in_an_impl_or_trait_is_checked() {
    const SAY: &str = "struct S;\nmacro_rules! m { () => { fn say() { println!(\"x\"); } }; }\n";
    assert_errors_at(
        "in-impl",
        &format!("{SAY}impl S {{ m!(); }} // SAID\nfn main() {{}}\n"),
        "E0101",
    );
    assert_errors_at(
        "in-made-impl",
        &format!(
            "{SAY}macro_rules! declare {{ () => {{ impl S {{ m!(); }} }}; }}\ndeclare!(); // SAID\nfn main() {{}}\n"
        ),
        "E0101",
    );
    assert_errors_at(
        "in-trait",
        &format!("{SAY}trait Say {{\n    m!(); // SAID\n}}\nfn main() {{}}\n"),
        "E0101",
    );
}

#[test]
fn macro_call_in_a_handler_impl_generates_its_methods() {
    let clock = format!(
        "#[effect]\ntrait Tick {{\n    fn now(&self) -> u64;\n    fn zero(&self) -> u64;\n}}\nstruct Sys;\n\
         macro_rules! m {{ () => {{ fn now(&self) -> u64 {{ {NOW} }} }}; }}\n"
    );
    // rsfx rewrites a block with an `ensures` itself.
    let block =
        "impl Tick for Sys {\n    m!();\n    fn zero(&self) -> u64 ensures result == 0 { 0 }\n}\n";
    accepted("in-handler", &format!("{clock}{block}fn main() {{}}\n"));
    accepted(
        "in-made-handler",
        &format!(
            "{clock}macro_rules! declare {{ () => {{ impl Tick for Sys {{ m!(); fn zero(&self) -> u64 {{ 0 }} }} }}; }}\ndeclare!();\nfn main() {{}}\n"
        ),
    );
}

#[test]
fn of_two_cfg_alternative_statics_the_mutable_one_counts() {
    let immutable = "#[cfg(unix)]\n        static N: u32 = 1;";
    let mutable = "#[cfg(not(unix))]\n        static mut N: u32 = 1;";
    for (name, first, second) in [
        ("cfg-constant-first", immutable, mutable),
        ("cfg-state-first", mutable, immutable),
    ] {
        let src = format!(
            "{}fn f() -> u32 with {{}} {{ unsafe {{ N }} }} // SAID\nfn main() {{}}\n",
            expanded_from_macro(&format!("{first}\n        {second}"))
        );
        assert_errors_at(name, &src, "E0101");
    }
}

#[test]
fn macro_generated_code_is_checked_for_linearity_std_names_and_properties() {
    assert_errors_at(
        "linear-dropped",
        r#"
#[linear]
struct T { id: u32 }
macro_rules! h { () => { fn go(t: T) {} }; }
h!(); // SAID
fn main() {}
"#,
        "E0201",
    );
    assert_errors_at(
        "returns-linear",
        r#"
#[linear]
struct T { id: u32 }
macro_rules! h { () => { fn make() -> T { T { id: 1 } } }; }
h!();
fn f() { make(); } // SAID
fn main() {}
"#,
        "E0201",
    );
    accepted(
        "type-named-as-std",
        r#"
macro_rules! t { () => { pub struct Instant(u32); impl Instant { pub fn now() -> Self { Instant(1) } } }; }
t!();
fn f() with {} { let _ = Instant::now(); }
fn main() {}
"#,
    );
    accepted(
        "property",
        r#"
macro_rules! t { ($n:ident) => { #[derive(Clone, Debug, PartialEq)] pub struct $n(pub u32); }; }
t!(Id);
#[property]
fn same(a: Id) -> bool { a == a.clone() }
fn main() {}
"#,
    );
}

#[test]
fn property_input_can_be_a_macro_generated_type_but_not_one_in_a_generated_mod() {
    let run_property = |name: &str, item: &str| {
        let src = format!(
            "macro_rules! ids {{ () => {{ {item} }}; }}\nids!();\n#[property]\nfn same(a: ids::Id) -> bool {{ a == a.clone() }}\nfn main() {{}}\n"
        );
        run("test", name, &src)
    };
    let id = "#[derive(Clone, Debug, PartialEq)] pub struct Id(pub u32);";
    let (ok, output) = run_property("made-mod-type", &format!("pub mod ids {{ {id} }}"));
    // There is nowhere to write its generator: rsfx reports the skip, and nothing fails to compile.
    assert!(
        output.contains("SKIPPED same: cannot generate a value of type `ids::Id`"),
        "{output}"
    );
    assert!(!output.contains("error["), "{ok}: {output}");
    let src = format!(
        "mod ids {{\nmacro_rules! id {{ () => {{ {id} }}; }}\nid!();\n}}\n#[property]\nfn same(a: ids::Id) -> bool {{ a == a.clone() }}\nfn main() {{}}\n"
    );
    let (ok, output) = run("test", "made-type", &src);
    assert!(ok && output.contains("PASS same"), "{output}");
}

/// A rule about functions, in the module `app`.
struct FunctionRule {
    code: &'static str,
    /// The attribute of `app`, and what precedes it.
    before: &'static str,
    /// The items of `app` that the functions use.
    items: &'static str,
    violating: &'static str,
    conforming: &'static str,
    /// Whether it applies to a method without a visibility: one of a trait `impl`, and a default
    /// method of a trait.
    in_trait_impl: bool,
    in_trait: bool,
}

const FUNCTION_RULES: [FunctionRule; 4] = [
    FunctionRule {
        code: "E0403",
        before: "#[require_contracts]\n",
        items: "",
        violating: "pub fn one(n: u32) -> u32 { n }",
        conforming: "fn one(n: u32) -> u32 { n }",
        in_trait_impl: false,
        in_trait: false,
    },
    FunctionRule {
        code: "E0405",
        before: "#[owns(Order, Item)]\nmod order { pub struct Order { pub items: Vec<Item> } pub struct Item { pub n: u32 } }\n",
        items: "",
        violating: "pub fn one() -> crate::order::Item { crate::order::Item { n: 1 } }",
        conforming: "pub fn one(item: crate::order::Item) -> u32 { item.n }",
        in_trait_impl: true,
        in_trait: true,
    },
    FunctionRule {
        code: "E0408",
        before: "#[no_swallow]\n",
        items: "",
        violating: "pub fn one(r: Result<u32, String>) -> u32 { r.unwrap_or(0) }",
        conforming: "pub fn one(r: Result<u32, String>) -> Result<u32, String> { r }",
        in_trait_impl: true,
        in_trait: true,
    },
    FunctionRule {
        code: "E0410",
        before: "#[no_wildcard_match]\n",
        items: "pub enum E { A, B, C }",
        violating: "pub fn one(e: E) -> u32 { match e { E::A => 1, _ => 0 } }",
        conforming: "pub fn one(e: E) -> u32 { match e { E::A => 1, E::B | E::C => 0 } }",
        in_trait_impl: true,
        in_trait: true,
    },
];

impl FunctionRule {
    /// A program for each place where a macro can generate `func`, whose attributes are `attrs`. The
    /// line of the call is marked.
    fn programs(&self, attrs: &str, func: &str) -> Vec<(&'static str, String)> {
        let method = func.trim_start_matches("pub ");
        let signature = method.split(" {").next().unwrap();
        let declared = format!("pub trait Q {{ {attrs} {signature}; }}");
        let mut places = vec![
            ("fn", "", format!("{attrs} {func}"), "m!(); // SAID"),
            (
                "mod",
                "",
                format!("pub mod inner {{ use super::*; {attrs} {func} }}"),
                "m!(); // SAID",
            ),
            (
                "impl",
                "",
                format!("impl S {{ {attrs} {func} }}"),
                "m!(); // SAID",
            ),
            (
                "impl-member",
                "",
                format!("{attrs} {func}"),
                "impl S {\nm!(); // SAID\n}",
            ),
        ];
        if self.in_trait_impl {
            places.push((
                "trait-impl",
                &declared,
                format!("impl Q for S {{ {attrs} {method} }}"),
                "m!(); // SAID",
            ));
            places.push((
                "trait-impl-member",
                &declared,
                format!("{attrs} {method}"),
                "impl Q for S {\nm!(); // SAID\n}",
            ));
        }
        if self.in_trait {
            places.push((
                "trait-member",
                "",
                format!("{attrs} {method}"),
                "pub trait R {\nm!(); // SAID\n}",
            ));
        }
        let programs = places.into_iter().map(|(place, declared, rules, call)| {
            let src = format!(
                "{}mod app {{\n{}\npub struct S;\n{declared}\nmacro_rules! m {{ () => {{ {rules} }}; }}\n{call}\n}}\nfn main() {{}}\n",
                self.before, self.items
            );
            (place, src)
        });
        programs.collect()
    }
}

#[test]
fn function_rules_apply_to_what_a_macro_generates() {
    for rule in &FUNCTION_RULES {
        let code = rule.code;
        for (place, src) in rule.programs("", rule.violating) {
            let output = assert_errors_at(&format!("rule-{code}-{place}"), &src, code);
            assert!(
                output.contains("(in the expansion of `m!`)"),
                "{code} {place}: {output}"
            );
            assert_eq!(
                output.contains("write the function outside the macro"),
                code == "E0403",
                "{code} {place}: {output}"
            );
        }
        for (place, src) in rule.programs("", rule.conforming) {
            accepted(&format!("rule-{code}-{place}-conforming"), &src);
        }
        for (place, src) in rule.programs("#[cfg(any())]", rule.violating) {
            accepted(&format!("rule-{code}-{place}-not-compiled"), &src);
        }
    }
}

/// The codes of the errors and warnings in `output`.
fn codes(output: &str) -> BTreeSet<&str> {
    let lines = output.lines().filter_map(|line| {
        let error = line.strip_prefix("error[");
        error.or_else(|| line.strip_prefix("warning["))
    });
    lines.filter_map(|line| line.split(']').next()).collect()
}

/// Checks that each piece of code, given with its name and with the items it uses, has the same
/// result written as generated by a macro, with and without a `#[cfg(..)]`. It is in a module with
/// this attribute, or at the root (`None`). Some of the code must have an error of `code`.
fn assert_same_as_written(attribute: Option<&str>, code: &str, pieces: &[(&str, &str, String)]) {
    let mut found = false;
    for (name, before, piece) in pieces {
        for (at, cfg) in ["", "#[cfg(any())]", "#[cfg(unix)]", "#[cfg(not(unix))]"]
            .into_iter()
            .enumerate()
        {
            let checked = |kind: &str, piece: &str| {
                let src = match attribute {
                    Some(attribute) => {
                        format!("{attribute}\nmod app {{\n{before}\n{piece}\n}}\nfn main() {{}}\n")
                    }
                    None => format!("{before}\n{piece}\nfn main() {{}}\n"),
                };
                check(&format!("same-{code}-{name}-{at}-{kind}"), &src)
            };
            let piece = format!("{cfg} {piece}");
            let (written_ok, written) = checked("written", &piece);
            let made = format!("macro_rules! make {{ () => {{ {piece} }}; }}\nmake!();");
            let passed =
                format!("macro_rules! id {{ ($($t:tt)*) => {{ $($t)* }}; }}\nid! {{ {piece} }}");
            for (kind, src) in [("made", made), ("passed", passed)] {
                let (ok, output) = checked(kind, &src);
                assert_eq!(
                    (ok, codes(&output)),
                    (written_ok, codes(&written)),
                    "{name} {cfg} {kind}:\n{output}\nwritten:\n{written}"
                );
            }
            found |= codes(&written).contains(code);
        }
    }
    assert!(found, "no code has an error of {code}");
}

/// The start of a function of each kind.
const HEADS: [(&str, &str); 6] = [
    ("plain", "fn one"),
    ("const", "const fn one"),
    ("async", "async fn one"),
    ("unsafe", "unsafe fn one"),
    ("extern", "extern \"C\" fn one"),
    ("unsafe-extern", "unsafe extern \"C\" fn one"),
];

#[test]
fn required_contracts_are_the_same_as_in_written_code() {
    let mut pieces = Vec::new();
    for (name, head) in HEADS {
        pieces.push((name, "", format!("pub {head}(n: u32) -> u32 {{ n }}")));
    }
    for (name, before, piece) in [
        ("private", "", "fn one(n: u32) -> u32 { n }"),
        ("crate", "", "pub(crate) fn one(n: u32) -> u32 { n }"),
        (
            "trait-impl",
            "pub struct S; pub trait Q { fn one(n: u32) -> u32; }",
            "impl Q for S { fn one(n: u32) -> u32 { n } }",
        ),
        ("trait", "", "pub trait Q { fn one(n: u32) -> u32 { n } }"),
        ("mod", "", "pub mod m { pub fn one(n: u32) -> u32 { n } }"),
        (
            "generic-impl",
            "pub struct S<T>(pub T);",
            "impl<T: Clone> S<T> { pub fn one(&self) -> T { self.0.clone() } }",
        ),
        (
            "higher-ranked-impl",
            "pub struct S<T>(pub T);",
            "impl<T: for<'a> Fn(&'a u8)> S<T> { pub fn one(&self) {} }",
        ),
        (
            "extern-method",
            "pub struct S;",
            "impl S { pub extern \"C\" fn one(n: u32) -> u32 { n } }",
        ),
    ] {
        pieces.push((name, before, piece.to_string()));
    }
    assert_same_as_written(Some("#[require_contracts]"), "E0403", &pieces);
}

#[test]
fn construction_of_an_owned_entity_is_the_same_as_in_written_code() {
    const OWNS: &str = "#[owns(Order, Item)]\nmod order { pub struct Order { pub items: Vec<Item> } pub struct Item { pub n: u32 } }\nstruct S;\ntrait Q { fn one() -> order::Item; }";
    let mut pieces = Vec::new();
    for (name, head) in HEADS {
        let function = format!("{head}() -> order::Item {{ order::Item {{ n: 1 }} }}");
        pieces.push((name, OWNS, function));
    }
    for (name, piece) in [
        (
            "impl",
            "impl S { fn one() -> order::Item { order::Item { n: 1 } } }",
        ),
        (
            "extern-method",
            "impl S { extern \"C\" fn one() -> order::Item { order::Item { n: 1 } } }",
        ),
        (
            "trait-impl",
            "impl Q for S { fn one() -> order::Item { order::Item { n: 1 } } }",
        ),
        (
            "drop",
            "impl Drop for S { fn drop(&mut self) { let _ = order::Item { n: 1 }; } }",
        ),
        (
            "trait",
            "trait R { fn one() -> order::Item { order::Item { n: 1 } } }",
        ),
        ("value", "const ONE: order::Item = order::Item { n: 1 };"),
        ("static", "static ONE: order::Item = order::Item { n: 1 };"),
        (
            "self",
            "impl Default for order::Item { fn default() -> Self { Self { n: 1 } } }",
        ),
        (
            "constructor",
            "fn one() -> Option<order::Item> { Some(1).map(|n| order::Item { n }) }",
        ),
        (
            "pattern",
            "fn one(item: order::Item) -> u32 { let order::Item { n } = item; n }",
        ),
    ] {
        pieces.push((name, OWNS, piece.to_string()));
    }
    assert_same_as_written(None, "E0405", &pieces);
}

#[test]
fn rules_about_bodies_are_the_same_as_in_written_code() {
    let swallow = "(r: Result<u32, String>) -> u32 { r.unwrap_or(0) }";
    let mut pieces: Vec<(&str, &str, String)> = Vec::new();
    for (name, head) in HEADS {
        pieces.push((name, "", format!("pub {head}{swallow}")));
    }
    pieces.push((
        "trait-impl",
        "pub struct S; pub trait Q { fn one(r: Result<u32, String>) -> u32; }",
        format!("impl Q for S {{ fn one{swallow} }}"),
    ));
    pieces.push(("trait", "", format!("pub trait Q {{ fn one{swallow} }}")));
    assert_same_as_written(Some("#[no_swallow]"), "E0408", &pieces);

    let wildcard = "(e: E) -> u32 { match e { E::A => 1, _ => 0 } }";
    let before = "pub enum E { A, B, C } pub struct S;";
    assert_same_as_written(
        Some("#[no_wildcard_match]"),
        "E0410",
        &[
            ("fn", before, format!("pub fn one{wildcard}")),
            ("impl", before, format!("impl S {{ pub fn one{wildcard} }}")),
        ],
    );
}

#[test]
fn effects_and_linear_structs_are_the_same_as_in_written_code() {
    let clock = "() -> u32 { let _ = std::time::Instant::now(); 1 }";
    assert_same_as_written(
        None,
        "E0101",
        &[
            ("fn", "", format!("fn one{clock}")),
            (
                "trait-impl",
                "struct S; trait Q { fn one() -> u32; }",
                format!("impl Q for S {{ fn one{clock} }}"),
            ),
        ],
    );
    let linear = "#[linear]\nstruct T { n: u32 }\nfn eat(t: T) -> u32 { let T { n } = t; n }";
    let clone = "impl Clone for T { fn clone(&self) -> Self { T { n: self.n } } }";
    assert_same_as_written(None, "E0202", &[("clone", linear, clone.to_string())]);
    let drop = "impl Drop for T { fn drop(&mut self) {} }";
    assert_same_as_written(
        None,
        "E0205",
        &[("drop", "#[linear(ghost)]\nstruct T(());", drop.to_string())],
    );
}

#[test]
fn requirements_on_the_impls_of_a_linear_struct_apply_to_what_a_macro_generates() {
    for (code, structure, violating, conforming) in [
        (
            "E0202",
            "#[linear]\nstruct T { n: u32 }",
            "impl Clone for T { fn clone(&self) -> Self { T { n: self.n } } }",
            "impl T { fn n(&self) -> u32 { self.n } }",
        ),
        (
            "E0205",
            "#[linear(ghost)]\nstruct T(());",
            "impl Drop for T { fn drop(&mut self) {} }",
            "impl T { fn look(&self) {} }",
        ),
    ] {
        let programs = |attrs: &str, block: &str| {
            [
                ("impl", format!("{attrs} {block}")),
                ("mod", format!("mod inner {{ use super::T; {attrs} {block} }}")),
            ]
            .map(|(place, rules)| {
                let src = format!(
                    "{structure}\nmacro_rules! m {{ () => {{ {rules} }}; }}\nm!(); // SAID\nfn main() {{}}\n"
                );
                (place, src)
            })
        };
        for (place, src) in programs("", violating) {
            let output = assert_errors_at(&format!("linear-{code}-{place}"), &src, code);
            assert!(
                output.contains("(in the expansion of `m!`)"),
                "{code} {place}: {output}"
            );
        }
        for (place, src) in programs("", conforming) {
            accepted(&format!("linear-{code}-{place}-conforming"), &src);
        }
        for (place, src) in programs("#[cfg(any())]", violating) {
            accepted(&format!("linear-{code}-{place}-not-compiled"), &src);
        }
    }
}

#[test]
fn owned_entities_may_come_from_a_macro() {
    accepted(
        "owns-made-structs",
        r#"
#[owns(Order, Item)]
mod order {
    macro_rules! make { () => { pub struct Order { pub items: Vec<Item> } pub struct Item { pub n: u32 } }; }
    make!();
}
fn main() {}
"#,
    );
    assert_errors_at(
        "owns-written",
        r#"
#[owns(Order, Item)]
mod order { pub struct Order { pub items: Vec<Item> } pub struct Item { pub n: u32 } }
fn one() -> order::Item { order::Item { n: 1 } } // SAID
fn main() {}
"#,
        "E0405",
    );
    // The value of a `const` and the default method of a trait are checked as well.
    assert_errors_at(
        "owns-const",
        r#"
#[owns(Order, Item)]
mod order { pub struct Order { pub items: Vec<Item> } pub struct Item { pub n: u32 } }
pub const ONE: order::Item = order::Item { n: 1 }; // SAID
pub trait Make { fn one() -> order::Item { order::Item { n: 1 } } } // SAID
fn main() {}
"#,
        "E0405",
    );
}

#[test]
fn deps_reports_a_path_in_a_macro_once() {
    assert_errors_at(
        "deps-once",
        r#"
mod low { pub fn f() -> u32 { 1 } }
#[deps()]
mod app { macro_rules! make { () => { pub fn one() -> u32 { crate::low::f() } }; } make!(); } // SAID
fn main() {}
"#,
        "E0402",
    );
}

/// An effect that no function here declares.
const LATE: &str = "let _ = std::time::Instant::now();";

#[test]
fn code_of_an_expansion_under_a_false_cfg_is_not_checked() {
    let item = "fn a() -> u32 { let _ = std::time::Instant::now(); 1 }";
    for (name, src) in [
        (
            "off-fn",
            format!("macro_rules! m {{ () => {{ #[cfg(any())] {item} }}; }}\nm!();\n"),
        ),
        (
            "off-statement",
            format!(
                "macro_rules! m {{ () => {{ fn a() -> u32 {{ #[cfg(any())] {LATE} 1 }} }}; }}\nm!();\n"
            ),
        ),
        (
            "off-member",
            format!(
                "struct S;\nmacro_rules! m {{ () => {{ #[cfg(any())] {item} }}; }}\nimpl S {{ m!(); }}\n"
            ),
        ),
        (
            "off-attribute-argument",
            format!(
                "macro_rules! m {{ ($(#[$m:meta])* $n:ident) => {{ $(#[$m])* fn $n() -> u32 {{ {LATE} 1 }} }}; }}\nm!(#[cfg(any())] a);\n"
            ),
        ),
        (
            "off-predicate-argument",
            format!(
                "macro_rules! m {{ ($m:meta, $n:ident) => {{ #[cfg($m)] fn $n() -> u32 {{ {LATE} 1 }} }}; }}\nm!(any(), a);\n"
            ),
        ),
        (
            "off-whole-attribute-argument",
            format!(
                "macro_rules! m {{ ($m:meta, $n:ident) => {{ #[$m] fn $n() -> u32 {{ {LATE} 1 }} }}; }}\nm!(cfg(any()), a);\n"
            ),
        ),
        (
            "off-in-body-call",
            format!(
                "macro_rules! say {{ () => {{ #[cfg(any())] {{ {LATE} }} }}; }}\nfn f() {{ say!(); }}\n"
            ),
        ),
    ] {
        accepted(name, &format!("{src}fn main() {{}}\n"));
    }
}

/// Macros whose code under the `#[cfg(cfg)]` is `gated`: `outer!` calls `inner!`, and `each!` calls
/// itself with other arguments.
fn gated_macros(cfg: &str, gated: &str) -> String {
    format!(
        "macro_rules! inner {{ ($e:expr) => {{ #[cfg({cfg})] {{ {gated} }} let _ = $e; }}; }}\n\
         macro_rules! outer {{ ($e:expr) => {{ inner!($e); }}; }}\n\
         macro_rules! each {{ () => {{}}; ($a:expr; $($r:tt)*) => {{ #[cfg({cfg})] {{ {gated} }} let _ = $a; each!($($r)*); }}; }}\n\
         macro_rules! holds {{ ($n:expr) => {{{{ #[cfg({cfg})] {{ {gated} }} $n > 0 }}}}; }}\n\
         macro_rules! either {{ (a) => {{ #[cfg({cfg})] {{ {gated} }} }}; (b) => {{ {gated} }}; }}\n"
    )
}

#[test]
fn a_cfg_in_the_expansion_of_a_body_call_is_evaluated_wherever_the_call_leads_to_it() {
    let calls = [
        ("nested", "fn f() with {} { outer!(1); }"),
        ("recursive", "fn f() with {} { each!(1; 2;); }"),
        ("contract", "fn f(n: u32) requires holds!(n) {}"),
        ("other-arm", "fn f() with {} { either!(a); }"),
    ];
    for (name, call) in calls {
        let off = gated_macros("any()", LATE);
        accepted(
            &format!("body-off-{name}"),
            &format!("{off}{call}\nfn main() {{}}\n"),
        );
        let on = gated_macros("not(unix)", LATE);
        let output = assert_errors_at(
            &format!("body-on-{name}"),
            &format!("{on}{call} // SAID\nfn main() {{}}\n"),
            "E0101",
        );
        assert!(output.contains("(where `not(unix)`)"), "{name}: {output}");
    }
}

#[test]
fn a_cfg_in_the_expansion_of_a_body_call_is_evaluated_under_no_alloc() {
    let allocates = "let _ = vec![1];";
    let local = |cfg: &str| {
        format!(
            "macro_rules! low {{ () => {{ #[cfg({cfg})] {{ {allocates} }} }}; }} macro_rules! top {{ () => {{ low!(); }}; }} top!();"
        )
    };
    let calls = |cfg: &str| {
        [
            ("direct", "inner!(1);".to_string()),
            ("nested", "outer!(1);".to_string()),
            ("recursive", "each!(1; 2;);".to_string()),
            ("local", local(cfg)),
        ]
    };
    for (name, call) in calls("any()") {
        let macros = gated_macros("any()", allocates);
        accepted(
            &format!("no-alloc-off-{name}"),
            &format!("{macros}#[no_alloc]\nfn f() {{ {call} }}\nfn main() {{}}\n"),
        );
    }
    for (name, call) in calls("unix") {
        let macros = gated_macros("unix", allocates);
        let (ok, output) = check(
            &format!("no-alloc-on-{name}"),
            &format!("{macros}#[no_alloc]\nfn f() {{ {call} }}\nfn main() {{}}\n"),
        );
        assert!(!ok && codes(&output).contains("E0404"), "{name}: {output}");
        assert!(output.contains("(where `unix`)"), "{name}: {output}");
    }
}

#[test]
fn the_rule_that_matches_a_body_call_is_that_of_rustc() {
    // With a `cfg`, only the code of the rule that matches is read.
    let cfg = "#[cfg(debug_assertions)] let _c = 1; #[cfg(not(debug_assertions))] let _c = 0;";
    for (name, macros, call) in [
        (
            "tt-operator",
            format!(
                "macro_rules! check {{\n\
                 ($a:expr, $op:tt, $b:expr) => {{{{ {cfg} if $a $op $b {{ log(); }} }}}};\n\
                 ($($t:tt)*) => {{{{ {cfg} }}}};\n\
                 }}"
            ),
            "check!(a, ==, 1)",
        ),
        (
            "tt-lifetime",
            format!(
                "macro_rules! check {{\n\
                 ($l:tt $n:expr) => {{{{ {cfg} $l: loop {{ log(); break $l; }} }}}};\n\
                 ($($t:tt)*) => {{{{ {cfg} }}}};\n\
                 }}"
            ),
            "check!('a 1)",
        ),
        (
            "forwarded-expr",
            format!(
                "macro_rules! inner {{\n\
                 (0) => {{ () }};\n\
                 ($e:expr) => {{{{ let _ = $e; log(); }}}};\n\
                 }}\n\
                 macro_rules! outer {{ ($e:expr) => {{{{ {cfg} inner!($e) }}}}; }}"
            ),
            "outer!(0)",
        ),
        (
            "forwarded-expr-tt",
            format!(
                "macro_rules! inner {{\n\
                 ($e:tt) => {{{{ let _ = $e; log(); }}}};\n\
                 ($($e:tt)*) => {{ () }};\n\
                 }}\n\
                 macro_rules! outer {{ ($e:expr) => {{{{ {cfg} inner!($e) }}}}; }}"
            ),
            "outer!(a + b)",
        ),
    ] {
        assert_errors_at(
            &format!("rule-{name}"),
            &format!(
                "fn log() -> u32 with {{ Console }} {{ println!(\"x\"); 1 }}\n{macros}\n\
                 fn f(a: u32, b: u32) with {{}} {{ {call} }} // SAID\nfn main() {{}}\n"
            ),
            "E0101",
        );
    }
}

#[test]
fn a_cfg_in_the_expansion_of_a_macro_of_the_body_is_evaluated() {
    let of = |cfg: &str| {
        format!(
            "macro_rules! low {{ () => {{ #[cfg({cfg})] {{ {LATE} }} }}; }} macro_rules! top {{ () => {{ low!(); }}; }} top!();"
        )
    };
    accepted(
        "body-macro-off",
        &format!("fn f() with {{}} {{ {} }}\nfn main() {{}}\n", of("any()")),
    );
    let output = assert_errors_at(
        "body-macro-on",
        &format!(
            "fn f() with {{}} {{ {} }} // SAID\nfn main() {{}}\n",
            of("not(unix)")
        ),
        "E0101",
    );
    assert!(output.contains("(where `not(unix)`)"), "{output}");
}

#[test]
fn a_body_call_that_leads_to_too_many_calls_is_read_by_the_rules_of_its_macro() {
    // The error in a generated item stops the check before `rustc`, which would expand every call.
    let item =
        format!("macro_rules! item {{ () => {{ fn made() {{ {LATE} }} }}; }}\nitem!(); // SAID\n");
    // The call never ends. All the rules are read, and the `#[cfg(..)]` in them is ignored.
    assert_errors_at(
        "body-endless",
        &format!(
            "{item}macro_rules! grow {{ ($($t:tt)*) => {{ #[cfg(any())] {{ {LATE} }} grow!($($t)* a); }}; }}\nfn f() with {{}} {{ grow!(); }} // SAID\nfn main() {{}}\n"
        ),
        "E0101",
    );
    // Equal calls are expanded once: here, that is 40 calls, and not 2^40.
    let chain: String = (0..40)
        .map(|at| {
            let next = at + 1;
            format!("macro_rules! m{at} {{ () => {{ #[cfg(any())] {{ {LATE} }} m{next}!(); m{next}!(); }}; }}\n")
        })
        .collect();
    assert_errors_at(
        "body-chain",
        &format!(
            "{item}{chain}macro_rules! m40 {{ () => {{}}; }}\nfn f() with {{}} {{ m0!(); }}\nfn main() {{}}\n"
        ),
        "E0101",
    );
}

#[test]
fn code_under_an_option_that_the_enumeration_did_not_find_is_checked() {
    // Without a configuration, each call has two definitions, and leads to too many calls to be
    // expanded, so the option of `late!` is not found. In a configuration, it has one definition.
    let level = |at: usize| {
        let calls = |next: usize| -> String {
            let args = ["a", "b", "c", "d", "e", "f"].into_iter();
            args.map(|arg| format!("d{next}!($($t)* {arg}); "))
                .collect()
        };
        ["unix", "not(unix)"]
            .map(|cfg| {
                format!(
                    "#[cfg({cfg})] macro_rules! d{at} {{ ($($t:tt)*) => {{ {} }}; }}\n",
                    calls(at + 1)
                )
            })
            .concat()
    };
    let levels: String = (0..4).map(level).collect();
    assert_errors_at(
        "unknown-option",
        &format!(
            "{levels}macro_rules! d4 {{ (a a a a) => {{ late!(); }}; ($($t:tt)*) => {{}}; }}\n\
             macro_rules! late {{ () => {{ #[cfg(feature = \"late\")] fn a() {{ {LATE} }} }}; }}\n\
             d0!(); // SAID\nfn main() {{}}\n"
        ),
        "E0101",
    );
}

#[test]
fn a_cfg_in_an_expansion_is_evaluated_by_the_test_command() {
    for (name, cfg) in [("test-never", "any()"), ("test-not-test", "not(test)")] {
        let (ok, output) = run(
            "test",
            name,
            &format!(
                "macro_rules! m {{ () => {{ #[cfg({cfg})] fn g() {{ {LATE} }} }}; }}\nm!();\n#[property]\nfn p(n: u32) -> bool {{ n.checked_sub(n) == Some(0) }}\nfn main() {{}}\n"
            ),
        );
        assert!(ok && output.contains("PASS p"), "{name}: {output}");
        assert!(!output.contains("E0101"), "{name}: {output}");
    }
}

#[test]
fn a_cfg_in_an_expansion_is_evaluated_in_each_verus_source() {
    let (ok, output) = run(
        "emit-verus",
        "verus-pair",
        "macro_rules! m { () => { #[cfg(unix)] pub struct P { pub n: u32 } #[cfg(not(unix))] pub struct P { pub n: u32, pub k: u32 } }; }\nm!();\nfn f(p: P) -> u32 ensures result == p.n { p.n }\nfn main() {}\n",
    );
    assert!(ok, "{output}");
    let sources: Vec<&str> = output.split("// where ").skip(1).collect();
    assert_eq!(sources.len(), 2, "{output}");
    for source in sources {
        assert_eq!(source.matches("struct P").count(), 1, "{source}");
        let is_unix = source.starts_with("`unix`");
        assert_eq!(source.contains("pub k"), !is_unix, "{source}");
    }
}

#[test]
fn a_cfg_built_from_the_arguments_of_a_call_is_a_configuration() {
    assert_errors_at(
        "on-feature",
        &format!(
            "#[cfg(unix)] fn z() {{}}\nmacro_rules! gated {{ ($f:literal, $n:ident) => {{ #[cfg(feature = $f)] fn $n() -> u32 {{ {LATE} 1 }} }}; }}\ngated!(\"a\", now); // SAID\nfn main() {{}}\n"
        ),
        "E0101",
    );
    assert_errors_at(
        "on-whole-attribute",
        &format!(
            "macro_rules! m {{ ($m:meta, $n:ident) => {{ #[$m] fn $n() -> u32 {{ {LATE} 1 }} }}; }}\nm!(cfg(unix), a); // SAID\nfn main() {{}}\n"
        ),
        "E0101",
    );
}

#[test]
fn an_error_in_one_configuration_of_an_expansion_names_the_condition() {
    let pair = format!(
        "#[cfg(unix)] fn a() -> u32 {{ 1 }} #[cfg(not(unix))] fn a() -> u32 {{ {LATE} 1 }}"
    );
    let in_expansion =
        format!("macro_rules! m {{ () => {{ {pair} }}; }}\nm!(); // SAID\nfn main() {{}}\n");
    let on_definition = format!(
        "#[cfg(unix)] macro_rules! m {{ () => {{ fn a() -> u32 {{ 1 }} }}; }}\n\
         #[cfg(not(unix))] macro_rules! m {{ () => {{ fn a() -> u32 {{ {LATE} 1 }} }}; }}\n\
         m!(); // SAID\nfn main() {{}}\n"
    );
    for (name, src) in [
        ("pair-in-expansion", in_expansion),
        ("pair-of-definitions", on_definition),
    ] {
        let output = assert_errors_at(name, &src, "E0101");
        assert!(
            output.contains("(in the expansion of `m!`) (where `not(unix)`)"),
            "{name}: {output}"
        );
    }
}

#[test]
fn a_generated_compile_error_excludes_its_configurations() {
    let (ok, output) = check(
        "made-compile-error",
        &format!(
            "macro_rules! only_unix {{ () => {{ #[cfg(not(unix))] compile_error!(\"unix only\"); }}; }}\nonly_unix!();\n#[cfg(not(unix))] fn a() -> u32 {{ {LATE} 1 }}\nfn main() {{}}\n"
        ),
    );
    assert!(ok && !output.contains("E0101"), "{output}");
}

#[test]
fn code_of_an_expansion_in_no_configuration_is_reported_once_at_the_call() {
    let (ok, output) = check(
        "never-compiled",
        "macro_rules! m { () => { #[cfg(all(unix, not(unix)))] fn a() {} #[cfg(all(unix, not(unix)))] fn b() {} fn c() {} }; }\nm!();\nfn main() {}\n",
    );
    assert!(ok, "{output}");
    assert_eq!(output.matches("warning[W0406]").count(), 1, "{output}");
    assert!(
        output.contains("warning[W0406] main.rsfx:2:")
            && output.contains("(in the expansion of `m!`)"),
        "{output}"
    );
}

#[test]
fn an_error_in_every_kind_of_member_names_the_macro() {
    let output = assert_errors_at(
        "members-named",
        r#"
struct S;
macro_rules! make { ($n:ident) => { fn $n(&self) -> u32 { let _ = std::time::Instant::now(); 1 } }; }
trait Q { fn a(&self) -> u32; }
impl Q for S {
    make!(a); // SAID
}
trait R {
    make!(b); // SAID
}
impl S {
    make!(c); // SAID
}
fn main() {}
"#,
        "E0101",
    );
    let named = output.matches("(in the expansion of `make!`)").count();
    assert_eq!(named, 3, "{output}");
}

#[test]
fn unexpandable_macro_call_of_the_program_is_one_warning() {
    let unsupported = "macro_rules! make { ($e:expr_2021) => { static mut N: u32 = $e; }; }\nmake!(1);\nfn f() -> u32 with {} { unsafe { N } }\n";
    let deep = "macro_rules! deep { () => { static mut N: u32 = 1; }; ($h:tt $($t:tt)*) => { deep!($($t)*); }; }\ndeep!(a a a a a a a a a a a a);\nfn f() -> u32 with {} { unsafe { N } }\n";
    let member = "struct S;\nmacro_rules! make { ($e:expr_2021) => { fn n() -> u32 { $e } }; }\nimpl S { make!(1); }\n";
    let configurations = "#[cfg(unix)] fn a() {}\n#[cfg(windows)] fn b() {}\n";
    for (name, src) in [
        ("warned-syntax", unsupported),
        ("warned-depth", deep),
        ("warned-member", member),
    ] {
        for (kind, rest) in [("", ""), ("-configurations", configurations)] {
            let name = format!("{name}{kind}");
            let (ok, output) = check(&name, &format!("{src}{rest}fn main() {{}}\n"));
            assert!(ok, "{name}: {output}");
            let warnings = output.matches("warning[W0408]").count();
            assert_eq!(warnings, 1, "{name}: {output}");
            // The message names the macro once.
            assert!(!output.contains("in the expansion of"), "{name}: {output}");
        }
    }
    let nested = "macro_rules! low { ($e:expr_2021) => {}; }\nmacro_rules! top { () => { low!(1); }; }\ntop!();\nfn main() {}\n";
    let (ok, output) = check("warned-nested", nested);
    assert!(ok, "{output}");
    assert!(
        output.contains("the call of `low!` is not expanded")
            && output.contains("(in the expansion of `top!`)"),
        "{output}"
    );
}

#[test]
fn macro_that_may_be_of_another_crate_is_no_warning() {
    // `thread_local!` is that of `std` here, although the module `t` has a macro of that name.
    let (ok, output) = check(
        "not-warned",
        r#"
mod t { macro_rules! thread_local { (own) => { pub fn x() {} }; } thread_local!(own); }
thread_local! { static N: u32 = 1; }
fn main() { t::x(); }
"#,
    );
    assert!(ok && !output.contains("W0408"), "{output}");
}

#[test]
fn unexpandable_macro_call_is_left_unexpanded() {
    let output = assert_errors_at(
        "unexpandable",
        r#"
macro_rules! t { ($($t:tt)*) => { ${concat(a, b)} }; }
t!(println!("x")); // SAID
fn main() {}
"#,
        "E0101",
    );
    assert!(!output.contains("in the expansion of"), "{output}");
}
