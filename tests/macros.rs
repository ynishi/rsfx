//! Integration tests for the program's own `macro_rules!`: the expansion of a call is checked as if
//! it were written at the call site.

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
