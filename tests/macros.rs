//! Integration tests for the program's own `macro_rules!`: what a call makes is checked as if it
//! were written where the call stands.

use std::path::Path;
use std::process::Command;

/// What `rsfx check` says of `src`, and whether it accepts it.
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

/// The codes of the errors in `said`, in the order of their numbers.
fn errors(said: &str) -> Vec<&str> {
    let mut codes: Vec<&str> = said
        .lines()
        .filter_map(|line| line.strip_prefix("error[")?.split(']').next())
        .collect();
    codes.sort_unstable();
    codes
}

/// The lines of the errors in `said`, in order.
fn lines_of(said: &str) -> Vec<usize> {
    let mut lines: Vec<usize> = said
        .lines()
        .filter(|line| line.starts_with("error["))
        .map(|line| line.split(':').nth(1).unwrap().parse().unwrap())
        .collect();
    lines.sort_unstable();
    lines
}

/// The lines of `src` that end with `// SAID`.
fn marked(src: &str) -> Vec<usize> {
    let lines = src.lines().enumerate();
    lines
        .filter(|(_, line)| line.trim_end().ends_with("// SAID"))
        .map(|(at, _)| at + 1)
        .collect()
}

/// `src` is checked: each of its marked lines has one error of `code`, and there is no other.
fn said_at(name: &str, src: &str, code: &str) -> String {
    let (ok, said) = check(name, src);
    let lines = marked(src);
    assert!(!lines.is_empty(), "nothing is marked: {name}");
    assert_eq!(errors(&said), vec![code; lines.len()], "{name}: {said}");
    assert_eq!(lines_of(&said), lines, "{name}: {said}");
    assert!(!ok, "{name}: {said}");
    said
}

fn accepted(name: &str, src: &str) {
    let (ok, said) = check(name, src);
    assert!(ok && errors(&said).is_empty(), "{name}: {said}");
}

/// `item` as `declare!(given)` makes it, where the rule of `declare!` takes `args`.
fn declared(args: &str, item: &str, given: &str) -> String {
    format!(
        "macro_rules! declare {{\n    ({args}) => {{\n        {item}\n    }};\n}}\ndeclare!({given});\n"
    )
}

fn made(item: &str) -> String {
    declared("", item, "")
}

const COUNTS: &str = "std::sync::atomic::AtomicU64";
const ADD: &str = "fetch_add(1, std::sync::atomic::Ordering::SeqCst)";
const CLOCK: &str = "#[effect]\ntrait Tick { fn now(&self) -> u64; }\n";
const NOW: &str = "std::time::SystemTime::now().elapsed().map_or(0, |d| d.as_secs())";

/// Programs in two forms: with a macro, and with what it makes written out.
fn pairs() -> Vec<(&'static str, String, String)> {
    let mut pairs = Vec::new();
    let mut pair = |name, with: String, written: String| pairs.push((name, with, written));

    // What is made, and what stands behind it.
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
            format!("{}{rest}", made(&item)),
            format!("{item}\n{rest}"),
        );
    }

    // A name that is handed in.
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

    // A type that is named by what is handed in.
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
        format!("{CLOCK}struct Sys;\n{}{calls}", made(&handler)),
        format!("{CLOCK}struct Sys;\n{handler}\n{calls}"),
    );

    let up = "mod low { macro_rules! up { () => { use crate::Tick; }; }\nup!();\n\
              pub fn f() -> u64 with { Tick } { Tick::now() } }";
    let written = "mod low { use crate::Tick;\npub fn f() -> u64 with { Tick } { Tick::now() } }";
    pair(
        "use-effect",
        format!("{CLOCK}{up}"),
        format!("{CLOCK}{written}"),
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

    // A call that stands for members of a block.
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
        // The method is known to who calls it.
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
fn what_a_macro_makes_is_checked_as_what_is_written_out() {
    let mut unlike = Vec::new();
    for (name, with, written) in pairs() {
        let (with_ok, with_said) = check(
            &format!("{name}-macro"),
            &format!("{with}\n\nfn main() {{}}\n"),
        );
        let (ok, said) = check(
            &format!("{name}-written"),
            &format!("{written}\n\nfn main() {{}}\n"),
        );
        if (with_ok, errors(&with_said)) != (ok, errors(&said)) {
            unlike.push(format!(
                "{name}\n--- with the macro:\n{with_said}--- written out:\n{said}"
            ));
        }
    }
    assert!(unlike.is_empty(), "{}", unlike.join("\n"));
}

#[test]
fn what_is_said_of_it_is_at_the_line_of_the_call_and_once() {
    let said = said_at(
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
    assert!(said.contains(" (in what `declare!` makes)"), "{said}");
}

#[test]
fn a_literal_of_more_than_one_line_moves_nothing_from_the_line_of_the_call() {
    said_at(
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
    said_at(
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
fn each_name_is_the_macro_that_rustc_takes_for_it() {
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
    said_at(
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
    said_at(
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
    said_at(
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
    said_at(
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
fn a_call_in_a_body_is_looked_up_from_its_module() {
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
    said_at(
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
fn a_call_inside_of_a_macro_is_looked_up_from_where_that_macro_is_called() {
    for (name, first, second) in [
        ("call-site-first", r#"println!("x")"#, "()"),
        ("call-site-second", "()", r#"println!("x")"#),
    ] {
        let said = |rules: &str| if rules == "()" { "" } else { " // SAID" };
        let src = format!(
            "macro_rules! outer {{ () => {{ say!() }}; }}\n\
             mod a {{\n    macro_rules! say {{ () => {{ {first} }}; }}\n    pub fn f() with {{}} {{ outer!() }}{}\n}}\n\
             mod b {{\n    macro_rules! say {{ () => {{ {second} }}; }}\n    pub fn g() with {{}} {{ outer!() }}{}\n}}\n\
             fn main() {{}}\n",
            said(first),
            said(second),
        );
        said_at(name, &src, "E0101");
    }
}

#[test]
fn a_macro_that_a_macro_makes_is_followed() {
    said_at(
        "made-prints",
        r#"
macro_rules! outer { () => { macro_rules! inner { () => { println!("x") }; } }; }
outer!();
fn f() with {} { inner!() } // SAID
fn main() {}
"#,
        "E0101",
    );
    said_at(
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
    said_at(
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
fn a_macro_that_a_macro_makes_is_known_in_other_modules() {
    let maker = |rules: &str| {
        format!(
            "mod a {{\n    macro_rules! outer {{ () => {{ macro_rules! inner {{ () => {{ {rules} }}; }} pub(crate) use inner; }}; }}\n    outer!();\n}}\n"
        )
    };
    let prints = maker("println!(\"x\")");
    said_at(
        "made-elsewhere-prints",
        &format!(
            "{prints}mod b {{ pub fn f() with {{}} {{ crate::a::inner!() }} }} // SAID\nfn main() {{}}\n"
        ),
        "E0101",
    );
    let allocates = maker("vec![1u8]");
    said_at(
        "made-elsewhere-allocates",
        &format!(
            "{allocates}mod b {{\n    #[no_alloc]\n    pub fn f() {{ let _ = crate::a::inner!(); }} // SAID\n}}\nfn main() {{}}\n"
        ),
        "E0404",
    );
    let state = maker("static mut N: u32 = 0;");
    let calls = "mod b {\n    crate::a::inner!();\n    pub fn f() -> u32 with {} { unsafe { N } } // SAID\n}\n";
    for (name, src) in [
        (
            "made-elsewhere-static",
            format!("{state}{calls}fn main() {{}}\n"),
        ),
        // The call stands in front of what makes the macro.
        (
            "made-later-static",
            format!("{calls}{state}fn main() {{}}\n"),
        ),
    ] {
        said_at(name, &src, "E0101");
    }
    // Without the `#[macro_use]`, the last `say` of the program would be meant.
    said_at(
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
fn a_path_names_the_macro_of_its_module_and_not_a_nearer_one() {
    said_at(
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
    said_at(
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
    said_at(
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
    said_at(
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
    // A `#[macro_export]` is called as one of the root, wherever it stands.
    said_at(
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
fn of_two_macros_of_one_name_in_the_rules_of_another_both_are_read() {
    said_at(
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
    said_at(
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
fn the_rules_of_a_module_hold_in_a_mod_that_a_macro_makes() {
    said_at(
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
    said_at(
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
fn a_call_inside_of_an_impl_is_read_by_the_rule_that_takes_it() {
    // The names in the call and in the other rules are used by nothing.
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
fn what_stands_behind_a_call_among_members_stays_on_its_line() {
    said_at(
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
fn of_more_calls_among_the_members_of_a_block_each_is_put_in_its_own_place() {
    said_at(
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
fn what_is_said_of_a_made_method_names_the_macro() {
    let said = said_at(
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
    assert!(said.contains(" (in what `m!` makes)"), "{said}");
}

#[test]
fn a_path_does_not_lead_to_a_macro_of_the_body() {
    said_at(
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
fn what_is_made_among_members_is_held_to_no_alloc_and_to_the_foreign_effect() {
    said_at(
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
    let said = said_at(
        "in-extern",
        r#"
macro_rules! m { () => { safe fn abs(n: i32) -> i32; }; }
unsafe extern "C" { m!(); }
fn f() -> i32 with {} { abs(1) } // SAID
fn main() {}
"#,
        "E0101",
    );
    assert!(said.contains("`Ffi`"), "{said}");
}

#[test]
fn a_call_in_the_trait_of_an_effect_is_not_the_operation_of_its_name() {
    // `rsfx` does not follow an `expr_2021`: the call stays, and is one value with that name.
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
fn a_call_inside_of_an_impl_or_a_trait_is_looked_at() {
    const SAY: &str = "struct S;\nmacro_rules! m { () => { fn say() { println!(\"x\"); } }; }\n";
    said_at(
        "in-impl",
        &format!("{SAY}impl S {{ m!(); }} // SAID\nfn main() {{}}\n"),
        "E0101",
    );
    said_at(
        "in-made-impl",
        &format!(
            "{SAY}macro_rules! declare {{ () => {{ impl S {{ m!(); }} }}; }}\ndeclare!(); // SAID\nfn main() {{}}\n"
        ),
        "E0101",
    );
    said_at(
        "in-trait",
        &format!("{SAY}trait Say {{\n    m!(); // SAID\n}}\nfn main() {{}}\n"),
        "E0101",
    );
}

#[test]
fn a_call_inside_of_a_handler_makes_methods_of_it() {
    let clock = format!(
        "#[effect]\ntrait Tick {{\n    fn now(&self) -> u64;\n    fn zero(&self) -> u64;\n}}\nstruct Sys;\n\
         macro_rules! m {{ () => {{ fn now(&self) -> u64 {{ {NOW} }} }}; }}\n"
    );
    // The `ensures` makes it a block that rsfx reads itself.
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
fn of_two_statics_of_one_name_under_a_cfg_the_state_counts() {
    let state = "#[cfg(unix)]\n        static N: u32 = 1;";
    let constant = "#[cfg(not(unix))]\n        static mut N: u32 = 1;";
    for (name, first, second) in [
        ("cfg-constant-first", state, constant),
        ("cfg-state-first", constant, state),
    ] {
        let src = format!(
            "{}fn f() -> u32 with {{}} {{ unsafe {{ N }} }} // SAID\nfn main() {{}}\n",
            made(&format!("{first}\n        {second}"))
        );
        said_at(name, &src, "E0101");
    }
}

#[test]
fn what_is_made_is_held_to_what_is_asked_of_its_values_and_names() {
    said_at(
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
    said_at(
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
fn a_property_takes_a_type_that_a_macro_makes_but_not_one_in_a_mod_it_makes() {
    let of = |name: &str, item: &str| {
        let src = format!(
            "macro_rules! ids {{ () => {{ {item} }}; }}\nids!();\n#[property]\nfn same(a: ids::Id) -> bool {{ a == a.clone() }}\nfn main() {{}}\n"
        );
        run("test", name, &src)
    };
    let id = "#[derive(Clone, Debug, PartialEq)] pub struct Id(pub u32);";
    let (ok, said) = of("made-mod-type", &format!("pub mod ids {{ {id} }}"));
    // There is no place to write what makes a value of it: it is said, and nothing breaks.
    assert!(
        said.contains("SKIPPED same: there is no way to make a `ids::Id`"),
        "{said}"
    );
    assert!(!said.contains("error["), "{ok}: {said}");
    let src = format!(
        "mod ids {{\nmacro_rules! id {{ () => {{ {id} }}; }}\nid!();\n}}\n#[property]\nfn same(a: ids::Id) -> bool {{ a == a.clone() }}\nfn main() {{}}\n"
    );
    let (ok, said) = run("test", "made-type", &src);
    assert!(ok && said.contains("PASS same"), "{said}");
}

#[test]
fn a_call_that_cannot_be_followed_stays_a_call() {
    let said = said_at(
        "unexpandable",
        r#"
macro_rules! t { ($($t:tt)*) => { ${concat(a, b)} }; }
t!(println!("x")); // SAID
fn main() {}
"#,
        "E0101",
    );
    assert!(!said.contains("makes)"), "{said}");
}
