//! The code that a macro call in a function body generates is checked as if it were written at the
//! call: for effects (`E0101`, `E0107`) and under `#[no_alloc]` (`E0404`), by the same rules.

use std::path::Path;
use std::process::Command;

/// Runs `rsfx check` on `src`. Returns its output, and the codes of the errors and warnings in it.
fn check(name: &str, src: &str) -> (String, Vec<String>) {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("macro_code")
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
    let mut codes: Vec<String> = codes.collect();
    if !out.status.success() && codes.is_empty() {
        codes.push("another error".to_string());
    }
    codes.sort();
    codes.dedup();
    (output, codes)
}

/// Asserts that `src` has errors of these codes, and no others.
fn assert_codes(name: &str, src: &str, expected: &[&str]) {
    let (output, codes) = check(name, src);
    assert_eq!(codes, expected, "{name}:\n{src}\n{output}");
}

/// The two checks: what `bad` does, how it declares that, the start of the function `t` that may
/// not do it, and the error if it does.
struct Kind {
    name: &'static str,
    work: &'static str,
    with: &'static str,
    may_not: &'static str,
    code: &'static str,
}

const KINDS: [Kind; 2] = [
    Kind {
        name: "effect",
        work: "let _ = std::time::Instant::now(); 2",
        with: "with { Clock }",
        may_not: "fn t(PARAMS) -> usize with {}",
        code: "E0101",
    },
    Kind {
        name: "alloc",
        work: "vec![1, 2].len()",
        with: "",
        may_not: "#[no_alloc]\nfn t(PARAMS) -> usize",
        code: "E0404",
    },
];

/// A program for one of the checks. In `items`, `BAD` declares the function `bad` that `t` may not
/// call, `DOES` is in the head of another function that calls it, and `CFG` is in the code of a
/// macro that has a `#[cfg(..)]`, or nothing.
fn program(kind: &Kind, items: &str, params: &str, body: &str, cfg: &str) -> String {
    let bad = format!("fn bad() -> usize {} {{ {} }}", kind.with, kind.work);
    let items = items.replace("BAD", &bad).replace("CFG", cfg);
    let items = items.replace("DOES", kind.with);
    let t = kind.may_not.replace("PARAMS", params);
    format!("{items}\n{t} {{ {body} }}\nfn main() {{}}\n")
}

const CFG: &str = "#[cfg(debug_assertions)] let _c = 1usize; \
                   #[cfg(not(debug_assertions))] let _c = 0usize;";

struct Case {
    name: &'static str,
    is_accepted: bool,
    items: &'static str,
    params: &'static str,
    body: &'static str,
}

/// Checks each case for effects and for allocations, with and without a `#[cfg(..)]` in it.
fn assert_all(cases: &[Case]) {
    for case in cases {
        for kind in &KINDS {
            let expected: &[&str] = if case.is_accepted { &[] } else { &[kind.code] };
            for (suffix, cfg) in [("plain", ""), ("cfg", CFG)] {
                if cfg.is_empty() || case.items.contains("CFG") {
                    let src = program(kind, case.items, case.params, case.body, cfg);
                    let name = format!("{}-{}-{suffix}", case.name, kind.name);
                    assert_codes(&name, &src, expected);
                }
            }
        }
    }
}

#[test]
fn only_the_rule_that_matches_is_checked() {
    assert_all(&[
        Case {
            name: "unused_rule",
            is_accepted: true,
            items: "BAD\nmacro_rules! m { (a) => { bad() }; (b) => {{ CFG 1usize }}; }",
            params: "",
            body: "m!(b)",
        },
        Case {
            name: "used_rule",
            is_accepted: false,
            items: "BAD\nmacro_rules! m { (a) => {{ CFG bad() }}; (b) => { 1usize }; }",
            params: "",
            body: "m!(a)",
        },
        Case {
            name: "unused_rule_nested",
            is_accepted: true,
            items: "BAD\nmacro_rules! c { (a) => { bad() }; (b) => { 1usize }; }\n\
                    macro_rules! m { () => {{ CFG c!(b) }}; }",
            params: "",
            body: "m!()",
        },
        Case {
            name: "used_rule_nested",
            is_accepted: false,
            items: "BAD\nmacro_rules! c { (a) => { bad() }; (b) => { 1usize }; }\n\
                    macro_rules! m { () => {{ CFG c!(a) }}; }",
            params: "",
            body: "m!()",
        },
        Case {
            name: "recursive_unused",
            is_accepted: true,
            items: "BAD\nmacro_rules! m { (x) => { bad() }; () => { 0usize }; \
                    ($h:literal $($t:tt)*) => {{ CFG $h + m!($($t)*) }}; }",
            params: "",
            body: "m!(1 2 3)",
        },
        Case {
            name: "recursive_used",
            is_accepted: false,
            items: "BAD\nmacro_rules! m { () => { 0usize }; \
                    ($h:tt $($t:tt)*) => {{ CFG bad() + m!($($t)*) }}; }",
            params: "",
            body: "m!(1 2 3)",
        },
        Case {
            name: "macro_as_argument",
            is_accepted: false,
            items: "BAD\nmacro_rules! a { () => { bad() }; }\n\
                    macro_rules! m { ($f:ident) => {{ CFG $f!() }}; }",
            params: "",
            body: "m!(a)",
        },
        Case {
            name: "other_macro_as_argument",
            is_accepted: true,
            items: "BAD\nmacro_rules! a { () => { bad() }; }\n\
                    macro_rules! b { () => { 1usize }; }\n\
                    macro_rules! m { ($f:ident) => {{ CFG $f!() }}; }",
            params: "",
            body: "m!(b)",
        },
        Case {
            name: "std_macro",
            is_accepted: false,
            items: "BAD\nmacro_rules! m { () => {{ CFG assert!(bad() == 2) }}; }",
            params: "",
            body: "m!(); 1",
        },
        Case {
            name: "format_label",
            is_accepted: true,
            items: "BAD\nmacro_rules! m { ($e:expr) => {{ CFG assert!($e == 1, \"{bad}\", bad = 1) }}; }",
            params: "",
            body: "m!(1usize); 1",
        },
        // Read one by one, the calls would be 2^11.
        Case {
            name: "doubling",
            is_accepted: true,
            items: "BAD\nmacro_rules! d0 { ($x:tt) => {{ CFG d1!(k) + d1!(k) }}; }\n\
                    macro_rules! d1 { ($x:tt) => { d2!(k) + d2!(k) }; }\n\
                    macro_rules! d2 { ($x:tt) => { d3!(k) + d3!(k) }; }\n\
                    macro_rules! d3 { ($x:tt) => { d4!(k) + d4!(k) }; }\n\
                    macro_rules! d4 { ($x:tt) => { d5!(k) + d5!(k) }; }\n\
                    macro_rules! d5 { ($x:tt) => { d6!(k) + d6!(k) }; }\n\
                    macro_rules! d6 { ($x:tt) => { d7!(k) + d7!(k) }; }\n\
                    macro_rules! d7 { ($x:tt) => { d8!(k) + d8!(k) }; }\n\
                    macro_rules! d8 { ($x:tt) => { d9!(k) + d9!(k) }; }\n\
                    macro_rules! d9 { ($x:tt) => { d10!(k) + d10!(k) }; }\n\
                    macro_rules! d10 { ($x:tt) => { d11!(k) + d11!(k) }; }\n\
                    macro_rules! d11 { (never) => { bad() }; ($x:tt) => { 1usize }; }",
            params: "",
            body: "d0!(k)",
        },
    ]);
}

#[test]
fn a_name_is_a_variable_only_where_a_token_of_the_same_origin_binds_it() {
    const RUN: &str = "BAD\nfn double(n: usize) -> usize { n * 2 }\n\
                       fn of(f: fn() -> usize) -> usize { f() }\n\
                       macro_rules! m { ($e:expr) => {{ CFG let r = double($e); r }}; }";
    assert_all(&[
        Case {
            name: "argument_calls",
            is_accepted: false,
            items: RUN,
            params: "",
            body: "m!(bad())",
        },
        Case {
            name: "argument_parameter",
            is_accepted: true,
            items: RUN,
            params: "bad: usize",
            body: "m!(bad)",
        },
        Case {
            name: "argument_let",
            is_accepted: true,
            items: RUN,
            params: "n: usize",
            body: "m!({ let bad = n; double(bad) })",
        },
        Case {
            name: "argument_after_let",
            is_accepted: false,
            items: RUN,
            params: "n: usize",
            body: "m!({ let a = { let bad = n; double(bad) }; a + of(bad) })",
        },
        Case {
            name: "argument_closure",
            is_accepted: true,
            items: RUN,
            params: "n: Option<usize>",
            body: "m!(n.map_or(0, |bad| double(bad)))",
        },
        Case {
            name: "argument_match",
            is_accepted: true,
            items: RUN,
            params: "n: Option<usize>",
            body: "m!(match n { Some(bad) => double(bad), None => 0 })",
        },
        Case {
            name: "rule_let_argument_fn",
            is_accepted: false,
            items: "BAD\nmacro_rules! m { ($e:expr) => {{ CFG let bad = 1usize; bad + $e }}; }",
            params: "",
            body: "m!(bad())",
        },
        Case {
            name: "argument_let_rule_fn",
            is_accepted: false,
            items: "BAD\nmacro_rules! m { ($x:ident) => {{ CFG let $x = 1usize; $x + bad() }}; }",
            params: "",
            body: "m!(bad)",
        },
        Case {
            name: "rule_let",
            is_accepted: true,
            items: "BAD\nmacro_rules! m { ($e:expr) => {{ CFG let bad = $e; std::convert::identity(bad) }}; }",
            params: "",
            body: "m!(3usize)",
        },
        Case {
            name: "rule_let_closure",
            is_accepted: true,
            items: "BAD\nmacro_rules! m { () => {{ CFG let bad = || 1usize; bad() }}; }",
            params: "",
            body: "m!()",
        },
        Case {
            name: "rule_closure",
            is_accepted: true,
            items: "BAD\nmacro_rules! m { ($e:expr) => {{ CFG \
                    Some($e).map(|bad: usize| std::convert::identity(bad)).unwrap_or(0) }}; }",
            params: "",
            body: "m!(1usize)",
        },
        Case {
            name: "rule_match",
            is_accepted: true,
            items: "BAD\nmacro_rules! m { ($e:expr) => {{ CFG \
                    match $e { Some(bad) => std::convert::identity(bad), None => 0usize } }}; }",
            params: "",
            body: "m!(Some(1usize))",
        },
        Case {
            name: "rule_variable_passed_on",
            is_accepted: true,
            items: "BAD\nmacro_rules! twice { ($e:expr) => { $e * 2 }; }\n\
                    macro_rules! m { () => {{ CFG let bad = 3usize; twice!(bad) }}; }",
            params: "",
            body: "m!()",
        },
        // The texts of the arguments of `one` differ, but `bad` is a variable only in the first.
        Case {
            name: "same_name_in_two_arguments",
            is_accepted: false,
            items: "BAD\nfn of(f: fn() -> usize) -> usize { f() }\n\
                    macro_rules! one { ($e:expr) => {{ CFG $e }}; }\n\
                    macro_rules! two { ($a:expr, $b:expr) => { one!($a) + one!($b) }; }",
            params: "",
            body: "two!({ let bad = 1usize; bad }, { of(bad) })",
        },
        // Both calls of `one` have the argument `bad`, from two places.
        Case {
            name: "same_text_of_two_origins",
            is_accepted: false,
            items: "BAD\nfn of(f: impl Fn() -> usize) -> usize { f() }\n\
                    macro_rules! one { ($e:expr) => {{ CFG of($e) }}; }\n\
                    macro_rules! m { ($e:expr) => {{ let bad = || 1usize; one!(bad) + one!($e) }}; }",
            params: "",
            body: "m!(bad)",
        },
        Case {
            name: "same_text_of_two_variables",
            is_accepted: true,
            items: "BAD\nfn of(f: impl Fn() -> usize) -> usize { f() }\n\
                    macro_rules! one { ($e:expr) => {{ CFG of($e) }}; }\n\
                    macro_rules! m { ($e:expr) => {{ let bad = || 1usize; one!(bad) + one!($e) }}; }",
            params: "bad: fn() -> usize",
            body: "m!(bad)",
        },
        Case {
            name: "macro_of_the_body_let",
            is_accepted: true,
            items: "BAD",
            params: "",
            body: "macro_rules! m { () => {{ let bad = 1usize; std::convert::identity(bad) }}; } m!()",
        },
        Case {
            name: "macro_of_the_body_names_a_variable_around_it",
            is_accepted: true,
            items: "BAD",
            params: "bad: usize",
            body: "macro_rules! m { () => { std::convert::identity(bad) }; } m!()",
        },
        Case {
            name: "macro_of_the_body_before_a_variable",
            is_accepted: false,
            items: "BAD",
            params: "",
            body: "macro_rules! m { () => { bad() }; } let bad = 1usize; m!() + bad",
        },
        Case {
            name: "macro_that_defines_a_macro",
            is_accepted: false,
            items: "BAD\nmacro_rules! step { () => { 0usize }; }\n\
                    macro_rules! m { () => {{ CFG macro_rules! step { () => { bad() }; } step!() }}; }",
            params: "",
            body: "m!()",
        },
        Case {
            name: "macro_that_defines_a_macro_without_it",
            is_accepted: true,
            items: "BAD\nmacro_rules! step { () => { bad() }; }\n\
                    macro_rules! m { () => {{ CFG macro_rules! step { () => { 0usize }; } step!() }}; }",
            params: "",
            body: "m!()",
        },
        Case {
            name: "macro_that_defines_a_macro_with_an_argument",
            is_accepted: false,
            items: "BAD\nmacro_rules! m { ($e:expr) => {{ CFG let bad = || 1usize; \
                    macro_rules! step { () => { $e + bad() }; } step!() }}; }",
            params: "",
            body: "m!(bad())",
        },
        // Where the call is, `bad` is no variable.
        Case {
            name: "arguments_bind_each_other",
            is_accepted: true,
            items: "BAD\nfn double(f: usize) -> usize { f }\n\
                    macro_rules! m { ($n:ident, $e:expr) => {{ CFG let $n = 3usize; $e }}; }",
            params: "",
            body: "m!(bad, double(bad))",
        },
        Case {
            name: "dropped_argument",
            is_accepted: true,
            items: "BAD\nmacro_rules! m { ($($t:tt)*) => {{ CFG 1usize }}; }",
            params: "",
            body: "m!(bad())",
        },
    ]);
}

#[test]
fn an_item_is_resolved_in_the_scopes_at_the_call() {
    const OTHER: &str = "mod other { pub BAD }\n\
                         #[allow(dead_code)]\nfn bad() -> usize { 3 }\n\
                         macro_rules! c { () => { bad() }; }\n";
    let with_other = |rest: &str| &*Box::leak(format!("{OTHER}{rest}").into_boxed_str());
    assert_all(&[
        Case {
            name: "use_then_nested",
            is_accepted: false,
            items: with_other("macro_rules! m { () => {{ CFG use other::bad; c!() }}; }"),
            params: "",
            body: "m!()",
        },
        Case {
            name: "use_and_call",
            is_accepted: false,
            items: with_other("macro_rules! m { () => {{ CFG use other::bad; bad() }}; }"),
            params: "",
            body: "let a = bad(); a + c!() + m!()",
        },
        Case {
            name: "use_in_another_block",
            is_accepted: true,
            items: with_other(
                "macro_rules! m { () => {{ CFG { #[allow(unused_imports)] use other::bad; } c!() }}; }",
            ),
            params: "",
            body: "m!()",
        },
        Case {
            name: "use_changes_the_argument",
            is_accepted: false,
            items: with_other("macro_rules! m { ($e:expr) => {{ CFG use other::bad; $e }}; }"),
            params: "",
            body: "let a = bad(); a + m!(bad())",
        },
        Case {
            name: "fn_then_nested",
            is_accepted: true,
            items: "BAD\nmacro_rules! c { () => { bad() }; }\n\
                    macro_rules! m { () => {{ CFG fn bad() -> usize { 3 } c!() }}; }",
            params: "",
            body: "m!()",
        },
        Case {
            name: "fn_and_call",
            is_accepted: true,
            items: "BAD\nmacro_rules! m { () => {{ CFG fn bad() -> usize { 3 } bad() }}; }",
            params: "",
            body: "m!()",
        },
        Case {
            name: "fn_in_another_block",
            is_accepted: false,
            items: "BAD\nmacro_rules! c { () => { bad() }; }\n\
                    macro_rules! m { () => {{ CFG { #[allow(dead_code)] fn bad() -> usize { 3 } } c!() }}; }",
            params: "",
            body: "m!()",
        },
        Case {
            name: "crate_path",
            is_accepted: false,
            items: "BAD\nmacro_rules! m { () => {{ CFG fn bad() -> usize { 3 } $crate::bad() + bad() }}; }",
            params: "",
            body: "m!()",
        },
    ]);
}

/// Two expansions of one macro have variables of their own, as two macros do.
#[test]
fn a_macro_that_calls_itself_has_other_variables_in_each_expansion() {
    assert_all(&[
        Case {
            name: "rules_of_two_macros",
            is_accepted: false,
            items: "BAD\nmacro_rules! i { ($s:ident) => { $s + bad() }; }\n\
                    macro_rules! m { ($n:expr) => {{ CFG let bad = $n; i!(bad) }}; }",
            params: "",
            body: "m!(1usize)",
        },
        Case {
            name: "variable_passed_to_itself",
            is_accepted: false,
            items: "BAD\nmacro_rules! m { (@ $s:ident) => { $s + bad() }; \
                    ($n:expr) => {{ CFG let bad = $n; m!(@ bad) }}; }",
            params: "",
            body: "m!(1usize)",
        },
        Case {
            name: "variable_passed_to_itself_as_a_value",
            is_accepted: false,
            items: "BAD\nfn of(f: fn() -> usize) -> usize { f() }\n\
                    macro_rules! m { (@ $s:ident) => { $s + of(bad) }; \
                    ($n:expr) => {{ CFG let bad = $n; m!(@ bad) }}; }",
            params: "",
            body: "m!(1usize)",
        },
        Case {
            name: "variable_passed_to_itself_by_another",
            is_accepted: false,
            items: "BAD\nmacro_rules! i { ($s:ident) => { m!(@ $s) }; }\n\
                    macro_rules! m { (@ $s:ident) => { $s + bad() }; \
                    ($n:expr) => {{ CFG let bad = $n; i!(bad) }}; }",
            params: "",
            body: "m!(1usize)",
        },
        Case {
            name: "variable_used_from_the_argument_only",
            is_accepted: true,
            items: "BAD\nfn same(n: usize) -> usize { n }\n\
                    macro_rules! m { (@ $s:ident) => { same($s) }; \
                    ($n:expr) => {{ CFG let bad = $n; m!(@ bad) }}; }",
            params: "",
            body: "m!(1usize)",
        },
        Case {
            name: "variable_in_each",
            is_accepted: true,
            items: "BAD\nfn same(n: usize) -> usize { n }\n\
                    macro_rules! m { (@ $s:ident) => {{ let bad = $s + 1; same(bad) }}; \
                    ($n:expr) => {{ CFG let bad = $n; m!(@ bad) }}; }",
            params: "",
            body: "m!(1usize)",
        },
        Case {
            name: "function_passed_into_a_let",
            is_accepted: false,
            items: "BAD\nmacro_rules! m { (@ $e:expr) => {{ let bad = 1usize; bad + $e }}; \
                    () => {{ CFG m!(@ bad()) }}; }",
            params: "",
            body: "m!()",
        },
        Case {
            name: "function_passed_into_a_closure",
            is_accepted: false,
            items: "BAD\nmacro_rules! m { \
                    (@ $e:expr) => { Some(1usize).map(|bad| bad + $e).unwrap_or(0) }; \
                    () => {{ CFG m!(@ bad()) }}; }",
            params: "",
            body: "m!()",
        },
        Case {
            name: "variable_passed_on_more_than_once",
            is_accepted: false,
            items: "BAD\nmacro_rules! m { (@ $a:ident) => { $a + bad() }; \
                    (@ $a:ident $h:tt $($t:tt)*) => {{ let bad = $a + $h; m!(@ bad $($t)*) }}; \
                    ($($t:tt)*) => {{ CFG let z = 0usize; m!(@ z $($t)*) }}; }",
            params: "",
            body: "m!(1 2 3)",
        },
        Case {
            name: "macro_of_the_body",
            is_accepted: false,
            items: "BAD",
            params: "",
            body: "macro_rules! m { (@ $s:ident) => { $s + bad() }; \
                   ($n:expr) => {{ let bad = $n; m!(@ bad) }}; } m!(1usize)",
        },
    ]);
}

/// The macro may take the arguments apart: what looks like a `let` there need not bind the names
/// after it.
#[test]
fn what_the_arguments_seem_to_bind_is_a_variable_only_if_the_expansion_binds_it() {
    const OF: &str = "BAD\nfn of(f: fn() -> usize) -> usize { f() }\n\
                      macro_rules! k { ($e:expr) => { of($e) }; }\n";
    let with_of = |rest: &str| &*Box::leak(format!("{OF}{rest}").into_boxed_str());
    assert_all(&[
        Case {
            name: "statement_in_a_block",
            is_accepted: false,
            items: with_of("macro_rules! m { ($s:stmt => $e:expr) => {{ CFG { $s; } $e }}; }"),
            params: "",
            body: "m!(let bad = 1usize => of(bad))",
        },
        Case {
            name: "statement_in_a_block_then_nested",
            is_accepted: false,
            items: with_of("macro_rules! m { ($s:stmt => $e:expr) => {{ CFG { $s; } $e }}; }"),
            params: "",
            body: "m!(let bad = 1usize => k!(bad))",
        },
        Case {
            name: "let_of_a_call",
            is_accepted: false,
            items: "BAD\nmacro_rules! m { (let $f:ident = $n:expr) => {{ CFG $f() + $n }}; }",
            params: "",
            body: "m!(let bad = 3)",
        },
        Case {
            name: "closure_of_a_call",
            is_accepted: false,
            items: "BAD\nmacro_rules! m { (|$f:ident| $n:expr) => {{ CFG $f() + $n }}; }",
            params: "",
            body: "m!(|bad| 3)",
        },
        Case {
            name: "closure_of_a_value",
            is_accepted: false,
            items: with_of("macro_rules! m { (|$f:ident| $n:expr) => {{ CFG of($f) + $n }}; }"),
            params: "",
            body: "m!(|bad| 3)",
        },
        Case {
            name: "label_of_a_call",
            is_accepted: false,
            items: "BAD\nmacro_rules! m { ($f:ident = $n:expr) => {{ CFG $f() + $n }}; }",
            params: "",
            body: "m!(bad = 3)",
        },
        Case {
            name: "let_in_a_block",
            is_accepted: false,
            items: with_of(
                "macro_rules! m { (let $v:ident = $n:expr; $($e:tt)*) => \
                 {{ CFG { let $v = $n; let _ = $v; } $($e)* }}; }",
            ),
            params: "",
            body: "m!(let bad = 1usize; of(bad))",
        },
        Case {
            name: "block_taken_apart",
            is_accepted: false,
            items: with_of(
                "macro_rules! m { ({ let $v:ident = $n:expr; $($e:tt)* }) => \
                 {{ CFG { let $v = $n; let _ = $v; } $($e)* }}; }",
            ),
            params: "",
            body: "m!({ let bad = 1usize; of(bad) })",
        },
        Case {
            name: "block_put_together",
            is_accepted: true,
            items: "BAD\nfn same(n: usize) -> usize { n }\n\
                    macro_rules! m { ({ let $v:ident = $n:expr; $($e:tt)* }) => \
                    {{ CFG let $v = $n; $($e)* }}; }",
            params: "",
            body: "m!({ let bad = 1usize; same(bad) })",
        },
    ]);
}

/// The arguments are read where the call is, and again where they mean something else.
#[test]
fn an_argument_that_means_something_else_in_the_expansion_is_read_there() {
    const OTHER: &str = "mod other { pub BAD }\n\
                         #[allow(dead_code)]\nfn bad() -> usize { 3 }\n\
                         macro_rules! c { () => { bad() }; }\n";
    const TICK: &str = "BAD\nstruct S;\nimpl S { fn tick(&self) -> usize DOES { bad() } }\n\
                        struct Q;\nimpl Q { fn tick(&self) -> usize { 1 } }\n\
                        macro_rules! m { ($r:ident, $v:expr, $e:expr) => {{ CFG let $r = $v; $e }}; }\n";
    let with_other = |rest: &str| &*Box::leak(format!("{OTHER}{rest}").into_boxed_str());
    assert_all(&[
        Case {
            name: "call_that_names_another_item",
            is_accepted: false,
            items: with_other("macro_rules! m { ($e:expr) => {{ CFG use other::bad; $e }}; }"),
            params: "",
            body: "m!(c!())",
        },
        Case {
            name: "call_that_names_the_same_item",
            is_accepted: true,
            items: with_other(
                "macro_rules! m { ($e:expr) => {{ CFG { #[allow(unused_imports)] use other::bad; } $e }}; }",
            ),
            params: "",
            body: "m!(c!())",
        },
        Case {
            name: "method_of_another_type",
            is_accepted: false,
            items: TICK,
            params: "",
            body: "let r = Q; r.tick() + m!(r, S, r.tick())",
        },
        Case {
            name: "method_of_the_same_type",
            is_accepted: true,
            items: TICK,
            params: "",
            body: "let r = Q; r.tick() + m!(r, Q, r.tick())",
        },
    ]);
}

#[test]
fn the_number_of_calls_in_an_expansion_does_not_hide_the_later_ones() {
    let numbers = |count: usize| -> String { (0..count).map(|n| format!("{n} ")).collect() };
    let leak = |text: String| &*Box::leak(text.into_boxed_str());
    let many = leak(format!("m!({})", numbers(300)));
    let blocks = leak(format!("m!({})", numbers(70)));
    let too_many = format!(
        "BAD\nmacro_rules! one {{ ($x:tt) => {{ $x }}; }}\n\
         macro_rules! c {{ () => {{ bad() }}; }}\n\
         macro_rules! all {{ ($($x:tt)*) => {{ $( let _ = one!($x); )* }}; }}\n\
         macro_rules! m {{ ($($x:tt)*) => {{{{ CFG \
         $( {{ fn g() -> usize {{ $x }} let _ = g(); all!({}); }} )* c!() }}}}; }}",
        numbers(70)
    );
    assert_all(&[
        // Within the limits, only the rule that matches counts.
        Case {
            name: "many_calls",
            is_accepted: true,
            items: "BAD\nmacro_rules! one { (never) => { bad() }; ($x:tt) => { $x }; }\n\
                    macro_rules! m { ($($x:tt)*) => {{ CFG $( let _ = one!($x); )* 1usize }}; }",
            params: "",
            body: many,
        },
        Case {
            name: "many_calls_then_two_scopes",
            is_accepted: false,
            items: "BAD\nmacro_rules! one { ($x:tt) => { $x }; }\n\
                    macro_rules! c { () => { bad() }; }\n\
                    macro_rules! m { ($($x:tt)*) => {{ CFG $( let _ = one!($x); )* \
                    let a = { fn bad() -> usize { 1 } c!() }; a + c!() }}; }",
            params: "",
            body: many,
        },
        // Each block has a scope of its own, in which `all!` is read again.
        Case {
            name: "too_many_scopes",
            is_accepted: false,
            items: leak(too_many),
            params: "",
            body: blocks,
        },
    ]);
}

/// A `#[cfg(..)]` in the rules of a macro that another macro generates decides which code is
/// checked.
#[test]
fn a_cfg_in_a_generated_macro_is_evaluated() {
    let accepted: &[&str] = &[];
    for kind in &KINDS {
        let found = [kind.code];
        for (name, cfg, expected) in [
            ("off", "any()", accepted),
            ("never", "all(unix, not(unix))", accepted),
            ("on", "unix", &found[..]),
        ] {
            let inner = format!("macro_rules! inner {{ () => {{ #[cfg({cfg})] {{ bad(); }} }}; }}");
            let outer =
                format!("macro_rules! outer {{ () => {{{{ {inner} inner!(); 1usize }}}}; }}");
            let defines = format!("macro_rules! defines {{ () => {{ {inner} }}; }}");
            for (place, items, body) in [
                ("module", format!("BAD\n{outer}"), "outer!()".to_string()),
                ("body", "BAD".to_string(), format!("{outer} outer!()")),
                (
                    "later",
                    format!("BAD\n{defines}"),
                    "defines!(); inner!(); 1".to_string(),
                ),
            ] {
                let src = program(kind, &items, "", &body, "");
                let name = format!("generated_cfg_{name}_{place}-{}", kind.name);
                assert_codes(&name, &src, expected);
            }
        }
    }
}

/// The rules of a macro `m`, a call of it, and the same code written by hand.
struct Pair {
    name: &'static str,
    is_accepted: bool,
    rules: &'static str,
    args: &'static str,
    by_hand: &'static str,
}

/// Each rule without `bad` is there to be chosen if the one before it is wrongly refused, and the
/// other way round.
const PAIRS: &[Pair] = &[
    Pair {
        name: "expr",
        is_accepted: false,
        rules: "($e:expr) => { $e * bad() }; ($($t:tt)*) => { 0usize };",
        args: "1usize << 1 | 3 & 2",
        by_hand: "(1usize << 1 | 3 & 2) * bad()",
    },
    Pair {
        name: "expr_operators",
        is_accepted: false,
        rules: "($e:expr) => { usize::from($e) + bad() }; ($($t:tt)*) => { 0usize };",
        args: "1usize >= 2 && 3 != 4 || (0..=5).contains(&2)",
        by_hand: "usize::from(1usize >= 2 && 3 != 4 || (0..=5).contains(&2)) + bad()",
    },
    Pair {
        name: "ident",
        is_accepted: false,
        rules: "($i:ident) => {{ let $i = bad(); $i }}; ($($t:tt)*) => { 0usize };",
        args: "r#match",
        by_hand: "{ let r#match = bad(); r#match }",
    },
    Pair {
        name: "ident_underscore",
        is_accepted: true,
        rules: "($i:ident) => { bad() }; ($($t:tt)*) => { 0usize };",
        args: "_",
        by_hand: "0usize",
    },
    Pair {
        name: "ty",
        is_accepted: false,
        rules: "($t:ty) => { None::<$t>.map_or(bad(), |_| 0) }; ($($t:tt)*) => { 0usize };",
        args: "Vec<Vec<&'static [fn(u8) -> u8]>>",
        by_hand: "None::<Vec<Vec<&'static [fn(u8) -> u8]>>>.map_or(bad(), |_| 0)",
    },
    Pair {
        name: "ty_of_a_method",
        is_accepted: true,
        rules: "($t:ty) => { <$t>::default().len() }; ($($t:tt)*) => { bad() };",
        args: "&'static [u8]",
        by_hand: "<&'static [u8]>::default().len()",
    },
    Pair {
        name: "path",
        is_accepted: false,
        rules: "($p:path) => { $p(bad()).unwrap_or(0) }; ($($t:tt)*) => { 0usize };",
        args: "std::option::Option::Some",
        by_hand: "std::option::Option::Some(bad()).unwrap_or(0)",
    },
    Pair {
        name: "path_function",
        is_accepted: false,
        rules: "($p:path) => { $p() }; ($($t:tt)*) => { 0usize };",
        args: "crate::bad",
        by_hand: "crate::bad()",
    },
    Pair {
        name: "block",
        is_accepted: false,
        rules: "($b:block) => {{ let n = $b; n + bad() }}; ($($t:tt)*) => { 0usize };",
        args: "{ let a = 1; a }",
        by_hand: "{ let n = { let a = 1; a }; n + bad() }",
    },
    Pair {
        name: "stmt",
        is_accepted: false,
        rules: "($s:stmt) => {{ $s; bad() }}; ($($t:tt)*) => { 0usize };",
        args: "let _n = 1usize",
        by_hand: "{ let _n = 1usize; bad() }",
    },
    Pair {
        name: "pat",
        is_accepted: false,
        rules: "($p:pat) => { match Some(1usize) { $p => bad(), _ => 0 } }; ($($t:tt)*) => { 0usize };",
        args: "Some(1 | 2..=5) | None",
        by_hand: "match Some(1usize) { Some(1 | 2..=5) | None => bad(), _ => 0 }",
    },
    Pair {
        name: "literal",
        is_accepted: false,
        rules: "($l:literal) => { bad() + usize::from($l < 0) }; ($($t:tt)*) => { 0usize };",
        args: "-1",
        by_hand: "bad() + usize::from(-1 < 0)",
    },
    Pair {
        name: "literal_not_an_expression",
        is_accepted: true,
        rules: "($l:literal) => { bad() }; ($($t:tt)*) => { 0usize };",
        args: "1 + 1",
        by_hand: "0usize",
    },
    Pair {
        name: "lifetime",
        is_accepted: false,
        rules: "($l:lifetime) => { $l: loop { break $l bad() } }; ($($t:tt)*) => { 0usize };",
        args: "'a",
        by_hand: "'a: loop { break 'a bad() }",
    },
    Pair {
        name: "lifetime_as_tt",
        is_accepted: false,
        rules: "($l:tt $n:expr) => { $l: loop { break $l bad() + $n } }; ($($t:tt)*) => { 0usize };",
        args: "'a 1",
        by_hand: "'a: loop { break 'a bad() + 1 }",
    },
    Pair {
        name: "tt_equal",
        is_accepted: false,
        rules: "($a:expr, $op:tt, $b:expr) => { usize::from($a $op $b) + bad() }; ($($t:tt)*) => { 0usize };",
        args: "1, ==, 1",
        by_hand: "usize::from(1 == 1) + bad()",
    },
    Pair {
        name: "tt_shift",
        is_accepted: false,
        rules: "($op:tt) => {{ let mut n = bad(); n $op 1; n }}; ($($t:tt)*) => { 0usize };",
        args: "<<=",
        by_hand: "{ let mut n = bad(); n <<= 1; n }",
    },
    Pair {
        name: "tt_range",
        is_accepted: false,
        rules: "($op:tt) => { (1..=bad()).count() }; ($($t:tt)*) => { 0usize };",
        args: "..=",
        by_hand: "(1..=bad()).count()",
    },
    Pair {
        name: "tt_two",
        is_accepted: true,
        rules: "($op:tt) => { bad() }; ($($t:tt)*) => { 0usize };",
        args: "= =",
        by_hand: "0usize",
    },
    Pair {
        name: "item",
        is_accepted: false,
        rules: "($i:item) => {{ $i own() + bad() }}; ($($t:tt)*) => { 0usize };",
        args: "fn own() -> usize { 3 }",
        by_hand: "{ fn own() -> usize { 3 } own() + bad() }",
    },
    Pair {
        name: "vis",
        is_accepted: false,
        rules: "($v:vis fn) => {{ #[allow(dead_code)] $v struct S; bad() }}; ($($t:tt)*) => { 0usize };",
        args: "pub(crate) fn",
        by_hand: "{ #[allow(dead_code)] pub(crate) struct S; bad() }",
    },
    Pair {
        name: "vis_empty",
        is_accepted: false,
        rules: "($v:vis fn) => {{ #[allow(dead_code)] $v struct S; bad() }}; ($($t:tt)*) => { 0usize };",
        args: "fn",
        by_hand: "{ #[allow(dead_code)] struct S; bad() }",
    },
    Pair {
        name: "meta",
        is_accepted: false,
        rules: "($m:meta) => {{ #[$m] let a = 1; bad() }}; ($($t:tt)*) => { 0usize };",
        args: "allow(unused_variables)",
        by_hand: "{ #[allow(unused_variables)] let a = 1; bad() }",
    },
    Pair {
        name: "repeated",
        is_accepted: false,
        rules: "($($e:expr),* $(,)?) => { bad() $(+ $e)* }; ($($t:tt)*) => { 0usize };",
        args: "1, 2 * 3,",
        by_hand: "bad() + 1 + 2 * 3",
    },
    Pair {
        name: "repeated_once_or_more",
        is_accepted: true,
        rules: "($($e:expr);+) => { bad() }; () => { 0usize };",
        args: "",
        by_hand: "0usize",
    },
    Pair {
        name: "repeated_at_most_once",
        is_accepted: true,
        rules: "(a $(,)?) => { bad() }; (a $(,)*) => { 0usize };",
        args: "a ,,",
        by_hand: "0usize",
    },
    Pair {
        name: "repeated_nested",
        is_accepted: false,
        rules: "($([$($e:expr),*])+) => { 0 $(+ [$($e),*].len() * bad())+ }; ($($t:tt)*) => { 0usize };",
        args: "[1, 2] [3]",
        by_hand: "0 + [1, 2].len() * bad() + [3].len() * bad()",
    },
    Pair {
        name: "repeated_no_time",
        is_accepted: true,
        rules: "($($e:expr),*) => { 0usize $(+ $e * bad())* };",
        args: "",
        by_hand: "0usize",
    },
    // An `$e:expr` that is passed on is one unit, and matches neither its text nor its tokens.
    Pair {
        name: "expr_passed_on",
        is_accepted: false,
        rules: "(@ 0) => { 0usize }; (@ $e:expr) => { $e + bad() }; ($e:expr) => { m!(@ $e) };",
        args: "0",
        by_hand: "0 + bad()",
    },
    Pair {
        name: "expr_passed_on_as_tt",
        is_accepted: false,
        rules: "(@ $e:tt) => { $e + bad() }; (@ $($e:tt)*) => { 0usize }; ($e:expr) => { m!(@ $e) };",
        args: "1 + 2",
        by_hand: "(1 + 2) + bad()",
    },
    Pair {
        name: "ident_passed_on",
        is_accepted: false,
        rules: "(@ x) => { bad() }; (@ $i:ident) => { 0usize }; ($i:ident) => { m!(@ $i) };",
        args: "x",
        by_hand: "bad()",
    },
    Pair {
        name: "operator_passed_on",
        is_accepted: false,
        rules: "(@ >=) => { bad() }; (@ $($t:tt)*) => { 0usize }; ($t:tt) => { m!(@ $t) };",
        args: ">=",
        by_hand: "bad()",
    },
    Pair {
        name: "lifetime_passed_on",
        is_accepted: false,
        rules: "(@ 'a) => { bad() }; (@ $($t:tt)*) => { 0usize }; ($l:lifetime) => { m!(@ $l) };",
        args: "'a",
        by_hand: "bad()",
    },
];

#[test]
fn generated_code_is_judged_like_the_same_code_written_by_hand() {
    for pair in PAIRS {
        let Pair { rules, args, .. } = pair;
        for kind in &KINDS {
            let expected: &[&str] = if pair.is_accepted { &[] } else { &[kind.code] };
            let items = format!(
                "BAD\n#[allow(unused_macros)]\nmacro_rules! m {{ {} }}",
                rules
            );
            let programs = [
                ("macro", format!("m!({args})")),
                ("hand", pair.by_hand.to_string()),
            ];
            for (way, body) in programs {
                let src = program(kind, &items, "", &body, "");
                let name = format!("pair_{}-{}-{way}", pair.name, kind.name);
                assert_codes(&name, &src, expected);
            }
        }
    }
}

/// Whether the method allocates depends on the type of its receiver, which only the whole
/// expansion tells.
#[test]
fn a_receiver_has_the_type_that_it_has_in_the_expansion() {
    let accepted: &[&str] = &[];
    for (name, expected, items, t) in [
        (
            "value_of_a_nested_call",
            &["E0404"][..],
            "macro_rules! same { ($e:expr) => { $e }; }\n\
             macro_rules! dup { ($v:expr) => {{ CFG let c = same!($v); c.clone().len() }}; }",
            "(v: Vec<u32>) -> usize { dup!(v) }",
        ),
        (
            "dereferenced",
            &["E0404"],
            "macro_rules! dup { ($r:ident, $v:expr, $e:expr) => {{ CFG let $r: &Vec<u32> = $v; $e.clone().len() }}; }",
            "(v: &Vec<u32>) -> usize { dup!(r, v, *r) }",
        ),
        (
            "dereferenced_by_hand",
            &["E0404"],
            "",
            "(v: &Vec<u32>) -> usize { let r: &Vec<u32> = v; (*r).clone().len() }",
        ),
        (
            "unit",
            accepted,
            "macro_rules! dup { ($e:expr) => {{ CFG let c = $e; c.clone() }}; }",
            "() { dup!({}) }",
        ),
    ] {
        for (suffix, cfg) in [("plain", ""), ("cfg", CFG)] {
            let items = items.replace("CFG", cfg);
            let src = format!("{items}\n#[no_alloc]\nfn t{t}\nfn main() {{}}\n");
            assert_codes(&format!("receiver_{name}-{suffix}"), &src, expected);
        }
    }
}

#[test]
fn an_unexpanded_call_is_checked_by_all_the_rules() {
    let many: String = (0..1001).map(|n| format!("{n} ")).collect();
    let deep = "x ".repeat(130);
    for (name, rules, args) in [
        ("no_rule", "(a) => { bad() };", "b"),
        (
            "uncertain",
            "($e:expr) => { 0usize }; ($($t:tt)*) => { bad() };",
            "1 +",
        ),
        (
            "syntax",
            "(a) => { bad() }; ($e:expr_2021) => { $e };",
            "1usize",
        ),
        (
            "depth",
            "(a) => { bad() }; () => { 0usize }; ($h:tt $($t:tt)*) => { m!($($t)*) };",
            &deep,
        ),
        (
            "calls",
            "(a) => { bad() }; (@ $n:tt) => { 0usize }; ($($n:tt)*) => {{ $(let _ = m!(@ $n);)* 0usize }};",
            &many,
        ),
        // Only the inner call is not expanded.
        (
            "nested",
            "(a) => { bad() }; (@ $e:expr_2021) => { $e }; (b) => { m!(@ 1usize) };",
            "b",
        ),
    ] {
        for kind in &KINDS {
            let items = format!("BAD\nmacro_rules! m {{ {rules} }}");
            let src = program(kind, &items, "", &format!("m!({args})"), "");
            // rustc rejects some of the programs as well.
            let (output, codes) = check(&format!("unexpanded_{name}-{}", kind.name), &src);
            assert!(
                codes.iter().any(|code| code == kind.code),
                "{name}:\n{output}"
            );
        }
    }
}

/// An operation of an effect trait needs its capability, which is not passed into generated code.
#[test]
fn a_capability_is_used_only_in_arguments() {
    const STORE: &str = "#[effect]\ntrait Store { fn save(&self, n: u32) -> u32; }\n\
                         fn put(n: u32) -> u32 with { Store } { Store::save(n) }\n\
                         macro_rules! id { ($e:expr) => {{ CFG $e }}; }\n\
                         macro_rules! twice { ($e:expr) => { $e + $e }; }\n";
    const EITHER: &str = "macro_rules! either { ($e:expr) => {{ #[cfg(unix)] let a = $e; \
                          #[cfg(not(unix))] let a = $e; a }}; }\n";
    let accepted: &[&str] = &[];
    for (name, expected, f) in [
        ("call", accepted, "with { Store } { id!(put(1)) }"),
        (
            "operation",
            accepted,
            "with { Store } { id!(Store::save(1)) }",
        ),
        (
            "either_call",
            accepted,
            "with { Store } { either!(put(1)) }",
        ),
        (
            "either_operation",
            accepted,
            "with { Store } { either!(Store::save(1)) }",
        ),
        ("undeclared", &["E0101"], "with {} { id!(put(1)) }"),
        ("undeclared_twice", &["E0101"], "with {} { twice!(put(1)) }"),
    ] {
        for (suffix, cfg) in [("plain", ""), ("cfg", CFG)] {
            let store = STORE.replace("CFG", cfg);
            let src = format!("{store}{EITHER}fn f() -> u32 {f}\nfn main() {{}}\n");
            assert_codes(&format!("capability_{name}-{suffix}"), &src, expected);
        }
    }
    let src = format!(
        "{STORE}macro_rules! p {{ () => {{ put(1) }}; }}\n\
         fn f() -> u32 with {{ Store }} {{ p!() }}\nfn main() {{}}\n"
    );
    let (output, codes) = check("capability_in_rules", &src.replace("CFG", ""));
    assert!(codes.iter().any(|code| code == "E0107"), "{output}");
}

/// The generated code has the argument twice, and names it at one place of the program.
#[test]
fn an_argument_is_reported_once_at_its_call() {
    let src = "fn now() -> u32 with { Clock } { let _ = std::time::Instant::now(); 1 }\n\
               macro_rules! m { ($e:expr) => { $e + $e }; }\n\
               fn f() -> u32 with {} {\n    m!(now())\n}\nfn main() {}\n";
    let (output, codes) = check("reported_once", src);
    assert_eq!(codes, ["E0101"], "{output}");
    assert_eq!(output.matches("error[").count(), 1, "{output}");
    assert!(output.contains("main.rsfx:4"), "{output}");
}

/// `result` and the macros of the program, in a contract.
#[test]
fn a_macro_in_a_contract_is_checked_by_the_code_that_it_generates() {
    const RULES: &str = "fn now() -> u32 with { Clock } { let _ = std::time::Instant::now(); 1 }\n\
                         macro_rules! m { (now) => { now() > 0 }; ($e:expr) => {{ CFG $e > 0 }}; }\n";
    let accepted: &[&str] = &[];
    for (name, expected, contract) in [
        ("result", accepted, "ensures m!(result)"),
        ("argument", accepted, "requires m!(n)"),
        ("effect", &["E0101"][..], "ensures result > 0 && m!(now)"),
    ] {
        for (suffix, cfg) in [("plain", ""), ("cfg", CFG)] {
            let rules = RULES.replace("CFG", cfg);
            let src = format!(
                "{rules}fn one(n: u32) -> u32\n    with {{}}\n    {contract}\n{{ n.max(1) }}\nfn main() {{}}\n"
            );
            assert_codes(&format!("contract_{name}-{suffix}"), &src, expected);
        }
    }
}

/// The lines of `output` that report a call of `sum` under `#[no_alloc]`.
fn calls_of_sum(output: &str) -> Vec<&str> {
    let lines = output
        .lines()
        .filter(|line| line.starts_with("error[E0404]"));
    lines
        .filter(|line| line.contains("cannot call `sum`"))
        .collect()
}

/// Of `odd!`, only the name is known where `outer!` calls it, so the call stays in the code of
/// `outer!`, which is what the body has.
#[test]
fn a_call_that_stays_in_generated_code_is_named_by_the_call_in_the_body() {
    let src = "fn sum() -> usize { vec![1u32].len() }
mod n {
    macro_rules! odd { () => { sum() }; }
    pub(crate) use odd;
}
use n::odd;
macro_rules! outer { () => { odd!() }; }
#[no_alloc]
fn f() -> usize { outer!() }
fn main() {}
";
    let (output, _) = check("name-of-a-staying-call", src);
    let found = calls_of_sum(&output);
    assert_eq!(found.len(), 1, "{output}");
    assert!(
        found[0].contains("(in the expansion of `outer!`)"),
        "{output}"
    );
}

/// `shadow!` has more code than is put in its place. The argument means another function in it than at
/// the call, so it is reported in that code, but it is written in the body and not by the macro.
#[test]
fn an_argument_of_a_call_that_stays_is_not_named_by_its_macro() {
    let src = format!(
        "fn sum() -> usize {{ 1 }}
mod heap {{ pub fn sum() -> usize {{ vec![1u32].len() }} }}
macro_rules! shadow {{ ($e:expr) => {{{{ use crate::heap::sum; let _ = \"{}\"; $e }}}}; }}
#[no_alloc]
fn f() -> usize {{ shadow!(sum()) }}
fn main() {{}}
",
        "x".repeat(61_000)
    );
    let (output, _) = check("name-of-an-argument-of-a-staying-call", &src);
    let found = calls_of_sum(&output);
    assert_eq!(found.len(), 1, "{output}");
    assert!(!found[0].contains("in the expansion of"), "{output}");
}
