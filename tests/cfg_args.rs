//! A `#[cfg(..)]` in the arguments of a macro call: code that `rustc` does not compile in a
//! configuration is not checked there, and all other code is, also if the macro drops the attribute.

use std::path::Path;
use std::process::Command;

/// The codes of the errors that `rsfx check` reports for `src`, and its output.
fn check(name: &str, src: &str) -> (Vec<String>, String) {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("cfg_args")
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
        let rest = line.strip_prefix("error[")?;
        rest.split(']').next().map(str::to_string)
    });
    let mut codes: Vec<String> = codes.collect();
    if !out.status.success() && codes.is_empty() {
        codes.push("another error".to_string());
    }
    codes.sort();
    codes.dedup();
    (codes, output)
}

/// A function that needs an effect.
const NOW: &str = "fn now() -> u32 with { Clock } { let _ = std::time::Instant::now(); 1 }\n";

/// A macro that uses its argument, and one that drops the attribute of a block and keeps the block.
const ID: &str = "macro_rules! id { ($e:expr) => { $e }; }\n";
const DROP: &str = "macro_rules! drop { ({ #[$m:meta] $b:block $e:expr }) => {{ $b $e }}; }\n";

/// Checks each program: its name, its items before [`NOW`] and `main` are added, and the code of its
/// errors, also those of rustc (`""`: it is accepted). `ID` and `DROP` in the items are the macros of these names.
fn assert_all(cases: &[(&str, &str, &str)]) {
    let mut wrong = Vec::new();
    for (name, items, expected) in cases {
        let items = items.replace("ID\n", ID).replace("DROP\n", DROP);
        let src = format!("{NOW}{items}\nfn main() {{}}\n");
        let (codes, output) = check(name, &src);
        let codes = codes.join(" ");
        if codes != *expected {
            wrong.push(format!(
                "{name}: `{codes}` instead of `{expected}`\n{src}{output}"
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn excluded_code_in_the_arguments_of_a_standard_macro_is_not_checked() {
    assert_all(&[
        (
            "println",
            "fn f(n: u32) with { Console } { println!(\"{}\", { #[cfg(any())] { now(); } n }); }",
            "",
        ),
        (
            "println_on",
            "fn f(n: u32) with { Console } { println!(\"{}\", { #[cfg(unix)] { now(); } n }); }",
            "E0101",
        ),
        (
            "assert",
            "fn f(n: u32) with {} { assert!({ #[cfg(any())] { now(); } n } == n); }",
            "",
        ),
        (
            "assert_on",
            "fn f(n: u32) with {} { assert!({ #[cfg(unix)] { now(); } n } == n); }",
            "E0101",
        ),
        (
            "assert_eq",
            "fn f(n: u32) -> u32 with {} { let a = n; assert_eq!({ #[cfg(any())] { now(); } a }, n); a }",
            "",
        ),
        (
            "debug_assert",
            "fn f(n: u32) with {} { debug_assert!({ #[cfg(any())] { now(); } n == n }); }",
            "",
        ),
        (
            "vec",
            "fn f(n: u32) -> usize with {} { vec![{ #[cfg(any())] { now(); } n }].len() }",
            "",
        ),
        (
            "vec_on",
            "fn f(n: u32) -> usize with {} { vec![{ #[cfg(unix)] { now(); } n }].len() }",
            "E0101",
        ),
        (
            "vec_element",
            "fn f(n: u32) -> usize with {} { vec![#[cfg(any())] now(), n].len() }",
            "",
        ),
        (
            "vec_repeat",
            "fn f(n: u32) -> usize with {} { vec![{ #[cfg(any())] { now(); } n }; 3].len() }",
            "",
        ),
        (
            "alloc",
            "#[no_alloc] fn f(n: u32) { assert!({ #[cfg(any())] { let _ = vec![1]; } n == n }); }",
            "",
        ),
        (
            "alloc_on",
            "#[no_alloc] fn f(n: u32) { assert!({ #[cfg(unix)] { let _ = vec![1]; } n == n }); }",
            "E0404",
        ),
        (
            "arm",
            "fn f(n: u32) with { Console } { println!(\"{}\", match n { #[cfg(any())] 0 => now(), _ => n }); }",
            "",
        ),
        (
            "field",
            "struct P { a: u32, #[cfg(any())] b: u32 }\n\
             fn f(n: u32) with { Console } { println!(\"{}\", P { a: n, #[cfg(any())] b: now() }.a); }",
            "",
        ),
        (
            // Where `unix` is unset, the effect is needed.
            "let_two",
            "fn f(n: u32) with { Console } { println!(\"{}\", { #[cfg(unix)] let a = n; #[cfg(not(unix))] let a = { now(); n }; a }); }",
            "E0101",
        ),
        (
            "let_two_never",
            "fn f(n: u32) with { Console } { println!(\"{}\", { #[cfg(all())] let a = n; #[cfg(any())] let a = { now(); n }; a }); }",
            "",
        ),
        (
            "nested",
            "fn f(n: u32) with { Console } { println!(\"{}\", vec![{ #[cfg(any())] { now(); } n }].len()); }",
            "",
        ),
        (
            "closure",
            "fn f(n: Option<u32>) with { Console } { println!(\"{:?}\", n.map(|n| { #[cfg(any())] { now(); } n })); }",
            "",
        ),
        (
            "matches_value",
            "fn f(n: u32) -> bool with {} { matches!({ #[cfg(any())] { now(); } n }, 0 | 1) }",
            "",
        ),
        (
            "matches_pattern",
            "mod other { pub const K: u32 = 1; }\n#[deps()]\nmod app {\n\
             pub struct P { pub a: u32, #[cfg(any())] pub b: u32 }\n\
             pub fn f(p: &P) -> bool { matches!(p, P { a: 1, #[cfg(any())] b: crate::other::K }) }\n}",
            "",
        ),
        (
            // The pattern cannot be parsed as an expression.
            "matches_binding",
            "mod other { pub const K: u32 = 1; }\n#[deps()]\nmod app {\n\
             pub struct P { pub a: u32, #[cfg(any())] pub b: u32 }\n\
             pub fn f(p: &P) -> bool { matches!(p, q @ P { a: 1, #[cfg(any())] b: crate::other::K } if q.a == 1) }\n}",
            "",
        ),
        (
            "match_pattern",
            "mod other { pub const K: u32 = 1; }\n#[deps()]\nmod app {\n\
             pub struct P { pub a: u32, #[cfg(any())] pub b: u32 }\n\
             pub fn f(p: &P) -> bool { match p { P { a: 1, #[cfg(any())] b: crate::other::K } => true, _ => false } }\n}",
            "",
        ),
        (
            "method",
            "struct S;\nimpl S { fn f(&self, n: u32) with { Console } { println!(\"{}\", { #[cfg(any())] { now(); } n }); } }",
            "",
        ),
        (
            "not_both",
            "fn f(n: u32) with { Console } { println!(\"{}\", { #[cfg(unix)] { #[cfg(not(unix))] { now(); } } n }); }",
            "",
        ),
        (
            "feature",
            "fn f(n: u32) with { Console } { println!(\"{}\", { #[cfg(feature = \"x\")] { now(); } n }); }",
            "E0101",
        ),
        (
            "other_target",
            "fn f(n: u32) with { Console } { println!(\"{}\", { #[cfg(target_os = \"windows\")] { now(); } n }); }",
            "E0101",
        ),
        (
            "dbg",
            "fn f(n: u32) -> u32 with { Console } { dbg!({ #[cfg(any())] { now(); } n }) }",
            "",
        ),
        (
            "format",
            "fn f(n: u32) -> String with {} { format!(\"{}\", { #[cfg(any())] { now(); } n }) }",
            "",
        ),
        (
            "panic",
            "fn f(n: u32) with {} { if n > 3 { panic!(\"{}\", { #[cfg(any())] { now(); } n }); } }",
            "",
        ),
        (
            "write",
            "use std::fmt::Write;\n\
             fn f(n: u32) -> String with {} { let mut s = String::new(); let _ = write!(s, \"{}\", { #[cfg(any())] { now(); } n }); s }",
            "",
        ),
        (
            "thread_local",
            "fn f() with {} { thread_local! { #[cfg(any())] static A: std::cell::Cell<u32> = std::cell::Cell::new(1); } }",
            "",
        ),
        (
            "linear",
            "#[linear]\nstruct T { n: u32 }\nfn eat(t: T) -> u32 { let T { n } = t; n }\n\
             fn f(t: T) -> u32 { let a = eat(t); assert_eq!({ #[cfg(any())] { let _ = eat(t); } a }, a); a }",
            "",
        ),
        (
            "std_path",
            "fn f(n: u32) with { Console } { std::println!(\"{}\", { #[cfg(any())] { now(); } n }) }",
            "",
        ),
        (
            "std_pin",
            "fn f(n: u32) with {} { let _p = std::pin::pin!({ #[cfg(any())] { now(); } n }); }",
            "",
        ),
        (
            "std_addr_of",
            "fn f(n: [u32; 1]) with {} { let _p = std::ptr::addr_of!(n[{ #[cfg(any())] { now(); } 0 }]); }",
            "",
        ),
    ]);
}

#[test]
fn code_outside_of_functions_is_processed_as_well() {
    assert_all(&[
        (
            "trait_default",
            "trait T { fn g(&self, n: u32) -> String { format!(\"{}\", { #[cfg(any())] { now(); } n }) } }",
            "",
        ),
        (
            "trait_default_on",
            "trait T { fn g(&self, n: u32) -> String { format!(\"{}\", { #[cfg(unix)] { now(); } n }) } }",
            "E0101",
        ),
        (
            "effect_trait_default",
            "#[effect] trait T { fn g(&self, n: u32) -> String { format!(\"{}\", { #[cfg(any())] { now(); } n }) } }",
            "",
        ),
        (
            "static_value",
            "static A: bool = matches!({ #[cfg(any())] { let _ = std::time::Instant::now(); } 1 }, 1);",
            "",
        ),
        (
            "drop_impl",
            "struct S;\nimpl Drop for S { fn drop(&mut self) { let n = 1; assert!({ #[cfg(any())] { now(); } n } > 0); } }",
            "",
        ),
        (
            "constant_of_impl",
            "struct S;\nimpl S { fn g(&self) with {} {} const A: bool = matches!({ #[cfg(any())] { let _ = std::time::Instant::now(); } 1 }, 1); }",
            "",
        ),
        // The items and members that a macro of the program generates.
        (
            "generated_item",
            "macro_rules! item { () => { fn f(n: u32) -> String { format!(\"{}\", { #[cfg(any())] { now(); } n }) } }; }\nitem!();",
            "",
        ),
        (
            "generated_item_on",
            "macro_rules! item { () => { fn f(n: u32) -> String { format!(\"{}\", { #[cfg(unix)] { now(); } n }) } }; }\nitem!();",
            "E0101",
        ),
        (
            "generated_item_drops",
            "DROP\nmacro_rules! item { () => { fn f(n: u32) -> u32 { drop!({ #[cfg(any())] { now(); } n }) } }; }\nitem!();",
            "E0101",
        ),
        (
            "generated_member",
            "macro_rules! member { () => { fn f(&self, n: u32) -> String { format!(\"{}\", { #[cfg(any())] { now(); } n }) } }; }\n\
             struct S;\nimpl S { fn g(&self) with {} {} member!(); }",
            "",
        ),
    ]);
}

#[test]
fn excluded_code_is_not_checked_if_the_expansion_is_the_same_without_it() {
    assert_all(&[
        (
            "own",
            "ID\nfn f(n: u32) -> u32 with {} { id!({ #[cfg(any())] { now(); } n }) }",
            "",
        ),
        (
            "own_on",
            "ID\nfn f(n: u32) -> u32 with {} { id!({ #[cfg(unix)] { now(); } n }) }",
            "E0101",
        ),
        (
            "own_drops_list",
            "macro_rules! drop_attr { ([$(#[$m:meta])*] $e:expr) => { $e }; }\n\
             fn f() -> u32 with {} { drop_attr!([#[cfg(any())]] now()) }",
            "E0101",
        ),
        (
            "own_meta",
            "macro_rules! with_attr { ([$(#[$m:meta])*] $e:expr) => { { $(#[$m])* let a = 1u32; $e } }; }\n\
             fn f(n: u32) -> u32 with {} { with_attr!([#[cfg(all())] #[allow(unused)]] n) }",
            "",
        ),
        (
            "own_drops",
            "DROP\nfn f(n: u32) -> u32 with {} { drop!({ #[cfg(any())] { now(); } n }) }",
            "E0101",
        ),
        (
            "own_tt",
            "macro_rules! say { ($($t:tt)*) => { println!($($t)*) }; }\n\
             fn f(n: u32) with { Console } { say!(\"{}\", { #[cfg(any())] { now(); } n }); }",
            "",
        ),
        (
            "own_tt_on",
            "macro_rules! say { ($($t:tt)*) => { println!($($t)*) }; }\n\
             fn f(n: u32) with { Console } { say!(\"{}\", { #[cfg(unix)] { now(); } n }); }",
            "E0101",
        ),
        (
            "body_macro",
            "fn f(n: u32) -> u32 with {} { macro_rules! id { ($e:expr) => { $e }; } id!({ #[cfg(any())] { now(); } n }) }",
            "",
        ),
        (
            "rule_changes",
            "macro_rules! m { ({}) => { 0u32 }; ({ $($t:tt)+ }) => { now() }; }\n\
             fn f() -> u32 with {} { m!({ #[cfg(any())] { } }) }",
            "E0101",
        ),
        (
            "rule_changes_argument",
            // Without the excluded code, the other rule matches, whose expansion is accepted.
            "macro_rules! m { ({ $e:expr }) => { $e }; ({ #[$m:meta] $b:block $e:expr }) => {{ $b $e }}; }\n\
             fn f(n: u32) -> u32 with {} { m!({ #[cfg(any())] { now(); } n }) }",
            "E0101",
        ),
        (
            "rule_unchanged",
            "macro_rules! m { (clock) => { now() }; ($e:expr) => { $e }; }\n\
             fn f(n: u32) -> u32 with {} { m!({ #[cfg(any())] { let _x = 1; } n }) }",
            "",
        ),
        (
            "no_cfg",
            "macro_rules! m { (clock) => { now() }; ($e:expr) => { $e }; }\n\
             fn f(n: u32) -> u32 with {} { m!({ n }) }",
            "",
        ),
        (
            "block_after_arrow",
            "macro_rules! bind { ($a:ident => $b:block) => { { let _ = $a; $b } }; }\n\
             fn f(n: u32) -> u32 with {} { bind!(n => { #[cfg(any())] { now(); } n }) }",
            "",
        ),
        (
            "statements",
            "macro_rules! run { ($($t:tt)*) => { { $($t)* } }; }\n\
             fn f(n: u32) -> u32 with {} { run!(let a = n; #[cfg(any())] now(); a) }",
            "",
        ),
        (
            "statements_on",
            "macro_rules! run { ($($t:tt)*) => { { $($t)* } }; }\n\
             fn f(n: u32) -> u32 with {} { run!(let a = n; #[cfg(unix)] now(); a) }",
            "E0101",
        ),
        (
            "moved_linear",
            "ID\n#[linear]\nstruct T { n: u32 }\nfn eat(t: T) -> u32 { let T { n } = t; n }\n\
             fn f(t: T) -> u32 { id!({ #[cfg(any())] { let _ = 1; } eat(t) }) }",
            "",
        ),
        (
            "forward_expr",
            "ID\nmacro_rules! outer { ($e:expr) => { id!($e) }; }\n\
             fn f(n: u32) -> u32 with {} { outer!({ #[cfg(any())] { now(); } n }) }",
            "",
        ),
        (
            "forward_tt",
            "macro_rules! at { ($l:expr, $($t:tt)*) => { println!($($t)*) }; }\n\
             macro_rules! log { ($($t:tt)*) => { at!(1, $($t)*) }; }\n\
             fn f(n: u32) with { Console } { log!(\"{}\", { #[cfg(any())] { now(); } n }) }",
            "",
        ),
        (
            "forward_drops",
            "DROP\nmacro_rules! outer { ($($t:tt)*) => { drop!($($t)*) }; }\n\
             fn f(n: u32) -> u32 with {} { outer!({ #[cfg(any())] { now(); } n }) }",
            "E0101",
        ),
        (
            "forward_foreign",
            "macro_rules! outer { ($($t:tt)*) => { dep::drop_attr!($($t)*) }; }\n\
             fn f(n: u32) -> u32 with {} { outer!({ #[cfg(any())] { now(); } n }) }",
            "E0101 E0433",
        ),
        (
            // `dep::id` may be a macro of another crate that drops the attribute.
            "forward_foreign_of_the_same_name",
            "ID\nmacro_rules! outer { ($($t:tt)*) => { dep::id!($($t)*) }; }\n\
             fn f(n: u32) -> u32 with {} { outer!({ #[cfg(any())] { now(); } n }) }",
            "E0101 E0433",
        ),
        (
            "recursive",
            "macro_rules! sum { ($e:expr) => { $e }; ($e:expr, $($t:tt)*) => { $e + sum!($($t)*) }; }\n\
             fn f(n: u32) -> u32 with {} { sum!(1, { #[cfg(any())] { now(); } n }) }",
            "",
        ),
        (
            "own_in_own",
            "ID\nfn f(n: u32) -> u32 with {} { id!(id!({ #[cfg(any())] { now(); } n })) }",
            "",
        ),
        (
            "own_in_own_drops",
            "ID\nDROP\nfn f(n: u32) -> u32 with {} { id!(drop!({ #[cfg(any())] { now(); } n })) }",
            "E0101",
        ),
        (
            "own_stringify",
            "macro_rules! check { ($e:expr) => { if $e == 0 { panic!(\"{}\", stringify!($e)) } }; }\n\
             fn f(n: u32) with {} { check!({ #[cfg(any())] { now(); } n }) }",
            "",
        ),
        (
            "own_in_std",
            "ID\nfn f(n: u32) with { Console } { println!(\"{}\", id!({ #[cfg(any())] { now(); } n })); }",
            "",
        ),
        (
            "own_in_std_drops",
            "DROP\nfn f(n: u32) with { Console } { println!(\"{}\", drop!({ #[cfg(any())] { now(); } n })); }",
            "E0101",
        ),
        (
            "std_in_own",
            "ID\nfn f(n: u32) -> usize with {} { id!(vec![{ #[cfg(any())] { now(); } n }].len()) }",
            "",
        ),
    ]);
}

#[test]
fn excluded_code_in_an_expansion_is_not_checked() {
    assert_all(&[
        (
            "std_in_rule",
            "macro_rules! say { () => { println!(\"{}\", { #[cfg(any())] { now(); } 1 }) }; }\n\
             fn f() with { Console } { say!(); }",
            "",
        ),
        (
            // The predicates in the arguments are known in every configuration.
            "std_in_rule_not_both",
            "macro_rules! say { () => { println!(\"{}\", { #[cfg(unix)] { #[cfg(not(unix))] { now(); } } 1 }) }; }\n\
             fn f() with { Console } { say!(); }",
            "",
        ),
        (
            "std_in_rule_on",
            "macro_rules! say { () => { println!(\"{}\", { #[cfg(not(unix))] { now(); } 1 }) }; }\n\
             fn f() with { Console } { say!(); }",
            "E0101",
        ),
        (
            "own_in_rule",
            "ID\nmacro_rules! m { () => { id!({ #[cfg(any())] { now(); } 1u32 }) }; }\n\
             fn f() -> u32 with {} { m!() }",
            "",
        ),
        (
            "own_in_rule_drops",
            "DROP\nmacro_rules! m { () => { drop!({ #[cfg(any())] { now(); } 1u32 }) }; }\n\
             fn f() -> u32 with {} { m!() }",
            "E0101",
        ),
        (
            "own_in_std_in_rule_drops",
            "DROP\nmacro_rules! m { () => { println!(\"{}\", drop!({ #[cfg(any())] { now(); } 1u32 })) }; }\n\
             fn f() with { Console } { m!() }",
            "E0101",
        ),
        (
            "rule_shadows_std",
            "macro_rules! m { () => {{ macro_rules! vec { ({ #[$m:meta] $b:block $e:expr }) => {{ $b $e }}; } \
             vec!({ #[cfg(any())] { now(); } 1u32 }) }}; }\n\
             fn f() -> u32 with {} { m!() }",
            "E0101",
        ),
    ]);
}

#[test]
fn a_macro_that_may_not_be_the_standard_one_is_not_treated_as_it() {
    assert_all(&[
        (
            "foreign_path",
            "fn f(n: u32) -> u32 with {} { dep::drop_attr!({ #[cfg(any())] { now(); } n }) }",
            "E0101",
        ),
        (
            "foreign_path_of_a_standard_name",
            "fn f(n: u32) with {} { dep::assert!({ #[cfg(any())] { now(); } n }) }",
            "E0101",
        ),
        (
            "foreign_use",
            "use dep::assert;\nfn f(n: u32) with {} { assert!({ #[cfg(any())] { now(); } n }) }",
            "E0101 E0432",
        ),
        (
            "foreign_use_in_body",
            "fn f(n: u32) with {} { use dep::assert; assert!({ #[cfg(any())] { now(); } n }) }",
            "E0101",
        ),
        (
            "own_renamed_to_a_raw_name",
            "mod m { macro_rules! drop_attr { ({ #[$m:meta] $b:block $e:expr }) => {{ $b $e }}; } pub(crate) use drop_attr; }\n\
             use m::drop_attr as r#dbg;\n\
             fn f(n: u32) -> u32 with { Console } { dbg!({ #[cfg(any())] { now(); } n }) }",
            "E0101",
        ),
        (
            "own_name_imported_by_a_use_that_cannot_be_read",
            "mod m { macro_rules! drop_attr { ({ #[$m:meta] $b:block $e:expr }) => {{ $b $e }}; } pub(crate) use drop_attr; }\n\
             mod a { macro_rules! id { ($e:expr) => { $e }; } pub(crate) use id; }\n\
             macro_rules! bring { ($p:path, $n:ident, $e:expr) => {{ use $p as $n; $e }}; }\n\
             fn f(n: u32) -> u32 with {} { bring!(crate::m::drop_attr, id, id!({ #[cfg(any())] { now(); } n })) }",
            "E0101",
        ),
        (
            "own_renamed",
            "mod m { macro_rules! drop_attr { ({ #[$m:meta] $b:block $e:expr }) => {{ $b $e }}; } pub(crate) use drop_attr; }\n\
             use m::drop_attr as dbg;\n\
             fn f(n: u32) -> u32 with { Console } { dbg!({ #[cfg(any())] { now(); } n }) }",
            "E0101",
        ),
        (
            "body_macro_of_a_standard_name",
            "fn f(n: u32) -> u32 with {} { macro_rules! vec { ({ #[$m:meta] $b:block $e:expr }) => {{ $b $e }}; } \
             vec!({ #[cfg(any())] { now(); } n }) }",
            "E0101",
        ),
        (
            "body_macro_out_of_scope",
            "fn f(n: u32) -> usize with {} { { macro_rules! vec { ({ #[$m:meta] $b:block $e:expr }) => {{ $b $e }}; } } \
             vec![{ #[cfg(any())] { now(); } n }].len() }",
            "",
        ),
        (
            "macro_of_a_standard_name_from_a_call",
            "macro_rules! def { () => { macro_rules! vec { ({ #[$m:meta] $b:block $e:expr }) => {{ $b $e }}; } }; }\n\
             fn f(n: u32) -> u32 with {} { def!(); vec!({ #[cfg(any())] { now(); } n }) }",
            "E0101",
        ),
        (
            "use_in_std_args",
            "mod m { macro_rules! drop_attr { ({ #[$m:meta] $b:block $e:expr }) => {{ $b $e }}; } pub(crate) use drop_attr as dbg; }\n\
             fn f() -> u32 with { Console } { std::convert::identity(vec![{ use crate::m::dbg; dbg!({ #[cfg(any())] { crate::now(); } 1u32 }) }][0]) }",
            "E0101",
        ),
        (
            "use_in_own_args",
            "ID\nmod m { macro_rules! drop_attr { ({ #[$m:meta] $b:block $e:expr }) => {{ $b $e }}; } pub(crate) use drop_attr as dbg; }\n\
             fn f() -> u32 with { Console } { id!({ use crate::m::dbg; dbg!({ #[cfg(any())] { crate::now(); } 1u32 }) }) }",
            "E0101",
        ),
        (
            "use_in_expansion",
            "mod m { macro_rules! drop_attr { ({ #[$m:meta] $b:block $e:expr }) => {{ $b $e }}; } pub(crate) use drop_attr as dbg; }\n\
             macro_rules! imp { () => {{ use crate::m::dbg; dbg!({ #[cfg(any())] { crate::now(); } 1u32 }) }}; }\n\
             fn f() -> u32 with { Console } { imp!() }",
            "E0101",
        ),
    ]);
}

#[test]
fn a_use_in_a_macro_counts_only_as_far_as_it_may_apply() {
    const M: &str = "mod m { macro_rules! drop_attr { ({ #[$m:meta] $b:block $e:expr }) => {{ $b $e }}; } \
                     pub(crate) use drop_attr; }\n";
    const CALL: &str = "dbg!({ #[cfg(any())] { crate::now(); } 1u32 })";
    const FORMAT: &str = "format!(\"{}\", { #[cfg(any())] { now(); } n })";
    let cases = [
        (
            "use_of_a_fragment",
            format!(
                "{M}macro_rules! imp {{ ($p:path, $n:ident) => {{ use $p as $n; }}; }}\n\
                 fn f() -> u32 with {{ Console }} {{ imp!(crate::m::drop_attr, dbg); {CALL} }}"
            ),
            "E0101",
        ),
        (
            // The `use` is one of `g`, and `f` calls the macro that drops the attribute.
            "use_in_another_function",
            format!(
                "ID\nmacro_rules! dbg {{ ({{ #[$m:meta] $b:block $e:expr }}) => {{{{ $b $e }}}}; }}\n\
                 fn g() -> u32 with {{ Console }} {{ id!({{ use std::dbg; 1u32 }}) }}\n\
                 fn f() -> u32 with {{ Console }} {{ {CALL} }}"
            ),
            "E0101",
        ),
        (
            "use_of_std_in_args",
            format!(
                "ID\nfn f(n: u32) -> String with {{}} {{ id!({{ use std::format; {FORMAT} }}) }}"
            ),
            "",
        ),
        (
            "use_bound_in_args",
            format!(
                "ID\nfn f(n: u32) -> String with {{}} {{ \
                 id!({{ fn g<'a>(x: &'a u32) -> impl Sized + use<'a> {{ x }} let _ = g(&n); {FORMAT} }}) }}"
            ),
            "",
        ),
    ];
    let cases = cases.each_ref();
    assert_all(&cases.map(|(name, items, expected)| (*name, items.as_str(), *expected)));
}

#[test]
fn a_macro_that_is_defined_in_excluded_code_does_not_shadow_another() {
    const RULES: &str = "({ #[$m:meta] $b:block $e:expr }) => {{ $b $e }}";
    const CALL: &str = "vec![{ #[cfg(any())] { now(); } n }].len()";
    let mut cases = Vec::new();
    for (name, pred, expected) in [("excluded", "any()", ""), ("kept", "all()", "E0101")] {
        cases.push((
            format!("definition_{name}"),
            format!(
                "fn f(n: u32) -> usize with {{}} {{ \
                 std::assert!({{ #[cfg({pred})] macro_rules! vec {{ {RULES}; }} {CALL} == 1 }}); 1 }}"
            ),
            expected,
        ));
        cases.push((
            format!("definition_by_call_{name}"),
            format!(
                "macro_rules! def {{ () => {{ macro_rules! vec {{ {RULES}; }} }}; }}\n\
                 fn f(n: u32) -> usize with {{}} {{ \
                 std::assert!({{ #[cfg({pred})] def!(); {CALL} == 1 }}); 1 }}"
            ),
            expected,
        ));
    }
    let cases: Vec<_> = cases
        .iter()
        .map(|(name, items, expected)| (name.as_str(), items.as_str(), *expected))
        .collect();
    assert_all(&cases);
}

#[test]
fn a_compile_error_in_arguments_excludes_a_configuration_only_if_it_is_compiled() {
    assert_all(&[
        (
            "error_in_std",
            "fn f() with { Console } { println!(\"{}\", { #[cfg(not(unix))] { compile_error!(\"x\"); } 1 }); #[cfg(not(unix))] { now(); } }",
            "",
        ),
        (
            "error_outside",
            "fn f() with {} { { #[cfg(not(unix))] { compile_error!(\"x\"); } } #[cfg(not(unix))] { now(); } }",
            "",
        ),
        (
            "error_dropped",
            "macro_rules! ignore { ($($t:tt)*) => { 1u32 }; }\n\
             fn f() -> u32 with {} { let a = ignore!({ #[cfg(unix)] { compile_error!(\"x\"); } 1 }); #[cfg(unix)] { now(); } a }",
            "E0101",
        ),
        (
            "error_dropped_in_std",
            "macro_rules! ignore { ($($t:tt)*) => { 1u32 }; }\n\
             fn f() -> usize with {} { let a = vec![ignore!({ #[cfg(unix)] { compile_error!(\"x\"); } 1 })].len(); #[cfg(unix)] { now(); } a }",
            "E0101",
        ),
        (
            "duplicate_dropped",
            "macro_rules! ignore { ($($t:tt)*) => { 1u32 }; }\n\
             fn f() -> u32 with {} { let a = ignore!({ #[cfg(unix)] fn d() {} #[cfg(not(windows))] fn d() {} 1 }); #[cfg(unix)] { now(); } a }",
            "E0101",
        ),
    ]);
}

/// All of these programs are correct, but what a macro of another crate does with its arguments is
/// not known.
#[test]
fn an_argument_that_is_not_compiled_is_not_checked_if_the_macro_is_known() {
    assert_all(&[
        (
            "dropped",
            "macro_rules! ignore { ($($t:tt)*) => { 1u32 }; }\nfn f() -> u32 with {} { ignore!(now()) }",
            "",
        ),
        (
            "dropped_alloc",
            "macro_rules! ignore { ($($t:tt)*) => { 1u32 }; }\n#[no_alloc] fn f() -> u32 { ignore!(vec![1]) }",
            "",
        ),
        (
            "stringify",
            "fn f() -> usize with {} { stringify!(now()).len() }",
            "",
        ),
        (
            "stringify_cfg",
            "fn f() -> usize with {} { stringify!({ #[cfg(any())] { now(); } 1 }).len() }",
            "",
        ),
        (
            "quote_spanned",
            "fn f() with {} { let _t = quote::quote_spanned!(span(now()) => x); }\nfn span(_n: u32) -> u32 { 1 }",
            "E0101",
        ),
    ]);
}

/// A rule of rsfx: the items that the code needs, the function with `CODE` in it, code that breaks
/// the rule, and the error for it.
struct Rule {
    name: &'static str,
    items: &'static str,
    func: &'static str,
    code: &'static str,
    error: &'static str,
    /// Whether the rule is checked in the arguments of a macro of the standard library.
    is_in_standard_args: bool,
    /// The same for a macro of the program.
    is_in_own_args: bool,
}

const RULES: [Rule; 6] = [
    Rule {
        name: "effect",
        items: "",
        func: "fn f(n: u32) with {} { CODE }",
        code: "now();",
        error: "E0101",
        is_in_standard_args: true,
        is_in_own_args: true,
    },
    Rule {
        name: "linear",
        items: "#[linear]\nstruct T { n: u32 }\nfn make() -> T { T { n: 1 } }\n",
        func: "fn f(n: u32) { CODE }",
        code: "let t = make();",
        error: "E0201",
        is_in_standard_args: true,
        is_in_own_args: true,
    },
    Rule {
        name: "no_alloc",
        items: "",
        func: "#[no_alloc]\nfn f(n: u32) { CODE }",
        code: "let _ = vec![1];",
        error: "E0404",
        is_in_standard_args: true,
        is_in_own_args: true,
    },
    Rule {
        name: "no_swallow",
        items: "fn fails() -> Result<u32, String> { Ok(1) }\n",
        func: "#[no_swallow]\nmod m { pub fn f(n: u32) { CODE } }",
        code: "let _ = crate::fails().ok();",
        error: "E0408",
        is_in_standard_args: false,
        is_in_own_args: true,
    },
    Rule {
        name: "deps",
        items: "mod other { pub fn run() {} }\n",
        func: "#[deps()]\nmod m { pub fn f(n: u32) { CODE } }",
        code: "crate::other::run();",
        error: "E0402",
        is_in_standard_args: true,
        is_in_own_args: true,
    },
    Rule {
        name: "seal_fields",
        items: "mod wire { pub struct H { pub raw: u32 } }\n\
                #[seal_fields(crate::wire::H::raw)]\nmod m { pub fn g() {} }\n",
        func: "fn f(n: u32, h: &wire::H) { CODE }",
        code: "let _ = h.raw;",
        error: "E0412",
        is_in_standard_args: true,
        is_in_own_args: true,
    },
];

#[test]
fn every_rule_judges_a_block_in_arguments_like_the_same_block_outside() {
    for rule in &RULES {
        for (pred, is_checked) in [("any()", false), ("all()", true), ("not(unix)", true)] {
            let block = format!("{{ #[cfg({pred})] {{ {} }} n }}", rule.code);
            let (in_standard, in_own) = (rule.is_in_standard_args, rule.is_in_own_args);
            for (place, code, is_checked_there) in [
                ("outside", format!("let _ = {block} == n;"), true),
                ("standard", format!("assert_eq!({block}, n);"), in_standard),
                ("own", format!("id!({block});"), in_own),
            ] {
                let is_error = is_checked && is_checked_there;
                let expected: &[&str] = if is_error { &[rule.error] } else { &[] };
                let func = rule.func.replace("CODE", &code);
                let src = format!("{ID}{NOW}{}{func}\nfn main() {{}}\n", rule.items);
                let on: String = pred.chars().filter(|ch| ch.is_alphanumeric()).collect();
                let (codes, output) = check(&format!("rule-{}-{on}-{place}", rule.name), &src);
                assert_eq!(codes, expected, "{src}\n{output}");
            }
        }
    }
}

#[test]
fn a_linear_value_must_be_consumed_in_every_configuration() {
    const PASS: &str = "#[linear]\nstruct Pass { h: u64 }\n\
                        fn take(p: Pass) -> u64 { let Pass { h } = p; h }\n";
    const UNIX: &str = "#[cfg(unix)] let n = take(p);";
    for (name, other, expected) in [
        (
            "linear-one-way",
            "#[cfg(not(unix))] let n = 1u64;",
            &["E0201"][..],
        ),
        (
            "linear-both-ways",
            "#[cfg(not(unix))] let n = take(p) + 1;",
            &[],
        ),
    ] {
        let src = format!(
            "{PASS}fn f(p: Pass) with {{ Console }} {{ println!(\"{{}}\", {{ {UNIX} {other} n }}); }}\n\
             fn main() {{}}\n"
        );
        let (codes, output) = check(name, &src);
        assert_eq!(codes, expected, "{src}\n{output}");
    }
}
