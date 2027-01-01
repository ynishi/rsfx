//! An argument of a macro call counts as far as the expansion of the call has it: one that the macro
//! drops, or takes as text, has no effect, does not allocate, and consumes no linear value.

use std::path::{Path, PathBuf};
use std::process::Command;

/// A function that needs an effect.
const NOW: &str = "fn now() -> u32 with { Clock } { let _ = std::time::Instant::now(); 1 }\n";
/// Macros that drop their arguments.
const IGNORE: &str = "macro_rules! ignore { ($($t:tt)*) => { 1u32 }; }\n";
const IGNORE_EXPR: &str = "macro_rules! ignore { ($e:expr) => { 1u32 }; }\n";
const FIRST: &str = "macro_rules! first { ($a:expr, $b:expr) => { $a }; }\n";
/// Macros that keep them.
const ID: &str = "macro_rules! id { ($e:expr) => { $e }; }\n";
const ID_TOKENS: &str = "macro_rules! id { ($($t:tt)*) => { $($t)* }; }\n";
/// Declares a variable whose name is an argument.
const BIND: &str = "macro_rules! m { ($n:ident, $e:expr) => {{ let $n = 3u32; $e }}; }\n";
/// Drops its argument, or keeps it, by a `#[cfg(..)]`.
const CFG_OFF: &str = "macro_rules! m { ($e:expr) => {{ #[cfg(any())] let a = $e; #[cfg(all())] let a = 1u32; a }}; }\n";
/// A function that needs a capability.
const STORE: &str = "#[effect]\ntrait Store { fn save(&self, n: u32) -> u32; }\n\
                     fn put(n: u32) -> u32 with { Store } { Store::save(n) }\n";
const LINEAR: &str = "#[linear]\nstruct T { id: u32 }\n\
                      impl T { fn close(self) -> u32 { let T { id } = self; id } fn peek(&self) -> u32 { self.id } }\n\
                      fn open() -> T { T { id: 1 } }\n";
const FAILS: &str = "fn g() -> Result<u32, String> { Ok(1) }\n";

/// The name of a program, the codes of the errors and warnings that it has, and its parts.
type Program = (&'static str, &'static str, &'static [&'static str]);

fn directory(name: &str, parts: &[&str]) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("used_args")
        .join(name);
    std::fs::create_dir_all(&dir).unwrap();
    let src = format!("{}\nfn main() {{}}\n", parts.concat());
    std::fs::write(dir.join("main.rsfx"), src).unwrap();
    dir
}

/// Runs a command of `rsfx` in the directory. Returns whether it succeeded, and its output.
fn run(dir: &Path, command: &[&str]) -> (bool, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .current_dir(dir)
        .args(["--work-dir", "work"])
        .args(command)
        .output()
        .unwrap();
    let output = String::from_utf8([out.stdout, out.stderr].concat()).unwrap();
    (out.status.success(), output)
}

/// The errors and warnings of `rsfx check`: each with its code, and the line.
fn check(name: &str, parts: &[&str]) -> (Vec<(String, String)>, String) {
    let (is_ok, output) = run(&directory(name, parts), &["check", "main.rsfx"]);
    let found = output.lines().filter_map(|line| {
        let rest = line
            .strip_prefix("error[")
            .or_else(|| line.strip_prefix("warning["))?;
        let (code, rest) = rest.split_once(']')?;
        let line = rest.split(':').nth(1).unwrap_or_default();
        Some((code.to_string(), line.trim().to_string()))
    });
    let mut found: Vec<(String, String)> = found.collect();
    if !is_ok && found.is_empty() {
        found.push(("another error".to_string(), String::new()));
    }
    (found, output)
}

fn assert_codes(programs: &[Program]) {
    let mut wrong = Vec::new();
    for (name, expected, parts) in programs {
        let (found, output) = check(name, parts);
        let mut codes: Vec<String> = found.into_iter().map(|(code, _)| code).collect();
        codes.sort();
        codes.dedup();
        let codes = codes.join(" ");
        if codes != *expected {
            let src = parts.concat();
            wrong.push(format!(
                "{name}: `{codes}` instead of `{expected}`\n{src}\n{output}"
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn a_dropped_argument_has_no_effect() {
    assert_codes(&[
        (
            "drop_tokens",
            "",
            &[NOW, IGNORE, "fn f() -> u32 with {} { ignore!(now()) }"],
        ),
        (
            "drop_expr",
            "",
            &[NOW, IGNORE_EXPR, "fn f() -> u32 with {} { ignore!(now()) }"],
        ),
        (
            "drop_not_expr",
            "",
            &[
                NOW,
                IGNORE,
                "fn f() -> u32 with {} { ignore!(x => now(); y) }",
            ],
        ),
        (
            "drop_block",
            "",
            &[
                NOW,
                IGNORE,
                "fn f() -> u32 with {} { ignore!({ let a = now(); a }) }",
            ],
        ),
        (
            "drop_one_of_two",
            "",
            &[NOW, FIRST, "fn f() -> u32 with {} { first!(1, now()) }"],
        ),
        (
            "keep_one_of_two",
            "E0101",
            &[NOW, FIRST, "fn f() -> u32 with {} { first!(now(), 1) }"],
        ),
        (
            "same_text_other_place",
            "E0101",
            &[NOW, FIRST, "fn f() -> u32 with {} { first!(now(), now()) }"],
        ),
        (
            "drop_method",
            "",
            &[
                IGNORE,
                "fn f(p: &std::path::Path) -> u32 with {} { ignore!(p.exists()) }",
            ],
        ),
        (
            "keep_method",
            "E0101",
            &[
                ID,
                "fn f(p: &std::path::Path) -> bool with {} { id!(p.exists()) }",
            ],
        ),
        (
            "drop_static",
            "",
            &[
                "static mut N: u32 = 0;\n",
                IGNORE,
                "fn f() -> u32 with {} { ignore!(N) }",
            ],
        ),
        (
            "keep_static",
            "E0101",
            &[
                "static mut N: u32 = 0;\n",
                ID,
                "fn f() -> u32 with {} { unsafe { id!(N) } }",
            ],
        ),
        (
            "drop_in_format",
            "",
            &[
                "static mut N: u32 = 0;\n",
                IGNORE,
                "fn f() -> u32 with {} { ignore!(format!(\"{N}\")) }",
            ],
        ),
        (
            "drop_console",
            "",
            &[IGNORE, "fn f() -> u32 with {} { ignore!(println!(\"x\")) }"],
        ),
        (
            "keep_console",
            "E0101",
            &[ID_TOKENS, "fn f() with {} { id!(println!(\"x\")) }"],
        ),
        (
            "drop_in_body_macro",
            "",
            &[
                NOW,
                "fn f() -> u32 with {} { macro_rules! ignore { ($($t:tt)*) => { 1u32 }; } ignore!(now()) }",
            ],
        ),
        (
            "drop_ambiguous",
            "",
            &[
                NOW,
                IGNORE,
                "struct A;\nstruct B;\nimpl A { fn step(&self) -> u32 with { Clock } { now() } }\nimpl B { fn step(&self) -> u32 { 1 } }\n",
                "fn f(all: &[B]) -> u32 with {} { ignore!(all[0].step()) }",
            ],
        ),
        (
            "drop_blocking",
            "",
            &[
                IGNORE,
                "async fn f() -> u32 { ignore!(std::thread::sleep(std::time::Duration::ZERO)) }",
            ],
        ),
        (
            "drop_in_contract",
            "W0401",
            &[
                NOW,
                "macro_rules! yes { ($($t:tt)*) => { true }; }\n",
                "fn f() -> u32 with {}\n    ensures yes!(now())\n{ 1 }",
            ],
        ),
        (
            "callee_only_dropped",
            "",
            &[
                NOW,
                "macro_rules! args { ($f:ident ( $($a:tt)* )) => { 1u32 $(+ $a)* }; }\n",
                "fn f() -> u32 with {} { args!(now(2 3)) }",
            ],
        ),
        (
            "callee_put_back",
            "E0101",
            &[
                NOW,
                "macro_rules! call { ($f:ident) => { $f() }; }\n",
                "fn f() -> u32 with {} { call!(now) }",
            ],
        ),
    ]);
}

#[test]
fn a_dropped_argument_does_not_allocate() {
    assert_codes(&[
        (
            "drop_alloc",
            "",
            &[IGNORE, "#[no_alloc]\nfn f() -> u32 { ignore!(vec![1]) }"],
        ),
        (
            "drop_alloc_method",
            "",
            &[
                IGNORE,
                "#[no_alloc]\nfn f(s: &str) -> u32 { ignore!(s.to_string()) }",
            ],
        ),
        (
            "drop_alloc_not_expr",
            "",
            &[
                IGNORE,
                "#[no_alloc]\nfn f() -> u32 { ignore!(x => vec![1]) }",
            ],
        ),
        (
            "drop_alloc_one_of_two",
            "",
            &[
                FIRST,
                "#[no_alloc]\nfn f() -> usize { first!(1, vec![1].len()) }",
            ],
        ),
        (
            "keep_alloc",
            "E0404",
            &[
                ID_TOKENS,
                "#[no_alloc]\nfn f() -> usize { id!(vec![1u8]).len() }",
            ],
        ),
        (
            "keep_alloc_one_of_two",
            "E0404",
            &[
                FIRST,
                "#[no_alloc]\nfn f() -> usize { first!(vec![1].len(), 1) }",
            ],
        ),
        (
            "keep_alloc_nested",
            "E0404",
            &[
                ID,
                IGNORE,
                "#[no_alloc]\nfn f() -> usize { id!(ignore!(vec![1]) as usize + vec![1].len()) }",
            ],
        ),
        (
            "stringify_alloc",
            "",
            &["#[no_alloc]\nfn f() -> usize { stringify!(vec![1]).len() }"],
        ),
    ]);
}

#[test]
fn an_argument_counts_only_if_it_means_the_same_in_the_expansion() {
    const LIKE: &str = "struct A;\nstruct B;\nimpl A { fn step(&self) -> u32 with { Clock } { now() } }\nimpl B { fn step(&self) -> u32 { 1 } }\n";
    assert_codes(&[
        (
            "bound",
            "",
            &[NOW, BIND, "fn f() -> u32 with {} { m!(now, now + 1) }"],
        ),
        (
            "bound_value",
            "",
            &[NOW, BIND, "fn f() -> u32 with {} { m!(now, now) }"],
        ),
        (
            "bound_other",
            "E0101",
            &[
                NOW,
                BIND,
                "fn f() -> u32 with {} { m!(other, now() + other) }",
            ],
        ),
        (
            "bound_param",
            "",
            &[
                "macro_rules! m { ($n:ident, $e:expr) => {{ fn g($n: u32) -> u32 { $e } g(3) }}; }\n",
                "fn f() -> u32 with {} { m!(n, n + 1) }",
            ],
        ),
        (
            "bound_outside",
            "E0101",
            &[
                NOW,
                "macro_rules! m { ($n:ident, $e:expr) => {{ { let $n = 3u32; let _ = $n; } $e }}; }\n",
                "fn f() -> u32 with {} { m!(now, now()) }",
            ],
        ),
        (
            "bound_closure",
            "",
            &[
                NOW,
                "macro_rules! m { ($n:ident, $e:expr) => { (|$n: u32| $e)(3) }; }\n",
                "fn f() -> u32 with {} { m!(now, now + 1) }",
            ],
        ),
        (
            "item_shadows",
            "",
            &[
                NOW,
                "macro_rules! m { ($e:expr) => {{ fn now() -> u32 { 2 } $e }}; }\n",
                "fn f() -> u32 with {} { m!(now()) }",
            ],
        ),
        (
            "item_shadows_one",
            "E0101",
            &[
                NOW,
                "macro_rules! m { ($e:expr) => {{ let a = { fn now() -> u32 { 2 } $e }; a + $e }}; }\n",
                "fn f() -> u32 with {} { m!(now()) }",
            ],
        ),
        (
            "method_on_bound",
            "",
            &[
                LIKE,
                NOW,
                "macro_rules! m { ($n:ident, $e:expr) => {{ let $n = B; $e }}; }\n",
                "fn f() -> u32 with {} { m!(b, b.step()) }",
            ],
        ),
        (
            "bound_capability",
            "",
            &[
                STORE,
                "macro_rules! m { ($n:ident, $e:expr) => { (|$n: fn(u32) -> u32| $e)(|a| a) }; }\n",
                "fn f() -> u32 with {} { m!(put, put(1)) }",
            ],
        ),
        (
            "linear_bound",
            "E0201",
            &[LINEAR, BIND, "fn f(t: T) -> u32 { m!(t, t + 1) }"],
        ),
        // Only what binds it tells the two apart.
        (
            "linear_bound_same_type",
            "E0201",
            &[
                LINEAR,
                "macro_rules! m { ($n:ident, $e:expr) => {{ let $n = open(); $e }}; }\n",
                "fn f(t: T) -> u32 { m!(t, t.close()) }",
            ],
        ),
        (
            "linear_bound_same_type_nested",
            "E0201",
            &[
                LINEAR,
                ID,
                "macro_rules! m { ($n:ident, $e:expr) => {{ let $n = open(); $e }}; }\n",
                "fn f(t: T) -> u32 { m!(t, id!(t.close())) }",
            ],
        ),
        (
            "linear_bound_in_args",
            "",
            &[
                LINEAR,
                ID,
                "fn f() -> u32 { id!({ let b = open(); b.close() }) }",
            ],
        ),
        (
            "linear_bound_in_args_left",
            "E0201",
            &[
                LINEAR,
                ID,
                "fn f() -> u32 { id!({ let b = open(); b.peek() }) }",
            ],
        ),
        (
            "linear_self",
            "",
            &[
                "#[linear]\nstruct T { id: u32 }\nfn close(t: T) -> u32 { let T { id } = t; id }\n",
                ID,
                "impl T { fn end(self) -> u32 { id!(close(self)) } }",
            ],
        ),
        // The code of `m` is no Rust, so nothing shows that `t` is another variable: only `rustc`
        // rejects the program.
        (
            "linear_code_not_parsed",
            "RUSTC",
            &[
                LINEAR,
                "macro_rules! m { ($n:ident, $e:expr) => {{ let $n 3u32; $e }}; }\n",
                "fn f(t: T) -> u32 { m!(t, t.close()) }",
            ],
        ),
    ]);
}

#[test]
fn an_argument_that_a_cfg_of_the_macro_removes_does_not_count() {
    assert_codes(&[
        (
            "cfg_off",
            "",
            &[NOW, CFG_OFF, "fn f() -> u32 with {} { m!(now()) }"],
        ),
        (
            "cfg_on",
            "E0101",
            &[
                NOW,
                "macro_rules! m { ($e:expr) => {{ #[cfg(all())] let a = $e; #[cfg(any())] let a = 1u32; a }}; }\n",
                "fn f() -> u32 with {} { m!(now()) }",
            ],
        ),
        (
            "cfg_unix",
            "E0101",
            &[
                NOW,
                "macro_rules! m { ($e:expr) => {{ #[cfg(unix)] let a = $e; #[cfg(not(unix))] let a = 1u32; a }}; }\n",
                "fn f() -> u32 with {} { m!(now()) }",
            ],
        ),
        (
            "cfg_pair",
            "",
            &[
                "#[cfg(unix)]\nfn now() -> u32 with {} { 1 }\n#[cfg(not(unix))]\n",
                NOW,
                "macro_rules! m { ($e:expr) => {{ #[cfg(unix)] let a = $e; #[cfg(not(unix))] let a = 1u32; a }}; }\n",
                "fn f() -> u32 with {} { m!(now()) }",
            ],
        ),
        (
            "cfg_in_argument_of_contract",
            "",
            &[
                NOW,
                ID,
                "fn f() -> u32 with {}\n    ensures result == id!({ #[cfg(any())] { now(); } 1 })\n{ 1 }",
            ],
        ),
        (
            "cfg_in_std_argument_of_contract",
            "E0101",
            &[
                NOW,
                "fn f() -> u32 with {}\n    ensures matches!({ #[cfg(any())] { now(); } result }, 1)\n{ 1 }",
            ],
        ),
        (
            "linear_cfg_off",
            "E0201",
            &[LINEAR, CFG_OFF, "fn f(t: T) -> u32 { m!(t.close()) }"],
        ),
    ]);
}

#[test]
fn an_argument_that_is_taken_as_text_does_not_count() {
    assert_codes(&[
        (
            "stringify",
            "",
            &[NOW, "fn f() -> usize with {} { stringify!(now()).len() }"],
        ),
        (
            "stringify_std_path",
            "",
            &[
                NOW,
                "fn f() -> usize with {} { std::stringify!(now()).len() }",
            ],
        ),
        (
            "stringify_in_macro",
            "",
            &[
                NOW,
                "macro_rules! s { ($e:expr) => { stringify!($e) }; }\n",
                "fn f() -> usize with {} { s!(now()).len() }",
            ],
        ),
        (
            "stringify_and_run",
            "E0101",
            &[
                NOW,
                "macro_rules! s { ($e:expr) => { (stringify!($e), $e) }; }\n",
                "fn f() -> usize with {} { s!(now()).0.len() }",
            ],
        ),
        (
            "stringify_in_concat",
            "",
            &[
                NOW,
                "fn f() -> usize with {} { concat!(stringify!(now()), \"x\").len() }",
            ],
        ),
        (
            "stringify_in_argument",
            "",
            &[
                NOW,
                ID,
                "fn f() -> usize with {} { id!(stringify!(now())).len() }",
            ],
        ),
        (
            "own_stringify",
            "E0101",
            &[
                NOW,
                "macro_rules! stringify { ($e:expr) => { $e }; }\n",
                "fn f() -> u32 with {} { stringify!(now()) }",
            ],
        ),
        (
            "own_stringify_in_macro",
            "E0101",
            &[
                NOW,
                "macro_rules! stringify { ($e:expr) => { $e }; }\nmacro_rules! s { ($e:expr) => { stringify!($e) }; }\n",
                "fn f() -> u32 with {} { s!(now()) }",
            ],
        ),
        (
            "linear_stringify",
            "",
            &[
                LINEAR,
                "fn f(t: T) -> u32 { let _n = stringify!(t.close()).len(); t.close() }",
            ],
        ),
        (
            "linear_stringify_only",
            "E0201",
            &[
                LINEAR,
                "fn f(t: T) -> usize { stringify!(t.close()).len() }",
            ],
        ),
        (
            "linear_twice",
            "",
            &[
                LINEAR,
                "macro_rules! m { ($a:expr) => {{ let _n = stringify!($a); $a }}; }\n",
                "fn f(t: T) -> u32 { m!(t.close()) }",
            ],
        ),
    ]);
}

#[test]
fn a_call_among_the_arguments_counts_by_both_calls() {
    assert_codes(&[
        (
            "nested_drops",
            "",
            &[
                NOW,
                IGNORE,
                ID,
                "fn f() -> u32 with {} { id!(ignore!(now())) }",
            ],
        ),
        (
            "nested_in_dropped",
            "",
            &[
                NOW,
                IGNORE,
                ID,
                "fn f() -> u32 with {} { ignore!(id!(now())) }",
            ],
        ),
        (
            "nested_keeps",
            "E0101",
            &[
                NOW,
                FIRST,
                ID,
                "fn f() -> u32 with {} { id!(first!(now(), 1)) }",
            ],
        ),
        (
            "nested_one",
            "E0101",
            &[
                NOW,
                IGNORE,
                ID,
                "fn f() -> u32 with {} { id!(ignore!(now()) + now()) }",
            ],
        ),
        (
            "forward_dropped",
            "",
            &[
                NOW,
                IGNORE,
                "macro_rules! to { ($($t:tt)*) => { ignore!($($t)*) }; }\n",
                "fn f() -> u32 with {} { to!(now()) }",
            ],
        ),
        (
            "forward_kept",
            "E0101",
            &[
                NOW,
                ID,
                "macro_rules! to { ($($t:tt)*) => { id!($($t)*) }; }\n",
                "fn f() -> u32 with {} { to!(now()) }",
            ],
        ),
        (
            "dropped_in_std",
            "",
            &[
                NOW,
                IGNORE,
                "fn f() -> usize with {} { vec![ignore!(now())].len() }",
            ],
        ),
        (
            "kept_in_std",
            "E0101",
            &[
                NOW,
                ID,
                "fn f() -> usize with {} { vec![id!(now())].len() }",
            ],
        ),
        (
            "std_kept",
            "E0101",
            &[
                NOW,
                ID,
                "fn f() -> usize with {} { id!(vec![now()]).len() }",
            ],
        ),
        (
            "std_kept_beside_dropped",
            "",
            &[
                NOW,
                FIRST,
                "fn f() -> usize with {} { first!(vec![1], vec![now()]).len() }",
            ],
        ),
        // The name of the call is not in the expansion, but what was given to it is.
        (
            "name_dropped",
            "E0101",
            &[
                NOW,
                IGNORE,
                "macro_rules! args { ($m:ident ! ($($t:tt)*)) => { $($t)* }; }\n",
                "fn f() -> u32 with {} { args!(ignore!(now())) }",
            ],
        ),
        (
            "name_dropped_console",
            "",
            &[
                "macro_rules! args { ($m:ident ! ($($t:tt)*)) => { ($($t)*) }; }\n",
                "fn f() -> &'static str with {} { args!(println!(\"x\")) }",
            ],
        ),
        (
            "name_dropped_panic",
            "E0201",
            &[
                LINEAR,
                "macro_rules! args { ($m:ident ! ($($t:tt)*)) => { ($($t)*) }; }\n",
                "fn f(t: T) -> &'static str { let n = args!(panic!(\"x\")); let _ = &t; n }",
            ],
        ),
    ]);
}

#[test]
fn a_call_that_cannot_be_expanded_counts_with_all_its_arguments() {
    let deep = "x ".repeat(200);
    let (found, output) = check(
        "limit",
        &[
            "#![recursion_limit = \"512\"]\n",
            NOW,
            "macro_rules! deep { ($e:expr,) => { 1u32 }; ($e:expr, x $($r:tt)*) => { deep!($e, $($r)*) }; }\n",
            &format!("fn f() -> u32 with {{}} {{ deep!(now(), {deep}) }}"),
        ],
    );
    assert!(found.iter().any(|(code, _)| code == "E0101"), "{output}");
    assert_codes(&[
        (
            "no_rule",
            "E0101",
            &[NOW, ID, "fn f() -> u32 with {} { id!(now(), 1, 2) }"],
        ),
        (
            "nested_no_rule",
            "E0101",
            &[
                NOW,
                "macro_rules! one { ($a:ident) => { 1u32 }; }\nmacro_rules! m { ($($t:tt)*) => { one!($($t)*) }; }\n",
                "fn f() -> u32 with {} { m!(now()) }",
            ],
        ),
        (
            "unknown_macro",
            "E0101",
            &[NOW, "fn f() with {} { other::thing!(now()); }"],
        ),
        (
            "within_the_limit",
            "",
            &[
                NOW,
                "macro_rules! deep { ($e:expr,) => { 1u32 }; ($e:expr, x $($r:tt)*) => { deep!($e, $($r)*) }; }\n",
                "fn f() -> u32 with {} { deep!(now(), x x x x) }",
            ],
        ),
    ]);
}

#[test]
fn a_dropped_argument_takes_no_capability() {
    assert_codes(&[
        (
            "cap_keep",
            "",
            &[STORE, ID, "fn f() -> u32 with { Store } { id!(put(1)) }"],
        ),
        (
            "cap_drop",
            "",
            &[STORE, IGNORE, "fn f() -> u32 with {} { ignore!(put(1)) }"],
        ),
        (
            "cap_drop_held",
            "",
            &[
                STORE,
                IGNORE,
                "fn f() -> u32 with { Store } { ignore!(put(1)) + put(2) }",
            ],
        ),
        (
            "cap_drop_not_expr",
            "",
            &[
                STORE,
                IGNORE,
                "fn f() -> u32 with { Store } { ignore!(x => put(1)) + put(2) }",
            ],
        ),
        (
            "cap_keep_not_expr",
            "",
            &[
                STORE,
                "macro_rules! m { (x => $e:expr) => { $e }; }\n",
                "fn f() -> u32 with { Store } { m!(x => put(1)) }",
            ],
        ),
        (
            "cap_drop_operation",
            "",
            &[
                STORE,
                IGNORE,
                "fn f() -> u32 with {} { ignore!(Store::save(1)) }",
            ],
        ),
        (
            "cap_keep_one",
            "",
            &[
                STORE,
                FIRST,
                "fn f() -> u32 with { Store } { first!(put(1), put(2)) }",
            ],
        ),
        (
            "cap_grade",
            "",
            &[
                STORE,
                IGNORE,
                "fn f() -> u32 with { Store[1] } { let a = ignore!(put(1)); a + Store::save(2) }",
            ],
        ),
        (
            "cap_grade_kept",
            "E0301",
            &[
                STORE,
                ID,
                "fn f() -> u32 with { Store[1] } { let a = id!(Store::save(1)); a + Store::save(2) }",
            ],
        ),
    ]);
}

/// `rustc` compiles what the arguments become.
#[test]
fn a_dropped_argument_is_not_rewritten() {
    let text = directory(
        "emit_stringify",
        &[
            STORE,
            "fn f() -> u32 with { Store } { let _n = stringify!(put(1)).len(); put(2) }",
        ],
    );
    let (is_ok, rust) = run(&text, &["emit-rust", "main.rsfx"]);
    assert!(is_ok && rust.contains("stringify!(put(1))"), "{rust}");
    assert!(rust.contains("put(2, "), "{rust}");
    let arm = directory(
        "build_arm",
        &[
            STORE,
            "macro_rules! m { ($f:ident ( $a:literal )) => { $a + 1u32 }; }\n\
             fn f() -> u32 with {} { m!(put(1)) }",
        ],
    );
    let (is_ok, output) = run(&arm, &["build", "main.rsfx", "-o", "built"]);
    assert!(is_ok, "{output}");
}

#[test]
fn a_dropped_argument_consumes_no_linear_value() {
    assert_codes(&[
        (
            "linear_keep",
            "",
            &[LINEAR, ID, "fn f(t: T) -> u32 { id!(t.close()) }"],
        ),
        (
            "linear_drop",
            "E0201",
            &[LINEAR, IGNORE, "fn f(t: T) -> u32 { ignore!(t.close()) }"],
        ),
        (
            "linear_drop_value",
            "E0201",
            &[LINEAR, IGNORE_EXPR, "fn f(t: T) -> u32 { ignore!(t) }"],
        ),
        (
            "linear_drop_then_use",
            "",
            &[
                LINEAR,
                IGNORE,
                "fn f(t: T) -> u32 { ignore!(t.close()) + t.close() }",
            ],
        ),
        (
            "linear_drop_not_expr_then_use",
            "",
            &[
                LINEAR,
                IGNORE,
                "fn f(t: T) -> u32 { ignore!(a => t) + t.close() }",
            ],
        ),
        (
            "linear_keep_not_expr",
            "",
            &[
                LINEAR,
                "macro_rules! m { (a => $e:expr) => { $e }; }\n",
                "fn f(t: T) -> u32 { m!(a => t.close()) }",
            ],
        ),
        (
            "linear_drop_temporary",
            "",
            &[LINEAR, IGNORE, "fn f() -> u32 { ignore!(open()) }"],
        ),
        (
            "linear_drop_in_std",
            "",
            &[
                LINEAR,
                FIRST,
                "fn f(t: T) -> usize { let n = vec![first!(1u32, t)].len(); t.close(); n }",
            ],
        ),
        (
            "linear_first",
            "E0201",
            &[
                LINEAR,
                FIRST,
                "fn f(a: T, b: T) -> u32 { first!(a.close(), b.close()) }",
            ],
        ),
        (
            "linear_by_name",
            "",
            &[
                LINEAR,
                "macro_rules! close { ($n:ident) => { $n.close() }; }\n",
                "fn f(t: T) -> u32 { close!(t) }",
            ],
        ),
        (
            "linear_closure",
            "",
            &[
                LINEAR,
                IGNORE,
                "fn f(t: T) -> u32 { ignore!(|| t.close()); t.close() }",
            ],
        ),
        (
            "linear_type_only",
            "",
            &[
                LINEAR,
                "macro_rules! m { ($n:ident : $t:ty) => { std::mem::size_of::<$t>() }; }\n",
                "fn f(t: T) -> usize { let n = m!(t : u32); t.close(); n }",
            ],
        ),
    ]);
}

/// A second linear type, and macros whose variable takes the name of an argument.
const OTHER_TYPE: &str = "#[linear]\nstruct U(u32);\n\
                          impl U { fn end(self) -> u32 { let U(n) = self; n } }\n";
const LET_NUMBER: &str = "macro_rules! m { ($x:ident, $e:expr) => {{ let $x = 5u32; $e }}; }\n";
const LET_UNTYPED: &str = "macro_rules! m { ($x:ident, $e:expr) => {{ let $x = 5; $e }}; }\n";
const LET_OPTION: &str = "macro_rules! m { ($x:ident, $e:expr) => {{ let $x = Some(5); $e }}; }\n";
const LET_VEC: &str = "macro_rules! m { ($x:ident, $e:expr) => {{ let $x = vec![5]; $e }}; }\n";
const LET_U: &str = "macro_rules! m { ($x:ident, $e:expr) => {{ let $x = U(1); $e }}; }\n";
const LET_OPTION_U: &str =
    "macro_rules! m { ($x:ident, $e:expr) => {{ let $x = Some(U(1)); $e }}; }\n";
const LET_VEC_U: &str =
    "macro_rules! m { ($x:ident, $e:expr) => {{ let $x = vec![U(1)]; $e }}; }\n";

/// The `t` outside the macro is linear, and that in the expansion is not.
#[test]
fn what_an_argument_makes_of_a_variable_of_the_macro_has_its_type() {
    const WITH_T: &str = "fn f(t: T) -> u32 { let n = m!(t, ";
    const THEN_T: &str = "); n + t.close() }";
    for (name, rules) in [("number", LET_NUMBER), ("untyped", LET_UNTYPED)] {
        for (form, arg) in [
            ("let", "{ let x = t; x + 1 }"),
            ("let_if", "{ let x = t; if x > 3 { 1 } else { x } }"),
            ("let_twice", "{ let x = t; let y = x; y + 1 }"),
            ("tuple", "{ let x = (t, 1); x.0 + x.1 }"),
            ("tuple_pattern", "{ let (x, y) = (t, 1); x + y }"),
            ("block", "{ let x = { t }; x + 1 }"),
            ("call", "{ let x = Some(t).unwrap(); x + 1 }"),
            ("vec", "{ let x = vec![t]; x[0] + 1 }"),
            ("match", "match t { x => x + 1 }"),
            ("match_value", "{ let x = match t { x => x }; x + 1 }"),
            ("closure", "{ let g = || { let x = t; x + 1 }; g() }"),
            ("wildcard", "{ let _ = t; 1u32 }"),
            ("inner_call", "id!({ let x = t; x + 1 })"),
        ] {
            let name = format!("type_{name}_{form}");
            let (found, output) = check(&name, &[LINEAR, ID, rules, WITH_T, arg, THEN_T]);
            assert!(found.is_empty(), "{name}: {output}");
        }
    }
    const WITH_OPTION: &str = "fn f(t: Option<T>) -> u32 { let n = m!(t, ";
    const THEN_OPTION: &str = "); n + match t { Some(t) => t.close(), None => 0 } }";
    assert_codes(&[
        (
            "type_if_let",
            "",
            &[
                LINEAR,
                LET_OPTION,
                WITH_OPTION,
                "if let Some(x) = t { x + 1 } else { 0 }",
                THEN_OPTION,
            ],
        ),
        (
            "type_closure_parameter",
            "",
            &[
                LINEAR,
                LET_OPTION,
                WITH_OPTION,
                "t.map(|x| x + 1).unwrap()",
                THEN_OPTION,
            ],
        ),
        (
            "type_for",
            "",
            &[
                LINEAR,
                LET_VEC,
                "fn f(t: Vec<T>) -> u32 { let mut n = m!(t, { let mut n = 0; for x in t { n += x; } n }); for t in t { n += t.close(); } n }",
            ],
        ),
        // Only the last macro has the argument as code.
        (
            "type_passed_on",
            "",
            &[
                LINEAR,
                LET_NUMBER,
                "macro_rules! on { ($x:ident, $e:expr) => { m!($x, $e) }; }\n",
                "fn f(t: T) -> u32 { let n = on!(t, { let x = t; x + 1 }); n + t.close() }",
            ],
        ),
        (
            "type_as_text",
            "",
            &[
                LINEAR,
                "macro_rules! m { ($x:ident, $e:expr) => {{ let _ = stringify!($e); let $x = 5u32; $e }}; }\n",
                WITH_T,
                "{ let x = t; x + 1 }",
                THEN_T,
            ],
        ),
        // The macro consumes its value after the argument.
        (
            "type_wildcard_kept",
            "",
            &[
                LINEAR,
                OTHER_TYPE,
                "macro_rules! m { ($x:ident, $e:expr) => {{ let $x = U(1); let n = $e; n + $x.end() }}; }\n",
                WITH_T,
                "{ let _ = t; 1u32 }",
                THEN_T,
            ],
        ),
        (
            "type_wildcard_kept_same_type",
            "",
            &[
                LINEAR,
                "macro_rules! m { ($x:ident, $e:expr) => {{ let $x = open(); let n = $e; n + $x.close() }}; }\n",
                WITH_T,
                "{ let _ = t; 1u32 }",
                THEN_T,
            ],
        ),
        (
            "type_of_item",
            "",
            &[
                LINEAR,
                "macro_rules! m { ($x:ident, $e:expr) => {{ fn $x() -> u32 { 5 } $e }}; }\n",
                "fn f() -> u32 { let n = m!(open, { let x = open(); x + 1 }); n + open().close() }",
            ],
        ),
        (
            "type_of_item_passed",
            "",
            &[
                LINEAR,
                "fn made(id: u32) -> T { T { id } }\n",
                "macro_rules! m { ($x:ident, $e:expr) => {{ fn $x(n: u32) -> u32 { n } $e }}; }\n",
                "fn f() -> u32 { let n = m!(made, { let x = Some(1).map(made); x.unwrap() }); n + made(1).close() }",
            ],
        ),
        // The type that this one returns is not inferred.
        (
            "type_of_generic_item_passed",
            "",
            &[
                LINEAR,
                "fn made(id: u32) -> T { T { id } }\n",
                "macro_rules! m { ($x:ident, $e:expr) => {{ fn $x<X>(n: X) -> X { n } $e }}; }\n",
                "fn f() -> u32 { let n = m!(made, { let x = Some(1).map_or(0, made); x + 1 }); n + made(1).close() }",
            ],
        ),
    ]);
}

/// The value of the macro is linear, and the argument drops it.
#[test]
fn a_linear_variable_of_the_macro_is_consumed_in_the_argument() {
    let message = |name: &str, parts: &[&str]| {
        let (found, output) = check(name, parts);
        assert_eq!(found.len(), 1, "{name}: {output}");
        assert_eq!(found[0].0, "E0201", "{name}: {output}");
        output
    };
    for (name, rules, param, arg, rest) in [
        ("let", LET_U, "T", "{ let x = t; 1u32 }", "t.close()"),
        (
            "let_twice",
            LET_U,
            "T",
            "{ let x = t; let y = x; 1u32 }",
            "t.close()",
        ),
        ("match", LET_U, "T", "match t { x => 1u32 }", "t.close()"),
        (
            "closure",
            LET_U,
            "T",
            "{ let g = || { let x = t; 1u32 }; g() }",
            "t.close()",
        ),
        (
            "if_let",
            LET_OPTION_U,
            "Option<T>",
            "if let Some(x) = t { 1u32 } else { 0 }",
            "t.map_or(0, |t| t.close())",
        ),
        (
            "for",
            LET_VEC_U,
            "Vec<T>",
            "{ for x in t { } 1u32 }",
            "t.into_iter().map(|t| t.close()).sum::<u32>()",
        ),
        // The one outside is not linear.
        ("plain", LET_U, "u32", "{ let x = t; 1u32 }", "t"),
    ] {
        let name = format!("type_u_{name}");
        let code = format!("fn f(t: {param}) -> u32 {{ let n = m!(t, {arg}); n + {rest} }}");
        let output = message(&name, &[LINEAR, OTHER_TYPE, rules, &code]);
        assert!(output.contains(": U`"), "{name}: {output}");
    }
    message(
        "type_u_item",
        &[
            LINEAR,
            OTHER_TYPE,
            "fn plain() -> u32 { 1 }\n",
            "macro_rules! m { ($x:ident, $e:expr) => {{ fn $x() -> U { U(1) } $e }}; }\n",
            "fn f() -> u32 { let n = m!(plain, { let x = plain(); 1u32 }); n + plain() }",
        ],
    );
    assert_codes(&[
        (
            "type_u_consumed",
            "",
            &[
                LINEAR,
                OTHER_TYPE,
                LET_U,
                "fn f(t: T) -> u32 { let n = m!(t, { let x = t; x.end() }); n + t.close() }",
            ],
        ),
        // The name still has its own type in code that the macro does not bind it in.
        (
            "type_after",
            "E0201",
            &[
                LINEAR,
                LET_NUMBER,
                "fn f(t: T) -> u32 { let n = m!(t, { let x = t; x + 1 }); let y = t; n }",
            ],
        ),
        // The argument is in the expansion twice, once with a number and once with a `U`.
        (
            "type_twice_of_macro",
            "E0201",
            &[
                LINEAR,
                OTHER_TYPE,
                "macro_rules! m { ($x:ident, $e:expr) => {{ let a = { let $x = 5u32; $e }; a + { let $x = U(1); $e } }}; }\n",
                "fn f(t: u32) -> u32 { m!(t, { let x = t; 1u32 }) }",
            ],
        ),
        // Once with the `t` outside, which is no linear value.
        (
            "type_twice_and_outside",
            "E0201",
            &[
                LINEAR,
                OTHER_TYPE,
                "macro_rules! m { ($x:ident, $e:expr) => {{ let a = $e; a + { let $x = U(1); $e } }}; }\n",
                "fn f(t: u32) -> u32 { m!(t, { let x = t; 1u32 }) }",
            ],
        ),
        // Nothing is known of the type of the `t` outside.
        (
            "type_u_untyped",
            "E0201",
            &[
                LINEAR,
                OTHER_TYPE,
                LET_U,
                "fn f() -> u32 { let t = 5; let n = m!(t, { let x = t; 1u32 }); n + t }",
            ],
        ),
        (
            "type_twice",
            "E0201",
            &[
                LINEAR,
                "macro_rules! m { ($x:ident, $e:expr) => {{ let a = $e; a + { let $x = 5u32; $e } }}; }\n",
                "fn f(t: T) -> u32 { m!(t, { let x = t; 1u32 }) }",
            ],
        ),
    ]);
}

#[test]
fn a_dropped_argument_is_no_exit() {
    assert_codes(&[
        (
            "drop_return",
            "",
            &[
                LINEAR,
                IGNORE,
                "fn f(t: T) -> u32 { ignore!(return 1); t.close() }",
            ],
        ),
        (
            "keep_return",
            "E0201",
            &[
                LINEAR,
                "macro_rules! when { ($c:expr, $e:expr) => { if $c { $e; } }; }\n",
                "fn f(t: T, k: bool) -> u32 { when!(k, return 1); t.close() }",
            ],
        ),
        (
            "drop_try",
            "",
            &[
                LINEAR,
                IGNORE,
                FAILS,
                "fn f(t: T) -> Result<u32, String> { let _n = ignore!(g()?); Ok(t.close()) }",
            ],
        ),
        (
            "keep_try",
            "E0201",
            &[
                LINEAR,
                ID,
                FAILS,
                "fn f(t: T) -> Result<u32, String> { let _n = id!(g()?); Ok(t.close()) }",
            ],
        ),
        (
            "drop_await",
            "",
            &[
                LINEAR,
                IGNORE,
                "async fn g() -> u32 { 1 }\nasync fn f(t: T) -> u32 { let _n = ignore!(g().await); t.close() }",
            ],
        ),
        (
            "keep_await",
            "E0203",
            &[
                LINEAR,
                ID,
                "async fn g() -> u32 { 1 }\nasync fn f(t: T) -> u32 { let _n = id!(g().await); t.close() }",
            ],
        ),
        // Only the word or the sign is dropped, and not what it applies to.
        (
            "only_return",
            "",
            &[
                LINEAR,
                "macro_rules! m { (return $e:expr) => { $e }; }\n",
                "fn f(t: T) -> u32 { m!(return 1u32) + t.close() }",
            ],
        ),
        (
            "only_return_effect",
            "E0101",
            &[
                NOW,
                "macro_rules! m { (return $e:expr) => { $e }; }\n",
                "fn f() -> u32 with {} { m!(return now()) }",
            ],
        ),
        (
            "only_try",
            "",
            &[
                LINEAR,
                FAILS,
                "macro_rules! m { ($e:tt ?) => { $e }; }\n",
                "fn f(t: T) -> Result<u32, String> { let n = m!((g())?); t.close(); n }",
            ],
        ),
        (
            "only_await",
            "",
            &[
                LINEAR,
                "async fn g() -> u32 { 1 }\nmacro_rules! m { ($e:tt . await) => { $e }; }\n",
                "async fn f(t: T) -> u32 { let n = m!((g()).await); t.close(); n.await }",
            ],
        ),
        (
            "only_closure",
            "E0201",
            &[
                LINEAR,
                "macro_rules! m { (|| $e:expr) => { $e }; }\n",
                "fn f(t: T, k: bool) -> u32 { if k { m!(|| return 1) } t.close() }",
            ],
        ),
    ]);
}

/// A macro that is generated from the arguments has them in its rules.
#[test]
fn an_argument_in_the_rules_of_a_generated_macro_counts_where_it_is_called() {
    const INNER: &str =
        "macro_rules! m { ($e:expr) => {{ macro_rules! g { () => { $e }; } g!() }}; }\n";
    const LATER: &str = "macro_rules! def { ($e:expr) => { macro_rules! g { () => { $e }; } }; }\n";
    assert_codes(&[
        (
            "inner_linear",
            "",
            &[LINEAR, INNER, "fn f(t: T) -> u32 { m!(t.close()) }"],
        ),
        (
            "inner_linear_borrowed",
            "E0201",
            &[LINEAR, INNER, "fn f(t: T) -> u32 { m!(t.peek()) }"],
        ),
        (
            "inner_effect",
            "E0101",
            &[NOW, INNER, "fn f() -> u32 with {} { m!(now()) }"],
        ),
        (
            "later_linear",
            "",
            &[LINEAR, LATER, "fn f(t: T) -> u32 { def!(t.close()); g!() }"],
        ),
        (
            "later_effect",
            "E0101",
            &[NOW, LATER, "fn f() -> u32 with {} { def!(now()); g!() }"],
        ),
    ]);
}

/// `#[owns(..)]` reads the arguments in the expansion, where it is known what they construct.
#[test]
fn a_construction_among_the_arguments_is_found_in_the_expansion() {
    const OWNED: &str = "#[owns(Order, Line)]\nmod order { pub struct Order { pub line: Line } pub struct Line { pub n: u32 } }\n";
    assert_codes(&[
        (
            "owned_kept",
            "E0405",
            &[OWNED, ID, "fn f() -> u32 { id!(order::Line { n: 1 }).n }"],
        ),
        (
            "owned_dropped",
            "",
            &[
                OWNED,
                IGNORE,
                "fn f() -> u32 { ignore!(order::Line { n: 1 }) }",
            ],
        ),
        (
            "owned_one",
            "E0405",
            &[
                OWNED,
                FIRST,
                "fn f() -> u32 { first!(order::Line { n: 1 }, 1).n }",
            ],
        ),
        (
            "owned_other",
            "",
            &[
                OWNED,
                FIRST,
                "fn f() -> u32 { first!(1, order::Line { n: 1 }) }",
            ],
        ),
    ]);
}

/// Another macro of the name may keep what the one that was expanded drops.
#[test]
fn all_arguments_count_if_it_is_not_certain_which_macro_is_called() {
    const BRING: &str = "#[allow(unused_macros)]\nmacro_rules! bring { ($p:path, $n:ident) => { use $p as $n; }; }\n";
    const OTHER: &str = "macro_rules! m { ($($t:tt)*) => { other::ignore!($($t)*) }; }\n";
    assert_codes(&[
        (
            "uncertain_use",
            "E0101",
            &[
                BRING,
                NOW,
                IGNORE,
                "fn f() -> u32 with {} { ignore!(now()) }",
            ],
        ),
        (
            "uncertain_use_nested",
            "E0101",
            &[
                BRING,
                NOW,
                IGNORE,
                ID,
                "fn f() -> u32 with {} { id!(ignore!(now())) }",
            ],
        ),
        (
            "uncertain_import",
            "E0101 E0432",
            &[
                NOW,
                "use other::stringify;\nfn f() -> usize with {} { stringify!(now()).len() }",
            ],
        ),
        (
            "uncertain_path",
            "E0101",
            &[
                NOW,
                IGNORE,
                "fn f() -> u32 with {} { other::ignore!(now()) }",
            ],
        ),
        (
            "uncertain_path_in_macro",
            "E0101 E0433",
            &[NOW, IGNORE, OTHER, "fn f() -> u32 with {} { m!(now()) }"],
        ),
    ]);
}

/// The rules that read a macro call as written, or that read no arguments.
#[test]
fn the_other_rules_are_as_before() {
    const SWALLOW: &str = "#[no_swallow]\nmod a { pub fn f() -> u32 { ";
    const ENUM: &str = "pub enum E { A, B }\n#[no_wildcard_match]\nmod a { use super::E; pub fn f(e: &E) -> u32 { ";
    assert_codes(&[
        (
            "swallow_drop",
            "",
            &[
                IGNORE,
                FAILS,
                SWALLOW,
                "ignore!({ let _ = super::g(); 1 }) } }",
            ],
        ),
        (
            "swallow_stringify",
            "",
            &[
                FAILS,
                SWALLOW,
                "stringify!({ let _ = super::g(); 1 }).len() as u32 } }",
            ],
        ),
        (
            "swallow_written",
            "E0408",
            &[FAILS, SWALLOW, "let _ = super::g(); 1 } }"],
        ),
        (
            "wildcard_drop",
            "",
            &[IGNORE, ENUM, "ignore!(match e { E::A => 1, _ => 2 }) } }"],
        ),
        (
            "wildcard_written",
            "E0410",
            &[ENUM, "match e { E::A => 1, _ => 2 } } }"],
        ),
        (
            "deps_drop",
            "E0402",
            &[
                IGNORE,
                "mod low { pub fn g() -> u32 { 1 } }\n#[deps()]\nmod a { pub fn f() -> u32 { ignore!(crate::low::g()) } }",
            ],
        ),
    ]);
}

/// What `rsfx` does not tell apart: these programs are judged wrongly.
#[test]
fn limits() {
    assert_codes(&[
        // The macro only borrows `t`, which is not consumed.
        (
            "limit_linear_borrow",
            "E0201",
            &[
                LINEAR,
                "macro_rules! peek { ($n:ident) => { $n.id }; }\n",
                "fn f(t: T) -> u32 { peek!(t) }",
            ],
        ),
        (
            "limit_linear_reference",
            "E0201",
            &[
                LINEAR,
                "macro_rules! m { ($e:expr) => { (&$e).id }; }\n",
                "fn f(t: T) -> u32 { m!(t) }",
            ],
        ),
        // The macro discards `t`, or uses it on one of the paths only.
        (
            "limit_linear_wildcard",
            "E0201",
            &[
                LINEAR,
                "macro_rules! m { ($e:expr) => {{ let _ = $e; 1u32 }}; }\n",
                "fn f(t: T) -> u32 { m!(t) }",
            ],
        ),
        (
            "limit_linear_statement",
            "E0201",
            &[
                LINEAR,
                "macro_rules! m { ($e:expr) => {{ $e; 1u32 }}; }\n",
                "fn f(t: T) -> u32 { m!(t) }",
            ],
        ),
        (
            "limit_linear_branch",
            "E0201",
            &[
                LINEAR,
                "macro_rules! m { ($c:expr, $e:expr) => { if $c { $e } else { 1u32 } }; }\n",
                "fn f(t: T, c: bool) -> u32 { m!(c, t.close()) }",
            ],
        ),
        // The parentheses of the call are in the rules, so the capability cannot be written.
        (
            "limit_arm",
            "E0107",
            &[
                STORE,
                "macro_rules! m { ($f:ident ( $a:literal )) => { $f($a) }; }\n",
                "fn f() -> u32 with { Store } { m!(put(1)) }",
            ],
        ),
        // Not a limitation: the macro drops the literal.
        (
            "limit_seal",
            "",
            &[
                IGNORE,
                "#[seal_fields(S::n)]\nmod a { pub struct S { pub n: u32 } }\n",
                "fn f() -> u32 { ignore!(a::S { n: 1 }) }",
            ],
        ),
    ]);
}

/// Replacing the parts that do not count moves no line.
#[test]
fn what_counts_is_reported_on_its_own_line() {
    let written = "fn f() -> u32 with {} {\n    (\n        {\n            let a = 1;\n            a + now()\n        }\n    )\n}";
    let as_args = |rest: &str| {
        written
            .replacen("    (", "    first!(", 1)
            .replace("\n    )", &format!("{rest}\n    )"))
    };
    let by_hand = check("line_by_hand", &[NOW, written]).0;
    assert_eq!(by_hand.len(), 1);
    for (name, rest) in [
        ("line_one", ",\n        1"),
        ("line_two", ",\n        {\n            now()\n        }"),
    ] {
        let (found, output) = check(name, &[FIRST.trim_end(), NOW, &as_args(rest)]);
        assert_eq!(found, by_hand, "{output}");
    }
}
