//! Effects, grades and linear values in the code that a macro generates in a function body: it counts
//! like code that is written there.

use std::path::{Path, PathBuf};
use std::process::Command;

/// A function that needs an effect.
const NOW: &str = "fn now() -> u32 with { Clock } { let _ = std::time::Instant::now(); 1 }\n";
const LINEAR: &str = "#[linear]\nstruct T { id: u32 }\n\
                      impl T { fn close(self) -> u32 { let T { id } = self; id } fn peek(&self) -> u32 { self.id } }\n";
/// A function that needs a capability.
const STORE: &str = "#[effect]\ntrait Store { fn save(&self, n: u32) -> u32; }\n\
                     fn put(n: u32) -> u32 with { Store } { Store::save(n) }\n";
/// A handler of its effect.
const MEM: &str = "struct Mem; impl Store for Mem { fn save(&self, n: u32) -> u32 { n } }\n";
const ID: &str = "macro_rules! id { ($e:expr) => { $e }; }\n";
/// Its loop has a label that an argument may name as well.
const RUN: &str = "macro_rules! run { ($e:expr) => { 'a: loop { $e; #[allow(unreachable_code)] { break 'a; } } }; }\n";
/// Two types with a method of one name.
const GO: &str = "struct A; impl A { fn go(&self) -> u32 with {} { 1 } }\n\
                  struct B; impl B { fn go(&self) -> u32 with { Clock } { now() } }\n";

/// Code behind which the code of a macro is too deep for the text of a body.
const LONG: &str = " + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 \
                    + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 \
                    + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 \
                    + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1";

/// The name of a program, the codes of the errors and warnings that it has, and its parts.
type Program<'p> = (&'p str, &'p str, &'p [&'p str]);

fn directory(name: &str, parts: &[&str]) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("macro_flow")
        .join(name);
    std::fs::create_dir_all(&dir).unwrap();
    let src = format!("{}\nfn main() {{}}\n", parts.concat());
    std::fs::write(dir.join("main.rsfx"), src).unwrap();
    dir
}

/// Runs a command of `rsfx` on the program, and returns its output.
fn run(name: &str, parts: &[&str], command: &str) -> String {
    let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .current_dir(directory(name, parts))
        .args(["--work-dir", "work", command, "main.rsfx"])
        .output()
        .unwrap();
    String::from_utf8([out.stdout, out.stderr].concat()).unwrap()
}

/// The errors and warnings in the output of `rsfx check`, without the `error[`.
fn found(output: &str) -> Vec<&str> {
    let lines = output.lines().filter_map(|line| {
        line.strip_prefix("error[")
            .or_else(|| line.strip_prefix("warning["))
    });
    lines.collect()
}

/// The codes of the errors and warnings in the output of `rsfx check`.
fn codes(output: &str) -> String {
    let found = found(output).into_iter();
    let mut codes: Vec<&str> = found.filter_map(|line| line.split(']').next()).collect();
    codes.sort();
    codes.dedup();
    codes.join(" ")
}

/// A program in which the code of a macro is too deep for the text of a body also has the codes and
/// the generated Rust that it has with the same code if it fits.
fn assert_codes(programs: &[Program<'_>]) {
    let mut wrong = Vec::new();
    for (name, expected, parts) in programs {
        let output = run(name, parts, "check");
        let found = codes(&output);
        let is_ok = output.lines().any(|line| line.starts_with("OK"));
        let src = parts.concat();
        if found != *expected || is_ok != expected.is_empty() {
            wrong.push(format!(
                "{name}: `{found}` instead of `{expected}`\n{src}\n{output}"
            ));
        }
        if src.contains(LONG) {
            let (fits, short) = (format!("{name}_fits"), src.replace(LONG, ""));
            let of_short = run(&fits, &[&short], "check");
            if codes(&of_short) != found {
                wrong.push(format!("{name}, if it fits:\n{short}\n{of_short}"));
            }
            let emitted = |name: &str, parts: &[&str]| {
                let rust = run(name, parts, "emit-rust");
                let rust: String = rust.split_whitespace().collect();
                rust.replace(&LONG.replace(' ', ""), "")
            };
            let (rust, of_short) = (emitted(name, parts), emitted(&fits, &[&short]));
            if rust != of_short {
                wrong.push(format!("{name}, if it fits:\n{rust}\n{of_short}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Each error is in the function of `expected` with its code, and no other function has one.
fn assert_functions(name: &str, parts: &[&str], expected: &[(&str, &str)]) {
    let output = run(name, parts, "check");
    let errors = found(&output);
    assert_eq!(errors.len(), expected.len(), "{output}");
    for (function, code) in expected {
        let quoted = format!("function `{function}`");
        let is_it = |line: &&str| line.starts_with(code) && line.contains(&quoted);
        assert!(errors.iter().any(is_it), "{function}: {code}\n{output}");
    }
}

#[test]
fn generated_code_that_leaves_drops_what_is_held() {
    let program = "#[linear]
struct Token { id: u32 }
fn spend(token: Token) -> u32 with {} { let Token { id } = token; id }
async fn tick() with {} {}
macro_rules! stop { () => { return 0 }; }
macro_rules! wait { () => { tick().await }; }
macro_rules! mint { () => { Token { id: 1 } }; }
macro_rules! twice { ($e:expr) => { let _ = $e; let _ = $e; }; }
fn lost_on_return(token: Token, c: bool) -> u32 with {} { if c { stop!(); } spend(token) }
async fn held_across_an_await(token: Token) -> u32 with {} { wait!(); spend(token) }
fn made_by_a_macro() -> u32 with {} { let token = mint!(); 1 }
fn used_twice() -> u32 with { Clock[1] } { twice!(std::time::Instant::now()); 1 }
";
    assert_functions(
        "generated_code",
        &[program],
        &[
            ("lost_on_return", "E0201"),
            ("held_across_an_await", "E0203"),
            ("made_by_a_macro", "E0201"),
            ("used_twice", "E0301"),
        ],
    );
    let output = run("generated_code", &[program], "check");
    for expected in [
        "main.rsfx:9: linear value `token: Token` in function `lost_on_return`",
        "main.rsfx:10: linear value `token: Token` in function `held_across_an_await` is held across an `.await` point (in the expansion of `wait!`)",
    ] {
        assert!(output.contains(expected), "{expected}\n{output}");
    }
}

#[test]
fn generated_code_counts_as_often_as_it_runs() {
    assert_codes(&[
        (
            "panics",
            "",
            &[
                LINEAR,
                "macro_rules! fail { () => { panic!(\"no token\") }; }\n",
                "fn f(t: T, c: bool) -> u32 with {} { if c { t.close() } else { fail!() } }",
            ],
        ),
        (
            "once",
            "",
            &[
                "macro_rules! read_clock { () => { let _ = std::time::Instant::now(); }; }\n",
                "fn f() -> u32 with { Clock[1] } { read_clock!(); 1 }",
            ],
        ),
        (
            "every_path",
            "",
            &[
                LINEAR,
                "macro_rules! m { ($c:expr, $e:expr) => { if $c { $e } else { $e + 1 } }; }\n",
                "fn f(t: T, c: bool) -> u32 { m!(c, t.close()) }",
            ],
        ),
        (
            "unparsed_arguments",
            "",
            &[
                LINEAR,
                "macro_rules! m { (a => $e:expr) => { $e }; }\n",
                "fn f(t: T) -> u32 { m!(a => t.close()) }",
            ],
        ),
    ]);
}

#[test]
fn an_argument_counts_as_the_macro_uses_it() {
    let program = "#[linear]
struct Token { id: u32 }
fn spend(token: Token) -> u32 with {} { let Token { id } = token; id }
macro_rules! peek { ($e:expr) => { (&$e).id }; }
macro_rules! discard { ($e:expr) => {{ let _ = $e; }}; }
macro_rules! spend_if { ($c:expr, $e:expr) => { if $c { $e } else { 0 } }; }
fn borrowed(token: Token) -> u32 with {} { peek!(token) }
fn discarded(token: Token) with {} { discard!(token) }
fn on_one_path(token: Token, c: bool) -> u32 with {} { spend_if!(c, spend(token)) }
";
    assert_functions(
        "used_by_the_macro",
        &[program],
        &[
            ("borrowed", "E0201"),
            ("discarded", "E0201"),
            ("on_one_path", "E0201"),
        ],
    );
    assert_codes(&[
        (
            "field_of_ident",
            "E0201",
            &[
                LINEAR,
                "macro_rules! m { ($n:ident) => { $n.id }; }\n",
                "fn f(t: T) -> u32 { m!(t) }",
            ],
        ),
        (
            "statement",
            "E0201",
            &[
                LINEAR,
                "macro_rules! m { ($e:expr) => { $e; }; }\n",
                "fn f(t: T) { m!(t); }",
            ],
        ),
        (
            "destructured_in_the_rules",
            "",
            &[
                LINEAR,
                "macro_rules! m { ($e:expr) => {{ let T { id } = $e; id }}; }\n",
                "fn f(t: T) -> u32 { m!(t) }",
            ],
        ),
        // rsfx cannot write the move that would let rustc find the second use.
        (
            "destructured_twice",
            "E0206",
            &[
                LINEAR,
                "macro_rules! m { ($e:expr) => {{ let T { id } = $e; id }}; }\n",
                "fn f(t: T) -> u32 { m!(t) + m!(t) }",
            ],
        ),
    ]);
}

/// A name refers to what it does in `rustc`: a variable, or an item that is in scope there.
#[test]
fn a_name_has_the_meaning_that_the_macro_gives_it() {
    const DECLARE: &str = "macro_rules! declare { ($n:ident) => { let $n = 3u32; }; }\n";
    const TICK: &str = "macro_rules! tick { () => { Self::start() }; }\nstruct Watch;\n";
    assert_codes(&[
        (
            "variable_behind_the_call",
            "",
            &[
                NOW,
                DECLARE,
                "fn f() -> u32 with {} { declare!(now); now + 1 }",
            ],
        ),
        (
            "item_before_the_call",
            "E0101",
            &[
                NOW,
                DECLARE,
                "fn f() -> u32 with {} { let a = now(); declare!(now); now + a }",
            ],
        ),
        (
            "item_outside_of_the_block",
            "E0101",
            &[
                NOW,
                DECLARE,
                "fn f() -> u32 with {} { { declare!(now); let _ = now; } now() }",
            ],
        ),
        (
            "self_type",
            "E0101",
            &[
                TICK,
                "impl Watch { fn start() -> u32 with { Clock } { let _ = std::time::Instant::now(); 1 }\n\
                 fn f() -> u32 with {} { tick!() } }",
            ],
        ),
        (
            "self_type_not_of_the_module",
            "",
            &[
                TICK,
                "impl Watch { fn start() -> u32 with {} { 1 }\nfn f() -> u32 with {} { tick!() } }\n",
                "fn start() -> u32 with { Clock } { let _ = std::time::Instant::now(); 1 }",
            ],
        ),
        (
            "parameter_of_a_function_of_the_rules",
            "",
            &[
                NOW,
                "macro_rules! helper { () => { fn helper(now: u32) -> u32 { now } }; }\n",
                "fn f() -> u32 with {} { helper!(); helper(1) }\n",
                "fn by_hand() -> u32 with {} { fn helper(now: u32) -> u32 { now } helper(1) }",
            ],
        ),
        (
            "function_around_a_parameter_of_the_rules",
            "E0101",
            &[
                NOW,
                "macro_rules! helper { () => { fn helper(now: u32) -> u32 { now } }; }\n",
                "fn f() -> u32 with {} { helper!(); helper(now()) }",
            ],
        ),
        // The `t` of the rules is another variable, also where the types are the same.
        (
            "variable_of_the_rules",
            "",
            &[
                LINEAR,
                "macro_rules! m { ($e:expr) => {{ let t = 1u32; t + $e }}; }\n",
                "fn f(t: T) -> u32 { m!(t.close()) }",
            ],
        ),
        (
            "linear_variable_of_the_rules",
            "E0201",
            &[
                LINEAR,
                "macro_rules! m { ($e:expr) => {{ let t = T { id: 1 }; $e + 1 }}; }\n",
                "fn f(t: T) -> u32 { m!(t.close()) }",
            ],
        ),
        (
            "variable_around_a_macro_of_the_body",
            "",
            &[
                LINEAR,
                "fn f(t: T) -> u32 { macro_rules! m { () => { t.close() }; } let n = 1; n + m!() }",
            ],
        ),
        (
            "variable_around_a_macro_is_consumed",
            "E0201",
            &[
                LINEAR,
                "fn g() -> T { T { id: 1 } }\n",
                "fn f(t: T) -> u32 { macro_rules! m { () => { t.close() }; } let t = g(); m!() }",
            ],
        ),
        (
            "name_in_a_format",
            "E0206",
            &[
                "#[linear]\n#[derive(Debug)]\nstruct T { id: u32 }\n",
                "macro_rules! m { ($e:expr) => {{ let T { id } = $e; id }}; }\n",
                "fn f(t: T) -> u32 with { Console } { let n = m!(t); println!(\"{t:?}\"); n }",
            ],
        ),
    ]);
}

#[test]
fn a_label_of_the_rules_is_another_one_than_in_the_argument() {
    assert_codes(&[
        (
            "label_lost",
            "E0201",
            &[
                LINEAR,
                RUN,
                "fn f(t: T, c: bool) -> u32 { 'a: loop { run!(if c { break 'a }); t.close(); return 1; } 0 }",
            ],
        ),
        (
            "label_dead",
            "",
            &[
                LINEAR,
                RUN,
                "fn f(t: T) -> u32 { 'a: loop { run!(break 'a); #[allow(unreachable_code)] { return 0; } } t.close() }",
            ],
        ),
    ]);
}

#[test]
fn a_handler_from_a_macro_is_one() {
    const WORK: &str = "#[effect]\ntrait Store { fn put(&self, n: u32) -> u32; }\nfn work() -> u32 with { Store } { Store::put(1) }\n";
    assert_codes(&[
        (
            "handler",
            "",
            &[
                WORK,
                "macro_rules! handler { () => { struct Mem; impl Store for Mem { fn put(&self, n: u32) -> u32 { n } } }; }\n",
                "fn f() { handler!(); using Store = Mem; work(); }",
            ],
        ),
        (
            "only_the_impl",
            "",
            &[
                WORK,
                "macro_rules! handler { ($t:ident) => { impl Store for $t { fn put(&self, n: u32) -> u32 { n } } }; }\n",
                "fn f() { struct Mem; handler!(Mem); using Store = Mem; work(); }",
            ],
        ),
        (
            "handler_with_effect",
            "",
            &[
                WORK,
                NOW,
                "macro_rules! handler { () => { struct Mem; impl Store for Mem { fn put(&self, n: u32) -> u32 { now() + n } } }; }\n",
                "fn f() with {} { handler!(); using Store = Mem; work(); }",
            ],
        ),
    ]);
}

/// A handler may use any effect, so rsfx does not report that it lacks one. But it has no capability
/// to pass to a call in the rules of a macro: `rustc` would report that call in the rules.
#[test]
fn a_handler_cannot_pass_a_capability_in_the_rules_of_a_macro() {
    const LOG: &str = "#[effect]\ntrait Log { fn log(&self, n: u32) -> u32; }\nstruct L;\n";
    for (name, parts) in [
        (
            "handler_calls_a_macro",
            [
                STORE,
                LOG,
                "macro_rules! b { ($n:ident) => { put($n) }; }\n",
                "impl Log for L { fn log(&self, n: u32) -> u32 { b!(n) } }",
            ],
        ),
        (
            "handler_from_a_macro",
            [
                STORE,
                LOG,
                "macro_rules! h { () => { impl Log for L { fn log(&self, n: u32) -> u32 { put(n) } } }; }\n",
                "fn f() with {} { h!(); }",
            ],
        ),
    ] {
        let output = run(name, &parts, "check");
        let errors = found(&output);
        assert_eq!(errors.len(), 1, "{name}: {output}");
        let message = "passes the capability `Store` to `put` in the code of a macro";
        assert!(errors[0].starts_with("E0107"), "{name}: {output}");
        assert!(errors[0].contains("main.rsfx:8: "), "{name}: {output}");
        assert!(errors[0].contains(message), "{name}: {output}");
    }
}

/// Where rsfx reports that it cannot write a capability, every error of `rustc` about the rules is
/// due to that, and not only a wrong number of arguments.
#[test]
fn rustc_does_not_report_the_rules_where_a_capability_is_missing() {
    let output = run(
        "lent_in_rules",
        &[
            STORE,
            "fn lend(s: &dyn Store) -> u32 { let _ = s; 1 }\n",
            "macro_rules! m { () => { lend(&Store) }; }\n",
            "fn f() -> u32 with { Store } { m!() }",
        ],
        "check",
    );
    let errors = found(&output);
    assert_eq!(errors.len(), 1, "{output}");
    assert!(errors[0].starts_with("E0107"), "{output}");
}

/// rsfx writes the capability where the argument is written, or reports that it cannot. `rustc` has
/// nothing to add: it would report the call in the rules of the macro.
#[test]
fn a_capability_is_written_into_an_argument_only() {
    let call = "fn f() -> u32 with { Store } { m!(put(1)) }";
    let in_rules = |callee: &str| {
        format!(
            "function `f` passes the capability `Store` to `{callee}` in the code of a macro, where rsfx cannot write it; write the call outside of the macro"
        )
    };
    let differs = "function `f` passes the capability `Store` to `put` in an argument that a macro uses more than once, and not each use needs it; bind the value with `let` first".to_string();
    assert_codes(&[
        (
            "in_tokens",
            "",
            &[
                STORE,
                "macro_rules! m { ($($t:tt)*) => { $($t)* }; }\n",
                call,
            ],
        ),
        (
            "used_twice",
            "",
            &[
                STORE,
                "macro_rules! m { ($e:expr) => { $e + $e }; }\n",
                call,
            ],
        ),
        (
            "also_as_text",
            "",
            &[
                STORE,
                "macro_rules! m { ($e:expr) => {{ let _ = stringify!($e); $e }}; }\n",
                call,
            ],
        ),
        // The effect is missing, so nothing is to be passed.
        (
            "without_the_effect",
            "E0101",
            &[
                STORE,
                "macro_rules! m { () => { put(1) }; }\n",
                "fn f() -> u32 with {} { m!() }",
            ],
        ),
    ]);
    for (name, rules, body, message) in [
        (
            "call_in_rules",
            "() => { put(1) };",
            "m!()",
            in_rules("put"),
        ),
        (
            "operation_in_rules",
            "() => { Store::save(1) };",
            "m!()",
            in_rules("Store::save"),
        ),
        (
            "parentheses_in_rules",
            "($f:ident, $a:expr) => { $f($a) };",
            "m!(put, 1)",
            in_rules("put"),
        ),
        (
            "literal_in_rules",
            "($f:ident ( $a:literal )) => { $f($a) };",
            "m!(put(1))",
            in_rules("put"),
        ),
        (
            "two_edits",
            "($e:expr) => {{ let a = { fn put(n: u32) -> u32 { n } $e }; a + $e }};",
            "m!(put(1))",
            differs,
        ),
    ] {
        let rules = format!("macro_rules! m {{ {rules} }}\n");
        let body = format!("fn f() -> u32 with {{ Store }} {{\n{body} }}");
        let output = run(name, &[STORE, &rules, &body], "check");
        let errors = found(&output);
        assert_eq!(errors.len(), 1, "{name}: {output}");
        assert!(errors[0].starts_with("E0107"), "{name}: {output}");
        assert!(
            errors[0].contains(&format!("main.rsfx:6: {message}")),
            "{name}: {output}"
        );
    }
}

/// A call whose code is too deep for the text. Its arguments count where the code has them.
#[test]
fn a_call_that_is_too_large_is_walked_in_its_code() {
    let pure = "fn f() -> u32 with {} ";
    let (method, other, dropped) = (
        deep("", "let b = B; b.go()"),
        deep("", "let a = A; a.go()"),
        deep("$e:expr", "1u32"),
    );
    let kept = deep("$e:expr, $o:expr", "$e");
    let leaves = deep("", "if true { return 0; } 1u32");
    assert_codes(&[
        (
            "deep_method",
            "E0101",
            &[NOW, GO, &method, pure, "{ deep!() }"],
        ),
        ("deep_pure", "", &[NOW, GO, &other, pure, "{ deep!() }"]),
        (
            "deep_dropped",
            "",
            &[NOW, &dropped, pure, "{ deep!(now()) }"],
        ),
        (
            "deep_dropped_and_kept",
            "",
            &[NOW, &kept, pure, "{ deep!(1, now()) }"],
        ),
        (
            "deep_kept",
            "E0101",
            &[NOW, &kept, pure, "{ deep!(now(), 1) }"],
        ),
        (
            "deep_kept_linear",
            "",
            &[LINEAR, &kept, "fn f(t: T) -> u32 { deep!(t.close(), 1) }"],
        ),
        (
            "deep_dropped_linear",
            "E0201",
            &[LINEAR, &dropped, "fn f(t: T) -> u32 { deep!(t.close()) }"],
        ),
        (
            "deep_leaves",
            "E0201",
            &[
                LINEAR,
                &leaves,
                "fn f(t: T, c: bool) -> u32 { if c { t.close() } else { deep!() } }",
            ],
        ),
        (
            "deep_continues",
            "E0201",
            &[
                LINEAR,
                &dropped,
                "fn f(t: T, c: bool) -> u32 { if c { t.close() } else { deep!(1) } }",
            ],
        ),
    ]);
}

/// Of the arguments of a call that stays although its code is known, only the names that refer there
/// to the same as where they are written count. Such a call is one that is too large, or one among
/// the arguments of a call that cannot be expanded, here of `keep!`.
#[test]
fn a_name_in_a_call_that_stays_has_the_meaning_that_its_code_gives_it() {
    const KEEP: &str = "macro_rules! keep { ($e:expr_2021) => { $e }; }\n";
    const BIND: &str = "macro_rules! bind { ($n:ident, $e:expr) => {{ let $n = 1u32; $e }}; }\n";
    let pure = "fn f() -> u32 with {} ";
    let own =
        |function: &str| format!("macro_rules! own {{ ($e:expr) => {{{{ {function} $e }}}}; }}\n");
    let (own_now, own_put) = (
        own("fn now() -> u32 { 1 }"),
        own("fn put(n: u32) -> u32 { n }"),
    );
    let binds = deep("$n:ident, $e:expr", "let $n = 1u32; $e");
    let binds_a = deep("$n:ident, $e:expr", "let $n = A; $e");
    let declares = deep("$e:expr", "fn now() -> u32 { 1 } $e");
    let keeps = deep("$e:expr", "0u32 + $e");
    assert_codes(&[
        (
            "kept_variable",
            "",
            &[NOW, KEEP, BIND, pure, "{ keep!(bind!(now, now + 1)) }"],
        ),
        (
            "kept_function",
            "",
            &[NOW, KEEP, &own_now, pure, "{ keep!(own!(now())) }"],
        ),
        (
            "kept_function_with_a_capability",
            "",
            &[STORE, KEEP, &own_put, pure, "{ keep!(own!(put(1))) }"],
        ),
        (
            "kept_linear_lost",
            "E0201",
            &[
                LINEAR,
                KEEP,
                BIND,
                "fn f(t: T) -> u32 { keep!(bind!(t, t + 1)) }",
            ],
        ),
        // `x` has the type of the variable of the macro, and not that of the linear value.
        (
            "kept_type_of_the_macro",
            "",
            &[
                LINEAR,
                KEEP,
                BIND,
                "fn f(t: T) -> u32 { let n = keep!(bind!(t, { let x = t; 1u32 })); n + t.close() }",
            ],
        ),
        (
            "large_variable",
            "",
            &[
                NOW,
                GO,
                &binds_a,
                pure,
                "{ let b = B; let _ = &b; deep!(b, b.go()) }",
            ],
        ),
        (
            "large_name_as_variable",
            "",
            &[NOW, &binds, pure, "{ deep!(now, now + 1) }"],
        ),
        (
            "large_function",
            "",
            &[NOW, &declares, pure, "{ deep!(now()) }"],
        ),
        (
            "large_linear_lost",
            "E0201",
            &[LINEAR, &binds, "fn f(t: T) -> u32 { deep!(t, t + 1) }"],
        ),
        // What the arguments bind themselves, behind the code of another call.
        (
            "large_variable_of_the_argument",
            "",
            &[
                LINEAR,
                ID,
                &keeps,
                "fn f(t: T) -> u32 { let n = id!(1u32); n + deep!({ let x = t; x.close() }) }",
            ],
        ),
    ]);
}

/// rsfx does not know `expr_2021`, so it cannot expand the call. Whether the code leaves the function
/// is not certain, so the value is not reported if another path consumes it.
#[test]
fn a_call_that_may_leave_does_not_count_beside_another_path() {
    let rule = |body: &str| format!("macro_rules! rule {{ ($e:expr_2021) => {{ {body} }}; }}\n");
    let (panics, returns, continues) = (rule("panic!()"), rule("return $e"), rule("$e + 1"));
    assert_codes(&[
        (
            "stays_and_panics",
            "",
            &[
                LINEAR,
                &panics,
                "fn f(t: T, c: bool) -> u32 { if c { t.close() } else { rule!(1u32) } }",
            ],
        ),
        (
            "stays_and_returns",
            "",
            &[
                LINEAR,
                &returns,
                "fn f(t: T, c: bool) -> u32 { let n = if c { t.close() } else { rule!(1u32) }; n }",
            ],
        ),
        (
            "stays_in_an_arm",
            "",
            &[
                LINEAR,
                &panics,
                "fn f(t: T, c: u8) -> u32 { match c { 0 => t.close(), 1 => { rule!(1u32); 0 } _ => t.close() + 1 } }",
            ],
        ),
        (
            "stays_and_continues",
            "E0201",
            &[
                LINEAR,
                &continues,
                "fn f(t: T, c: bool) -> u32 { if c { t.close() } else { rule!(1u32) } }",
            ],
        ),
        // No other path tells what becomes of the value.
        (
            "stays_on_the_only_path",
            "E0201",
            &[LINEAR, &panics, "fn f(t: T) -> u32 { rule!(1u32); 1 }"],
        ),
        (
            "grade_of_the_certain_path",
            "",
            &[
                NOW,
                &panics,
                "fn f(c: bool) -> u32 with { Clock[1] } { if c { let _ = std::time::Instant::now(); 1 } else { rule!(1u32) } }",
            ],
        ),
        // The argument leaves, but rsfx cannot read it.
        (
            "unread_argument_panics",
            "",
            &[
                LINEAR,
                "macro_rules! arm { ($x:expr_2021 => $e:expr) => {{ let _ = $x; $e }}; }\n",
                "fn f(t: T, c: bool) -> u32 { if c { t.close() } else { arm!(1u32 => panic!(\"no token\")) } }",
            ],
        ),
        // What leaves a closure does not leave the function.
        (
            "only_the_closure_is_left",
            "E0201",
            &[
                LINEAR,
                &panics,
                "fn f(t: T, c: bool) -> u32 { if c { t.close() } else { let g = || -> u32 { rule!(1u32) }; g() } }",
            ],
        ),
    ]);
}

/// An iteration with a call that may leave the loop does not count either: if the macro always leaves,
/// there is no second one.
#[test]
fn an_iteration_that_may_leave_the_loop_does_not_count() {
    const TICK: &str = "let _ = std::time::Instant::now();";
    let rule = |body: &str| format!("macro_rules! rule {{ ($e:expr_2021) => {{ {body} }}; }}\n");
    let (returns, may_return) = (rule("return $e"), rule("if $e > 1 { return 0 }"));
    let once = format!(
        "fn f(c: bool) -> u32 with {{ Clock[1] }} {{ while c {{ {TICK} rule!(1u32); }} {TICK} 1 }}"
    );
    assert_codes(&[
        ("iteration_returns", "", &[&returns, &once]),
        // `Clock` is used any number of times here, which rsfx misses.
        ("iteration_may_return", "", &[&may_return, &once]),
    ]);

    let uncounted =
        ", not counting its uses on a path with a macro call that may leave the function or a loop";
    for (name, body, count) in [
        (
            "uncounted_iteration",
            format!("while c {{ {TICK} rule!(1u32); }} 1"),
            format!("0 time(s){uncounted}"),
        ),
        (
            "uncounted_branch",
            format!("if c {{ {TICK} rule!(1u32); }} 1"),
            format!("0 time(s){uncounted}"),
        ),
        (
            "uncounted_other_branch",
            format!("if c {{}} else {{ {TICK} rule!(1u32); }} 1"),
            format!("0 time(s){uncounted}"),
        ),
        (
            "uncounted_exit",
            format!("if c {{ {TICK} rule!(1u32); return 1; }} else {{ 2 }}"),
            format!("0 time(s){uncounted}"),
        ),
        // The loop ends only with the `break`, so no iteration joins what is after it.
        (
            "uncounted_endless_loop",
            format!("loop {{ if c {{ break; }} {TICK} rule!(1u32); }} 1"),
            format!("0 time(s){uncounted}"),
        ),
        (
            "nothing_uncounted",
            "if c { rule!(1u32); } 1".to_string(),
            "0 time(s)".to_string(),
        ),
    ] {
        let program = format!("fn f(c: bool) -> u32 with {{ Clock[1] }} {{ {body} }}");
        let output = run(name, &[&may_return, &program], "check");
        let errors = found(&output);
        assert_eq!(errors.len(), 1, "{name}: {output}");
        assert!(errors[0].starts_with("E0301"), "{name}: {output}");
        let message = format!("but invokes `Clock` {count}");
        assert!(errors[0].ends_with(&message), "{name}: {output}");
    }
}

/// A macro of the program that has the name of one of the standard library, but is not in scope.
#[test]
fn a_call_of_which_the_macro_is_not_certain_panics_by_its_name() {
    assert_codes(&[(
        "own_panic",
        "",
        &[
            LINEAR,
            "mod a { macro_rules! panic { () => { 1u32 }; } }\n",
            "fn f(t: T, c: bool) -> u32 { if c { t.close() } else { std::panic!(\"x\") } }",
        ],
    )]);
}

/// The rule of a macro `deep!` whose code is too deep for the text of a body.
fn deep(args: &str, body: &str) -> String {
    format!("macro_rules! deep {{ ({args}) => {{{{ {body}{LONG} }}}}; }}\n")
}

/// The same for code that consists of statements.
fn deep_statements(args: &str, body: &str) -> String {
    format!("macro_rules! deep {{ ({args}) => {{ {body} let _n = 0u32{LONG}; }}; }}\n")
}

/// The arguments are walked in the code, where they have a syntax tree, also if they cannot be parsed
/// where they are written.
#[test]
fn an_argument_of_a_call_that_is_too_large_is_walked_in_its_code() {
    let linear = "fn f(t: T) -> u32 ";
    let arrow = deep("a => $e:expr", "$e");
    let tokens = deep("$($t:tt)*", "let a = { $($t)* }; a");
    let twice = deep("$c:expr, $e:expr", "let a = if $c { $e } else { $e }; a");
    let once = deep("$c:expr, $e:expr", "let a = if $c { $e } else { 0 }; a");
    let (statement, method) = (
        deep("$s:stmt, $e:expr", "$s; let z = 1u32; $e"),
        deep("$x:ident . $m:ident", "$x.$m()"),
    );
    let brackets = deep("[$($s:stmt;)*] $e:expr", "$($s; let z = 1u32;)* $e");
    let inner = deep("$s:stmt, $e:expr", "{ $s; let _ = 1; } $e");
    let arms = deep("$n:expr, $($t:tt)*", "let a = match $n { $($t)* }; a");
    let store = "fn f() -> u32 with { Store } ";
    assert_codes(&[
        (
            "arrow_linear",
            "",
            &[LINEAR, &arrow, linear, "{ deep!(a => t.close()) }"],
        ),
        (
            "arrow_linear_lost",
            "E0201",
            &[LINEAR, &arrow, linear, "{ deep!(a => t.peek()) }"],
        ),
        (
            "arrow_capability",
            "",
            &[STORE, &arrow, store, "{ deep!(a => put(1)) }"],
        ),
        (
            "tokens_linear",
            "",
            &[LINEAR, &tokens, linear, "{ deep!(let u = t; u.close()) }"],
        ),
        (
            "tokens_linear_lost",
            "E0201",
            &[LINEAR, &tokens, linear, "{ deep!(let u = t; u.peek()) }"],
        ),
        (
            "both_branches",
            "",
            &[
                LINEAR,
                &twice,
                "fn f(t: T, c: bool) -> u32 { deep!(c, t.close()) }",
            ],
        ),
        (
            "one_branch",
            "E0201",
            &[
                LINEAR,
                &once,
                "fn f(t: T, c: bool) -> u32 { deep!(c, t.close()) }",
            ],
        ),
        (
            "statement_first",
            "",
            &[
                LINEAR,
                &statement,
                linear,
                "{ deep!(let u = t, u.close()) }",
            ],
        ),
        (
            "statement_first_lost",
            "E0201",
            &[LINEAR, &statement, linear, "{ deep!(let u = t, 1u32) }"],
        ),
        (
            "statements_in_brackets",
            "",
            &[
                LINEAR,
                &brackets,
                linear,
                "{ deep!([let u = t; let v = u;] v.close()) }",
            ],
        ),
        (
            "statements_in_brackets_lost",
            "E0201",
            &[
                LINEAR,
                &brackets,
                linear,
                "{ deep!([let u = t; let v = u;] v.peek()) }",
            ],
        ),
        // The `t` of the statement is not in scope in the other argument.
        (
            "statement_in_a_block",
            "",
            &[LINEAR, &inner, linear, "{ deep!(let t = 1u32, t.close()) }"],
        ),
        (
            "receiver",
            "",
            &[LINEAR, &method, linear, "{ deep!(t.close) }"],
        ),
        (
            "arms",
            "",
            &[
                LINEAR,
                &arms,
                "fn f(t: T, n: u32) -> u32 { deep!(n, 0 => t.close(), _ => t.close() + 1) }",
            ],
        ),
        (
            "arms_lost",
            "E0201",
            &[
                LINEAR,
                &arms,
                "fn f(t: T, n: u32) -> u32 { deep!(n, 0 => t.close(), _ => 1) }",
            ],
        ),
    ]);
}

/// The macro may bind the name of an argument for one of its uses. Each copy is walked where it is.
#[test]
fn another_copy_of_an_argument_may_mean_something_else() {
    const CLOSE: &str =
        "trait C { fn close(self) -> u32; } impl C for u32 { fn close(self) -> u32 { self } }\n";
    let copies = deep("$n:ident, $e:expr", "let a = { let $n = 1u32; $e }; a + $e");
    let functions = deep("$e:expr", "let a = { fn now() -> u32 { 1 } $e }; a + $e");
    let each = deep(
        "$a:ident, $b:ident, $e:expr",
        "let x = { let $a = 1u32; $e }; let y = { let $b = 1u32; $e }; x + y",
    );
    let twice = deep("$e:expr", "$e + $e");
    let linear = "fn f(t: T) -> u32 ";
    assert_codes(&[
        (
            "outer_copy",
            "",
            &[LINEAR, CLOSE, &copies, linear, "{ deep!(t, t.close()) }"],
        ),
        (
            "outer_copy_loses",
            "E0201",
            &[LINEAR, &copies, linear, "{ deep!(t, { let x = t; 1u32 }) }"],
        ),
        (
            "function_of_one_copy",
            "E0101",
            &[NOW, &functions, "fn f() -> u32 with {} { deep!(now()) }"],
        ),
        // Each copy consumes one of the two.
        (
            "each_copy_names_another",
            "",
            &[
                LINEAR,
                CLOSE,
                &each,
                "fn f(a: T, b: T) -> u32 { deep!(a, b, a.close() + b.close()) }",
            ],
        ),
        (
            "both_copies_peek",
            "E0201",
            &[LINEAR, &twice, linear, "{ deep!(t.peek()) }"],
        ),
        (
            "both_copies_pass",
            "",
            &[
                STORE,
                &twice,
                "fn f() -> u32 with { Store } { deep!(put(1)) }",
            ],
        ),
        (
            "both_copies_tick",
            "E0301",
            &[
                &twice,
                "fn f() -> u32 with { Clock[1] } { deep!(({ let _ = std::time::Instant::now(); 1u32 })) }",
            ],
        ),
    ]);
}

/// A move is written where the code of the call has it once. One that the code has twice is left as it
/// is, and the other use is an error.
#[test]
fn a_destructuring_in_a_call_that_is_too_large_is_moved() {
    let (once, both) = (
        deep("$e:expr", "let a = $e; a"),
        deep("$e:expr", "let a = $e; let b = $e; a + b"),
    );
    let call = "fn f(o: Option<T>) -> u32 { deep!(match o { Some(T { id }) => id, None => 0 }) }";
    let moved = [LINEAR, &once, call];
    let rust = emitted("emit_once_in_deep", &moved);
    assert!(rust.contains("let __rsfx_held"), "{rust}");
    assert_codes(&[
        ("emit_once_in_deep", "", &moved),
        ("emit_twice_in_deep", "E0206", &[LINEAR, &both, call]),
    ]);
}

/// A variable that a statement of a macro binds is in scope behind the call.
#[test]
fn a_statement_of_an_argument_binds_for_the_code_behind_the_call() {
    let statement = deep_statements("$s:stmt", "$s;");
    let through = format!(
        "macro_rules! bind {{ ($s:stmt) => {{ $s; }}; }}\n{}",
        deep_statements("$s:stmt", "bind!($s);")
    );
    let closure = deep_statements("$n:ident", "let $n = || 1u32;");
    let linear = "fn f(t: T) -> u32 ";
    assert_codes(&[
        (
            "open",
            "",
            &[
                LINEAR,
                &statement,
                linear,
                "{ deep!(let u = t); u.close() }",
            ],
        ),
        (
            "open_through",
            "",
            &[LINEAR, &through, linear, "{ deep!(let u = t); u.close() }"],
        ),
        (
            "open_name_of_a_function",
            "",
            &[NOW, &closure, "fn f() -> u32 with {} { deep!(now); now() }"],
        ),
        (
            "open_lost",
            "E0201",
            &[LINEAR, &statement, linear, "{ deep!(let u = t); u.peek() }"],
        ),
    ]);
}

/// The rules of a macro that the code defines have names from the arguments. The macro is called
/// behind the call that defines it.
#[test]
fn an_argument_in_the_rules_of_a_generated_macro_counts() {
    let defines = deep_statements("$n:ident, $e:expr", "macro_rules! $n { () => { $e }; }");
    let defines_deep = deep_statements(
        "$n:ident, $e:expr",
        &format!("macro_rules! $n {{ () => {{{{ $e{LONG} }}}}; }}"),
    );
    let value = deep("$e:expr", "let a = $e; a").replace("deep", "value");
    assert_codes(&[
        (
            "defined_linear",
            "",
            &[
                LINEAR,
                &defines,
                "fn f(t: T) -> u32 { deep!(g, t.close()); g!() }",
            ],
        ),
        (
            "defined_capability",
            "",
            &[
                STORE,
                &defines,
                "fn f() -> u32 with { Store } { deep!(g, put(1)); g!() }",
            ],
        ),
        // `g!` stays as well. Its `now` is the variable that is in scope where `g!` is defined.
        (
            "defined_variable",
            "",
            &[
                NOW,
                &defines_deep,
                "fn f() -> u32 with {} { let now = 1u32; deep!(g, now + 1); g!() }",
            ],
        ),
        (
            "defined_variable_in_nested_calls",
            "",
            &[
                NOW,
                &defines_deep,
                &value,
                "fn f() -> u32 with {} { let now = 1u32; deep!(g, now + 1); ",
                &"value!(".repeat(30),
                "g!()",
                &")".repeat(30),
                " }",
            ],
        ),
        (
            "defined_function",
            "E0101",
            &[
                NOW,
                &defines_deep,
                "fn f() -> u32 with {} { deep!(g, now() + 1); g!() }",
            ],
        ),
    ]);
}

/// The rules of a macro of the body see what is in scope where it is defined, also if it is called in
/// an argument.
#[test]
fn an_argument_may_call_a_macro_of_the_body() {
    let value = deep("$e:expr", "let a = $e; a");
    assert_codes(&[
        (
            "macro_of_the_body",
            "",
            &[
                LINEAR,
                &value,
                "fn f(t: T) -> u32 { macro_rules! m { () => { t.close() }; } let t = 1u32; deep!(m!()) + t }",
            ],
        ),
        (
            "macro_of_the_body_leaves",
            "",
            &[
                LINEAR,
                &value,
                "fn f(t: T, c: bool) -> u32 { 'a: loop { macro_rules! m { () => { if c { break 'a; } }; } deep!({ m!(); 1 }); } t.close() }",
            ],
        ),
        (
            "macro_of_the_body_leaves_lost",
            "E0201",
            &[
                LINEAR,
                &value,
                "fn f(t: T, c: bool) -> u32 { 'a: loop { macro_rules! m { () => { if c { break 'a; } }; } deep!({ m!(); 1 }); } t.peek() }",
            ],
        ),
    ]);
}

/// The code of a macro that is called in an argument counts like in the body.
#[test]
fn the_code_of_a_macro_in_an_argument_is_counted() {
    let value = deep("$e:expr", "let a = $e; a");
    let tick = |name: &str| {
        format!(
            "macro_rules! {name} {{ () => {{{{ let _ = std::time::Instant::now(); 1u32 }}}}; }}\n"
        )
    };
    let (tick, tock) = (tick("tick"), tick("tock"));
    let once = "fn f() -> u32 with { Clock[1] } ";
    let twice = [
        &tick,
        &tock,
        &value,
        once,
        "{ deep!({ tick!() + tock!() }) }",
    ];
    assert_codes(&[
        (
            "tick_once",
            "",
            &[&tick, &value, once, "{ deep!({ tick!() }) }"],
        ),
        ("tick_twice", "E0301", &twice),
    ]);
    let output = run("tick_twice", &twice, "check");
    assert!(output.contains("but invokes `Clock` 2 time(s)"), "{output}");
}

/// What leaves a closure or a function of the rules does not leave the call, and what leaves the
/// function drops what is held.
#[test]
fn code_that_leaves_a_call_that_is_too_large_is_seen() {
    let body = "fn f(t: T, c: bool) -> u32 { if c { t.close() } else { deep!() } }";
    let nested = format!(
        "macro_rules! stop {{ () => {{ return 1 }}; }}\n{}",
        deep("", "let g = || -> u32 { stop!() }; g()")
    );
    for (name, rules, expected) in [
        (
            "leaves_closure",
            deep("", "let g = || -> u32 { return 1; }; g()"),
            "E0201",
        ),
        (
            "leaves_function",
            deep("", "fn g() -> u32 { return 1; } g()"),
            "E0201",
        ),
        ("leaves_closure_in_a_call", nested, "E0201"),
        (
            "leaves_the_call",
            deep("", "if true { return 1; } 1"),
            "E0201",
        ),
    ] {
        assert_codes(&[(name, expected, &[LINEAR, &rules, body])]);
    }
}

/// `with |..|` and `using` are no Rust. In the code of a macro they are read as in a written body.
#[test]
fn the_syntax_of_rsfx_may_be_in_an_argument() {
    const EACH: &str = "fn each(mut go: impl FnMut(u32) -> u32) -> u32 with { Store } { go(1) }\n\
        struct Mem; impl Store for Mem { fn save(&self, n: u32) -> u32 { n } }\n";
    let fits = "macro_rules! deep { ($($t:tt)*) => { $($t)* }; }\n".to_string();
    let store = "fn f() -> u32 with { Store } ";
    for (kind, rules) in [
        ("fits", fits),
        ("expr", deep("$e:expr", "let a = $e; a")),
        ("tokens", deep("$($t:tt)*", "let a = $($t)*; a")),
    ] {
        let name = |what: &str| format!("rsfx_{what}_{kind}");
        let [closure, typed, using] = ["closure", "typed", "using"].map(name);
        assert_codes(&[
            (
                &closure,
                "",
                &[
                    STORE,
                    EACH,
                    &rules,
                    store,
                    "{ deep!(each(with |n| put(n))) }",
                ],
            ),
            (
                &typed,
                "",
                &[
                    STORE,
                    EACH,
                    &rules,
                    store,
                    "{ deep!(each(with |n: u32| put(n))) }",
                ],
            ),
            (
                &using,
                "",
                &[
                    STORE,
                    EACH,
                    &rules,
                    "fn f() -> u32 { deep!({ using Store = Mem; put(1) }) }",
                ],
            ),
        ]);
    }
    // The items beside it are known as well.
    let declares = "macro_rules! declare { ($($t:tt)*) => { fn now() -> u32 { 1 } $($t)* }; }\n";
    assert_codes(&[(
        "rsfx_using_beside_an_item",
        "",
        &[
            STORE,
            MEM,
            NOW,
            declares,
            "fn f() -> u32 { declare!(using Store = Mem;); now() + put(1) }",
        ],
    )]);
    // `with` and `using` are also names.
    const NAMES: &str = "fn with(n: u32) -> u32 { n }\nfn using(n: u32) -> u32 { n }\n";
    let value = deep("$e:expr", "let a = $e; a");
    for (name, body) in [
        ("rsfx_functions", "with(1) + using(1)"),
        (
            "rsfx_variables",
            "{ let with = 1u32; let mut using = with + 1; using = using + with; using }",
        ),
    ] {
        for (kind, body) in [
            ("written", body.to_string()),
            ("id", format!("id!({body})")),
            ("deep", format!("deep!({body})")),
        ] {
            let name = format!("{name}_{kind}");
            let f = format!("fn f() -> u32 {{ {body} }}");
            assert_codes(&[(&name, "", &[NAMES, ID, &value, &f])]);
        }
    }
}

/// What becomes of an argument is not known if the code passes it to an unknown macro in a form that
/// is no expression.
#[test]
fn an_argument_that_no_code_reads_is_reported() {
    let passes = deep("$($t:tt)*", "other::go!($($t)*); 1");
    let two = deep("$a:expr, $b:expr", "other::go!($a $b); 1");
    for (name, rules, function, codes, used) in [
        (
            "unknown_linear",
            &passes,
            "fn f(t: T) -> u32 { deep!(a => t.close()) }",
            "E0107 E0201",
            "`t`",
        ),
        (
            "unknown_capability",
            &passes,
            "fn f() -> u32 with { Store } { deep!(a => put(1)) }",
            "E0107",
            "`put`",
        ),
        (
            "unknown_two",
            &two,
            "fn f(t: T) -> u32 { deep!(t.close(), 1) }",
            "E0107 E0201",
            "`t`",
        ),
    ] {
        let parts = [LINEAR, STORE, rules, function];
        assert_codes(&[(name, codes, &parts)]);
        let output = run(name, &parts, "check");
        let message = format!("uses {used} inside `go!`, which rsfx cannot analyze");
        assert!(output.contains(&message), "{name}: {output}");
    }
}

/// Each of these was wrong as long as only the arguments of such a call were walked, one by one.
#[test]
fn the_code_of_a_call_that_is_too_large_is_walked_along_its_control_flow() {
    const TICK: &str =
        "fn tick() -> u32 with { Clock[1] } { let _ = std::time::Instant::now(); 1 }\n";
    const CONN: &str = "#[effect]\ntrait Conn { #[transition(Off -> On)] fn on(&self); \
                        #[transition(On -> Off)] fn off(&self); }\n";
    let linear = "fn f(t: T) -> u32 ";
    let (store, clock) = (
        "fn f(n: u32) -> u32 with { Store } ",
        "fn f(c: bool) -> u32 with { Clock[1] } ",
    );
    let (open, value) = (
        deep_statements("$s:stmt", "$s;"),
        deep("$e:expr", "let a = $e; a").replace("deep", "value"),
    );
    let blocks = deep(
        "if $c:ident $a:block else $b:block",
        "let x = if $c $a else $b; x",
    );
    let branches = deep(
        "$c:expr, $a:expr, $b:expr, $d:expr",
        "if $c { $a; $b; } else { $b; $d; } 1u32",
    );
    let statement = deep("$s:stmt, $e:expr", "{ $s; } let a = $e; a");
    let closure = deep(
        "|$n:ident| $b:expr, $e:expr",
        "let g = |$n: u32| $b; let a = g(1); a + $e",
    );
    let block = deep(
        "$n:ident, $e:expr",
        "let a = { let $n = 1u32; $n + 1 }; a + $e",
    );
    let (twice, both) = (
        deep("$e:expr", "$e; $e; 1u32"),
        deep("$e:expr", "let _a = $e; let _b = $e; 1u32"),
    );
    let reversed = deep("$a:expr, $b:expr", "$b; $a; 1u32");
    let pops = deep(
        "while ($($c:tt)*) $e:block",
        "let mut a = 0u32; while $($c)* { a += $e; } a",
    );
    let repeats = deep("loop $b:block", "let mut a = 0u32; a += 1; loop $b; a");
    let using = deep("$e:expr", "let x = { using Store = Mem; $e }; x");
    let awaits = deep("$e:expr", "let a = $e.await; a");
    let mixed = deep(
        "$n:ident, $e:expr",
        "let y = $e; let x = { let $n = |n: u32| n; $e }; x + y",
    );
    assert_codes(&[
        // What a call binds as a statement is another variable than that of the next call.
        (
            "flow_open_twice",
            "",
            &[
                LINEAR,
                &open,
                linear,
                "{ deep!(let u = t); deep!(let u = u.close()); u }",
            ],
        ),
        (
            "flow_open_in_a_call",
            "",
            &[
                LINEAR,
                &open,
                &value,
                linear,
                "{ value!({ deep!(let u = t); value!(u.close()) }) }",
            ],
        ),
        (
            "flow_open_twice_in_a_call",
            "",
            &[
                LINEAR,
                &open,
                &value,
                linear,
                "{ value!({ deep!(let u = t); deep!(let v = u); v.close() }) }",
            ],
        ),
        // A name that the macro binds somewhere else.
        (
            "flow_variable_of_a_block",
            "E0101",
            &[
                NOW,
                &statement,
                "fn f() -> u32 with {} { deep!(let now = || 1u32, now()) }",
            ],
        ),
        (
            "flow_function_of_the_body",
            "",
            &[
                NOW,
                &value,
                "fn f() -> u32 with {} { fn now() -> u32 { 1 } value!(now()) }",
            ],
        ),
        (
            "flow_closure_param",
            "",
            &[STORE, &closure, store, "{ deep!(|put| put + 1, put(n)) }"],
        ),
        (
            "flow_ident_in_a_block",
            "",
            &[STORE, &block, store, "{ deep!(put, put(n)) }"],
        ),
        // Arguments on different paths.
        (
            "flow_branches",
            "",
            &[
                STORE,
                &branches,
                store,
                "{ deep!(n > 1, put(1), put(2), put(3)) }",
            ],
        ),
        (
            "flow_one_branch_returns",
            "E0201",
            &[
                LINEAR,
                &branches,
                "fn f(n: u32, t: T) -> u32 { let k = deep!(n > 1, n + 1, n + 2, { return 1 }); k + t.close() }",
            ],
        ),
        (
            "flow_branches_tick",
            "",
            &[
                TICK,
                &blocks,
                clock,
                "{ deep!(if c { tick() } else { tick() }) }",
            ],
        ),
        (
            "flow_one_branch_consumes",
            "E0201",
            &[
                LINEAR,
                &blocks,
                "fn f(c: bool, t: T) -> u32 { deep!(if c { t.close() } else { 1 }) }",
            ],
        ),
        (
            "flow_pops_all",
            "",
            &[
                LINEAR,
                &pops,
                "fn f(mut v: Vec<T>) -> u32 { deep!(while (let Some(u) = v.pop()) { u.close() }) }",
            ],
        ),
        (
            "flow_break_of_the_rules",
            "",
            &[
                LINEAR,
                &repeats,
                "fn f(t: T) -> u32 { let mut k = 0u32; while k < 3 { k += deep!(loop { break; }); } k + t.close() }",
            ],
        ),
        // As often as the code runs, and in its order.
        (
            "flow_twice",
            "E0301",
            &[TICK, &twice, clock, "{ deep!(tick()) }"],
        ),
        (
            "flow_twice_bound",
            "E0301",
            &[TICK, &both, clock, "{ deep!(tick()) }"],
        ),
        (
            "flow_state_twice",
            "E0302",
            &[
                CONN,
                &twice,
                "fn f() -> u32 with { Conn(Off -> Off) } { deep!(Conn::on()); Conn::off(); 1 }",
            ],
        ),
        (
            "flow_state_in_the_order_of_the_code",
            "",
            &[
                CONN,
                &reversed,
                "fn f() -> u32 with { Conn(Off -> Off) } { deep!(Conn::off(), Conn::on()) }",
            ],
        ),
        (
            "flow_await",
            "E0203",
            &[
                LINEAR,
                "async fn wait() -> u32 { 1 }\n",
                &awaits,
                "async fn f(t: T) -> u32 with { Async } { let n = deep!(wait()); t.close() + n }",
            ],
        ),
        // The capability is missing for the code of the macro, or for one copy of the argument only.
        (
            "flow_using_of_the_rules",
            "E0107",
            &[STORE, MEM, &using, "fn f() -> u32 { deep!(put(1)) }"],
        ),
        (
            "flow_one_copy_passes",
            "E0107",
            &[STORE, &mixed, store, "{ deep!(put, put(n)) }"],
        ),
    ]);
}

/// The value of a call is where its code has it, and a macro may generate members.
#[test]
fn the_code_of_a_call_that_is_too_large_stands_in_the_place_of_the_call() {
    let (open, close) = ("(".repeat(70), ")".repeat(70));
    let place = format!("macro_rules! deep {{ ($e:expr) => {{ {open}$e{close} }}; }}\n");
    let member =
        format!("macro_rules! deep {{ ($e:expr) => {{ fn g(&self) -> u32 {{ $e{LONG} }} }}; }}\n");
    let members = "{ struct S; impl S { deep!(now()); } S.g() }";
    assert_codes(&[
        (
            "place_borrowed",
            "",
            &[
                LINEAR,
                &place,
                "fn f(t: T) -> u32 { let n = deep!(t).peek(); n + t.close() }",
            ],
        ),
        (
            "place_borrowed_lost",
            "E0201",
            &[LINEAR, &place, "fn f(t: T) -> u32 { deep!(t).peek() }"],
        ),
        (
            "member_missing",
            "E0101",
            &[NOW, &member, "fn f() -> u32 with {} ", members],
        ),
        (
            "member",
            "",
            &[NOW, &member, "fn f() -> u32 with { Clock } ", members],
        ),
    ]);
}

/// The argument `innermost` in `levels` calls of a macro whose code is too deep for the text.
fn nested(levels: usize, innermost: &str) -> String {
    let (open, close) = ("deep!(".repeat(levels), ")".repeat(levels));
    format!("{{ {open}{innermost}{close} }}")
}

/// Calls inside one another are walked up to a depth. Beyond it, the arguments pass their
/// capabilities and count as they are written, and a linear value that they name counts as used.
#[test]
fn calls_that_are_nested_too_deeply_count_as_they_are_written() {
    const TICK: &str =
        "fn tick() -> u32 with { Clock[1] } { let _ = std::time::Instant::now(); 1 }\n";
    const CONN: &str = "#[effect]\ntrait Conn { #[transition(Off -> On)] fn on(&self) -> u32; }\n";
    let value = deep("$e:expr", "let a = $e; a");
    let branch = "fn f(t: T, c: bool) -> u32 { if c { t.close() } else ";
    let last = "macro_rules! last { ($e:expr) => {{ put(1) + $e }}; }\n";
    let linear = "fn f(t: T) -> u32 ";
    let store = "fn f() -> u32 with { Store } ";
    for (name, expected, parts) in [
        (
            "nested_capability",
            "",
            [STORE, store, &nested(30, "put(1)")],
        ),
        (
            "nested_capability_missing",
            "E0101",
            [STORE, "fn f() -> u32 with {} ", &nested(30, "put(1)")],
        ),
        (
            "nested_grade",
            "",
            [
                TICK,
                "fn f() -> u32 with { Clock[1] } ",
                &nested(30, "tick()"),
            ],
        ),
        (
            "nested_state",
            "",
            [
                CONN,
                "fn f() -> u32 with { Conn(Off -> On) } ",
                &nested(30, "Conn::on()"),
            ],
        ),
        (
            "nested_linear",
            "",
            [LINEAR, linear, &nested(30, "t.close()")],
        ),
        // Known up to the depth only: the value is lost.
        (
            "nested_linear_lost",
            "E0201",
            [LINEAR, linear, &nested(2, "t.peek()")],
        ),
        (
            "nested_linear_unknown",
            "",
            [LINEAR, linear, &nested(30, "t.peek()")],
        ),
        (
            "nested_linear_not_named",
            "E0201",
            [LINEAR, linear, &nested(30, "1")],
        ),
        (
            "nested_linear_lost_inside",
            "",
            [
                &[LINEAR, TICK].concat(),
                "fn f() -> u32 with { Clock[1] } ",
                &nested(30, "{ let u = T { id: 1 }; u.peek() + tick() }"),
            ],
        ),
        // The code may leave the function, or it does not.
        (
            "nested_return",
            "",
            [
                LINEAR,
                branch,
                &format!("{} }}", nested(30, "{ if c { return 2; } 1 }")),
            ],
        ),
        (
            "nested_without_return",
            "E0201",
            [
                LINEAR,
                branch,
                &format!(
                    "{} }}",
                    nested(30, "{ let g = || -> u32 { return 2; }; g() }")
                ),
            ],
        ),
        (
            "nested_function_returns",
            "E0201",
            [
                LINEAR,
                branch,
                &format!("{} }}", nested(30, "{ fn g() -> u32 { return 2; } g() }")),
            ],
        ),
        (
            "nested_using",
            "",
            [
                &[STORE, MEM].concat(),
                "fn f() -> u32 ",
                &nested(30, "{ using Store = Mem; put(1) }"),
            ],
        ),
        (
            "nested_call_of_the_rules",
            "E0107",
            [&[STORE, last].concat(), store, &nested(30, "last!(1)")],
        ),
    ] {
        let [declared, head, body] = parts;
        let parts = [declared, &value, head, body];
        let output = run(name, &parts, "check");
        assert_eq!(codes(&output), expected, "{name}: {output}");
    }
}

/// The code of each level has that of the next one twice. The walk of a call ends at a limit, and the
/// next call in the body has one of its own.
#[test]
fn calls_that_double_their_code_are_walked_in_time() {
    let twice = deep("$e:expr", "$e; $e; 1u32");
    let body = nested(25, "put(1)");
    let parts = [STORE, &twice, "fn f() -> u32 with { Store } ", &body];
    let start = std::time::Instant::now();
    let rust = emitted("doubled_code", &parts);
    assert!(rust.contains("put(1, &*__eff_Store)"), "{rust}");
    assert!(start.elapsed().as_secs() < 60, "{:?}", start.elapsed());

    let known = nested(11, "1");
    let body = format!("{{ {known}; {known}; deep!(deep!(t.peek())) }}");
    let parts = [LINEAR, &twice, "fn f(t: T) -> u32 ", &body];
    let output = run("doubled_code_of_two_calls", &parts, "emit-rust");
    assert!(output.contains("linear value `t: T`"), "{output}");
}

/// A name in a type is no use of a capability.
#[test]
fn a_type_in_a_call_that_is_too_large_needs_no_capability() {
    let typed = deep("", "fn inner(s: &dyn Store) -> u32 { 1 } 1");
    assert_codes(&[(
        "effect_in_a_type",
        "",
        &[STORE, &typed, "fn f() -> u32 with {} { deep!() }"],
    )]);
}

/// The generated Rust of the function `f`, on one line.
fn emitted(name: &str, parts: &[&str]) -> String {
    let rust = run(name, parts, "emit-rust");
    let start = rust.rfind("fn f(").expect(&rust);
    let text = &rust[start..];
    let end = text.find("fn main").unwrap_or(text.len());
    text[..end].split_whitespace().collect::<Vec<_>>().join(" ")
}

/// The moves are written where the code is written, and only if all of them can be.
#[test]
fn a_destructuring_is_moved_where_it_is_written() {
    let held = "__rsfx_held = __rsfx_taken; let T { id } = __rsfx_held;";
    let of = "fn f(o: Option<T>) -> u32";
    for (name, rules, written, expected) in [
        (
            "emit_arm_is_a_call",
            ID,
            format!("{of} {{ match o {{ Some(T {{ id }}) => id!(id), None => 0 }} }}"),
            format!(
                "{of} {{ let __rsfx_held; match o {{ Some(__rsfx_taken @ T {{ id: _ }}) => {{ {held} id!(id) }}, None => 0 }} }}"
            ),
        ),
        (
            "emit_statement_is_a_call",
            ID,
            format!("{of} {{ id!(match o {{ Some(T {{ id }}) => id, None => 0 }}) }}"),
            format!(
                "{of} {{ let __rsfx_held; id!(match o {{ Some(__rsfx_taken @ T {{ id: _ }}) => {{ {held} id }}, None => 0 }}) }}"
            ),
        ),
        // `match` starts the statement in the code of the macro, but not where it is written.
        (
            "emit_statement_in_tokens",
            "macro_rules! id { ($($t:tt)*) => { $($t)* }; }\n",
            format!("{of} {{ id!(match o {{ Some(T {{ id }}) => id, None => 0 }}) }}"),
            format!(
                "{of} {{ let __rsfx_held; id!(match o {{ Some(__rsfx_taken @ T {{ id: _ }}) => {{ {held} id }}, None => 0 }}) }}"
            ),
        ),
        (
            "emit_behind_a_call",
            ID,
            format!(
                "{of} {{ let a = id!(1u32); match o {{ Some(T {{ id }}) => id + a, None => 0 }} }}"
            ),
            format!(
                "{of} {{ let a = id!(1u32); let __rsfx_held; match o {{ Some(__rsfx_taken @ T {{ id: _ }}) => {{ {held} id + a }}, None => 0 }} }}"
            ),
        ),
        // The value is the code of a call.
        (
            "emit_let_of_a_call",
            ID,
            "fn f(t: T) -> u32 { let T { id } = id!(t); id }".to_string(),
            "fn f(t: T) -> u32 { let T { id } = id!(t); id }".to_string(),
        ),
        // The statement before which the variable belongs is in the rules.
        (
            "emit_block_of_the_rules",
            "macro_rules! id { ($e:expr) => {{ let n = 1u32; n + $e }}; }\n",
            format!("{of} {{ id!(match o {{ Some(T {{ id }}) => id, None => 0 }}) }}"),
            format!(
                "{of} {{ let __rsfx_held; id!(match o {{ Some(__rsfx_taken @ T {{ id: _ }}) => {{ {held} id }}, None => 0 }}) }}"
            ),
        ),
        // The pattern is in the code twice.
        (
            "emit_pattern_twice",
            "macro_rules! id { ($e:expr) => { if false { $e } else { $e } }; }\n",
            format!("{of} {{ id!(match o {{ Some(T {{ id }}) => id, None => 0 }}) }}"),
            format!("{of} {{ id!(match o {{ Some(T {{ id }}) => id, None => 0 }}) }}"),
        ),
    ] {
        let parts = [LINEAR, rules, &written];
        let rust = emitted(name, &parts);
        // The numbers of the variables are the position of the pattern in the body as written.
        let body = written.find(") -> u32 ").unwrap() + ") -> u32 ".len();
        let number = written.find("T { id }").unwrap_or_default();
        let number = number.saturating_sub(body).to_string();
        let expected = expected
            .replace("__rsfx_held", &format!("__rsfx_held{number}"))
            .replace("__rsfx_taken", &format!("__rsfx_taken{number}"));
        assert_eq!(rust, expected, "{name}");
        assert_codes(&[(name, "", &parts)]);
    }
}

/// The variable that holds a moved value is declared only where the statement with the call is:
/// `rustc` cannot tell the type of one that nothing is assigned to.
#[test]
fn a_move_out_of_a_call_has_the_cfg_of_its_statement() {
    let call = "id!(match o { Some(T { id }) => id, None => 0 });";
    let body =
        format!("fn f(o: Option<T>) -> u32 {{ #[cfg(unix)] {call} #[cfg(not(unix))] {call} 1 }}");
    let parts = [LINEAR, ID, &body];
    let rust = emitted("emit_cfg_of_the_call", &parts).replace(' ', "");
    for cfg in ["#[cfg(unix)]", "#[cfg(not(unix))]"] {
        assert!(rust.contains(&format!("{cfg}let__rsfx_held")), "{rust}");
    }
    assert_codes(&[("emit_cfg_of_the_call", "", &parts)]);
}

/// `using` is written before the code of a call, and a capability behind it in each copy.
#[test]
fn a_using_of_a_generated_value_is_written() {
    let parts = [
        STORE,
        ID,
        "struct Mem; impl Store for Mem { fn save(&self, n: u32) -> u32 { n } }\n",
        "fn f() -> u32 { using Store = id!(Mem); put(1) }",
    ];
    let rust = emitted("emit_using", &parts);
    let expected = "fn f() -> u32 { let __eff_Store = &(id!(Mem)); put(1, &*__eff_Store) }";
    assert_eq!(rust, expected);
    assert_codes(&[("emit_using", "", &parts)]);
}
