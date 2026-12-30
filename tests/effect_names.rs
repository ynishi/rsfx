//! A name in a `with` or an `#[allow_effects(..)]` resolves the same way in every file.

use std::path::Path;
use std::process::Command;

/// Returns the output lines of `rsfx check` on a program of these files (the first is its entry).
fn check_output(name: &str, files: &[(&str, &str)]) -> Vec<String> {
    run_rsfx("check", name, files)
}

fn run_rsfx(command: &str, name: &str, files: &[(&str, &str)]) -> Vec<String> {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("effect_names")
        .join(name);
    std::fs::create_dir_all(&dir).unwrap();
    for (file, text) in files {
        std::fs::write(dir.join(file), text).unwrap();
    }
    let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .current_dir(&dir)
        .args(["--work-dir", "work", command, files[0].0])
        .output()
        .unwrap();
    let text = String::from_utf8([out.stdout, out.stderr].concat()).unwrap();
    text.lines().map(str::to_string).collect()
}

#[test]
fn an_alias_from_another_file_resolves_everywhere() {
    let main = r#"mod ports;
#[allow_effects(P)]
mod work {
    pub fn bare() with P { println!("bare"); }
    pub fn braced() with { P } { println!("braced"); }
}
fn main() {}
"#;
    let files = [
        ("main.rsfx", main),
        ("ports.rsfx", "pub type P = { Console };\n"),
    ];
    assert_eq!(check_output("places", &files), ["OK"]);
}

#[test]
fn a_root_alias_takes_precedence_over_a_child_alias_in_another_file() {
    let main = "mod low;\ntype P = { Console };\nfn main() {}\n";
    let low = "mod deep { pub type P = { FS }; }\npub fn f() with P { println!(\"x\"); }\n";
    let files = [("main.rsfx", main), ("low.rsfx", low)];
    assert_eq!(check_output("root-first", &files), ["OK"]);
}

#[test]
fn an_error_in_an_alias_is_reported_in_its_file() {
    let main = "mod ports;\nfn f() with P {}\nfn main() {}\n";
    let ports = "pub type P = { Clokc };\n";
    let output = check_output("wrong", &[("main.rsfx", main), ("ports.rsfx", ports)]);
    assert_eq!(output.len(), 1, "{output:#?}");
    assert!(
        output[0].contains("[E0103] ports.rsfx:1: effect alias `P` names `Clokc`"),
        "{output:#?}"
    );
}

#[test]
fn an_unreadable_module_is_the_only_diagnostic() {
    let main = "mod gone;\nfn f() with { Clokc } { println!(\"x\"); }\nfn main() {}\n";
    let output = check_output("unread", &[("main.rsfx", main)]);
    assert!(
        output.len() == 1 && output[0].contains("E0583"),
        "{output:#?}"
    );
}

/// The modifiers written before and after a name, and how the diagnostic lists them.
const MODIFIERS: [(&str, &str, &str); 4] = [
    ("mut ", "", "`mut`"),
    ("", "[1]", "`[1]`"),
    ("", "(A -> B)", "`(A -> B)`"),
    ("mut ", "[1]", "`mut`, `[1]`"),
];

/// Returns the reason an alias `Io` written with the modifiers `listed` is rejected.
fn modifier_error(listed: &str) -> String {
    format!(
        "which is an alias, and an alias takes no modifiers ({listed}): remove them here, and write them on the effects in `type Io = {{ .. }};`"
    )
}

#[test]
fn a_modifier_on_an_alias_is_rejected_everywhere() {
    for (form, declared, name) in [
        ("name", "type Io = { Console };", "Io"),
        ("path", "mod a { pub type Io = { Console }; }", "a::Io"),
    ] {
        for (at, (prefix, suffix, listed)) in MODIFIERS.into_iter().enumerate() {
            let reference = format!("{prefix}{name}{suffix}");
            for (place, item, subject) in [
                (
                    "function",
                    format!("fn f() with {{ {reference} }} {{ println!(\"x\"); }}"),
                    format!("function `f` names `{name}` in its `with`"),
                ),
                (
                    "operation",
                    format!("#[effect] trait T {{ fn m(&self) with {{ {reference} }}; }}"),
                    format!("operation `T::m` names `{name}` in its `with`"),
                ),
                (
                    "alias",
                    format!("type Mine = {{ {reference} }};"),
                    format!("effect alias `Mine` names `{name}`"),
                ),
                (
                    "module",
                    format!("#[allow_effects({reference})]\nmod c {{}}"),
                    format!("module `c` names `{name}` in `#[allow_effects(..)]`"),
                ),
            ] {
                let case = format!("marked-{form}-{place}-{at}");
                let main = format!("{declared}\n{item}\nfn main() {{}}\n");
                assert_eq!(
                    check_output(&case, &[("main.rsfx", &main)]),
                    [format!(
                        "error[E0103] main.rsfx:2: {subject}, {}",
                        modifier_error(listed)
                    )],
                    "{main}"
                );
            }
        }
    }
}

#[test]
fn unmodified_aliases_and_modifiers_inside_them_are_accepted() {
    let main = r#"#[effect]
trait Door {
    #[transition(Shut -> Open)]
    fn open(&mut self);
}
type Way = { mut Door[1](Shut -> Open) };
fn bare() with Way { Door::open(); }
fn braced() with { Way } { Door::open(); }
fn any() with { Way[*] } { Door::open(); }
fn main() {}
"#;
    assert_eq!(check_output("unmarked", &[("main.rsfx", main)]), ["OK"]);
}

#[test]
fn mut_on_an_alias_is_not_also_reported_as_a_missing_mut() {
    let main = "#[effect]\ntrait St { fn put(&mut self); }\ntype Io = { St };\nfn f() with { mut Io } { St::put(); }\nfn main() {}\n";
    assert_eq!(
        check_output("marked-mut-used", &[("main.rsfx", main)]),
        [format!(
            "error[E0103] main.rsfx:4: function `f` names `Io` in its `with`, {}",
            modifier_error("`mut`")
        )]
    );
}

#[test]
fn an_unexpandable_alias_reports_only_that() {
    let two = "mod a { pub type Io = { Console }; }\nmod b { pub type Io = { Console }; }\nfn f() with { Io[1] } {}\nfn main() {}\n";
    assert_eq!(
        check_output("marked-ambiguous", &[("main.rsfx", two)]),
        [
            "error[E0103] main.rsfx:3: function `f` names `Io` in its `with`, which is an ambiguous alias, declared in `a`, `b`: write its path, such as `a::Io`"
        ]
    );
    let cycle = "type A = { B[1] };\ntype B = { A };\nfn main() {}\n";
    let reason = "which is a cyclic alias reference: remove it from one of the aliases";
    assert_eq!(
        check_output("marked-circle", &[("main.rsfx", cycle)]),
        [
            format!("error[E0103] main.rsfx:1: effect alias `A` names `B`, {reason}"),
            format!("error[E0103] main.rsfx:2: effect alias `B` names `A`, {reason}"),
        ]
    );
}

#[test]
fn a_modified_alias_causes_no_follow_up_diagnostics() {
    // Without the modifier, `println!` would require `Console`.
    let missing_effect =
        "type Io = { Clock };\nfn f() with { Io[1] } { println!(\"x\"); }\nfn main() {}\n";
    assert_eq!(
        check_output("marked-lacking", &[("main.rsfx", missing_effect)]),
        [format!(
            "error[E0103] main.rsfx:2: function `f` names `Io` in its `with`, {}",
            modifier_error("`[1]`")
        )]
    );
    // Without the modifier, the `with` of the handler would differ from that of its operation.
    let handler = "struct X;\ntype Io = { Console };\n#[effect] trait Log { fn put(&self) with { Io[1] }; }\nimpl Log for X { fn put(&self) with { Clock } {} }\nfn main() {}\n";
    assert_eq!(
        check_output("marked-handler", &[("main.rsfx", handler)]),
        [format!(
            "error[E0103] main.rsfx:3: operation `Log::put` names `Io` in its `with`, {}",
            modifier_error("`[1]`")
        )]
    );
}

#[test]
fn effects_of_a_modified_alias_are_checked_against_allow_effects() {
    let main = "type Io = { Clock };\n#[allow_effects(Console)]\nmod m {\n    fn f() with { mut Io } {}\n}\nfn main() {}\n";
    assert_eq!(
        check_output("marked-over-ceiling", &[("main.rsfx", main)]),
        [
            "error[E0401] main.rsfx:4: function `f` in module `m` declares effect `Clock` which is forbidden by `#[allow_effects(...)]`".to_string(),
            format!(
                "error[E0103] main.rsfx:4: function `f` names `Io` in its `with`, {}",
                modifier_error("`mut`")
            ),
        ]
    );
}

#[test]
fn a_mismatched_handler_with_shows_modifiers_as_written() {
    let main = "#[effect] trait Tx { fn close(&mut self); }\n#[effect] trait Gate { fn pass(&self) with { mut Tx[1](Open -> Closed) }; }\nstruct Real;\nimpl Gate for Real { fn pass(&self) with { Tx } {} }\nfn main() {}\n";
    let mut output = check_output("handler-marks", &[("main.rsfx", main)]);
    output.retain(|line| line.contains("[E0109]"));
    assert_eq!(
        output,
        [
            "error[E0109] main.rsfx:4: method `pass` has `with { Tx }`, but `Gate` declares it with `{ mut Tx[1](Open -> Closed) }`"
        ]
    );
}

#[test]
fn allow_effects_with_a_modified_alias_keeps_the_parent_ceiling() {
    let main = "type Io = { Console };\n#[allow_effects()]\nmod outer {\n    #[allow_effects(Io[1])]\n    mod inner {\n        pub fn f() with { Console } { println!(\"x\"); }\n    }\n}\nfn main() {}\n";
    let output = check_output("marked-ceiling", &[("main.rsfx", main)]);
    assert_eq!(output.len(), 2, "{output:#?}");
    assert!(
        output[0].starts_with("error[E0103] main.rsfx:4: module `inner` names `Io` "),
        "{output:#?}"
    );
    assert!(
        output[1].starts_with("error[E0401] main.rsfx:6: "),
        "{output:#?}"
    );
}

#[test]
fn a_modified_alias_inside_an_alias_is_reported_once_there() {
    let main = "type Io = { Console };\ntype Mine = { Io[1] };\nfn bare() with Mine { println!(\"x\"); }\nfn braced() with { Mine } { println!(\"x\"); }\nfn main() {}\n";
    assert_eq!(
        check_output("marked-inside", &[("main.rsfx", main)]),
        [format!(
            "error[E0103] main.rsfx:2: effect alias `Mine` names `Io`, {}",
            modifier_error("`[1]`")
        )]
    );
}

/// `rsfx test` omits test code that has nothing to test, together with the errors in it.
#[test]
fn rsfx_test_reports_names_declared_only_in_omitted_test_code() {
    let rest = "#[property]\nfn p(n: u64) -> bool { n == n }\nfn main() {}\n";
    for (name, main) in [
        (
            "test-unread",
            "#[cfg(test)]\nmod gone;\nfn f() with { Clokc } { println!(\"x\"); }\n",
        ),
        (
            "test-alias",
            "#[cfg(test)]\nmod t { pub type P = { Clokc }; }\nfn f() with P { println!(\"x\"); }\n",
        ),
    ] {
        let output = run_rsfx("test", name, &[("main.rsfx", &format!("{main}{rest}"))]);
        assert!(
            output.len() == 1 && output[0].contains("[E0103] main.rsfx:3: function `f` names "),
            "{name}: {output:#?}"
        );
    }
}

/// Returns the `E0114` diagnostic for a second declaration in a module with another path.
fn duplicate_effect(at: &str, name: &str, module: &str, first: &str) -> String {
    format!(
        "error[E0114] {at}: effect `{name}` is also declared in {module} ({first}): rsfx identifies an effect by its name alone, so rename one of them"
    )
}

/// Returns the `E0114` diagnostic for `Fs` and `FS`.
fn duplicate_builtin_effect(
    at: &str,
    name: &str,
    first_name: &str,
    module: &str,
    first: &str,
) -> String {
    format!(
        "error[E0114] {at}: effect `{name}` names the same built-in effect as `{first_name}`, which is declared in {module} ({first}): keep one of them"
    )
}

#[test]
fn a_duplicate_effect_name_is_an_error_in_either_order() {
    let a =
        "mod a { #[effect] pub trait Tx { #[transition(Open -> Closed)] fn commit(&self); } }\n";
    let b = "mod b { #[effect] pub trait Tx { fn commit(&self); } }\n";
    let rest = "mod c {\n    use crate::a::Tx;\n    pub fn end() with { Tx(Open -> Closed) } { Tx::commit(); }\n}\nfn main() {}\n";
    for (name, main, module) in [
        ("twice-behind", format!("{a}{b}{rest}"), "`a`"),
        ("twice-in-front", format!("{b}{a}{rest}"), "`b`"),
    ] {
        assert_eq!(
            check_output(name, &[("main.rsfx", &main)]),
            [duplicate_effect("main.rsfx:2", "Tx", module, "main.rsfx:1")],
            "{name}"
        );
    }
}

#[test]
fn duplicate_effects_cause_no_follow_up_diagnostics() {
    let store = |mod_name: &str, receiver: &str| {
        format!("mod {mod_name} {{ #[effect] pub trait Store {{ fn put({receiver}); }} }}\n")
    };
    let changed = format!(
        "{}{}mod c {{\n    use crate::a::Store;\n    pub fn save() with {{ Store }} {{ Store::put(); }}\n}}\nfn main() {{}}\n",
        store("a", "&mut self"),
        store("b", "&self"),
    );
    let passed_on = format!(
        "{}{}mod low {{ use crate::b::Store; pub fn save() with {{ Store }} {{ Store::put(); }} }}\nmod high {{ use crate::a::Store; pub fn run() with {{ Store }} {{ crate::low::save(); }} }}\nfn main() {{}}\n",
        store("a", "&self"),
        store("b", "&self"),
    );
    for (name, main) in [("twice-mut", changed), ("twice-handed-on", passed_on)] {
        assert_eq!(
            check_output(name, &[("main.rsfx", &main)]),
            [duplicate_effect(
                "main.rsfx:2",
                "Store",
                "`a`",
                "main.rsfx:1"
            )],
            "{name}"
        );
    }
}

#[test]
fn every_later_effect_declaration_is_reported_with_the_first() {
    let tx = "#[effect] pub trait Tx { fn go(&self); }";

    let main = "mod a { #[effect] pub trait App { fn put(&self); } }\nmod b { #[effect] pub struct App<'a> { pub held: &'a u64 } }\nfn main() {}\n";
    assert_eq!(
        check_output("twice-struct", &[("main.rsfx", main)]),
        [duplicate_effect("main.rsfx:2", "App", "`a`", "main.rsfx:1")]
    );

    let main = "mod a { #[effect] pub trait Fs { fn read(&self); } }\nmod b { #[effect] pub trait FS { fn read(&self); } }\nfn main() {}\n";
    assert_eq!(
        check_output("twice-fs", &[("main.rsfx", main)]),
        [duplicate_builtin_effect(
            "main.rsfx:2",
            "FS",
            "Fs",
            "`a`",
            "main.rsfx:1"
        )]
    );

    let main = format!("mod a {{ {tx} }}\nmod b {{ {tx} }}\nmod c {{ {tx} }}\nfn main() {{}}\n");
    assert_eq!(
        check_output("twice-three", &[("main.rsfx", &main)]),
        [
            duplicate_effect("main.rsfx:2", "Tx", "`a`", "main.rsfx:1"),
            duplicate_effect("main.rsfx:3", "Tx", "`a`", "main.rsfx:1"),
        ]
    );

    let files = [
        ("main.rsfx", "mod a;\nmod b;\nfn main() {}\n"),
        ("a.rsfx", tx),
        ("b.rsfx", tx),
    ];
    assert_eq!(
        check_output("twice-files", &files),
        [duplicate_effect("b.rsfx:1", "Tx", "`a`", "a.rsfx:1")]
    );

    let main = format!("{tx}\nmod a {{ {tx} }}\nfn main() {{}}\n");
    assert_eq!(
        check_output("twice-root", &[("main.rsfx", &main)]),
        [duplicate_effect(
            "main.rsfx:2",
            "Tx",
            "the root of the program",
            "main.rsfx:1"
        )]
    );
}

#[test]
fn declaring_both_names_of_a_built_in_effect_is_an_error() {
    for (name, first, later) in [("both-fs-first", "Fs", "FS"), ("both-fs-last", "FS", "Fs")] {
        let main = format!(
            "#[effect] trait {first} {{ fn read(&self); }}\n#[effect] trait {later} {{ fn read(&self); }}\nfn main() {{}}\n"
        );
        assert_eq!(
            check_output(name, &[("main.rsfx", &main)]),
            [duplicate_builtin_effect(
                "main.rsfx:2",
                later,
                first,
                "the root of the program",
                "main.rsfx:1"
            )],
            "{name}"
        );
    }
}

const PORTS: &str =
    "#[effect]\npub trait Log { fn put(&self); }\n#[effect]\npub trait Tick { fn tick(&self); }\n";

/// Checks a program in which a `#[cfg(..)]` selects one of two `mod imp`, on lines 2 and 4.
fn check_cfg_modules(name: &str, unix: &str, other: &str, rest: &str) -> Vec<String> {
    let main = format!(
        "#[cfg(unix)]\nmod imp {{ {unix} }}\n#[cfg(not(unix))]\nmod imp {{ {other} }}\n{rest}fn main() {{}}\n"
    );
    check_output(name, &[("main.rsfx", &main)])
}

/// Returns the `E0114` diagnostic for the effect in the second `mod imp` of [`check_cfg_modules`].
fn conflicting_declarations(name: &str) -> String {
    format!(
        "error[E0114] main.rsfx:4: effect `{name}` has conflicting declarations in `imp` (main.rsfx:2): keep one of them, or make them identical where a `#[cfg(..)]` selects one"
    )
}

#[test]
fn identical_cfg_selected_effect_declarations_are_one_effect() {
    let check_cfg_modules =
        |name: &str, unix: &str, other: &str| check_cfg_modules(name, unix, other, PORTS);

    let tx = |transition: &str, value: u64| {
        format!("#[effect] pub trait Tx {{ {transition}fn go(&self) -> u64 {{ {value} }} }}")
    };
    assert_eq!(
        check_cfg_modules("cfg-body", &tx("", 1), &tx("", 2)),
        ["OK"]
    );
    let step = "#[transition(Open -> Closed)] ";
    assert_eq!(
        check_cfg_modules("cfg-transition", &tx("", 1), &tx(step, 1)),
        [conflicting_declarations("Tx")]
    );

    let app = "#[effect] pub struct App<'a> { pub log: &'a dyn crate::Log }";
    let more = "#[effect] pub struct App<'a> { pub log: &'a dyn crate::Log, pub tick: &'a dyn crate::Tick }";
    assert_eq!(check_cfg_modules("cfg-struct", app, app), ["OK"]);
    assert_eq!(
        check_cfg_modules("cfg-field", app, more),
        [conflicting_declarations("App")]
    );
}

/// Each pair differs in exactly one respect.
#[test]
fn any_difference_between_cfg_effect_declarations_is_an_error() {
    let tx = |supers: &str, op: &str| format!("#[effect] pub trait Tx{supers} {{ {op} }}");
    let app = |bound: &str| format!("#[effect] pub struct App<T: {bound}> {{ pub port: T }}");
    let go = "fn go(&self);";
    for (what, effect, one, other) in [
        ("mut", "Tx", tx("", go), tx("", "fn go(&mut self);")),
        (
            "returns",
            "Tx",
            tx("", "fn go(&self) -> u64;"),
            tx("", "fn go(&self) -> u32;"),
        ),
        (
            "given",
            "Tx",
            tx("", "fn go(&self) with { Log };"),
            tx("", "fn go(&self) with { Tick };"),
        ),
        (
            "unresolved",
            "Tx",
            tx("", go),
            tx("", "fn go(&self) with { Clokc };"),
        ),
        ("supers", "Tx", tx("", go), tx(": crate::Log", go)),
        ("generics", "App", app("crate::Log"), app("crate::Tick")),
    ] {
        assert_eq!(
            check_cfg_modules(&format!("differ-{what}"), &one, &other, PORTS),
            [conflicting_declarations(effect)],
            "{what}"
        );
    }
}

#[test]
fn same_named_return_types_from_two_modules_conflict() {
    let types = "#[seal_fields(T::secret)]\nmod a { pub struct T { pub secret: u64 } }\nmod b { pub struct T { pub secret: u64 } }\nmod c {\n    use crate::imp::Src;\n    pub fn read() -> u64 with { Src } { Src::get().secret }\n}\n";
    let src = |return_type: &str| {
        format!("#[effect] pub trait Src {{ fn get(&self) -> {return_type}; }}")
    };
    for (name, one, other) in [
        ("home-sealed-first", "crate::a::T", "crate::b::T"),
        ("home-sealed-last", "crate::b::T", "crate::a::T"),
        ("home-within", "Option<crate::a::T>", "Option<crate::b::T>"),
    ] {
        assert_eq!(
            check_cfg_modules(name, &src(one), &src(other), types),
            [conflicting_declarations("Src")],
            "{name}"
        );
    }
    // Two ways to write one type.
    let short = format!("use std::io; {}", src("io::Result<()>"));
    assert_eq!(
        check_cfg_modules("home-std", &short, &src("std::io::Result<()>"), ""),
        ["OK"]
    );
}

#[test]
fn effect_struct_lifetime_names_do_not_matter() {
    let app = |generics: &str, log: &str, tick: &str| {
        format!(
            "#[effect] pub struct App<{generics}> {{ pub log: &{log} dyn crate::Log, pub tick: &{tick} dyn crate::Tick }}"
        )
    };
    let first = app("'a, 'b", "'a", "'b");
    assert_eq!(
        check_cfg_modules("lifetime-names", &first, &app("'x, 'a", "'x", "'a"), PORTS),
        ["OK"]
    );
    assert_eq!(
        check_cfg_modules("lifetime-order", &first, &app("'a, 'b", "'b", "'a"), PORTS),
        [conflicting_declarations("App")]
    );
}

#[test]
fn a_duplicate_effect_with_a_body_stops_before_rustc_and_verus() {
    let main = "mod a { #[effect] pub trait Tx { fn go(&self) -> u64 { 1 } } }\nmod b { #[effect] pub trait Tx { fn go(&self) -> u64 { 1 } } }\nfn same(n: u64) -> u64 ensures result == n { n }\nfn main() { let _n: u64 = \"no number\"; }\n";
    let error = duplicate_effect("main.rsfx:2", "Tx", "`a`", "main.rsfx:1");
    assert_eq!(
        check_output("twice-body", &[("main.rsfx", main)]),
        [error.as_str()]
    );
    let output = run_rsfx("verify", "twice-proved", &[("main.rsfx", main)]);
    assert_eq!(output.first(), Some(&error), "{output:#?}");
    assert!(
        !output.iter().any(|line| line.starts_with("VERIFIED")),
        "{output:#?}"
    );
}

#[test]
fn an_effect_may_share_its_name_with_an_alias_or_a_plain_trait() {
    let main = "mod a { #[effect] pub trait Store { fn put(&self); } }\nmod b { pub type Store = { Console }; }\nmod c { pub trait Store {} }\nfn main() {}\n";
    assert_eq!(check_output("not-twice", &[("main.rsfx", main)]), ["OK"]);
}

/// Returns the error lines of the output.
fn errors(output: &[String]) -> Vec<&str> {
    let lines = output.iter().map(String::as_str);
    lines.filter(|line| line.starts_with("error[")).collect()
}

#[test]
fn a_user_clock_effect_coexists_with_std_clock() {
    let main = "#[effect]\ntrait Clock { fn now(&self) -> u64; }\nstruct Fixed;\nimpl Clock for Fixed { fn now(&self) -> u64 { 7 } }\nfn stamp() -> u64 with { Clock } { Clock::now() }\nfn main() with { Console, std::Clock } {\n    using Clock = Fixed;\n    let _ = std::time::SystemTime::now();\n    println!(\"stamp {}\", stamp());\n}\n";
    let output = run_rsfx("run", "own-clock", &[("main.rsfx", main)]);
    assert!(output.iter().any(|line| line == "stamp 7"), "{output:#?}");
}

#[test]
fn a_user_effect_is_provided_under_the_other_built_in_name() {
    let main = "#[effect]\ntrait Fs { fn read(&self) -> u8; }\nstruct Mem;\nimpl Fs for Mem { fn read(&self) -> u8 { 1 } }\nfn load() -> u8 with { FS } { Fs::read() }\nfn main() with { Console } {\n    using FS = Mem;\n    println!(\"load {}\", load());\n}\n";
    let output = run_rsfx("run", "own-fs", &[("main.rsfx", main)]);
    assert!(output.iter().any(|line| line == "load 1"), "{output:#?}");
}

#[test]
fn using_resolves_like_with_when_cfg_removes_the_declaration() {
    let main = "#[cfg(unix)]\nmod ports { #[effect] pub trait Fs { fn read(&self) -> u8; } }\nstruct M;\n#[cfg(unix)]\nimpl ports::Fs for M { fn read(&self) -> u8 { 1 } }\nfn load() -> u8 with { FS } { 1 }\nfn main() with { Console } {\n    using FS = M;\n    println!(\"{}\", load());\n}\n";
    let output = check_output("cfg-using", &[("main.rsfx", main)]);
    assert!(
        !output.iter().any(|line| line.contains("[E0101]")),
        "{output:#?}"
    );
    // The configuration without the declaration was checked, and the diagnostic gives the name as
    // written.
    let missing = "warning[E0106] main.rsfx:8: `using FS` names no `#[effect]` trait or struct";
    assert!(
        output.iter().any(|line| line.starts_with(missing)),
        "{output:#?}"
    );
}

#[test]
fn a_cfg_declared_effect_name_shadows_in_every_configuration() {
    let clock = "#[cfg(unix)]\nmod ports { #[effect] pub trait Clock { fn now(&self) -> u64; } }\n";
    let main = format!(
        "{clock}fn stamp() -> std::time::SystemTime with {{}} {{ std::time::SystemTime::now() }}\nfn main() {{}}\n"
    );
    let output = check_output("cfg-clock", &[("main.rsfx", &main)]);
    assert_eq!(
        errors(&output),
        [
            "error[E0101] main.rsfx:3: function `stamp` calls function `std::time::SystemTime::now` requiring effect `std::Clock`, which is not declared in `with { ... }`; `Clock` is an `#[effect]` of the program, not this effect"
        ],
        "{output:#?}"
    );

    let main = format!(
        "{clock}fn stamp() -> std::time::SystemTime with {{ std::Clock }} {{ std::time::SystemTime::now() }}\n#[cfg(not(unix))]\nfn bad() with {{}} {{ let _ = std::fs::read(\"x\"); }}\nfn main() {{}}\n"
    );
    let output = check_output("cfg-std-clock", &[("main.rsfx", &main)]);
    let errors = errors(&output);
    assert!(
        errors.len() == 1 && errors[0].contains("error[E0101]") && errors[0].contains("`bad`"),
        "{output:#?}"
    );
}
