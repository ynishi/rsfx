//! A name in a `with` or an `#[allow_effects(..)]` means the same whatever file it is written in.

use std::path::Path;
use std::process::Command;

/// What `rsfx check` says of a program of these files (the first is its entry).
fn checked(name: &str, files: &[(&str, &str)]) -> Vec<String> {
    said_by("check", name, files)
}

fn said_by(command: &str, name: &str, files: &[(&str, &str)]) -> Vec<String> {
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
fn an_alias_of_another_file_is_found_in_every_place() {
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
    assert_eq!(checked("places", &files), ["OK"]);
}

#[test]
fn the_alias_of_the_root_comes_before_one_of_a_child_in_another_file() {
    let main = "mod low;\ntype P = { Console };\nfn main() {}\n";
    let low = "mod deep { pub type P = { FS }; }\npub fn f() with P { println!(\"x\"); }\n";
    let files = [("main.rsfx", main), ("low.rsfx", low)];
    assert_eq!(checked("root-first", &files), ["OK"]);
}

#[test]
fn what_is_wrong_in_an_alias_of_another_file_is_said_in_that_file() {
    let main = "mod ports;\nfn f() with P {}\nfn main() {}\n";
    let ports = "pub type P = { Clokc };\n";
    let said = checked("wrong", &[("main.rsfx", main), ("ports.rsfx", ports)]);
    assert_eq!(said.len(), 1, "{said:#?}");
    assert!(
        said[0].contains("[E0103] ports.rsfx:1: effect alias `P` names `Clokc`"),
        "{said:#?}"
    );
}

#[test]
fn a_module_that_cannot_be_read_is_all_that_is_said() {
    let main = "mod gone;\nfn f() with { Clokc } { println!(\"x\"); }\nfn main() {}\n";
    let said = checked("unread", &[("main.rsfx", main)]);
    assert!(said.len() == 1 && said[0].contains("E0583"), "{said:#?}");
}

/// What is written in front of a name and behind it, and how the marks are listed.
const MARKS: [(&str, &str, &str); 4] = [
    ("mut ", "", "`mut`"),
    ("", "[1]", "`[1]`"),
    ("", "(A -> B)", "`(A -> B)`"),
    ("mut ", "[1]", "`mut`, `[1]`"),
];

/// Why an alias of the name `Io` that is written with the marks `listed` is refused.
fn marked(listed: &str) -> String {
    format!(
        "which is an alias, and an alias takes no mark ({listed}): leave it out here, and write it at the effects in `type Io = {{ .. }};`"
    )
}

#[test]
fn an_alias_takes_no_mark_wherever_it_is_written() {
    for (form, declared, name) in [
        ("name", "type Io = { Console };", "Io"),
        ("path", "mod a { pub type Io = { Console }; }", "a::Io"),
    ] {
        for (at, (front, behind, listed)) in MARKS.into_iter().enumerate() {
            let written = format!("{front}{name}{behind}");
            for (place, user, head) in [
                (
                    "function",
                    format!("fn f() with {{ {written} }} {{ println!(\"x\"); }}"),
                    format!("function `f` names `{name}` in its `with`"),
                ),
                (
                    "operation",
                    format!("#[effect] trait T {{ fn m(&self) with {{ {written} }}; }}"),
                    format!("operation `T::m` names `{name}` in its `with`"),
                ),
                (
                    "alias",
                    format!("type Mine = {{ {written} }};"),
                    format!("effect alias `Mine` names `{name}`"),
                ),
                (
                    "module",
                    format!("#[allow_effects({written})]\nmod c {{}}"),
                    format!("module `c` names `{name}` in `#[allow_effects(..)]`"),
                ),
            ] {
                let case = format!("marked-{form}-{place}-{at}");
                let main = format!("{declared}\n{user}\nfn main() {{}}\n");
                assert_eq!(
                    checked(&case, &[("main.rsfx", &main)]),
                    [format!(
                        "error[E0103] main.rsfx:2: {head}, {}",
                        marked(listed)
                    )],
                    "{main}"
                );
            }
        }
    }
}

#[test]
fn an_alias_without_a_mark_and_the_marks_in_one_stay_as_they_are() {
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
    assert_eq!(checked("unmarked", &[("main.rsfx", main)]), ["OK"]);
}

#[test]
fn a_mut_on_an_alias_is_not_said_again_as_a_change_without_it() {
    let main = "#[effect]\ntrait St { fn put(&mut self); }\ntype Io = { St };\nfn f() with { mut Io } { St::put(); }\nfn main() {}\n";
    assert_eq!(
        checked("marked-mut-used", &[("main.rsfx", main)]),
        [format!(
            "error[E0103] main.rsfx:4: function `f` names `Io` in its `with`, {}",
            marked("`mut`")
        )]
    );
}

#[test]
fn an_alias_that_cannot_be_opened_says_that_alone() {
    let two = "mod a { pub type Io = { Console }; }\nmod b { pub type Io = { Console }; }\nfn f() with { Io[1] } {}\nfn main() {}\n";
    assert_eq!(
        checked("marked-ambiguous", &[("main.rsfx", two)]),
        [
            "error[E0103] main.rsfx:3: function `f` names `Io` in its `with`, which is an alias of `a`, `b`: write its path, such as `a::Io`"
        ]
    );
    let circle = "type A = { B[1] };\ntype B = { A };\nfn main() {}\n";
    let back =
        "which is an alias that leads back to the one it stands in: take it out of one of them";
    assert_eq!(
        checked("marked-circle", &[("main.rsfx", circle)]),
        [
            format!("error[E0103] main.rsfx:1: effect alias `A` names `B`, {back}"),
            format!("error[E0103] main.rsfx:2: effect alias `B` names `A`, {back}"),
        ]
    );
}

#[test]
fn what_follows_from_a_marked_alias_is_not_said_on_top() {
    // Without the mark, the `println!` would want `Console`.
    let lacking =
        "type Io = { Clock };\nfn f() with { Io[1] } { println!(\"x\"); }\nfn main() {}\n";
    assert_eq!(
        checked("marked-lacking", &[("main.rsfx", lacking)]),
        [format!(
            "error[E0103] main.rsfx:2: function `f` names `Io` in its `with`, {}",
            marked("`[1]`")
        )]
    );
    // Without the mark, the handler would have another `with` than its operation.
    let handler = "struct X;\ntype Io = { Console };\n#[effect] trait Log { fn put(&self) with { Io[1] }; }\nimpl Log for X { fn put(&self) with { Clock } {} }\nfn main() {}\n";
    assert_eq!(
        checked("marked-handler", &[("main.rsfx", handler)]),
        [format!(
            "error[E0103] main.rsfx:3: operation `Log::put` names `Io` in its `with`, {}",
            marked("`[1]`")
        )]
    );
}

#[test]
fn the_effects_in_a_marked_alias_are_held_to_the_ceiling() {
    let main = "type Io = { Clock };\n#[allow_effects(Console)]\nmod m {\n    fn f() with { mut Io } {}\n}\nfn main() {}\n";
    assert_eq!(
        checked("marked-over-ceiling", &[("main.rsfx", main)]),
        [
            "error[E0401] main.rsfx:4: function `f` in module `m` declares effect `Clock` which is forbidden by `#[allow_effects(...)]`".to_string(),
            format!(
                "error[E0103] main.rsfx:4: function `f` names `Io` in its `with`, {}",
                marked("`mut`")
            ),
        ]
    );
}

#[test]
fn a_handler_with_another_with_is_told_the_marks_as_they_are_written() {
    let main = "#[effect] trait Tx { fn close(&mut self); }\n#[effect] trait Gate { fn pass(&self) with { mut Tx[1](Open -> Closed) }; }\nstruct Real;\nimpl Gate for Real { fn pass(&self) with { Tx } {} }\nfn main() {}\n";
    let mut said = checked("handler-marks", &[("main.rsfx", main)]);
    said.retain(|line| line.contains("[E0109]"));
    assert_eq!(
        said,
        [
            "error[E0109] main.rsfx:4: method `pass` has `with { Tx }`, but `Gate` declares it with `{ mut Tx[1](Open -> Closed) }`"
        ]
    );
}

#[test]
fn a_ceiling_with_a_marked_alias_leaves_that_of_the_parent() {
    let main = "type Io = { Console };\n#[allow_effects()]\nmod outer {\n    #[allow_effects(Io[1])]\n    mod inner {\n        pub fn f() with { Console } { println!(\"x\"); }\n    }\n}\nfn main() {}\n";
    let said = checked("marked-ceiling", &[("main.rsfx", main)]);
    assert_eq!(said.len(), 2, "{said:#?}");
    assert!(
        said[0].starts_with("error[E0103] main.rsfx:4: module `inner` names `Io` "),
        "{said:#?}"
    );
    assert!(
        said[1].starts_with("error[E0401] main.rsfx:6: "),
        "{said:#?}"
    );
}

#[test]
fn an_alias_with_a_marked_alias_in_it_is_said_once_at_the_alias() {
    let main = "type Io = { Console };\ntype Mine = { Io[1] };\nfn bare() with Mine { println!(\"x\"); }\nfn braced() with { Mine } { println!(\"x\"); }\nfn main() {}\n";
    assert_eq!(
        checked("marked-inside", &[("main.rsfx", main)]),
        [format!(
            "error[E0103] main.rsfx:2: effect alias `Mine` names `Io`, {}",
            marked("`[1]`")
        )]
    );
}

/// `rsfx test` leaves out test code that holds nothing to try, and what is wrong in it with it.
#[test]
fn a_name_that_only_left_out_test_code_has_is_said_by_rsfx_test() {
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
        let said = said_by("test", name, &[("main.rsfx", &format!("{main}{rest}"))]);
        assert!(
            said.len() == 1 && said[0].contains("[E0103] main.rsfx:3: function `f` names "),
            "{name}: {said:#?}"
        );
    }
}

/// What `E0114` says of a second declaration in a module of another path.
fn too(at: &str, name: &str, module: &str, first: &str) -> String {
    format!(
        "error[E0114] {at}: effect `{name}` is declared in {module}, too ({first}): rsfx knows an effect by its name alone, so give one of them another"
    )
}

/// What `E0114` says of `Fs` and `FS`.
fn built_in(at: &str, name: &str, first_name: &str, module: &str, first: &str) -> String {
    format!(
        "error[E0114] {at}: effect `{name}` has the name of the same built-in effect as `{first_name}`, which is declared in {module} ({first}): keep one of them"
    )
}

#[test]
fn a_second_effect_of_a_name_is_an_error_in_either_order() {
    let a =
        "mod a { #[effect] pub trait Tx { #[transition(Open -> Closed)] fn commit(&self); } }\n";
    let b = "mod b { #[effect] pub trait Tx { fn commit(&self); } }\n";
    let rest = "mod c {\n    use crate::a::Tx;\n    pub fn end() with { Tx(Open -> Closed) } { Tx::commit(); }\n}\nfn main() {}\n";
    for (name, main, module) in [
        ("twice-behind", format!("{a}{b}{rest}"), "`a`"),
        ("twice-in-front", format!("{b}{a}{rest}"), "`b`"),
    ] {
        assert_eq!(
            checked(name, &[("main.rsfx", &main)]),
            [too("main.rsfx:2", "Tx", module, "main.rsfx:1")],
            "{name}"
        );
    }
}

#[test]
fn what_two_effects_of_a_name_would_mix_up_is_not_said() {
    let store = |mod_name: &str, receiver: &str| {
        format!("mod {mod_name} {{ #[effect] pub trait Store {{ fn put({receiver}); }} }}\n")
    };
    let changed = format!(
        "{}{}mod c {{\n    use crate::a::Store;\n    pub fn save() with {{ Store }} {{ Store::put(); }}\n}}\nfn main() {{}}\n",
        store("a", "&mut self"),
        store("b", "&self"),
    );
    let handed_on = format!(
        "{}{}mod low {{ use crate::b::Store; pub fn save() with {{ Store }} {{ Store::put(); }} }}\nmod high {{ use crate::a::Store; pub fn run() with {{ Store }} {{ crate::low::save(); }} }}\nfn main() {{}}\n",
        store("a", "&self"),
        store("b", "&self"),
    );
    for (name, main) in [("twice-mut", changed), ("twice-handed-on", handed_on)] {
        assert_eq!(
            checked(name, &[("main.rsfx", &main)]),
            [too("main.rsfx:2", "Store", "`a`", "main.rsfx:1")],
            "{name}"
        );
    }
}

#[test]
fn every_later_declaration_of_an_effect_is_said_with_the_first() {
    let tx = "#[effect] pub trait Tx { fn go(&self); }";

    let main = "mod a { #[effect] pub trait App { fn put(&self); } }\nmod b { #[effect] pub struct App<'a> { pub held: &'a u64 } }\nfn main() {}\n";
    assert_eq!(
        checked("twice-struct", &[("main.rsfx", main)]),
        [too("main.rsfx:2", "App", "`a`", "main.rsfx:1")]
    );

    let main = "mod a { #[effect] pub trait Fs { fn read(&self); } }\nmod b { #[effect] pub trait FS { fn read(&self); } }\nfn main() {}\n";
    assert_eq!(
        checked("twice-fs", &[("main.rsfx", main)]),
        [built_in("main.rsfx:2", "FS", "Fs", "`a`", "main.rsfx:1")]
    );

    let main = format!("mod a {{ {tx} }}\nmod b {{ {tx} }}\nmod c {{ {tx} }}\nfn main() {{}}\n");
    assert_eq!(
        checked("twice-three", &[("main.rsfx", &main)]),
        [
            too("main.rsfx:2", "Tx", "`a`", "main.rsfx:1"),
            too("main.rsfx:3", "Tx", "`a`", "main.rsfx:1"),
        ]
    );

    let files = [
        ("main.rsfx", "mod a;\nmod b;\nfn main() {}\n"),
        ("a.rsfx", tx),
        ("b.rsfx", tx),
    ];
    assert_eq!(
        checked("twice-files", &files),
        [too("b.rsfx:1", "Tx", "`a`", "a.rsfx:1")]
    );

    let main = format!("{tx}\nmod a {{ {tx} }}\nfn main() {{}}\n");
    assert_eq!(
        checked("twice-root", &[("main.rsfx", &main)]),
        [too(
            "main.rsfx:2",
            "Tx",
            "the root of the program",
            "main.rsfx:1"
        )]
    );
}

#[test]
fn a_built_in_effect_declared_with_both_its_names_is_an_error() {
    for (name, first, later) in [("both-fs-first", "Fs", "FS"), ("both-fs-last", "FS", "Fs")] {
        let main = format!(
            "#[effect] trait {first} {{ fn read(&self); }}\n#[effect] trait {later} {{ fn read(&self); }}\nfn main() {{}}\n"
        );
        assert_eq!(
            checked(name, &[("main.rsfx", &main)]),
            [built_in(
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

/// What is said of a program where a `#[cfg(..)]` chooses one of two `mod imp`, on the lines 2
/// and 4.
fn split(name: &str, unix: &str, other: &str, rest: &str) -> Vec<String> {
    let main = format!(
        "#[cfg(unix)]\nmod imp {{ {unix} }}\n#[cfg(not(unix))]\nmod imp {{ {other} }}\n{rest}fn main() {{}}\n"
    );
    checked(name, &[("main.rsfx", &main)])
}

/// What `E0114` says of the effect in the second `mod imp` of [`split`].
fn differ(name: &str) -> String {
    format!(
        "error[E0114] main.rsfx:4: effect `{name}` is declared in `imp` more than once, and not the same each time (main.rsfx:2): keep one of them, or write both the same where a `#[cfg(..)]` chooses one"
    )
}

#[test]
fn an_effect_a_cfg_chooses_is_one_where_both_say_the_same() {
    let split = |name: &str, unix: &str, other: &str| split(name, unix, other, PORTS);

    let tx = |transition: &str, gives: u64| {
        format!("#[effect] pub trait Tx {{ {transition}fn go(&self) -> u64 {{ {gives} }} }}")
    };
    assert_eq!(split("cfg-body", &tx("", 1), &tx("", 2)), ["OK"]);
    let step = "#[transition(Open -> Closed)] ";
    assert_eq!(
        split("cfg-transition", &tx("", 1), &tx(step, 1)),
        [differ("Tx")]
    );

    let app = "#[effect] pub struct App<'a> { pub log: &'a dyn crate::Log }";
    let more = "#[effect] pub struct App<'a> { pub log: &'a dyn crate::Log, pub tick: &'a dyn crate::Tick }";
    assert_eq!(split("cfg-struct", app, app), ["OK"]);
    assert_eq!(split("cfg-field", app, more), [differ("App")]);
}

/// Each pair differs in one thing alone.
#[test]
fn whatever_two_declarations_say_differently_of_an_effect_is_an_error() {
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
            split(&format!("differ-{what}"), &one, &other, PORTS),
            [differ(effect)],
            "{what}"
        );
    }
}

#[test]
fn operations_that_give_types_of_one_name_from_two_modules_are_not_the_same() {
    let types = "#[seal_fields(T::secret)]\nmod a { pub struct T { pub secret: u64 } }\nmod b { pub struct T { pub secret: u64 } }\nmod c {\n    use crate::imp::Src;\n    pub fn read() -> u64 with { Src } { Src::get().secret }\n}\n";
    let src = |gives: &str| format!("#[effect] pub trait Src {{ fn get(&self) -> {gives}; }}");
    for (name, one, other) in [
        ("home-sealed-first", "crate::a::T", "crate::b::T"),
        ("home-sealed-last", "crate::b::T", "crate::a::T"),
        ("home-within", "Option<crate::a::T>", "Option<crate::b::T>"),
    ] {
        assert_eq!(
            split(name, &src(one), &src(other), types),
            [differ("Src")],
            "{name}"
        );
    }
    // Two ways to write one type.
    let short = format!("use std::io; {}", src("io::Result<()>"));
    assert_eq!(
        split("home-std", &short, &src("std::io::Result<()>"), ""),
        ["OK"]
    );
}

#[test]
fn the_names_of_the_lifetimes_of_an_effect_struct_make_no_difference() {
    let app = |generics: &str, log: &str, tick: &str| {
        format!(
            "#[effect] pub struct App<{generics}> {{ pub log: &{log} dyn crate::Log, pub tick: &{tick} dyn crate::Tick }}"
        )
    };
    let first = app("'a, 'b", "'a", "'b");
    assert_eq!(
        split("lifetime-names", &first, &app("'x, 'a", "'x", "'a"), PORTS),
        ["OK"]
    );
    assert_eq!(
        split("lifetime-order", &first, &app("'a, 'b", "'b", "'a"), PORTS),
        [differ("App")]
    );
}

#[test]
fn a_second_effect_on_the_line_of_a_body_keeps_rustc_and_verus_out() {
    let main = "mod a { #[effect] pub trait Tx { fn go(&self) -> u64 { 1 } } }\nmod b { #[effect] pub trait Tx { fn go(&self) -> u64 { 1 } } }\nfn same(n: u64) -> u64 ensures result == n { n }\nfn main() { let _n: u64 = \"no number\"; }\n";
    let error = too("main.rsfx:2", "Tx", "`a`", "main.rsfx:1");
    assert_eq!(
        checked("twice-body", &[("main.rsfx", main)]),
        [error.as_str()]
    );
    let said = said_by("verify", "twice-proved", &[("main.rsfx", main)]);
    assert_eq!(said.first(), Some(&error), "{said:#?}");
    assert!(
        !said.iter().any(|line| line.starts_with("VERIFIED")),
        "{said:#?}"
    );
}

#[test]
fn an_effect_may_have_the_name_of_an_alias_or_of_a_plain_trait() {
    let main = "mod a { #[effect] pub trait Store { fn put(&self); } }\nmod b { pub type Store = { Console }; }\nmod c { pub trait Store {} }\nfn main() {}\n";
    assert_eq!(checked("not-twice", &[("main.rsfx", main)]), ["OK"]);
}

/// The lines of what was said that name an error.
fn errors(said: &[String]) -> Vec<&str> {
    let lines = said.iter().map(String::as_str);
    lines.filter(|line| line.starts_with("error[")).collect()
}

#[test]
fn an_effect_of_the_program_named_clock_and_the_one_of_rsfx_run_side_by_side() {
    let main = "#[effect]\ntrait Clock { fn now(&self) -> u64; }\nstruct Fixed;\nimpl Clock for Fixed { fn now(&self) -> u64 { 7 } }\nfn stamp() -> u64 with { Clock } { Clock::now() }\nfn main() with { Console, std::Clock } {\n    using Clock = Fixed;\n    let _ = std::time::SystemTime::now();\n    println!(\"stamp {}\", stamp());\n}\n";
    let said = said_by("run", "own-clock", &[("main.rsfx", main)]);
    assert!(said.iter().any(|line| line == "stamp 7"), "{said:#?}");
}

#[test]
fn an_effect_of_the_program_is_provided_under_the_other_name_of_the_built_in_one() {
    let main = "#[effect]\ntrait Fs { fn read(&self) -> u8; }\nstruct Mem;\nimpl Fs for Mem { fn read(&self) -> u8 { 1 } }\nfn load() -> u8 with { FS } { Fs::read() }\nfn main() with { Console } {\n    using FS = Mem;\n    println!(\"load {}\", load());\n}\n";
    let said = said_by("run", "own-fs", &[("main.rsfx", main)]);
    assert!(said.iter().any(|line| line == "load 1"), "{said:#?}");
}

#[test]
fn a_using_stands_for_the_same_effect_as_a_with_where_a_cfg_leaves_out_its_declaration() {
    let main = "#[cfg(unix)]\nmod ports { #[effect] pub trait Fs { fn read(&self) -> u8; } }\nstruct M;\n#[cfg(unix)]\nimpl ports::Fs for M { fn read(&self) -> u8 { 1 } }\nfn load() -> u8 with { FS } { 1 }\nfn main() with { Console } {\n    using FS = M;\n    println!(\"{}\", load());\n}\n";
    let said = checked("cfg-using", &[("main.rsfx", main)]);
    assert!(
        !said.iter().any(|line| line.contains("[E0101]")),
        "{said:#?}"
    );
    // The way without the declaration was looked at, and the name is said as it is written.
    let missing = "warning[E0106] main.rsfx:8: `using FS` names no `#[effect]` trait or struct";
    assert!(
        said.iter().any(|line| line.starts_with(missing)),
        "{said:#?}"
    );
}

#[test]
fn a_name_a_cfg_takes_is_taken_in_every_way_of_the_program() {
    let clock = "#[cfg(unix)]\nmod ports { #[effect] pub trait Clock { fn now(&self) -> u64; } }\n";
    let main = format!(
        "{clock}fn stamp() -> std::time::SystemTime with {{}} {{ std::time::SystemTime::now() }}\nfn main() {{}}\n"
    );
    let said = checked("cfg-clock", &[("main.rsfx", &main)]);
    assert_eq!(
        errors(&said),
        [
            "error[E0101] main.rsfx:3: function `stamp` calls function `std::time::SystemTime::now` requiring effect `std::Clock`, which is not declared in `with { ... }`; `Clock` is an `#[effect]` of the program, and does not stand for it"
        ],
        "{said:#?}"
    );

    let main = format!(
        "{clock}fn stamp() -> std::time::SystemTime with {{ std::Clock }} {{ std::time::SystemTime::now() }}\n#[cfg(not(unix))]\nfn bad() with {{}} {{ let _ = std::fs::read(\"x\"); }}\nfn main() {{}}\n"
    );
    let said = checked("cfg-std-clock", &[("main.rsfx", &main)]);
    let errors = errors(&said);
    assert!(
        errors.len() == 1 && errors[0].contains("error[E0101]") && errors[0].contains("`bad`"),
        "{said:#?}"
    );
}
