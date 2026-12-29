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
