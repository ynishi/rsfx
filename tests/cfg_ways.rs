//! One text is another program wherever its `#[cfg(..)]`s say something else: what is said of
//! each, where it is said to be, and the one Rust for all of them.

use std::path::{Path, PathBuf};
use std::process::Command;

fn write(name: &str, files: &[(&str, &str)]) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("cfg_ways")
        .join(name);
    for (file, text) in files {
        std::fs::create_dir_all(dir.join(file).parent().unwrap()).unwrap();
        std::fs::write(dir.join(file), text).unwrap();
    }
    dir
}

fn rsfx(dir: &Path, args: &[&str]) -> (bool, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .current_dir(dir)
        .args(["--work-dir", "work"])
        .args(args)
        .output()
        .unwrap();
    let text = |bytes| String::from_utf8(bytes).unwrap();
    (out.status.success(), text(out.stdout), text(out.stderr))
}

const BASE: &str = "\
#[effect] pub trait Log { fn put(&mut self, n: u64); }
pub mod quiet { pub fn run() -> u64 { 1 } }
pub mod loud { pub fn run() -> u64 with { Console } { println!(\"x\"); 2 } }
pub mod port { use crate::Log; pub fn run() -> u64 with { mut Log } { Log::put(1); 3 } }
";

/// What `emit-rust` says of a text behind `BASE`, line by line, and the Rust.
fn emitted(name: &str, text: &str) -> (bool, Vec<String>, String) {
    let text = format!("{BASE}{text}\nfn main() {{}}\n");
    let dir = write(name, &[("main.rsfx", &text)]);
    let (ok, rust, said) = rsfx(&dir, &["emit-rust", "main.rsfx"]);
    (ok, said.lines().map(str::to_string).collect(), rust)
}

/// Rust that `rustc` takes where these hold, for a target that is none of them.
#[track_caller]
fn assert_rust(name: &str, rust: &str, cfgs: &[&[&str]]) {
    // `unix` is for the compiler to set.
    let rust = rust.replace("unix", "nix").replace("windows", "win");
    let dir = write(name, &[("main.rs", &rust)]);
    for on in cfgs {
        let flags = on.iter().flat_map(|one| ["--cfg", one]);
        let out = Command::new("rustc")
            .current_dir(&dir)
            .args(["--edition", "2024", "--emit=metadata", "-Awarnings"])
            .args(flags)
            .arg("main.rs")
            .output()
            .unwrap();
        let said = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{name} where {on:?}: {said}\n{rust}");
    }
}

/// The two in either order, each behind its `#[cfg(..)]`.
fn both_orders(one: (&str, &str), other: (&str, &str)) -> [String; 2] {
    let [one, other] = [one, other].map(|(pred, text)| format!("#[cfg({pred})]\n{text}\n"));
    [format!("{one}{other}"), format!("{other}{one}")]
}

const UNDECLARED: &str = "requiring effect `Console`, which is neither declared in `with { ... }` nor provided by `using Console = ...`";

#[test]
fn a_name_two_uses_bring_is_what_each_of_them_brings() {
    let uses = both_orders(("unix", "use loud::run;"), ("not(unix)", "use quiet::run;"));
    for (nth, uses) in uses.iter().enumerate() {
        // It needs `Console` on unix alone.
        let text = format!("{uses}pub fn f() -> u64 {{ run() }}");
        let (ok, said, _) = emitted(&format!("uses-{nth}"), &text);
        assert!(!ok);
        let right = format!(
            "error[E0101] main.rsfx:9: function `f` calls function `run` {UNDECLARED} (where `unix`)"
        );
        assert_eq!(said, [right], "{uses}");

        let text = format!("{uses}pub fn f() -> u64 with {{ Console }} {{ run() }}");
        let (ok, said, rust) = emitted(&format!("uses-with-{nth}"), &text);
        assert!(ok && said.is_empty(), "{said:?}");
        assert_rust(&format!("uses-with-{nth}"), &rust, &[&[], &["nix"]]);
    }
}

#[test]
fn what_is_wrong_for_another_platform_is_said_here() {
    let wrong = "pub fn f() -> u64 { println!(\"x\"); 1 }";
    let of = |name: &str, cfg: &str| {
        let (ok, said, _) = emitted(name, &format!("{cfg}\n{wrong}"));
        assert!(!ok && said.len() == 1, "{cfg}: {said:?}");
        said[0].clone()
    };
    // Whatever this is run on, one of them is another platform; and it is in every way there is.
    for (name, cfg) in [
        ("on-unix", "#[cfg(unix)]"),
        ("on-windows", "#[cfg(windows)]"),
        ("on-neither", "#[cfg(not(any(unix, windows)))]"),
        ("with-feature", "#[cfg(feature = \"a\")]"),
        ("in-tests", "#[cfg(test)]"),
    ] {
        let said = of(name, cfg);
        assert!(said.starts_with("error[E0101] main.rsfx:6:"), "{said}");
        assert!(said.ends_with("`using Console = ...`"), "{said}");
    }
}

#[test]
fn code_that_no_way_has_is_said_to_be_left_out() {
    let wrong = "pub fn f() -> u64 { println!(\"x\"); 1 }";
    let never = "warning[W0406] main.rsfx:5: no target that rustc knows, and no choice of the other `#[cfg(..)]`s, gives a program with this code: it is not looked at";
    let (ok, said, _) = emitted("both", &format!("#[cfg(all(unix, windows))]\n{wrong}"));
    assert!(ok);
    assert_eq!(said, [never]);
    // Who writes these means it.
    let meant = format!("#[cfg(any())]\n{wrong}\n#[cfg(windows)]\ncompile_error!(\"no\");");
    let (ok, said, _) = emitted("meant", &meant);
    assert!(ok && said.is_empty(), "{said:?}");
}

#[test]
fn what_no_one_text_can_say_is_refused() {
    let uses = both_orders(("unix", "use port::run;"), ("not(unix)", "use quiet::run;"));
    for (nth, uses) in uses.iter().enumerate() {
        let text = format!("{uses}pub fn f() -> u64 with {{ mut Log }} {{ run() }}");
        let (ok, said, _) = emitted(&format!("torn-{nth}"), &text);
        assert!(!ok);
        assert_eq!(
            said,
            [
                "error[E0105] main.rsfx:9: function `f`: what a name in it stands for hangs on a `#[cfg(..)]`, and no one text in Rust fits every case; name its module, or write the function once for each"
            ]
        );
    }
    // Each of the two things it says to do.
    let named = "pub fn f() -> u64 with { mut Log } {\n#[cfg(unix)]\nlet n = port::run();\n#[cfg(not(unix))]\nlet n = quiet::run();\nn\n}";
    let twice = format!(
        "{}#[cfg(unix)]\npub fn f() -> u64 with {{ mut Log }} {{ run() }}\n#[cfg(not(unix))]\npub fn f() -> u64 {{ run() }}",
        uses[0]
    );
    for (name, text) in [("named", named), ("written-twice", &twice)] {
        let (ok, said, rust) = emitted(name, text);
        assert!(ok && said.is_empty(), "{name}: {said:?}");
        assert_rust(name, &rust, &[&[], &["nix"]]);
    }
}

/// A crate for unix and windows, which rustc refuses for any other target.
const IMP: &str = "\
#[cfg(unix)]
pub mod imp { pub struct Buf { pub n: u64 } impl Buf { pub fn push(&mut self, n: u64) { self.n = n; } } }
#[cfg(windows)]
pub mod imp { pub struct Buf { pub n: u64 } impl Buf { pub fn push(&mut self, n: u64) { self.n = n; } } }
#[no_alloc] pub mod m { pub fn f(b: &mut crate::imp::Buf) { b.push(1); } }
";

#[test]
fn what_is_wrong_only_where_a_name_is_missing_is_a_warning() {
    let (ok, said, _) = emitted("third", IMP);
    assert!(ok);
    assert_eq!(
        said,
        [
            "warning[E0404] main.rsfx:9: function `f` is marked `#[no_alloc]` and cannot perform heap allocation `.push()` (where `not(unix)` and `not(windows)`); there `crate::imp::Buf` is missing (main.rsfx:9), so that it is likely to be no program: say so with a `compile_error!`, or mend this"
        ]
    );
    // Said to be no program, it is none.
    let only = "#[cfg(not(any(unix, windows)))]\ncompile_error!(\"for unix and windows\");";
    let (ok, said, _) = emitted("third-refused", &format!("{IMP}{only}"));
    assert!(ok && said.is_empty(), "{said:?}");
    // What is wrong there, and in a way that has the name, too, is wrong.
    let text = format!("{IMP}#[cfg(not(windows))]\npub fn g() {{ println!(\"x\"); }}");
    let (ok, said, _) = emitted("third-and-unix", &text);
    assert!(!ok);
    let errors: Vec<_> = said
        .iter()
        .filter(|line| line.starts_with("error"))
        .collect();
    assert_eq!(errors.len(), 1, "{said:?}");
    assert!(errors[0].starts_with("error[E0101] main.rsfx:11:"));
}

#[test]
fn a_safe_fn_that_another_way_has_is_missing_as_one_without_safe() {
    let of = |name: &str, item: &str, call: &str| {
        let text = format!(
            "#[cfg(unix)]\nunsafe extern \"C\" {{ {item} }}\npub fn f() with {{ Ffi }} {{\n{call};\n#[cfg(not(unix))]\nlet _ = std::time::SystemTime::now();\n}}"
        );
        let (ok, said, _) = emitted(name, &text);
        assert!(ok, "{item}: {said:?}");
        said
    };
    let safe = of("foreign-safe", "pub safe fn far();", "far()");
    assert_eq!(
        safe,
        of("foreign-plain", "pub fn far();", "unsafe { far() }")
    );
    assert!(
        safe.len() == 1 && safe[0].starts_with("warning[E0101]"),
        "{safe:?}"
    );
}

#[test]
fn a_type_that_goes_with_its_argument_of_a_safe_fn_is_not_missing() {
    for (name, item) in [
        ("foreign-argument", "pub fn go(#[cfg(unix)] t: T);"),
        (
            "foreign-argument-safe",
            "pub safe fn go(#[cfg(unix)] t: T);",
        ),
    ] {
        let text = format!(
            "#[cfg(unix)]\n#[repr(C)]\npub struct T(i32);\nunsafe extern \"C\" {{ {item} }}\npub fn f() with {{}} {{\n#[cfg(not(unix))]\nlet _ = std::time::SystemTime::now();\n}}"
        );
        let (ok, said, _) = emitted(name, &text);
        assert!(!ok, "{item}: {said:?}");
        assert!(
            said.iter().any(|line| line.starts_with("error[E0101]")),
            "{item}: {said:?}"
        );
    }
}

#[test]
fn a_way_with_one_name_twice_is_left_out_and_said() {
    let own = "pub mod fake { pub struct Instant { pub n: u64 } impl Instant { pub fn now() -> Self { Instant { n: 1 } } } }\n";
    let uses = both_orders(
        ("feature = \"a\"", "use std::time::Instant;"),
        ("feature = \"b\"", "use fake::Instant;"),
    );
    for (nth, uses) in uses.iter().enumerate() {
        let text = format!(
            "{own}{uses}#[cfg(feature = \"b\")]\npub fn start() -> Instant {{ Instant::now() }}"
        );
        let (ok, said, _) = emitted(&format!("twice-{nth}"), &text);
        assert!(ok, "{said:?}");
        assert_eq!(
            said,
            [
                "where `feature = \"a\"` and `feature = \"b\"`: `Instant` is there twice (main.rsfx:8), so that this is taken for no program"
            ]
        );
    }
}

#[test]
fn what_only_rsfx_would_miss_is_a_warning_and_what_is_never_needed_is_said() {
    // A field one platform has: rustc sees no attribute of rsfx.
    let seal = "pub mod wire {\n#[cfg(unix)]\npub struct Header { pub raw: u64 }\n#[cfg(not(unix))]\npub struct Header { pub text: u64 }\n}\n#[seal_fields(crate::wire::Header::raw)] pub mod parse { pub fn f() -> u64 { 1 } }";
    let (ok, said, _) = emitted("seal", seal);
    assert!(ok);
    assert_eq!(
        said,
        [
            "warning[E0413] main.rsfx:11: module `parse` seals `crate::wire::Header::raw`, but the struct has no field `raw` (where `not(unix)`)"
        ]
    );
    // An opt-out that one platform needs is needed; one that none does is said to be so.
    let opt_out = |body: &str| {
        format!(
            "#[no_swallow] pub mod m {{\n#[allow_swallow = \"best effort\"]\npub fn f(r: Result<u64, String>) -> u64 {{\n{body}\nr.map_or(0, |n| n)\n}}\n}}"
        )
    };
    let needed = opt_out("#[cfg(unix)]\nlet _ = r.clone();");
    let (ok, said, _) = emitted("needed", &needed);
    assert!(ok && said.is_empty(), "{said:?}");
    let not_needed = opt_out("#[cfg(unix)]\nlet r = r;");
    let (ok, said, _) = emitted("not-needed", &not_needed);
    assert!(
        ok && said.len() == 1 && said[0].starts_with("warning[W0"),
        "{said:?}"
    );
}

#[test]
fn a_type_that_is_linear_in_one_way_is_so_there() {
    let types = both_orders(
        ("unix", "#[linear] pub struct Token { pub id: u64 }"),
        ("not(unix)", "pub struct Token { pub id: u64 }"),
    );
    for (nth, types) in types.iter().enumerate() {
        let of =
            |name: &str, code: &str| emitted(&format!("{name}-{nth}"), &format!("{types}{code}"));
        let (ok, said, _) = of("lost", "pub fn lose(t: Token) -> u64 { 1 }");
        assert!(!ok && said.len() == 1, "{said:?}");
        assert!(said[0].starts_with("error[E0201]"), "{said:?}");
        assert!(said[0].ends_with("(where `unix`)"), "{said:?}");
        let (ok, said, rust) = of("passed", "pub fn pass(t: Token) -> Token { t }");
        assert!(ok && said.is_empty(), "{said:?}");
        assert_rust(&format!("passed-{nth}"), &rust, &[&[], &["nix"]]);
        // It is taken apart in another way than what is not linear.
        let (ok, said, _) = of(
            "apart",
            "pub fn take(t: Token) -> u64 { let Token { id } = t; id }",
        );
        assert!(!ok && said.len() == 1, "{said:?}");
        assert!(said[0].contains("no one text in Rust fits every case"));
    }
}

#[test]
fn the_manifest_says_which_features_go_together() {
    let text = "#[cfg(feature = \"a\")]\npub fn run() -> u64 { 1 }\n#[cfg(all(feature = \"b\", not(feature = \"a\")))]\npub fn run() -> u64 with { Console } { println!(\"x\"); 2 }\n#[cfg(feature = \"b\")]\npub fn f() -> u64 { run() }\nfn main() {}\n";
    let manifest = |features: &str| {
        format!(
            "[package]\nname = \"one\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[workspace]\n[features]\n{features}\n[[bin]]\nname = \"one\"\npath = \"src/main.rs\"\n"
        )
    };
    let of = |name: &str, features: &str| {
        let files = [
            ("Cargo.toml", manifest(features)),
            ("src/main.rsfx", text.to_string()),
        ];
        let dir = write(name, &files.each_ref().map(|(file, text)| (*file, &**text)));
        let args = [
            "--manifest-path",
            "Cargo.toml",
            "emit-rust",
            "src/main.rsfx",
        ];
        let (ok, _, said) = rsfx(&dir, &args);
        (ok, said)
    };
    let (ok, said) = of("alone", "a = []\nb = []");
    assert!(
        !ok && said.contains("E0101") && said.contains("(where `not(feature = \"a\")`)"),
        "{said}"
    );
    // With `b` there is always an `a`, however many steps away.
    let (ok, said) = of("implied", "a = []\nb = [\"c\"]\nc = [\"a\"]");
    assert!(ok && said.contains("W0406"), "{said}");
}

#[test]
fn how_far_it_was_looked_at_is_said() {
    let many = |count: usize| {
        (0..count)
            .map(|nth| format!("#[cfg(feature = \"f{nth}\")]\npub fn g{nth}() {{}}\n"))
            .collect::<String>()
    };
    let (ok, said, _) = emitted("all-of-them", &many(6));
    assert!(ok && said.is_empty(), "{said:?}");
    let (ok, said, _) = emitted("some-of-them", &many(12));
    assert!(ok && said.len() == 1, "{said:?}");
    assert!(
        said[0].starts_with("looked at ")
            && said[0].ends_with(
                " of at most 4096 ways the `#[cfg(..)]`s can go: every three of them together"
            ),
        "{said:?}"
    );
    let (ok, said, _) = emitted("so-many-of-them", &many(70));
    assert!(ok && said.len() == 1, "{said:?}");
    assert!(
        said[0].contains(" of more ways the `#[cfg(..)]`s can go than can be counted: every"),
        "{said:?}"
    );
    // What hangs on more than three of them is seen, too.
    let deep = "#[cfg(all(feature = \"f0\", not(feature = \"f1\"), feature = \"f2\", not(feature = \"f3\"), feature = \"f4\"))]\npub fn h() { println!(\"x\"); }\n";
    let (ok, said, _) = emitted("deep", &format!("{}{deep}", many(12)));
    assert!(!ok && said.iter().any(|line| line.contains("E0101")));

    let dir = write(
        "json",
        &[("main.rsfx", &format!("{}fn main() {{}}\n", many(12)))],
    );
    let (ok, json, _) = rsfx(&dir, &["check", "--json", "main.rsfx"]);
    let json: serde_json::Value = serde_json::from_str(&json).unwrap();
    assert!(ok);
    assert_eq!(json["looked"]["part"]["of_at_most"], 4096);
    assert_eq!(json["looked"]["part"]["every_three"], true);
}

#[test]
fn a_way_that_lacks_a_name_has_no_say_in_the_rust() {
    let imp = |cfg: &str| {
        format!(
            "#[cfg({cfg})]\npub mod imp {{ use crate::Log; pub fn run() -> u64 with {{ mut Log }} {{ Log::put(1); 3 }} }}\n"
        )
    };
    let imps = [imp("unix"), imp("windows")];
    for (nth, imps) in [imps.concat(), [&*imps[1], &imps[0]].concat()]
        .iter()
        .enumerate()
    {
        // Where there is no `imp`, nothing says that `imp::run` is given a `Log`.
        let text = format!("{imps}pub fn f() -> u64 with {{ mut Log }} {{ imp::run() }}");
        let name = format!("no-say-{nth}");
        let (ok, said, rust) = emitted(&name, &text);
        assert!(ok, "{said:?}");
        assert_eq!(
            said,
            [
                "where `not(unix)` and `not(windows)`: `imp::run` is missing (main.rsfx:9), so that this is taken for no program"
            ]
        );
        assert_rust(&name, &rust, &[&["nix"], &["win"]]);
    }
}

/// Features of which exactly one is there, as a `compile_error!` says.
fn exactly_one(all: &[String]) -> String {
    let mut text = format!(
        "#[cfg(not(any({})))]\ncompile_error!(\"one\");\n",
        all.join(", ")
    );
    for (nth, one) in all.iter().enumerate() {
        for other in &all[nth + 1..] {
            text.push_str(&format!(
                "#[cfg(all({one}, {other}))]\ncompile_error!(\"one\");\n"
            ));
        }
    }
    text
}

fn features(name: &str, count: usize) -> Vec<String> {
    let all = 0..count;
    all.map(|nth| format!("feature = \"{name}{nth}\""))
        .collect()
}

#[test]
fn what_is_wrong_is_found_however_the_features_hang_together() {
    let wrong = "pub fn bad() { println!(\"x\"); }\n";
    // Where none of many features is there.
    let none = format!(
        "#[cfg(not(any({})))]\n{wrong}",
        features("f", 20).join(", ")
    );
    // With one of each of six pairs, and with one of thirty.
    let pairs: String = (0..6)
        .map(|nth| exactly_one(&features(&format!("g{nth}x"), 2)))
        .collect();
    let pairs = format!("{pairs}#[cfg(feature = \"g3x1\")]\n{wrong}");
    let one = format!(
        "{}#[cfg(feature = \"chip17\")]\n{wrong}",
        exactly_one(&features("chip", 30))
    );
    for (name, text) in [("none", none), ("pairs", pairs), ("one", one)] {
        let (ok, said, _) = emitted(&format!("bad-{name}"), &text);
        let errors: Vec<&String> = said.iter().filter(|line| line.contains("error[")).collect();
        assert!(!ok && errors.len() == 1, "{name}: {said:?}");
        assert!(errors[0].contains("E0101") && !said.iter().any(|line| line.contains("W0406")));
    }
}

#[test]
fn a_text_that_is_no_program_anywhere_is_refused() {
    let never = "#[cfg(unix)]\npub fn f() { println!(\"x\"); }\n#[cfg(any(unix, not(unix)))]\ncompile_error!(\"no\");";
    let twice = "#[cfg(unix)]\npub struct T;\n#[cfg(not(unix))]\npub struct T;\n#[cfg(any(unix, not(unix)))]\npub struct T;";
    let nothing =
        "no target that rustc knows, and no choice of the other `#[cfg(..)]`s, gives a program";
    for (name, text, why) in [
        ("never", never, "see this `compile_error!`"),
        ("twice", twice, "`T` is there twice"),
    ] {
        let (ok, said, _) = emitted(&format!("nowhere-{name}"), text);
        assert!(!ok && said.len() == 1, "{said:?}");
        assert!(said[0].starts_with("error[E0115] main.rsfx:"), "{said:?}");
        assert!(
            said[0].ends_with(&format!("{nothing} ({why}): nothing was looked at")),
            "{said:?}"
        );
    }
}
