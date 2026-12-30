//! One source text is a different program in each `#[cfg(..)]` configuration. These tests cover the
//! diagnostics of each configuration, the configuration that a diagnostic names, and the single
//! Rust source emitted for all of them.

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

/// Runs `emit-rust` on `text` appended to `BASE`. Returns the exit status, the diagnostic lines,
/// and the emitted Rust.
fn emitted(name: &str, text: &str) -> (bool, Vec<String>, String) {
    let text = format!("{BASE}{text}\nfn main() {{}}\n");
    let dir = write(name, &[("main.rsfx", &text)]);
    let (ok, rust, diagnostics) = rsfx(&dir, &["emit-rust", "main.rsfx"]);
    (ok, diagnostics.lines().map(str::to_string).collect(), rust)
}

/// Asserts that `rustc` accepts `rust` with each of these sets of `--cfg` flags.
#[track_caller]
fn assert_rust(name: &str, rust: &str, cfgs: &[&[&str]]) {
    // The compiler sets `unix` and `windows` itself, so the source uses `nix` and `win` instead.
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
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "{name} where {on:?}: {stderr}\n{rust}"
        );
    }
}

/// Returns the two items in both orders, each under its `#[cfg(..)]`.
fn both_orders(one: (&str, &str), other: (&str, &str)) -> [String; 2] {
    let [one, other] = [one, other].map(|(pred, text)| format!("#[cfg({pred})]\n{text}\n"));
    [format!("{one}{other}"), format!("{other}{one}")]
}

const UNDECLARED: &str = "requiring effect `Console`, which is neither declared in `with { ... }` nor provided by `using Console = ...`";

#[test]
fn a_name_imported_by_two_cfg_uses_resolves_to_each() {
    let uses = both_orders(("unix", "use loud::run;"), ("not(unix)", "use quiet::run;"));
    for (nth, uses) in uses.iter().enumerate() {
        // `run` needs `Console` only on unix.
        let text = format!("{uses}pub fn f() -> u64 {{ run() }}");
        let (ok, diagnostics, _) = emitted(&format!("uses-{nth}"), &text);
        assert!(!ok);
        let expected = format!(
            "error[E0101] main.rsfx:9: function `f` calls function `run` {UNDECLARED} (where `unix`)"
        );
        assert_eq!(diagnostics, [expected], "{uses}");

        let text = format!("{uses}pub fn f() -> u64 with {{ Console }} {{ run() }}");
        let (ok, diagnostics, rust) = emitted(&format!("uses-with-{nth}"), &text);
        assert!(ok && diagnostics.is_empty(), "{diagnostics:?}");
        assert_rust(&format!("uses-with-{nth}"), &rust, &[&[], &["nix"]]);
    }
}

#[test]
fn errors_for_other_platforms_are_reported() {
    let wrong = "pub fn f() -> u64 { println!(\"x\"); 1 }";
    let diagnostic_for = |name: &str, cfg: &str| {
        let (ok, diagnostics, _) = emitted(name, &format!("{cfg}\n{wrong}"));
        assert!(!ok && diagnostics.len() == 1, "{cfg}: {diagnostics:?}");
        diagnostics[0].clone()
    };
    // Whatever the host is, some of these are other platforms. Each error occurs in every
    // configuration that has the code, so it has no `(where ..)` suffix.
    for (name, cfg) in [
        ("on-unix", "#[cfg(unix)]"),
        ("on-windows", "#[cfg(windows)]"),
        ("on-neither", "#[cfg(not(any(unix, windows)))]"),
        ("with-feature", "#[cfg(feature = \"a\")]"),
        ("in-tests", "#[cfg(test)]"),
    ] {
        let diagnostics = diagnostic_for(name, cfg);
        assert!(
            diagnostics.starts_with("error[E0101] main.rsfx:6:"),
            "{diagnostics}"
        );
        assert!(
            diagnostics.ends_with("`using Console = ...`"),
            "{diagnostics}"
        );
    }
}

#[test]
fn code_in_no_valid_configuration_is_warned_as_unchecked() {
    let wrong = "pub fn f() -> u64 { println!(\"x\"); 1 }";
    let never = "warning[W0406] main.rsfx:5: no target known to rustc, with any setting of the other `#[cfg(..)]` predicates, gives a valid configuration with this code: it is not checked";
    let (ok, diagnostics, _) = emitted("both", &format!("#[cfg(all(unix, windows))]\n{wrong}"));
    assert!(ok);
    assert_eq!(diagnostics, [never]);
    // `cfg(any())` and `compile_error!` are deliberate, so neither is warned about.
    let deliberate = format!("#[cfg(any())]\n{wrong}\n#[cfg(windows)]\ncompile_error!(\"no\");");
    let (ok, diagnostics, _) = emitted("meant", &deliberate);
    assert!(ok && diagnostics.is_empty(), "{diagnostics:?}");
}

#[test]
fn a_name_that_resolves_differently_per_configuration_is_rejected() {
    let uses = both_orders(("unix", "use port::run;"), ("not(unix)", "use quiet::run;"));
    for (nth, uses) in uses.iter().enumerate() {
        let text = format!("{uses}pub fn f() -> u64 with {{ mut Log }} {{ run() }}");
        let (ok, diagnostics, _) = emitted(&format!("torn-{nth}"), &text);
        assert!(!ok);
        assert_eq!(
            diagnostics,
            [
                "error[E0105] main.rsfx:9: function `f`: a name in it resolves differently depending on `#[cfg(..)]`, and no single Rust source is correct for every configuration; qualify the name with its module, or write the function once for each configuration"
            ]
        );
    }
    // Each of the two fixes that the diagnostic suggests.
    let qualified = "pub fn f() -> u64 with { mut Log } {\n#[cfg(unix)]\nlet n = port::run();\n#[cfg(not(unix))]\nlet n = quiet::run();\nn\n}";
    let duplicated = format!(
        "{}#[cfg(unix)]\npub fn f() -> u64 with {{ mut Log }} {{ run() }}\n#[cfg(not(unix))]\npub fn f() -> u64 {{ run() }}",
        uses[0]
    );
    for (name, text) in [("named", qualified), ("written-twice", &duplicated)] {
        let (ok, diagnostics, rust) = emitted(name, text);
        assert!(ok && diagnostics.is_empty(), "{name}: {diagnostics:?}");
        assert_rust(name, &rust, &[&[], &["nix"]]);
    }
}

/// A crate for unix and windows, which rustc rejects for any other target.
const IMP: &str = "\
#[cfg(unix)]
pub mod imp { pub struct Buf { pub n: u64 } impl Buf { pub fn push(&mut self, n: u64) { self.n = n; } } }
#[cfg(windows)]
pub mod imp { pub struct Buf { pub n: u64 } impl Buf { pub fn push(&mut self, n: u64) { self.n = n; } } }
#[no_alloc] pub mod m { pub fn f(b: &mut crate::imp::Buf) { b.push(1); } }
";

#[test]
fn an_error_only_where_a_name_is_unresolved_is_a_warning() {
    let (ok, diagnostics, _) = emitted("third", IMP);
    assert!(ok);
    assert_eq!(
        diagnostics,
        [
            "warning[E0404] main.rsfx:9: function `f` is marked `#[no_alloc]` and cannot perform heap allocation `.push()` (where `not(unix)` and `not(windows)`); there `crate::imp::Buf` is unresolved (main.rsfx:9), so this configuration is probably invalid: reject it with a `compile_error!`, or fix the name"
        ]
    );
    // A `compile_error!` that rejects the configuration removes the warning.
    let only = "#[cfg(not(any(unix, windows)))]\ncompile_error!(\"for unix and windows\");";
    let (ok, diagnostics, _) = emitted("third-refused", &format!("{IMP}{only}"));
    assert!(ok && diagnostics.is_empty(), "{diagnostics:?}");
    // An error that also occurs in a configuration where the name resolves is still an error.
    let text = format!("{IMP}#[cfg(not(windows))]\npub fn g() {{ println!(\"x\"); }}");
    let (ok, diagnostics, _) = emitted("third-and-unix", &text);
    assert!(!ok);
    let errors: Vec<_> = diagnostics
        .iter()
        .filter(|line| line.starts_with("error"))
        .collect();
    assert_eq!(errors.len(), 1, "{diagnostics:?}");
    assert!(errors[0].starts_with("error[E0101] main.rsfx:11:"));
}

#[test]
fn a_safe_foreign_fn_of_another_configuration_is_reported_like_one_without_safe() {
    let emit_foreign = |name: &str, item: &str, call: &str| {
        let text = format!(
            "#[cfg(unix)]\nunsafe extern \"C\" {{ {item} }}\npub fn f() with {{ Ffi }} {{\n{call};\n#[cfg(not(unix))]\nlet _ = std::time::SystemTime::now();\n}}"
        );
        let (ok, diagnostics, _) = emitted(name, &text);
        assert!(ok, "{item}: {diagnostics:?}");
        diagnostics
    };
    let safe = emit_foreign("foreign-safe", "pub safe fn far();", "far()");
    assert_eq!(
        safe,
        emit_foreign("foreign-plain", "pub fn far();", "unsafe { far() }")
    );
    assert!(
        safe.len() == 1 && safe[0].starts_with("warning[E0101]"),
        "{safe:?}"
    );
}

#[test]
fn a_type_removed_with_its_foreign_fn_argument_is_not_unresolved() {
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
        let (ok, diagnostics, _) = emitted(name, &text);
        assert!(!ok, "{item}: {diagnostics:?}");
        assert!(
            diagnostics
                .iter()
                .any(|line| line.starts_with("error[E0101]")),
            "{item}: {diagnostics:?}"
        );
    }
}

#[test]
fn a_configuration_with_a_duplicate_definition_is_skipped_and_reported() {
    let own = "pub mod fake { pub struct Instant { pub n: u64 } impl Instant { pub fn now() -> Self { Instant { n: 1 } } } }\n";
    let uses = both_orders(
        ("feature = \"a\"", "use std::time::Instant;"),
        ("feature = \"b\"", "use fake::Instant;"),
    );
    for (nth, uses) in uses.iter().enumerate() {
        let text = format!(
            "{own}{uses}#[cfg(feature = \"b\")]\npub fn start() -> Instant {{ Instant::now() }}"
        );
        let (ok, diagnostics, _) = emitted(&format!("twice-{nth}"), &text);
        assert!(ok, "{diagnostics:?}");
        assert_eq!(
            diagnostics,
            [
                "where `feature = \"a\"` and `feature = \"b\"`: `Instant` is defined more than once (main.rsfx:8), so this configuration is treated as invalid"
            ]
        );
    }
}

#[test]
fn rsfx_only_problems_are_warnings_and_unused_opt_outs_are_reported() {
    // A field that only one platform has. rustc does not see rsfx attributes, so it accepts the
    // program.
    let seal = "pub mod wire {\n#[cfg(unix)]\npub struct Header { pub raw: u64 }\n#[cfg(not(unix))]\npub struct Header { pub text: u64 }\n}\n#[seal_fields(crate::wire::Header::raw)] pub mod parse { pub fn f() -> u64 { 1 } }";
    let (ok, diagnostics, _) = emitted("seal", seal);
    assert!(ok);
    assert_eq!(
        diagnostics,
        [
            "warning[E0413] main.rsfx:11: module `parse` seals `crate::wire::Header::raw`, but the struct has no field `raw` (where `not(unix)`)"
        ]
    );
    // An opt-out that one platform needs is used. One that no platform needs is reported.
    let opt_out = |body: &str| {
        format!(
            "#[no_swallow] pub mod m {{\n#[allow_swallow = \"best effort\"]\npub fn f(r: Result<u64, String>) -> u64 {{\n{body}\nr.map_or(0, |n| n)\n}}\n}}"
        )
    };
    let needed = opt_out("#[cfg(unix)]\nlet _ = r.clone();");
    let (ok, diagnostics, _) = emitted("needed", &needed);
    assert!(ok && diagnostics.is_empty(), "{diagnostics:?}");
    let not_needed = opt_out("#[cfg(unix)]\nlet r = r;");
    let (ok, diagnostics, _) = emitted("not-needed", &not_needed);
    assert!(
        ok && diagnostics.len() == 1 && diagnostics[0].starts_with("warning[W0"),
        "{diagnostics:?}"
    );
}

#[test]
fn a_type_linear_in_one_configuration_is_linear_there() {
    let types = both_orders(
        ("unix", "#[linear] pub struct Token { pub id: u64 }"),
        ("not(unix)", "pub struct Token { pub id: u64 }"),
    );
    for (nth, types) in types.iter().enumerate() {
        let emit =
            |name: &str, code: &str| emitted(&format!("{name}-{nth}"), &format!("{types}{code}"));
        let (ok, diagnostics, _) = emit("lost", "pub fn lose(t: Token) -> u64 { 1 }");
        assert!(!ok && diagnostics.len() == 1, "{diagnostics:?}");
        assert!(
            diagnostics[0].starts_with("error[E0201]"),
            "{diagnostics:?}"
        );
        assert!(
            diagnostics[0].ends_with("(where `unix`)"),
            "{diagnostics:?}"
        );
        let (ok, diagnostics, rust) = emit("passed", "pub fn pass(t: Token) -> Token { t }");
        assert!(ok && diagnostics.is_empty(), "{diagnostics:?}");
        assert_rust(&format!("passed-{nth}"), &rust, &[&[], &["nix"]]);
        // Destructuring a linear type is emitted differently from destructuring a non-linear one.
        let (ok, diagnostics, _) = emit(
            "apart",
            "pub fn take(t: Token) -> u64 { let Token { id } = t; id }",
        );
        assert!(!ok && diagnostics.len() == 1, "{diagnostics:?}");
        assert!(
            diagnostics[0].contains("no single Rust source is correct for every configuration")
        );
    }
}

#[test]
fn feature_implications_in_the_manifest_restrict_configurations() {
    let text = "#[cfg(feature = \"a\")]\npub fn run() -> u64 { 1 }\n#[cfg(all(feature = \"b\", not(feature = \"a\")))]\npub fn run() -> u64 with { Console } { println!(\"x\"); 2 }\n#[cfg(feature = \"b\")]\npub fn f() -> u64 { run() }\nfn main() {}\n";
    let manifest = |features: &str| {
        format!(
            "[package]\nname = \"one\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[workspace]\n[features]\n{features}\n[[bin]]\nname = \"one\"\npath = \"src/main.rs\"\n"
        )
    };
    let emit_with = |name: &str, features: &str| {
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
        let (ok, _, stderr) = rsfx(&dir, &args);
        (ok, stderr)
    };
    let (ok, stderr) = emit_with("alone", "a = []\nb = []");
    assert!(
        !ok && stderr.contains("E0101") && stderr.contains("(where `not(feature = \"a\")`)"),
        "{stderr}"
    );
    // Enabling `b` always enables `a`, also through other features.
    let (ok, stderr) = emit_with("implied", "a = []\nb = [\"c\"]\nc = [\"a\"]");
    assert!(ok && stderr.contains("W0406"), "{stderr}");
}

#[test]
fn configuration_coverage_is_reported() {
    let many = |count: usize| {
        (0..count)
            .map(|nth| format!("#[cfg(feature = \"f{nth}\")]\npub fn g{nth}() {{}}\n"))
            .collect::<String>()
    };
    let (ok, diagnostics, _) = emitted("all-of-them", &many(6));
    assert!(ok && diagnostics.is_empty(), "{diagnostics:?}");
    let (ok, diagnostics, _) = emitted("some-of-them", &many(12));
    assert!(ok && diagnostics.len() == 1, "{diagnostics:?}");
    assert!(
        diagnostics[0].starts_with("checked ")
            && diagnostics[0].ends_with(
                " of at most 4096 `#[cfg(..)]` configurations: every combination of three predicates is covered"
            ),
        "{diagnostics:?}"
    );
    let (ok, diagnostics, _) = emitted("so-many-of-them", &many(70));
    assert!(ok && diagnostics.len() == 1, "{diagnostics:?}");
    assert!(
        diagnostics[0].contains(" of more `#[cfg(..)]` configurations than can be counted: every"),
        "{diagnostics:?}"
    );
    // An error that depends on more than three predicates is found, too.
    let deep = "#[cfg(all(feature = \"f0\", not(feature = \"f1\"), feature = \"f2\", not(feature = \"f3\"), feature = \"f4\"))]\npub fn h() { println!(\"x\"); }\n";
    let (ok, diagnostics, _) = emitted("deep", &format!("{}{deep}", many(12)));
    assert!(!ok && diagnostics.iter().any(|line| line.contains("E0101")));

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
fn configurations_with_unresolved_names_do_not_affect_the_emitted_rust() {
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
        // Without `imp`, nothing declares that `imp::run` requires a `Log`.
        let text = format!("{imps}pub fn f() -> u64 with {{ mut Log }} {{ imp::run() }}");
        let name = format!("no-say-{nth}");
        let (ok, diagnostics, rust) = emitted(&name, &text);
        assert!(ok, "{diagnostics:?}");
        assert_eq!(
            diagnostics,
            [
                "where `not(unix)` and `not(windows)`: `imp::run` is unresolved (main.rsfx:9), so this configuration is treated as invalid"
            ]
        );
        assert_rust(&name, &rust, &[&["nix"], &["win"]]);
    }
}

/// Returns `compile_error!` items that require exactly one of these features.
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
fn errors_are_found_however_features_depend_on_each_other() {
    let wrong = "pub fn bad() { println!(\"x\"); }\n";
    // Code compiled only when none of many features is enabled.
    let none = format!(
        "#[cfg(not(any({})))]\n{wrong}",
        features("f", 20).join(", ")
    );
    // Exactly one feature of each of six pairs, and exactly one of thirty.
    let pairs: String = (0..6)
        .map(|nth| exactly_one(&features(&format!("g{nth}x"), 2)))
        .collect();
    let pairs = format!("{pairs}#[cfg(feature = \"g3x1\")]\n{wrong}");
    let one = format!(
        "{}#[cfg(feature = \"chip17\")]\n{wrong}",
        exactly_one(&features("chip", 30))
    );
    for (name, text) in [("none", none), ("pairs", pairs), ("one", one)] {
        let (ok, diagnostics, _) = emitted(&format!("bad-{name}"), &text);
        let errors: Vec<&String> = diagnostics
            .iter()
            .filter(|line| line.contains("error["))
            .collect();
        assert!(!ok && errors.len() == 1, "{name}: {diagnostics:?}");
        assert!(
            errors[0].contains("E0101") && !diagnostics.iter().any(|line| line.contains("W0406"))
        );
    }
}

#[test]
fn a_program_with_no_valid_configuration_is_rejected() {
    let never = "#[cfg(unix)]\npub fn f() { println!(\"x\"); }\n#[cfg(any(unix, not(unix)))]\ncompile_error!(\"no\");";
    let twice = "#[cfg(unix)]\npub struct T;\n#[cfg(not(unix))]\npub struct T;\n#[cfg(any(unix, not(unix)))]\npub struct T;";
    let no_configuration = "no target known to rustc, with any setting of the other `#[cfg(..)]` predicates, gives a valid configuration";
    for (name, text, why) in [
        ("never", never, "see this `compile_error!`"),
        ("twice", twice, "duplicate definition of `T`"),
    ] {
        let (ok, diagnostics, _) = emitted(&format!("nowhere-{name}"), text);
        assert!(!ok && diagnostics.len() == 1, "{diagnostics:?}");
        assert!(
            diagnostics[0].starts_with("error[E0115] main.rsfx:"),
            "{diagnostics:?}"
        );
        assert!(
            diagnostics[0].ends_with(&format!("{no_configuration} ({why}): nothing was checked")),
            "{diagnostics:?}"
        );
    }
}
