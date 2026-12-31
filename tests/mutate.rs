//! `rsfx mutate`: which mutants of a program it reports, and with which exit code.

use std::path::{Path, PathBuf};
use std::process::Command;

use serde_json::Value;

fn write(name: &str, files: &[(&str, &str)]) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("mutate")
        .join(name);
    for (file, text) in files {
        let file = dir.join(file);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(file, text).unwrap();
    }
    dir
}

fn mutate_command(dir: &Path, args: &[&str]) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_rsfx"));
    command
        .current_dir(dir)
        .args(["mutate", "--work-dir", "work"])
        .args(args);
    command
}

/// Whether it succeeded, and its output.
fn mutate(dir: &Path, args: &[&str]) -> (bool, String) {
    let out = mutate_command(dir, args).output().unwrap();
    (
        out.status.success(),
        String::from_utf8([out.stdout, out.stderr].concat()).unwrap(),
    )
}

/// Whether it succeeded, and its report.
fn mutate_json(dir: &Path, args: &[&str]) -> (bool, Value) {
    let (ok, text) = mutate(dir, &[args, &["--json"]].concat());
    let report = serde_json::from_str(&text).unwrap_or_else(|error| panic!("{error}: {text}"));
    (ok, report)
}

/// Each mutant of a report as `function: before -> after = OUTCOME`.
fn outcomes(report: &Value) -> Vec<String> {
    let mutants = report["mutants"].as_array().unwrap().iter();
    let text = |one: &Value, key: &str| one[key].as_str().unwrap().to_string();
    mutants
        .map(|one| {
            let [function, before, after, outcome] =
                ["function", "original", "replacement", "outcome"].map(|key| text(one, key));
            format!("{function}: {before} -> {after} = {outcome}")
        })
        .collect()
}

const WEAK: &str = "pub fn clamp(n: u32, most: u32) -> u32
    ensures result <= most
{
    if n > most { most } else { n }
}

fn main() {}
";

#[test]
fn a_weak_contract_lets_mutants_survive_and_a_strong_one_detects_all() {
    let strong = WEAK.replace("result <= most", "result == n.min(most)");
    let dir = write("clamp", &[("weak.rsfx", WEAK), ("strong.rsfx", &strong)]);
    // `n > most` -> `n >= most` is no mutant here: no contract could detect it.
    let (ok, text) = mutate(&dir, &["weak.rsfx"]);
    assert_eq!(
        (ok, text.as_str()),
        (
            false,
            "SURVIVED weak.rsfx:3 clamp: `{ if n > most { most } else { n } }` -> `{ 0 }` (1 more on this line)
SURVIVED weak.rsfx:4 clamp: `n > most` -> `true` (1 more on this line)
4 MUTANT(S): 2 SURVIVED, 2 NOT RUN
"
        )
    );
    let (ok, text) = mutate(&dir, &["strong.rsfx"]);
    assert_eq!((ok, text.as_str()), (true, "4 MUTANT(S): 4 DETECTED\n"));
    // Only the generated files were written.
    let source = std::fs::read_to_string(dir.join("weak.rsfx")).unwrap();
    assert_eq!(source, WEAK);
}

#[test]
fn json_has_every_mutant_and_is_the_same_on_every_run() {
    let dir = write("json", &[("weak.rsfx", WEAK)]);
    let (ok, report) = mutate_json(&dir, &["weak.rsfx"]);
    let body = "{\n    if n > most { most } else { n }\n}";
    assert!(!ok);
    assert_eq!(
        outcomes(&report),
        [
            format!("clamp: {body} -> {{ 0 }} = SURVIVED"),
            format!("clamp: {body} -> {{ 1 }} = NOT RUN"),
            "clamp: n > most -> true = SURVIVED".to_string(),
            "clamp: n > most -> false = NOT RUN".to_string(),
        ]
    );
    assert_eq!(report["ok"], false);
    assert_eq!(report["baseline"], Value::Null);
    assert_eq!(report["mutants"][2]["file"], "weak.rsfx");
    assert_eq!(report["mutants"][2]["line"], 4);
    assert_eq!(mutate_json(&dir, &["weak.rsfx"]), (ok, report));
}

#[test]
fn each_outcome_other_than_survived_is_reported_and_does_not_fail() {
    let source = r#"
pub fn count(n: u8) -> u32
    ensures result == u32::from(n)
{
    let mut at = 0;
    while at < u32::from(n) {
        at += 1;
    }
    at
}
pub fn joined() -> String
    ensures result == "ab"
{
    "a".to_string() + "b"
}
fn never(n: u32) -> bool { n > 1 }
#[cfg(not(any(unix, windows)))]
pub fn elsewhere() -> bool ensures result { true }
"#;
    let dir = write("outcomes", &[("main.rsfx", source)]);
    let (ok, report) = mutate_json(&dir, &["main.rsfx", "--timeout", "3"]);
    let all = outcomes(&report);
    let has = |end: &str| all.iter().any(|one| one.ends_with(end));
    assert!(ok, "{all:#?}");
    assert!(has("at += 1; ->  = TIMEOUT"), "{all:#?}");
    assert!(
        has("at < u32::from(n) -> at <= u32::from(n) = DETECTED"),
        "{all:#?}"
    );
    assert!(
        has("\"a\".to_string() + \"b\" -> \"a\".to_string() - \"b\" = COMPILE ERROR"),
        "{all:#?}"
    );
    let uncovered = all.iter().filter(|one| one.ends_with("NO COVERAGE"));
    assert_eq!(
        uncovered.collect::<Vec<_>>(),
        [
            "never: { n > 1 } -> { true } = NO COVERAGE",
            "never: { n > 1 } -> { false } = NO COVERAGE",
            "never: n > 1 -> n >= 1 = NO COVERAGE",
            "elsewhere: { true } -> { false } = NO COVERAGE",
        ]
    );
    for one in report["mutants"].as_array().unwrap() {
        match one["outcome"].as_str().unwrap() {
            "DETECTED" => assert_eq!(one["failed_tests"], serde_json::json!([one["function"]])),
            "COMPILE ERROR" => assert_eq!(one["diagnostics"][0]["code"], "E0369", "{one}"),
            _ => {}
        }
    }
}

#[test]
fn a_mutant_is_tested_with_the_inputs_of_the_unchanged_program() {
    // `if false` removes the only 4242 of `bonus`.
    let source = "fn is_special(n: u32) -> bool { n == 4242 }
pub fn bonus(n: u32) -> u32
    ensures (result == 7) == is_special(n)
{
    if n == 4242 { 7 } else { 0 }
}
";
    let dir = write("literal", &[("main.rsfx", source)]);
    let (ok, text) = mutate(&dir, &["main.rsfx"]);
    assert_eq!((ok, text.as_str()), (true, "7 MUTANT(S): 7 DETECTED\n"));
}

#[test]
fn a_const_fn_is_covered_if_a_test_or_a_constant_calls_it() {
    let source = "const fn in_test(n: u32) -> u32 { n }
const fn in_const(n: u32) -> u32 { n }
const fn unused(n: u32) -> u32 { n }
const TOP: u32 = in_const(3);
pub fn small(n: u32) -> u32
    ensures result <= 20 + TOP
{
    in_test(n).min(20)
}
";
    let dir = write("constant", &[("main.rsfx", source)]);
    let (ok, report) = mutate_json(&dir, &["main.rsfx", "--only", "n_"]);
    assert!(!ok);
    assert_eq!(
        outcomes(&report),
        [
            "in_test: { n } -> { 0 } = SURVIVED",
            "in_test: { n } -> { 1 } = NOT RUN",
            "in_const: { n } -> { 0 } = SURVIVED",
            "in_const: { n } -> { 1 } = NOT RUN",
        ]
    );
    let (ok, text) = mutate(&dir, &["main.rsfx", "--only", "unused"]);
    assert_eq!(
        (ok, text.as_str()),
        (
            true,
            "NO COVERAGE main.rsfx:3 unused: `{ n }` -> `{ 0 }`
NO COVERAGE main.rsfx:3 unused: `{ n }` -> `{ 1 }`
2 MUTANT(S): 2 NO COVERAGE
"
        )
    );
}

#[test]
fn functions_in_traits_and_impls_are_covered_by_the_tests_that_call_them() {
    let source = r#"
use std::fmt;
pub struct Level(pub u32);
impl fmt::Display for Level {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.0 > 3 { f.write_str("high") } else { f.write_str("low") }
    }
}
impl From<u32> for Level {
    fn from(n: u32) -> Level { Level(n + 1) }
}
#[effect]
trait Store {
    fn get(&self) -> u32;
    fn twice(&self) -> u32 { self.get() + self.get() }
}
#[mock(Store)]
pub struct Memory { pub n: u16 }
impl Store for Memory { fn get(&self) -> u32 { u32::from(self.n) } }
pub fn stored() -> u32
    with { Store }
    ensures result % 2 == 0
{
    Store::twice()
}
pub fn level(n: u16) -> u32
    ensures result > u32::from(n)
{
    Level::from(u32::from(n)).0
}
"#;
    let dir = write("traits", &[("main.rsfx", source)]);
    let (ok, report) = mutate_json(&dir, &["main.rsfx"]);
    let all = outcomes(&report);
    assert!(!ok);
    assert!(
        all.contains(&"Level::from: n + 1 -> n - 1 = DETECTED".to_string()),
        "{all:#?}"
    );
    // `ensures` accepts every even number.
    assert!(
        all.contains(&"Store::twice: { self.get() + self.get() } -> { 0 } = SURVIVED".to_string()),
        "{all:#?}"
    );
    assert!(
        !all.iter()
            .any(|one| one.contains("fmt") || one.ends_with("NO COVERAGE")),
        "{all:#?}"
    );
}

#[test]
fn nothing_is_mutated_if_the_unchanged_program_fails() {
    let source = "pub fn more(n: u8) -> u8 ensures result > n { n }\n";
    let dir = write("failing", &[("main.rsfx", source)]);
    let (ok, text) = mutate(&dir, &["main.rsfx"]);
    assert!(!ok && text.contains("FAILED more ("), "{text}");
    assert!(!text.contains("MUTANT"), "{text}");
    let (ok, report) = mutate_json(&dir, &["main.rsfx"]);
    assert!(!ok);
    assert_eq!(report["mutants"], serde_json::json!([]));
    assert_eq!(report["baseline"]["ok"], false);
    // An error of the checks, too.
    let source = "pub fn loud(n: u8) -> u8 ensures result == n { println!(\"x\"); n }\n";
    let dir = write("rejected", &[("main.rsfx", source)]);
    let (ok, text) = mutate(&dir, &["main.rsfx"]);
    assert!(!ok && text.starts_with("error[E0101]"), "{text}");
}

#[test]
fn only_selects_functions_and_a_program_without_mutants_passes() {
    let source = "mod page {
    pub struct Page(pub u8);
    impl Page {
        pub fn is_first(&self) -> bool ensures result == (self.0 == 0) { self.0 == 0 }
        pub fn is_last(&self) -> bool ensures result == (self.0 > 8) { self.0 > 8 }
    }
}
";
    let dir = write(
        "only",
        &[("main.rsfx", source), ("none.rsfx", "struct S;\n")],
    );
    let (ok, report) = mutate_json(&dir, &["main.rsfx", "--only", "page::Page::is_f"]);
    assert!(ok);
    assert_eq!(
        outcomes(&report),
        [
            "page::Page::is_first: { self.0 == 0 } -> { true } = DETECTED",
            "page::Page::is_first: { self.0 == 0 } -> { false } = DETECTED",
            "page::Page::is_first: self.0 == 0 -> self.0 != 0 = DETECTED",
        ]
    );
    let (ok, text) = mutate(&dir, &["main.rsfx", "--only", "Pgae"]);
    assert!(
        !ok && text.contains("no function with a mutant has `Pgae` in its name"),
        "{text}"
    );
    let (ok, text) = mutate(&dir, &["none.rsfx"]);
    assert_eq!((ok, text.as_str()), (true, "NO MUTANTS\n"));
}

#[test]
fn a_file_of_two_modules_and_a_dependency_are_supported() {
    let manifest = "[package]\nname = \"own\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\nhelper = { path = \"helper\" }\n";
    let helper =
        "[package]\nname = \"helper\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[workspace]\n";
    let shared = "pub fn is_big(n: u8) -> bool ensures result == (n > helper::limit()) { n > helper::limit() }\n";
    let files = [
        ("Cargo.toml", manifest),
        ("helper/Cargo.toml", helper),
        ("helper/src/lib.rs", "pub fn limit() -> u8 { 3 }\n"),
        ("shared.rsfx", shared),
        (
            "main.rsfx",
            "#[path = \"shared.rsfx\"]\nmod one;\n#[path = \"./shared.rsfx\"]\nmod two;\n",
        ),
    ];
    let dir = write("modules", &files);
    let args = ["main.rsfx", "--manifest-path", "Cargo.toml"];
    let (ok, report) = mutate_json(&dir, &args);
    assert!(ok);
    let body = "{ n > helper::limit() }";
    assert_eq!(
        outcomes(&report),
        [
            format!("one::is_big: {body} -> {{ true }} = DETECTED"),
            format!("one::is_big: {body} -> {{ false }} = DETECTED"),
            "one::is_big: n > helper::limit() -> n >= helper::limit() = DETECTED".to_string(),
        ]
    );
    // Both modules have the change.
    let failed = &report["mutants"][2]["failed_tests"];
    assert_eq!(*failed, serde_json::json!(["one::is_big", "two::is_big"]));
}

/// The running processes of the binary at this path, by their ids.
#[cfg(target_os = "linux")]
fn processes_of(binary: &str) -> Vec<String> {
    let entries = std::fs::read_dir("/proc").unwrap().flatten();
    let entries = entries.filter(|entry| {
        // A process may end meanwhile.
        let command = std::fs::read(entry.path().join("cmdline")).unwrap_or_default();
        String::from_utf8_lossy(&command).starts_with(binary)
    });
    entries
        .map(|entry| entry.file_name().to_string_lossy().into_owned())
        .collect()
}

#[cfg(target_os = "linux")]
#[test]
fn an_interrupted_run_leaves_the_source_and_no_process() {
    use std::time::{Duration, Instant};

    // Without its statement, the loop does not end.
    let source = "pub struct Count(pub u8);
pub fn count(n: u8) -> Count
    ensures result.0 == n
{
    let mut at = 0;
    while at != n {
        at += 1;
    }
    Count(at)
}
";
    let dir = write("interrupted", &[("looping.rsfx", source)]);
    let work = dir.join("work");
    let work = work.to_str().unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_rsfx"));
    command
        .current_dir(&dir)
        .args(["mutate", "looping.rsfx", "--timeout", "4"])
        .args(["--work-dir", work])
        .stdout(std::process::Stdio::null());
    let mut run = command.spawn().unwrap();
    let binary = format!("{work}/looping_mutant.bin");
    // The process of the loop is the one that is still there after a while.
    let looping = loop {
        assert!(run.try_wait().unwrap().is_none(), "no process looped");
        let before = processes_of(&binary);
        std::thread::sleep(Duration::from_millis(1000));
        let after = processes_of(&binary);
        if let Some(same) = before.into_iter().find(|one| after.contains(one)) {
            break same;
        }
    };
    run.kill().unwrap();
    run.wait().unwrap();
    let killed = Instant::now();
    while processes_of(&binary).contains(&looping) {
        assert!(killed.elapsed() < Duration::from_secs(30), "it still runs");
        std::thread::sleep(Duration::from_millis(100));
    }
    let after = std::fs::read_to_string(dir.join("looping.rsfx")).unwrap();
    assert_eq!(after, source);
}
