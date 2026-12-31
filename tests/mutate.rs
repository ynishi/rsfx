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
            "NO COVERAGE main.rsfx:3 unused: no test calls it (2 mutants)
2 MUTANT(S): 2 NO COVERAGE
"
        )
    );
}

#[test]
fn a_function_that_no_test_calls_has_one_line() {
    let source = "fn one(n: u32) -> T { T(n > 1) }
fn two(n: u32) -> bool {
    n > 1 &&
        n < 9
}
struct T(bool);
pub fn tested(n: u32) -> u32 ensures result == n { n }
fn main() { one(1); two(2); }
";
    let dir = write("uncovered", &[("main.rsfx", source)]);
    let (ok, text) = mutate(&dir, &["main.rsfx"]);
    assert_eq!(
        (ok, text.as_str()),
        (
            true,
            "NO COVERAGE main.rsfx:1 one: no test calls it (1 mutant)
NO COVERAGE main.rsfx:2 two: no test calls it (5 mutants)
8 MUTANT(S): 2 DETECTED, 6 NO COVERAGE
"
        )
    );
}

/// Of a user-defined mutant.
fn mutant(name: &str, file: &str, replace: &str, with: &str) -> String {
    format!(
        "[[mutant]]\nname = \"{name}\"\nfile = \"{file}\"\nreplace = '''{replace}'''\nwith = '''{with}'''\n"
    )
}

#[test]
fn a_user_defined_mutant_survives_a_weak_contract_only() {
    let strong = WEAK.replace("result <= most", "result == n.min(most)");
    let name = "the else branch returns 0";
    let of = |file: &str| mutant(name, file, "else { n }", "else { 0 }");
    let files = [
        ("src/weak.rsfx", WEAK),
        ("src/strong.rsfx", &strong),
        ("weak.toml", &of("weak.rsfx")),
        ("strong.toml", &of("./strong.rsfx")),
    ];
    let dir = write("user-defined", &files);
    let args = [
        "src/weak.rsfx",
        "--mutants",
        "weak.toml",
        "--only",
        "branch",
    ];
    let (ok, text) = mutate(&dir, &args);
    assert_eq!(
        (ok, text.as_str()),
        (
            false,
            "SURVIVED src/weak.rsfx:4 clamp: `else { n }` -> the else branch returns 0
1 MUTANT(S): 1 SURVIVED
"
        )
    );
    // Without `--only`, it is the last one, and a survivor of its line does not skip it.
    let (_, report) = mutate_json(&dir, &args[..3]);
    let all = report["mutants"].as_array().unwrap();
    assert_eq!(all.len(), 5);
    assert_eq!(all[4]["name"], name);
    assert_eq!(all[4]["outcome"], "SURVIVED");
    assert_eq!(all[0]["name"], Value::Null);
    let (ok, text) = mutate(&dir, &["src/strong.rsfx", "--mutants", "strong.toml"]);
    assert_eq!((ok, text.as_str()), (true, "5 MUTANT(S): 5 DETECTED\n"));
}

#[test]
fn an_error_in_the_mutants_file_is_reported_before_anything_runs() {
    let error = |name: &str, toml: &str| {
        // A failure of the program itself would be reported first if it was run.
        let failing = WEAK.replace("result <= most", "result > most");
        let files = [("main.rsfx", failing.as_str()), ("mutants.toml", toml)];
        let dir = write(&format!("mutants-{name}"), &files);
        let args = ["main.rsfx", "--mutants", "mutants.toml", "--only", "clamp"];
        let (ok, text) = mutate(&dir, &args);
        assert!(!ok && !text.contains("FAILED"), "{text}");
        text
    };
    let text = error(
        "twice",
        &mutant("no upper bound", "main.rsfx", "> most", "> n"),
    );
    assert!(
        text.contains("mutant `no upper bound`: the text to replace occurs 2 times"),
        "{text}"
    );
    let text = error("absent", &mutant("gone", "main.rsfx", "least", "n"));
    assert!(
        text.contains("mutant `gone`: the text to replace occurs 0 times"),
        "{text}"
    );
    let text = error("file", &mutant("other", "lib.rsfx", "n", "m"));
    assert!(
        text.contains("mutant `other`: `lib.rsfx` is not a file of the program"),
        "{text}"
    );
    let text = error(
        "key",
        &format!("{}line = 3\n", mutant("m", "main.rsfx", "a", "b")),
    );
    assert!(
        text.contains("mutants.toml") && text.contains("unknown field `line`"),
        "{text}"
    );
    let by = format!(
        "{}detected_by = \"rustc\"\n",
        mutant("m", "main.rsfx", "a", "b")
    );
    let text = error("detected-by", &by);
    assert!(text.contains("unknown variant `rustc`"), "{text}");
    let text = error(
        "reason",
        "[[equivalent]]\nfile = \"main.rsfx\"\nreplace = \"n > most\"\nwith = \"true\"\n",
    );
    assert!(text.contains("missing field `reason`"), "{text}");
}

#[test]
fn a_user_defined_mutant_fails_if_it_could_not_be_tested() {
    let source = "pub fn count(n: u8) -> u32
    ensures result == u32::from(n)
{
    let mut at = 0;
    while at < u32::from(n) {
        at += 1;
    }
    at
}
fn never(n: u32) -> u32 { n * 3 }
const fn never_const(n: u32) -> u32 { n * 5 }
pub struct Even(u32);
#[property]
fn is_even(n: u16) -> bool { u32::from(n) * 2 % 2 == 0 }
";
    let toml = [
        mutant("endless", "main.rsfx", "at += 1;", ""),
        mutant("no type", "main.rsfx", "= 0;", "= \"\";"),
        mutant(
            "no syntax",
            "main.rsfx",
            "u32::from(n) {",
            "u32::from(n) {{",
        ),
        mutant("uncalled", "main.rsfx", "n * 3", "n * 4"),
        mutant("uncalled const", "main.rsfx", "n * 5", "n * 6"),
        mutant("a type", "main.rsfx", "Even(u32)", "Even(u64)"),
        mutant("a property", "main.rsfx", "* 2 % 2", "* 3 % 2"),
        mutant(
            "a contract",
            "main.rsfx",
            "result == u32::from(n)",
            "result != 3",
        ),
    ];
    let dir = write(
        "untested",
        &[("main.rsfx", source), ("mutants.toml", &toml.concat())],
    );
    let args = ["main.rsfx", "--mutants", "mutants.toml", "--timeout", "4"];
    let run = |only: &str| {
        let (ok, report) = mutate_json(&dir, &[&args[..], &["--only", only]].concat());
        let all = report["mutants"].as_array().unwrap();
        assert_eq!(all.len(), 1, "{only}: {all:#?}");
        (ok, all[0].clone())
    };
    for (only, outcome, function, passes) in [
        ("endless", "TIMEOUT", "count", true),
        ("no type", "COMPILE ERROR", "count", false),
        ("no syntax", "COMPILE ERROR", "count", false),
        ("uncalled const", "NO COVERAGE", "never_const", false),
        // No function body: it is run although no test needs the type.
        ("a type", "SURVIVED", "", false),
        ("a property", "DETECTED", "is_even", true),
        ("a contract", "DETECTED", "", true),
    ] {
        let (ok, one) = run(only);
        assert_eq!(ok, passes, "{only}: {one}");
        assert_eq!(one["outcome"], outcome, "{only}: {one}");
        assert_eq!(one["function"], function, "{only}");
    }
    let (ok, text) = mutate(&dir, &[&args[..], &["--only", "uncalled"]].concat());
    assert_eq!(
        (ok, text.as_str()),
        (
            false,
            "NO COVERAGE main.rsfx:10 never: `n * 3` -> uncalled
NO COVERAGE main.rsfx:11 never_const: `n * 5` -> uncalled const
2 MUTANT(S): 2 NO COVERAGE
"
        )
    );
    // A name that selects nothing.
    let (ok, text) = mutate(&dir, &[&args[..], &["--only", "Pgae"]].concat());
    assert!(
        !ok && text.contains("and neither has a user-defined mutant"),
        "{text}"
    );
}

#[test]
fn a_mutant_without_a_test_runner_does_not_stop_the_others() {
    let source = "#[effect]
trait Store {
    fn get(&self) -> u32;
}
#[mock(Store)]
pub struct Memory { pub n: u16 }
impl Store for Memory { fn get(&self) -> u32 { u32::from(self.n) } }
#[property(cases = 50)]
fn small() -> bool
    with { Store }
{
    Store::get() < 65_536
}
";
    let toml = [
        mutant("no mock", "main.rsfx", "#[mock(Store)]\n", ""),
        mutant("no number", "main.rsfx", "cases = 50", "cases = many"),
        mutant("no option", "main.rsfx", "cases = 50", "case = 50"),
        mutant("too small", "main.rsfx", "< 65_536", "< 3"),
    ];
    let files = [("main.rsfx", source), ("mutants.toml", &toml.concat())];
    let dir = write("no-runner", &files);
    let args = ["main.rsfx", "--mutants", "mutants.toml"];
    let (ok, report) = mutate_json(&dir, &args);
    assert!(!ok);
    let all = report["mutants"].as_array().unwrap();
    let mine: Vec<&Value> = all.iter().filter(|one| one["name"].is_string()).collect();
    let [mock, number, option, small] = mine.as_slice() else {
        panic!("{report}");
    };
    for (one, error) in [
        (mock, "property `small` has effect `Store`"),
        (number, "invalid digit found in string"),
        (option, "unknown `#[property(...)]` option `case`"),
    ] {
        assert_eq!(one["outcome"], "COMPILE ERROR", "{one}");
        assert!(one["stderr"].as_str().unwrap().starts_with(error), "{one}");
    }
    assert_eq!(small["outcome"], "DETECTED", "{small}");
    let (ok, text) = mutate(&dir, &args);
    assert!(
        !ok && text.contains("-> no number: invalid digit found in string\n"),
        "{text}"
    );
}

#[test]
fn a_number_that_a_mutant_adds_is_an_input_of_its_tests() {
    let source = "pub fn same(n: u32) -> u32
    ensures result == n
{
    n
}
";
    let wrong = "    if n == 77_123_456 { return 0; }\n    n\n}";
    let toml = mutant("one number", "main.rsfx", "    n\n}", wrong);
    let files = [("main.rsfx", source), ("mutants.toml", &toml)];
    let dir = write("added-literal", &files);
    let args = ["main.rsfx", "--mutants", "mutants.toml"];
    let (ok, text) = mutate(&dir, &args);
    assert_eq!((ok, text.as_str()), (true, "3 MUTANT(S): 3 DETECTED\n"));
}

#[test]
fn a_mutant_for_check_is_detected_if_check_rejects_it() {
    let source = "#[no_swallow]
mod store {
    pub fn save(n: u32) -> Result<u32, String> { Ok(n) }
    pub fn twice(n: u32) -> Result<u32, String>
        ensures result == Ok(n)
    {
        save(n)?;
        save(n)
    }
    pub fn is_big(n: u32) -> bool ensures result == (n > 3) { n > 3 }
}
";
    let for_check = |name: &str, replace: &str, with: &str| {
        let written = mutant(name, "main.rsfx", replace, with);
        format!("{written}detected_by = \"check\"\n")
    };
    let toml = [
        for_check("prints", "save(n)?;", "println!(\"{n}\");"),
        for_check("swallows", "save(n)?;", "let _ = save(n);"),
        for_check("saves once", "save(n)?;", ""),
        for_check("no syntax", "save(n)?;", "save(n?;"),
    ];
    let files = [("main.rsfx", source), ("mutants.toml", &toml.concat())];
    let dir = write("for-check", &files);
    let args = ["main.rsfx", "--mutants", "mutants.toml", "--only"];
    let run = |only: &str| {
        let (ok, report) = mutate_json(&dir, &[&args[..], &[only]].concat());
        (ok, report["mutants"][0].clone())
    };
    for (only, code) in [("prints", "E0101"), ("swallows", "E0408")] {
        let (ok, one) = run(only);
        assert!(ok, "{one}");
        assert_eq!(one["outcome"], "DETECTED", "{one}");
        assert_eq!(one["diagnostics"][0]["code"], code, "{one}");
        assert_eq!(one["failed_tests"], serde_json::json!([]));
    }
    let (ok, one) = run("saves once");
    assert_eq!((ok, &one["outcome"]), (false, &Value::from("SURVIVED")));
    let (ok, one) = run("no syntax");
    assert_eq!(
        (ok, &one["outcome"]),
        (false, &Value::from("COMPILE ERROR"))
    );

    // `rsfx test` does not see the function of another platform, and `rsfx check` rejects it.
    let elsewhere = "#[cfg(not(any(unix, windows)))]\nfn elsewhere() { println!(\"\"); }\n";
    let files = [
        ("main.rsfx", &*format!("{source}{elsewhere}")),
        ("mutants.toml", &toml.concat()),
    ];
    let dir = write("for-check-failing", &files);
    let (ok, report) = mutate_json(&dir, &[&args[..], &["prints"]].concat());
    assert!(!ok);
    assert_eq!(report["mutants"], serde_json::json!([]));
    assert_eq!(
        report["baseline"]["diagnostics"][0]["code"], "E0101",
        "{report}"
    );
    // No check is needed without such a mutant.
    let (ok, report) = mutate_json(&dir, &["main.rsfx", "--only", "is_big"]);
    assert!(ok && report["baseline"] == Value::Null, "{report}");
}

#[test]
fn an_equivalent_mutant_is_excluded_with_its_reason() {
    let source = "pub fn price(total: u32) -> u64
    ensures result == u64::from(total) * 3
{
    if total == 0 { 0 } else { u64::from(total) * 3 }
}
";
    let equivalent = |replace: &str| {
        format!(
            "[[equivalent]]\nfile = \"main.rsfx\"\nreplace = \"{replace}\"\nwith = \"false\"\nreason = \"the other branch also returns 0\"\n"
        )
    };
    let files = [
        ("main.rsfx", source),
        ("mutants.toml", &equivalent("total == 0")),
        ("stale.toml", &equivalent("total == 1")),
    ];
    let dir = write("equivalent", &files);
    let (ok, text) = mutate(&dir, &["main.rsfx"]);
    assert!(!ok && text.contains("`total == 0` -> `false`"), "{text}");
    let args = ["main.rsfx", "--mutants", "mutants.toml"];
    let (ok, text) = mutate(&dir, &args);
    assert_eq!(
        (ok, text.as_str()),
        (true, "5 MUTANT(S): 4 DETECTED, 1 EQUIVALENT\n")
    );
    let (_, report) = mutate_json(&dir, &args);
    let all = report["mutants"].as_array().unwrap();
    let excluded = all
        .iter()
        .find(|one| one["outcome"] == "EQUIVALENT")
        .unwrap();
    assert_eq!(excluded["reason"], "the other branch also returns 0");
    let (ok, text) = mutate(&dir, &["main.rsfx", "--mutants", "stale.toml"]);
    assert!(
        !ok && text
            .contains("the equivalent mutant of `total == 1`: the text to replace occurs 0 times"),
        "{text}"
    );
}

#[test]
fn a_diff_limits_the_built_in_mutants() {
    let main = "mod page;
pub fn is_big(n: u32) -> bool
    ensures result == (n > 5)
{
    n > 5
}
pub fn half(n: u32) -> u32
    ensures result == n / 2
{
    n / 2
}
";
    let page = "pub fn next(n: u8) -> u16
    ensures result == u16::from(n) + 1
{
    u16::from(n) + 1
}
";
    let page_changed = "diff --git a/src/page.rsfx b/src/page.rsfx
--- a/src/page.rsfx
+++ b/src/page.rsfx
@@ -4 +4 @@
-    u16::from(n)
+    u16::from(n) + 1
";
    let contract_changed = "diff --git a/README.md b/README.md
--- a/README.md
+++ b/README.md
@@ -1 +1 @@
-old
+new
--- a/src/main.rsfx
+++ b/src/main.rsfx
@@ -8 +8 @@
-    ensures result <= n
+    ensures result == n / 2
";
    let files = [
        ("src/main.rsfx", main),
        ("src/page.rsfx", page),
        ("page.diff", page_changed),
        ("both.diff", &format!("{page_changed}{contract_changed}")),
        ("stale.diff", &page_changed.replace("+ 1", "+ 2")),
        ("empty.diff", ""),
        (
            "mutants.toml",
            &mutant("mine", "main.rsfx", "    n > 5", "    n > 6"),
        ),
    ];
    let dir = write("in-diff", &files);
    let functions = |args: &[&str]| -> Vec<String> {
        let (ok, report) = mutate_json(&dir, &[&["src/main.rsfx"], args].concat());
        assert!(ok, "{report}");
        let all = report["mutants"].as_array().unwrap().iter();
        all.map(|one| one["function"].as_str().unwrap().to_string())
            .collect()
    };
    assert_eq!(functions(&["--in-diff", "page.diff"]), ["page::next"; 3]);
    assert_eq!(
        functions(&["--in-diff", "both.diff"]),
        [
            "page::next",
            "page::next",
            "page::next",
            "half",
            "half",
            "half"
        ]
    );
    // The user-defined ones do not depend on the diff.
    let args = ["--in-diff", "empty.diff", "--mutants", "mutants.toml"];
    assert_eq!(functions(&args), ["is_big"]);
    let (ok, text) = mutate(&dir, &["src/main.rsfx", "--in-diff", "empty.diff"]);
    assert_eq!((ok, text.as_str()), (true, "NO MUTANTS\n"));
    let (ok, text) = mutate(&dir, &["src/main.rsfx", "--in-diff", "stale.diff"]);
    assert!(
        !ok && text.contains("the diff is of another version of `src/page.rsfx`: its line 4 is"),
        "{text}"
    );

    // From the standard input, in the directory of the program.
    let mut command = mutate_command(&dir.join("src"), &["main.rsfx", "--in-diff", "-"]);
    let diff = std::fs::File::open(dir.join("page.diff")).unwrap();
    let out = command.stdin(diff).output().unwrap();
    assert_eq!(
        String::from_utf8(out.stdout).unwrap(),
        "3 MUTANT(S): 3 DETECTED\n"
    );
}

#[test]
fn a_diff_of_a_file_with_the_same_name_in_another_directory_is_skipped() {
    let lib = "pub fn is_big(n: u32) -> bool ensures result == (n > 5) { n > 5 }\n";
    let other = "pub fn other() {}\n";
    let diff = |path: &str, line: &str| {
        format!(
            "diff --git a/{path} b/{path}\n--- a/{path}\n+++ b/{path}\n@@ -1 +1 @@\n-old\n+{line}"
        )
    };
    let files = [
        ("lib.rsfx", other),
        ("crates/a/lib.rsfx", lib),
        ("crates/b/lib.rsfx", other),
        ("a.diff", &diff("crates/a/lib.rsfx", lib)),
        ("b.diff", &diff("crates/b/lib.rsfx", other)),
        ("root.diff", &diff("lib.rsfx", other)),
    ];
    let dir = write("same-name", &files);
    let in_a = dir.join("crates/a");
    let elsewhere = dir.join("crates/b");
    let absolute = in_a.join("lib.rsfx");
    let absolute = absolute.to_str().unwrap();
    let (none, all) = ("NO MUTANTS\n", "3 MUTANT(S): 3 DETECTED\n");
    for (from, file, diff, expected) in [
        (&in_a, "lib.rsfx", "b.diff", none),
        (&in_a, "lib.rsfx", "a.diff", all),
        (&dir, "crates/a/lib.rsfx", "a.diff", all),
        (&dir, "crates/a/lib.rsfx", "root.diff", none),
        (&elsewhere, absolute, "a.diff", all),
        (&elsewhere, absolute, "b.diff", none),
    ] {
        let diff = dir.join(diff);
        let (ok, text) = mutate(from, &[file, "--in-diff", diff.to_str().unwrap()]);
        assert_eq!((ok, text.as_str()), (true, expected), "{from:?} {diff:?}");
    }
    // The path of the diff also exists in this directory, and the lines differ.
    let diff = dir.join("root.diff");
    let args = ["lib.rsfx", "--in-diff", diff.to_str().unwrap()];
    let (ok, text) = mutate(&in_a, &args);
    assert!(
        !ok && text.contains("run `rsfx` in the directory that the paths of the diff are"),
        "{text}"
    );
}

/// The code blocks in the section of the guide on mutation testing, in their order.
fn guide_blocks(language: &str) -> Vec<String> {
    let guide = include_str!("../site/content/docs/contracts-and-testing.md");
    let (_, section) = guide.split_once("\n## Mutation testing").unwrap();
    let section = section.split("\n## ").next().unwrap();
    let start = format!("```{language}\n");
    let blocks = section.split(&start).skip(1);
    blocks
        .map(|block| block.split("```").next().unwrap().to_string())
        .collect()
}

#[test]
fn the_guide_shows_the_output_of_its_examples() {
    let programs = guide_blocks("rust");
    let outputs = guide_blocks("text");
    let mutants = guide_blocks("toml");
    let [weak, price] = programs.as_slice() else {
        panic!("{programs:#?}");
    };
    assert_eq!(weak, WEAK);
    let strong = WEAK.replace("result <= most", "result == n.min(most)");
    let user_defined = mutants[0].split("[[equivalent]]").next().unwrap();
    let files = [
        ("clamp.rsfx", WEAK),
        ("price.rsfx", price),
        ("strong/clamp.rsfx", &strong),
        ("strong/mutants.toml", user_defined),
        ("mutants.toml", user_defined),
        ("equivalent.toml", &mutants[0][user_defined.len()..]),
    ];
    let dir = write("guide", &files);
    assert_eq!(mutate(&dir, &["clamp.rsfx"]), (false, outputs[0].clone()));
    let (ok, text) = mutate(&dir, &["strong/clamp.rsfx"]);
    assert_eq!((ok, text.as_str()), (true, "4 MUTANT(S): 4 DETECTED\n"));
    let args = ["clamp.rsfx", "--mutants", "mutants.toml"];
    let (_, text) = mutate(&dir, &args);
    let line = outputs[1].trim_end();
    assert!(text.lines().any(|one| one == line), "{line}: {text}");
    let args = ["strong/clamp.rsfx", "--mutants", "strong/mutants.toml"];
    assert!(mutate(&dir, &args).0);
    assert!(!mutate(&dir, &["price.rsfx"]).0);
    assert!(mutate(&dir, &["price.rsfx", "--mutants", "equivalent.toml"]).0);
}

#[test]
fn the_tests_of_the_generator_example_detect_every_mutant() {
    let example = include_str!("../examples/custom_generator.rsfx");
    let dir = write("example", &[("custom_generator.rsfx", example)]);
    let (ok, report) = mutate_json(&dir, &["custom_generator.rsfx"]);
    let all = outcomes(&report);
    assert!(
        ok && all.len() > 3 && all.iter().all(|one| one.ends_with("= DETECTED")),
        "{all:#?}"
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
