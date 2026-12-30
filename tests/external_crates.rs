use std::process::Command;

fn rsfx_bin() -> &'static str {
    env!("CARGO_BIN_EXE_rsfx")
}

#[test]
fn checks_runs_and_tests_program_using_external_crates_via_manifest_path() {
    let dir = std::path::Path::new("target/rsfx-test-external-crates");
    std::fs::create_dir_all(dir).unwrap();

    // 1. Library check using external proc-macro (`serde::Serialize`) and `serde_json`
    let lib_file = dir.join("lib_serde.rsfx");
    std::fs::write(
        &lib_file,
        r#"
use serde::Serialize;

#[derive(Serialize)]
pub struct Payload {
    pub id: u64,
    pub label: String,
}

pub fn encode(id: u64) -> String with {} {
    let p = Payload {
        id,
        label: "ok".to_string(),
    };
    serde_json::to_string(&p).unwrap()
}
"#,
    )
    .unwrap();

    let check_out = Command::new(rsfx_bin())
        .args([
            "--work-dir",
            "target/rsfx-test-external-crates",
            "--manifest-path",
            "Cargo.toml",
            "check",
            lib_file.to_str().unwrap(),
        ])
        .output()
        .expect("run rsfx check with --manifest-path");
    assert!(
        check_out.status.success(),
        "lib check failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&check_out.stdout),
        String::from_utf8_lossy(&check_out.stderr)
    );

    // 2. Run binary + PBT using `serde_json`
    let bin_file = dir.join("bin_serde.rsfx");
    std::fs::write(
        &bin_file,
        r#"
use serde::Serialize;

#[derive(Serialize)]
struct Item {
    n: u64,
}

#[property(cases = 20, seed = 1)]
fn json_roundtrip_contains_number(n: u64) -> bool with {} {
    let s = serde_json::to_string(&Item { n }).unwrap();
    s.contains(&n.to_string())
}

fn main() with { Console } {
    let s = serde_json::to_string(&Item { n: 42 }).unwrap();
    println!("{}", s);
}
"#,
    )
    .unwrap();

    let run_out = Command::new(rsfx_bin())
        .args([
            "--work-dir",
            "target/rsfx-test-external-crates",
            "--manifest-path",
            "Cargo.toml",
            "run",
            bin_file.to_str().unwrap(),
        ])
        .output()
        .expect("run rsfx run with --manifest-path");
    assert!(
        run_out.status.success(),
        "run failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&run_out.stdout),
        String::from_utf8_lossy(&run_out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&run_out.stdout).trim(),
        "{\"n\":42}"
    );

    let test_out = Command::new(rsfx_bin())
        .args([
            "--work-dir",
            "target/rsfx-test-external-crates",
            "--manifest-path",
            "Cargo.toml",
            "test",
            bin_file.to_str().unwrap(),
        ])
        .output()
        .expect("run rsfx test with --manifest-path");
    assert!(
        test_out.status.success(),
        "pbt test failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&test_out.stdout),
        String::from_utf8_lossy(&test_out.stderr)
    );
    assert!(String::from_utf8_lossy(&test_out.stdout).contains("ALL 1 PROPERTY TEST(S) PASSED"));
}

const HELPER: &str = "[package]\nname = \"helper\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\
    [features]\ndefault = [\"base\"]\nbase = []\nshared = []\nown = []\ndev = []\n";
const HELPER_LIB: &str = "pub fn on() -> String {\n    let all = [(\"base\", cfg!(feature = \"base\")), (\"shared\", cfg!(feature = \"shared\")), (\"own\", cfg!(feature = \"own\")), (\"dev\", cfg!(feature = \"dev\"))];\n    all.iter().filter(|one| one.1).map(|one| one.0).collect::<Vec<_>>().join(\" \")\n}\n";
const WORKSPACE_MANIFEST: &str = "[workspace]\nmembers = [\"member\", \"crates/helper\"]\nresolver = \"3\"\n\
    [workspace.package]\nedition = \"2021\"\n[workspace.dependencies]\n";

/// Runs `rsfx <command>` on a program of the package `member`, in a workspace that has a crate
/// `helper` in `crates/helper`. The arguments give the entries of `[workspace.dependencies]`, the
/// rest of the manifest of the member, and the program.
fn in_workspace(
    name: &str,
    shared: &str,
    member: &str,
    command: &str,
    program: &str,
) -> (bool, String) {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("workspaces")
        .join(name);
    let member = match member.contains("edition") {
        true => member.to_string(),
        false => format!("edition = \"2024\"\n{member}"),
    };
    for (file, text) in [
        ("Cargo.toml", format!("{WORKSPACE_MANIFEST}{shared}\n")),
        ("crates/helper/Cargo.toml", HELPER.to_string()),
        ("crates/helper/src/lib.rs", HELPER_LIB.to_string()),
        // The member has no Rust source files.
        (
            "member/Cargo.toml",
            format!("[package]\nname = \"member\"\nversion = \"0.1.0\"\n{member}\n"),
        ),
        ("member/main.rsfx", program.to_string()),
    ] {
        let path = dir.join(file);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }
    let out = Command::new(rsfx_bin())
        .current_dir(&dir)
        .args(["--work-dir", "work", "--manifest-path", "member/Cargo.toml"])
        .args([command, "member/main.rsfx"])
        .output()
        .unwrap();
    let text = [out.stdout, out.stderr].concat();
    (out.status.success(), String::from_utf8(text).unwrap())
}

/// Returns a program whose property test passes only if exactly these features of `helper` are
/// enabled.
fn with_features(helper: &str, on: &str) -> String {
    format!(
        "#[property(cases = 2)]\nfn has(n: u64) -> bool {{ n == n && {helper}::on() == \"{on}\" }}\nfn main() {{}}\n"
    )
}

#[test]
fn a_package_inherits_dependencies_of_its_workspace() {
    let plain = "helper = { path = \"crates/helper\" }";
    let off =
        "helper = { path = \"crates/helper\", default-features = false, features = [\"shared\"] }";
    let renamed = "other = { path = \"crates/helper\", package = \"helper\" }";
    for (name, shared, member, helper, on) in [
        (
            "dotted",
            plain,
            "[dependencies]\nhelper.workspace = true",
            "helper",
            "base",
        ),
        (
            "inline",
            plain,
            "[dependencies]\nhelper = { workspace = true }",
            "helper",
            "base",
        ),
        (
            "long",
            plain,
            "[dependencies.helper]\nworkspace = true",
            "helper",
            "base",
        ),
        (
            "features",
            off,
            "[dependencies]\nhelper = { workspace = true, features = [\"own\"] }",
            "helper",
            "shared own",
        ),
        (
            "optional",
            plain,
            "[dependencies]\nhelper = { workspace = true, optional = true }\n[features]\ndefault = [\"helper\"]",
            "helper",
            "base",
        ),
        (
            "renamed",
            renamed,
            "[dependencies]\nother.workspace = true",
            "other",
            "base",
        ),
        // Up to edition 2021, `cargo` ignores the `default-features` setting of the member.
        (
            "edition",
            plain,
            "edition.workspace = true\n[dependencies]\nhelper = { workspace = true, default-features = false }",
            "helper",
            "base",
        ),
        (
            "own",
            "",
            "[dependencies]\nhelper = { path = \"../crates/helper\" }",
            "helper",
            "base",
        ),
    ] {
        for command in ["check", "test"] {
            let (ok, text) =
                in_workspace(name, shared, member, command, &with_features(helper, on));
            assert!(ok, "{name} {command}: {text}");
        }
    }
}

#[test]
fn rsfx_test_includes_dev_dependencies() {
    let shared = "helper = { path = \"crates/helper\" }";
    let dev = "[dev-dependencies]\nhelper = { workspace = true, features = [\"dev\"] }";
    let (ok, text) = in_workspace(
        "dev",
        shared,
        dev,
        "test",
        &with_features("helper", "base dev"),
    );
    assert!(ok, "{text}");
    let (ok, text) = in_workspace("dev-check", shared, dev, "check", "fn main() {}\n");
    assert!(ok, "{text}");
    for (name, own) in [
        (
            "both",
            "helper = { workspace = true, features = [\"own\"] }",
        ),
        (
            "both-optional",
            "helper = { workspace = true, optional = true, features = [\"own\"] }",
        ),
    ] {
        let both = format!(
            "[dependencies]\n{own}\n{dev}\n[features]\ndefault = [{}]",
            if name == "both" { "" } else { "\"helper\"" }
        );
        let program = with_features("helper", "base own dev");
        let (ok, text) = in_workspace(name, shared, &both, "test", &program);
        assert!(ok, "{name}: {text}");
    }
}

#[test]
fn a_dependency_missing_from_the_workspace_is_named() {
    let member = "[dependencies]\nabsent.workspace = true";
    let (ok, text) = in_workspace("absent", "", member, "check", "fn main() {}\n");
    assert!(!ok, "{text}");
    assert!(
        text.contains("`absent`") && text.contains("workspaces/absent/Cargo.toml has no"),
        "{text}"
    );
}
