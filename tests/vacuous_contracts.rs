//! Vacuous contract warnings (`W0401`), `#[require_contracts]` enforcement (`E0403`),
//! `#[no_contract = "..."]` exemptions (`E0407` / `W0402`), and `rsfx test` `PASS` / `SMOKE`
//! separation.

use std::path::{Path, PathBuf};
use std::process::Command;

fn write(name: &str, text: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("vacuous_contracts")
        .join(name);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("main.rsfx"), text).unwrap();
    dir
}

fn rsfx(dir: &Path, args: &[&str]) -> (bool, String, String) {
    let mut full = vec!["--work-dir", "work"];
    full.extend_from_slice(args);
    let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .current_dir(dir)
        .args(full)
        .output()
        .unwrap();
    (
        out.status.success(),
        String::from_utf8(out.stdout).unwrap(),
        String::from_utf8(out.stderr).unwrap(),
    )
}

#[test]
fn vacuous_contracts_warn_without_failing_outside_require_contracts() {
    let src = r#"
fn a(x: i32) -> i32
    requires true
    ensures (true)
{ x }

fn b(x: i32) -> i32
    requires false
    ensures 1 == 1
{ x }

fn main() {}
"#;
    let dir = write("warn_only", src);

    let (ok, stdout, _) = rsfx(&dir, &["check", "main.rsfx"]);
    assert!(ok, "{stdout}");
    assert!(stdout.contains("warning[W0401] main.rsfx:3:"), "{stdout}");
    assert!(stdout.contains("warning[W0401] main.rsfx:4:"), "{stdout}");
    assert!(stdout.contains("warning[W0401] main.rsfx:8:"), "{stdout}");
    assert!(stdout.contains("warning[W0401] main.rsfx:9:"), "{stdout}");
    assert!(stdout.ends_with("OK\n"), "{stdout}");

    // `--json` carries explicit `"severity": "warning"` and `ok: true`.
    let (ok, json_out, _) = rsfx(&dir, &["check", "--json", "main.rsfx"]);
    assert!(ok, "{json_out}");
    let parsed: serde_json::Value = serde_json::from_str(&json_out).unwrap();
    assert_eq!(parsed["ok"], true);
    let diags = parsed["diagnostics"].as_array().unwrap();
    assert_eq!(diags.len(), 4, "{json_out}");
    for d in diags {
        assert_eq!(d["severity"], "warning");
        assert_eq!(d["code"], "W0401");
    }

    // `emit-rust` and `run` continue on warnings while reporting them on stderr.
    let (ok, emitted, stderr) = rsfx(&dir, &["emit-rust", "main.rsfx"]);
    assert!(ok, "{stderr}");
    assert!(stderr.contains("warning[W0401]"), "{stderr}");
    assert!(emitted.contains("fn a("), "{emitted}");

    let (ok, _, stderr) = rsfx(&dir, &["run", "main.rsfx"]);
    assert!(ok, "{stderr}");
    assert!(stderr.contains("warning[W0401]"), "{stderr}");
}

#[test]
fn vacuous_contracts_do_not_satisfy_require_contracts() {
    let src = r#"
#[require_contracts]
mod domain {
    pub fn clamp_vacuous(x: i32) -> i32
        ensures true
    { x }

    pub fn unbound_vacuous(x: i32) -> i32
        ensures 1 == 1
    { x }

    pub fn real_contract(x: i32) -> i32
        ensures result >= 0
    { if x < 0 { 0 } else { x } }
}

fn main() {}
"#;
    let dir = write("require_contracts_vacuous", src);
    let (ok, stdout, _) = rsfx(&dir, &["check", "main.rsfx"]);
    assert!(!ok, "{stdout}");
    assert!(
        stdout.lines().any(|l| l.contains("error[E0403]")
            && l.contains("clamp_vacuous")
            && l.contains("vacuous contracts do not satisfy `#[require_contracts]`")),
        "{stdout}"
    );
    assert!(
        stdout.lines().any(|l| l.contains("error[E0403]")
            && l.contains("unbound_vacuous")
            && l.contains("vacuous contracts do not satisfy `#[require_contracts]`")),
        "{stdout}"
    );
    assert!(stdout.contains("warning[W0401]"), "{stdout}");
    assert!(!stdout.contains("real_contract"), "{stdout}");
}

#[test]
fn no_contract_attribute_exempts_strips_and_validates() {
    let valid_src = r#"
#[require_contracts]
mod domain {
    #[no_contract = "pure delegation to formatter"]
    pub fn format_id(id: u64) -> String {
        format!("id-{id}")
    }
}

fn main() {
    let _ = domain::format_id(1);
}
"#;
    let dir = write("no_contract_valid", valid_src);
    let (ok, stdout, _) = rsfx(&dir, &["check", "main.rsfx"]);
    assert!(ok && stdout == "OK\n", "{stdout}");

    let (ok, emitted, stderr) = rsfx(&dir, &["emit-rust", "main.rsfx"]);
    assert!(ok && stderr.is_empty(), "{stderr}");
    assert!(!emitted.contains("no_contract"), "{emitted}");

    // Empty and malformed `#[no_contract]` produce E0407.
    let bad_src = r#"
#[require_contracts]
mod domain {
    #[no_contract = ""]
    pub fn empty_reason(x: i32) -> i32 { x }

    #[no_contract = "   "]
    pub fn blank_reason(x: i32) -> i32 { x }

    #[no_contract]
    pub fn bare_attr(x: i32) -> i32 { x }

    #[no_contract = 42]
    pub fn int_attr(x: i32) -> i32 { x }
}

fn main() {}
"#;
    let dir = write("no_contract_bad", bad_src);
    let (ok, stdout, _) = rsfx(&dir, &["check", "main.rsfx"]);
    assert!(!ok, "{stdout}");
    for name in ["empty_reason", "blank_reason", "bare_attr", "int_attr"] {
        assert!(
            stdout
                .lines()
                .any(|l| l.contains("error[E0407]") && l.contains(name)),
            "{name}: {stdout}"
        );
    }

    // Unnecessary or duplicate `#[no_contract]` produces W0402 without failing `check`.
    let warn_src = r#"
#[no_contract = "outside require_contracts"]
pub fn outside(x: i32) -> i32 { x }

#[require_contracts]
mod domain {
    #[no_contract = "private helper"]
    fn helper(x: i32) -> i32 { x }

    #[no_contract = "already has contract"]
    pub fn redundant(x: i32) -> i32
        ensures result == x
    { x }

    #[no_contract = "first"]
    #[no_contract = "second"]
    pub fn duplicated(x: i32) -> i32 { helper(x) }
}

fn main() {}
"#;
    let dir = write("no_contract_warn", warn_src);
    let (ok, stdout, _) = rsfx(&dir, &["check", "main.rsfx"]);
    assert!(ok, "{stdout}");
    for name in ["outside", "helper", "redundant", "duplicated"] {
        assert!(
            stdout
                .lines()
                .any(|l| l.contains("warning[W0402]") && l.contains(name)),
            "{name}: {stdout}"
        );
    }
    assert!(stdout.ends_with("OK\n"), "{stdout}");
}

#[test]
fn rsfx_test_separates_verified_properties_from_smoke_checks() {
    let src = r#"
// Case 1: substantive ensures -> PASS
pub fn clamp(x: i32) -> i32
    ensures result >= 0
{
    if x < 0 { 0 } else { x }
}

// Case 2: #[property] returning bool -> PASS
#[property(cases = 20)]
fn prop_bool(x: i32) -> bool {
    x.wrapping_add(0) == x
}

// Case 3: #[property] returning () with body assert_eq! -> PASS
#[property(cases = 20)]
fn prop_assert(x: i32) {
    assert_eq!(x.wrapping_sub(0), x);
}

// Case 4: #[property] with no assertion -> SMOKE
#[property(cases = 20)]
fn prop_smoke(x: i32) {
    let _ = x.wrapping_add(1);
}

// Case 5: vacuous ensures without #[property] -> SMOKE
pub fn vacuous_fn(x: i32) -> i32
    ensures true
{
    x
}

// Case 6: requires only -> not collected
pub fn requires_only(x: i32) -> i32
    requires x >= 0
{
    x
}

fn main() {}
"#;
    let dir = write("pbt_smoke_separation", src);
    let (ok, stdout, stderr) = rsfx(&dir, &["test", "--cases", "20", "main.rsfx"]);
    let combined = format!("{stdout}{stderr}");
    assert!(ok, "{combined}");
    assert!(combined.contains("warning[W0401]"), "{combined}");
    assert!(combined.contains("PASS clamp (20 cases"), "{combined}");
    assert!(combined.contains("PASS prop_bool (20 cases"), "{combined}");
    assert!(
        combined.contains("PASS prop_assert (20 cases"),
        "{combined}"
    );
    assert!(
        combined.contains("SMOKE prop_smoke (20 cases, base_seed=1; no contract asserted)"),
        "{combined}"
    );
    assert!(
        combined.contains("SMOKE vacuous_fn (20 cases, base_seed=1; no contract asserted)"),
        "{combined}"
    );
    assert!(!combined.contains("requires_only"), "{combined}");
    assert!(
        combined.contains("3 PROPERTY TEST(S) PASSED, 2 SMOKE CHECK(S) PASSED"),
        "{combined}"
    );

    // A smoke check that panics still fails `rsfx test`.
    let panic_smoke = r#"
#[property(cases = 10)]
fn panics(x: i32) {
    if x == x {
        panic!("boom");
    }
}
fn main() {}
"#;
    let dir = write("pbt_smoke_panic", panic_smoke);
    let (ok, stdout, stderr) = rsfx(&dir, &["test", "--cases", "10", "main.rsfx"]);
    let combined = format!("{stdout}{stderr}");
    assert!(!ok, "{combined}");
    assert!(combined.contains("FAILED panics"), "{combined}");
}

#[test]
fn edge_cases_ensures_false_const_generic_shadowing_and_fields() {
    // `ensures false` is substantive (not W0401, satisfies E0403, fails PBT).
    let ensures_false = r#"
#[require_contracts]
mod domain {
    pub fn impossible(x: i32) -> i32
        ensures false
    { x }
}
fn main() {}
"#;
    let dir = write("ensures_false", ensures_false);
    let (ok, stdout, _) = rsfx(&dir, &["check", "main.rsfx"]);
    assert!(ok && stdout == "OK\n", "{stdout}");
    let (ok, stdout, stderr) = rsfx(&dir, &["test", "--cases", "5", "main.rsfx"]);
    let combined = format!("{stdout}{stderr}");
    assert!(
        !ok && combined.contains("FAILED domain::impossible"),
        "{combined}"
    );

    // `const` generic parameter is a valid binding.
    let const_gen = r#"
#[require_contracts]
mod domain {
    pub fn grid<const N: usize>(xs: [u8; N]) -> usize
        requires N > 2
        ensures result == N
    { xs.len() }
}
fn main() {}
"#;
    let dir = write("const_generic", const_gen);
    let (ok, stdout, _) = rsfx(&dir, &["check", "main.rsfx"]);
    assert!(ok && stdout == "OK\n", "{stdout}");

    // Shadowing and field/path names do not count as references to parameters or `result`.
    let tricky = r#"
mod foo {
    #[allow(non_upper_case_globals)]
    pub const x: i32 = 1;
}
struct Other {
    result: i32,
}
const OTHER: Other = Other { result: 1 };

fn shadowed(x: i32) -> i32
    requires ({ let x = 1; x > 0 })
    ensures (|result: i32| result > 0)(1)
{ x }

fn field_and_path(x: i32) -> i32
    requires foo::x > 0
    ensures OTHER.result > 0
{ x }

fn main() {}
"#;
    let dir = write("shadowing_and_fields", tricky);
    let (ok, stdout, _) = rsfx(&dir, &["check", "main.rsfx"]);
    assert!(ok, "{stdout}");
    assert_eq!(
        stdout
            .lines()
            .filter(|l| l.contains("warning[W0401]"))
            .count(),
        4,
        "{stdout}"
    );
}

#[test]
fn warnings_do_not_drop_cfg_test_modules_or_fail_build() {
    let src = r#"
fn helper(x: i32) -> i32
    ensures true
{ x }

#[cfg(test)]
mod tests {
    #[property(cases = 5, seed = 1)]
    fn keeps_test_module(x: u32) -> bool
        requires true
    {
        x == x
    }
}

fn main() {
    let _ = helper(1);
}
"#;
    let dir = write("warn_cfg_test_and_build", src);

    // `rsfx test` must keep the `#[cfg(test)]` module even when it carries `W0401`.
    let (ok, stdout, stderr) = rsfx(&dir, &["test", "main.rsfx"]);
    let combined = format!("{stdout}{stderr}");
    assert!(ok, "{combined}");
    assert!(
        combined.contains("PASS tests::keeps_test_module"),
        "{combined}"
    );
    assert!(combined.contains("warning[W0401]"), "{combined}");

    // `rsfx build` must emit warnings to stderr and still exit 0.
    let bin = dir.join("out_bin");
    let (ok, stdout, stderr) = rsfx(&dir, &["build", "main.rsfx", "-o", bin.to_str().unwrap()]);
    assert!(ok, "stdout={stdout}\nstderr={stderr}");
    assert!(stderr.contains("warning[W0401]"), "stderr={stderr}");
    assert!(bin.exists(), "expected built binary at {}", bin.display());
}
