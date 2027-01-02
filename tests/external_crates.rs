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

/// A crate that gives types methods which `rsfx` does not see: by a trait for every type, by a
/// trait that a type implements, and by a macro.
const GIVING_LIB: &str = "
pub trait Every { fn note(&self) -> usize { 1 } }
impl<T> Every for T {}
pub trait Vecs { fn to_vec(&self) -> Vec<u8> { vec![1] } }
impl<T> Vecs for T {}
pub trait Foreign {}
#[macro_export]
macro_rules! give {
    ($name:ident) => { impl $name { fn push(&self) -> usize { vec![1].len() } } };
}
#[macro_export]
macro_rules! own_read {
    () => { fn read(&self) -> usize { 1 } };
}
pub mod dup {
    pub trait Dup { fn clone(self) -> usize; }
    impl<T> Dup for T { fn clone(self) -> usize { 1 } }
}
pub mod fixed {
    #[derive(Clone)]
    pub struct Vec { all: [u8; 4] }
    impl Vec { pub fn insert(&self, _: usize, _: u8) -> usize { self.all.len() } }
}
";

/// A derive macro that gives a struct a method, and an attribute macro that gives the type it names one.
const DERIVING_LIB: &str = "
extern crate proc_macro;
#[proc_macro_derive(Getters)]
pub fn getters(item: proc_macro::TokenStream) -> proc_macro::TokenStream {
    let mut tokens = item.into_iter().skip_while(|token| token.to_string() != \"struct\").skip(1);
    let name = tokens.next().unwrap();
    format!(\"impl {name} {{ pub fn read(&self) -> usize {{ 1 }} }}\").parse().unwrap()
}
#[proc_macro_attribute]
pub fn reads(of: proc_macro::TokenStream, item: proc_macro::TokenStream) -> proc_macro::TokenStream {
    format!(\"{item} impl {of} {{ pub fn read(&self) -> usize {{ 1 }} }}\").parse().unwrap()
}
";

/// `impl Deref for of`, which gives its first field.
fn deref(of: &str, target: &str) -> String {
    format!(
        "impl std::ops::Deref for {of} {{ type Target = {target}; \
         fn deref(&self) -> &{target} {{ &self.0 }} }}\n"
    )
}

/// Writes a workspace with a package `member` that depends on the crates `dep` and `depm`.
fn giving_workspace() -> std::path::PathBuf {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("workspaces")
        .join("unseen");
    let package = |name: &str, rest: &str| {
        format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n{rest}")
    };
    for (file, text) in [
        (
            "Cargo.toml",
            "[workspace]\nmembers = [\"member\", \"dep\", \"depm\"]\nresolver = \"3\"\n"
                .to_string(),
        ),
        ("dep/Cargo.toml", package("dep", "")),
        ("dep/src/lib.rs", GIVING_LIB.to_string()),
        (
            "depm/Cargo.toml",
            package("depm", "[lib]\nproc-macro = true\n"),
        ),
        ("depm/src/lib.rs", DERIVING_LIB.to_string()),
        (
            "member/Cargo.toml",
            package(
                "member",
                "[dependencies]\ndep = { path = \"../dep\" }\ndepm = { path = \"../depm\" }\n",
            ),
        ),
    ] {
        let path = dir.join(file);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }
    dir
}

/// Where another crate may give a type a method that is not seen, `#[no_alloc]` does not take a
/// default method, or what the type dereferences to, for the one that is called.
#[test]
fn no_alloc_doubts_a_method_that_another_crate_may_give() {
    let dir = giving_workspace();
    let check = |name: &str, program: &str| {
        let file = format!("member/{name}.rsfx");
        std::fs::write(dir.join(&file), format!("{program}\nfn main() {{}}\n")).unwrap();
        let out = Command::new(rsfx_bin())
            .current_dir(&dir)
            .args(["--work-dir", "work", "--manifest-path", "member/Cargo.toml"])
            .args(["check", &file])
            .output()
            .unwrap();
        let text = [out.stdout, out.stderr].concat();
        (out.status.success(), String::from_utf8(text).unwrap())
    };
    let outer = deref("Outer", "Log");
    let read = "struct Log; impl Log { fn read(&self) -> usize { vec![1].len() } }\n";
    let note = "struct Log; impl Log { fn note(&self) -> usize { vec![1].len() } }\n";
    let noted = format!(
        "{note}struct Outer(Log);\n{outer}#[no_alloc] fn t(o: &Outer) -> usize {{ o.note() }}"
    );
    let label = "#[derive(Clone)] pub struct Label { text: Option<Box<u8>> }\n";
    let to_label = deref("W", "Label");
    let to_ring = deref("W", "Ring");
    let ring = "struct Ring(u32);\nimpl Ring { fn push(&self) -> u32 { self.0 } }\n";
    let given = format!("struct W(Ring); {to_ring} dep::give!(W); W(Ring(1)).push()");
    let (open, close) = ("(".repeat(70), ")".repeat(70));
    let to_fixed = deref("Outer", "dep::fixed::Vec");
    let template = "trait Tr { fn read(&self) -> usize { vec![1].len() } }\n\
                    struct Log; impl Tr for Log { dep::own_read!(); }\n";
    let hand = "struct Hand; impl Clone for Hand \
                { fn clone(&self) -> Self { let _ = vec![1]; Hand } }\n";

    // The method of the other crate is called, which allocates nothing.
    for (name, program) in [
        (
            "derive_before_deref",
            format!(
                "{read}#[derive(depm::Getters)] struct Outer(Log);\n{outer}\
                 #[no_alloc] fn t(o: &Outer) -> usize {{ o.read() }}"
            ),
        ),
        (
            "derive_before_default",
            "trait Tr { fn read(&self) -> usize { vec![1].len() } }\n\
             #[derive(depm::Getters)] struct Outer(u8); impl Tr for Outer {}\n\
             #[no_alloc] fn t(o: &Outer) -> usize { o.read() }"
                .to_string(),
        ),
        (
            "attribute_of_an_impl",
            format!(
                "{read}struct Outer(Log);\n{outer}\
                 #[depm::reads(Outer)] impl Outer {{ fn own(&self) {{}} }}\n\
                 #[no_alloc] fn t(o: &Outer) -> usize {{ o.read() }}"
            ),
        ),
        ("used_trait", format!("use dep::Every;\n{noted}")),
        ("used_unnamed", format!("use dep::Every as _;\n{noted}")),
        ("used_renamed", format!("use dep::Every as Other;\n{noted}")),
        ("used_by_glob", format!("use dep::*;\n{noted}")),
        // The macro writes the function in the place of the default one.
        (
            "macro_in_an_impl",
            format!("{template}#[no_alloc] fn t(l: &Log) -> usize {{ l.read() }}"),
        ),
        (
            "macro_in_an_impl_by_type",
            format!("{template}#[no_alloc] fn t(l: &Log) -> usize {{ Log::read(l) }}"),
        ),
        (
            "macro_in_an_impl_qualified",
            format!("{template}#[no_alloc] fn t(l: &Log) -> usize {{ <Log as Tr>::read(l) }}"),
        ),
        // A type of the other crate with the name of one of the standard library.
        (
            "namesake_by_trait",
            "#[no_alloc] fn t(v: &dep::fixed::Vec) -> dep::fixed::Vec { Clone::clone(v) }"
                .to_string(),
        ),
        (
            "namesake_passed_on",
            "#[no_alloc] fn t(v: Option<&dep::fixed::Vec>) -> Option<dep::fixed::Vec> \
             { v.map(Clone::clone) }"
                .to_string(),
        ),
        (
            "namesake_in_a_field",
            "#[derive(Clone)] struct Holds { v: dep::fixed::Vec }\n\
             #[no_alloc] fn t(h: &Holds) -> Holds { Clone::clone(h) }"
                .to_string(),
        ),
        (
            "namesake_behind",
            format!(
                "struct Outer(dep::fixed::Vec);\n{to_fixed}\
                 #[no_alloc] fn t(o: &Outer) -> usize {{ o.insert(0, 1) }}"
            ),
        ),
    ] {
        let (passed, text) = check(name, &program);
        assert!(passed, "{name}: {text}");
    }

    // What is called allocates, or may allocate as far as the names tell.
    for (name, program) in [
        (
            "namesake_by_trait_beside_hand",
            format!(
                "{hand}#[no_alloc] fn t(v: &dep::fixed::Vec) -> dep::fixed::Vec {{ Clone::clone(v) }}"
            ),
        ),
        (
            "namesake_in_a_field_beside_hand",
            format!(
                "{hand}#[derive(Clone)] struct Holds {{ v: dep::fixed::Vec }}\n\
                 #[no_alloc] fn t(h: &Holds) -> Holds {{ Clone::clone(h) }}"
            ),
        ),
        (
            "namesake_by_method",
            "#[no_alloc] fn t(v: &dep::fixed::Vec) -> dep::fixed::Vec { v.clone() }".to_string(),
        ),
        (
            "clone_of_a_trait_of_the_other_crate",
            "use dep::dup::Dup;\n#[derive(Clone)] struct Heavy { b: Box<u8> }\n\
             #[no_alloc] fn t(x: Heavy) -> usize { <Heavy as Dup>::clone(x) }"
                .to_string(),
        ),
        (
            "macro_in_body",
            format!("{ring}#[no_alloc] fn t() -> usize {{ {given} }}"),
        ),
        (
            "macro_in_the_text_of_a_call",
            format!(
                "{ring}macro_rules! deep {{ () => {{ {open}{{ {given} }}{close} }}; }}\n\
                 #[no_alloc] fn t() -> usize {{ deep!() }}"
            ),
        ),
        // No trait but the `Clone` of the standard library is known to have a `clone`.
        (
            "clone_beside_a_foreign_trait",
            format!(
                "{label}#[no_alloc] fn t(l: Label) -> Label \
                 {{ use dep::Foreign as _; struct W(Label); impl dep::Foreign for W {{}} {to_label} \
                 let w = W(l); w.clone() }}"
            ),
        ),
        (
            "found_by_the_name",
            "#[no_alloc] fn t() -> usize { use dep::Vecs; struct W; W.to_vec().len() }".to_string(),
        ),
    ] {
        let (_, text) = check(name, &program);
        assert!(text.contains("error[E0404]"), "{name}: {text}");
    }
}
