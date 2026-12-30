//! `rsfx emit-verus` writes a complete program: without the contracts, `rustc` accepts it.

use std::path::{Path, PathBuf};
use std::process::Command;

/// A stub of `vstd`: `verus! { .. }` expands to its contents.
const VSTD: &str = "pub mod prelude { pub use crate::verus; }
#[macro_export] macro_rules! verus { ($($all:tt)*) => { $($all)* }; }";

const FILES: [(&str, &str); 5] = [
    (
        "main.rsfx",
        "mod math;\nmod shop;\n#[derive(Clone, Debug)]\nstruct Unused { v: std::cell::Cell<u64> }\n\
         fn main() with { Console } { println!(\"{}\", shop::total(1, 2)); }\n",
    ),
    (
        "math.rsfx",
        "mod low;\npub use low::{Bounded as Bound, MOST};\npub type Count = u64;\n\
         pub fn half(n: Count) -> Count ensures result <= n { n / 2 }\n\
         pub fn plain(mut n: Count) -> Count { n += 1; let _ = format!(\"{n}\"); n }\n\
         pub fn printed(n: u64) requires n > 0 { let _ = format!(\"{n}\"); }\n",
    ),
    (
        "math/low.rsfx",
        "use std::fmt;\nuse super::Count;\npub const MOST: Count = LEAST * 100;\nconst LEAST: Count = 1;\n\
         /// Said of it.\n#[derive(Clone, Copy, PartialEq, Eq, Debug)]\n#[repr(C)]\n\
         pub struct Bounded { /// How much.\n    #[doc(hidden)]\n    pub n: Count, pub kind: Kind }\n\
         #[derive(Clone, Copy, PartialEq, Eq, Debug)]\npub enum Kind { #[doc = \"a\"] Few, Many(u64) }\n\
         impl fmt::Display for Bounded { fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, \"{}\", self.n) } }\n\
         impl Bounded {\n    pub fn new(n: Count) -> Option<Self>\n        ensures n > MOST || result.is_some()\n    {\n\
         if n > MOST { return None; }\n let kind = if n > 9 { Kind::Many(n) } else { Kind::Few };\n Some(Self { n, kind })\n }\n\
         pub fn add(self, more: u64) -> Self\n requires self.n + more <= MOST\n { Self { n: self.n + more, ..self } }\n\
         pub fn loud(&self) { let _ = format!(\"{self}\"); }\n}\n",
    ),
    (
        "shop/mod.rsfx",
        "use crate::math::{self, Bound};\nmod shelf;\nuse shelf::*;\nuse std::collections::BTreeMap;\n\
         pub fn total(a: u64, b: u64) -> u64\n    requires a <= 10\n    requires b <= 10\n    ensures result <= math::MOST\n\
         {\n    let kept = keep(Held { it: math::half(a) });\n    let more = crate::math::plain(kept.it);\n    let kept = kept.put(more);\n    match Bound::new(kept.it) { Some(bound) => bound.add(b).n, None => 0 }\n}\n",
    ),
    (
        "shop/shelf.rsfx",
        "pub struct Held<T> { pub it: T }\n\
         impl<T> Held<T> where T: Copy {\n    pub fn get(&self) -> T ensures result == self.it { self.it }\n    pub fn put(mut self, it: T) -> Self { self.it = it; self }\n}\n\
         pub fn keep<T>(held: Held<T>) -> Held<T>\nwhere\n    T: Copy, // as it is read\n    ensures result.it == held.it\n\
         { Held { it: held.get() } }\n",
    ),
];

fn run(dir: &Path, program: &str, args: &[&str]) -> (bool, String, String) {
    let out = Command::new(program)
        .current_dir(dir)
        .args(args)
        .output()
        .unwrap();
    let text = |bytes| String::from_utf8(bytes).unwrap();
    (out.status.success(), text(out.stdout), text(out.stderr))
}

fn write(name: &str, files: &[(&str, &str)]) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("verus")
        .join(name);
    for (file, text) in files {
        std::fs::create_dir_all(dir.join(file).parent().unwrap()).unwrap();
        std::fs::write(dir.join(file), text).unwrap();
    }
    dir
}

#[test]
fn emitted_program_compiles_without_contracts() {
    let dir = write("whole", &FILES);
    let rsfx = env!("CARGO_BIN_EXE_rsfx");
    let (ok, code, stderr) = run(&dir, rsfx, &["emit-verus", "main.rsfx"]);
    assert!(ok, "{stderr}");
    assert_eq!(
        stderr,
        "NOT COVERED math::printed math.rsfx:6: it uses `format!`\n"
    );
    for function in ["half", "new", "add", "total", "get", "keep"] {
        assert!(
            code.contains(&format!("fn {function}")),
            "{function}: {code}"
        );
    }
    assert!(
        !code.contains("Unused") && !code.contains("fn loud") && !code.contains("fmt::Display"),
        "{code}"
    );

    let mut in_contract = false;
    let plain = code.lines().filter(|line| {
        in_contract = matches!(*line, "    requires" | "    ensures")
            || (in_contract && line.starts_with("        ") && line.ends_with(','));
        !in_contract && !line.starts_with("#[verifier::")
    });
    // `-> (result: T)`
    let plain = plain.map(|line| match line.split_once("-> (result: ") {
        Some((head, ty)) => format!("{head}-> {}", ty.strip_suffix(')').unwrap()),
        None => line.to_string(),
    });
    let plain = plain.collect::<Vec<_>>().join("\n");
    std::fs::write(dir.join("vstd.rs"), VSTD).unwrap();
    std::fs::write(dir.join("plain.rs"), &plain).unwrap();
    let lib = ["--edition", "2021", "--crate-type", "rlib", "vstd.rs"];
    assert!(run(&dir, "rustc", &lib).0);
    let check = [
        "--edition",
        "2021",
        "-Awarnings",
        "--extern",
        "vstd=libvstd.rlib",
        "plain.rs",
    ];
    let (ok, _, stderr) = run(&dir, "rustc", &check);
    assert!(ok, "{stderr}\n{code}");
}

/// A fake Verus with the behaviour that `rsfx` relies on: it does not support a line with `odd`,
/// cannot resolve `lost` in a contract, and proves everything except `result == 3`. It reports each
/// at the first such line.
#[cfg(unix)]
const VERUS: &str = r#"#!/bin/sh
for last; do case "$last" in *.rs) file=$last;; esac; done
say() {
    at=$(grep -n "$1" "$file" | head -1 | cut -d: -f1)
    [ -z "$at" ] && return
    echo "{\"level\":\"error\",\"message\":\"$2\",\"code\":$3,\"spans\":[{\"is_primary\":true,\"line_start\":$at}],\"rendered\":\"\"}" >&2
    exit 1
}
case "$*" in
    # What it would ask of where it runs is settled before it is run.
    *--no-verify*) say "cfg(" "a cfg is left" null; say "lost" "cannot find value" '{"code":"E0425"}'; say "odd" "odd is not supported (note: teach it)" null;;
    *) say "result == 3" "postcondition not satisfied" null;;
esac
exit 0
"#;

fn verify(dir: &Path, verus: Option<&Path>, file: &str) -> (bool, String) {
    let mut command = Command::new(env!("CARGO_BIN_EXE_rsfx"));
    if let Some(verus) = verus {
        command.env(
            "PATH",
            format!("{}:{}", verus.display(), std::env::var("PATH").unwrap()),
        );
    }
    let out = command
        .current_dir(dir)
        .args(["--work-dir", "work", "verify", file])
        .output()
        .unwrap();
    (out.status.success(), String::from_utf8(out.stdout).unwrap())
}

#[cfg(unix)]
#[test]
fn verify_reports_verified_and_unverified_functions() {
    use std::os::unix::fs::PermissionsExt;
    let a = "fn a(n: u64) -> u64 ensures result == n { n }\n";
    let loud = "fn b(n: u64) with { Console } requires n > 0 { println!(\"{n}\"); }\n";
    let main = "fn main() {}\n";
    let files = [
        ("both.rsfx", format!("{a}{loud}{main}")),
        ("proved.rsfx", format!("{a}{main}")),
        ("none.rsfx", format!("{loud}{main}")),
        ("empty.rsfx", main.to_string()),
        // An unsupported function and its callers are not covered; the rest is verified.
        (
            "odd.rsfx",
            format!(
                "{a}fn b(n: u64) requires n > 0\n{{\n    let odd = n;\n}}\nfn c() requires true {{ b(1); }}\n{main}"
            ),
        ),
        (
            "odd_type.rsfx",
            format!("{a}struct T {{ odd: u64 }}\nfn b(t: &T) requires t.odd > 0 {{}}\n{main}"),
        ),
        (
            "wrong.rsfx",
            format!(
                "{a}\nfn b(n: u64) -> u64\n    requires n > 0\n    ensures result == 3\n{{\n    n\n}}\n{main}"
            ),
        ),
        (
            "lost.rsfx",
            format!("{a}fn b(n: u64)\n    requires lost > 0\n{{}}\n{main}"),
        ),
        // An rsfx error in one function does not stop the verification of the others.
        (
            "said.rsfx",
            format!(
                "{a}fn b(n: u64) requires n > 0\n{{\n    std::process::exit(1);\n}}\nfn c() requires true {{ b(1); }}\nfn d() {{ println!(); }}\n{main}"
            ),
        ),
        ("bin/verus", VERUS.to_string()),
    ];
    let files: Vec<(&str, &str)> = files
        .iter()
        .map(|(file, text)| (*file, text.as_str()))
        .collect();
    let dir = write("report", &files);
    let bin = dir.join("bin");
    std::fs::set_permissions(bin.join("verus"), std::fs::Permissions::from_mode(0o755)).unwrap();
    for (file, ok, expected) in [
        (
            "both.rsfx",
            true,
            "NOT COVERED b both.rsfx:2: it has the effect `Console`\nVERIFIED (1 function(s): a), 1 NOT COVERED\n",
        ),
        ("proved.rsfx", true, "VERIFIED (1 function(s): a)\n"),
        (
            "none.rsfx",
            false,
            "NOT COVERED b none.rsfx:1: it has the effect `Console`\nNOTHING VERIFIED\n",
        ),
        ("empty.rsfx", true, "NO CONTRACTS\n"),
        (
            "odd.rsfx",
            true,
            "warning[W0401] odd.rsfx:6: vacuous `requires` contract on function `c`: it is always `true`\n\
             NOT COVERED b odd.rsfx:2: Verus reports: odd is not supported\n\
             NOT COVERED c odd.rsfx:6: it calls `b`, which is not covered itself\n\
             VERIFIED (1 function(s): a), 2 NOT COVERED\n",
        ),
        (
            "odd_type.rsfx",
            true,
            "NOT COVERED b odd_type.rsfx:3: in `T`, which it depends on: Verus reports: odd is not supported\n\
             VERIFIED (1 function(s): a), 1 NOT COVERED\n",
        ),
        (
            "wrong.rsfx",
            false,
            "error[VERUS] wrong.rsfx:5: postcondition not satisfied\n",
        ),
        (
            "said.rsfx",
            false,
            "error[E0101] said.rsfx:4: function `b` calls function `std::process::exit` requiring effect `Process`, which is neither declared in `with { ... }` nor provided by `using Process = ...`\n\
             warning[W0401] said.rsfx:6: vacuous `requires` contract on function `c`: it is always `true`\n\
             error[E0101] said.rsfx:7: function `d` calls macro `println` requiring effect `Console`, which is neither declared in `with { ... }` nor provided by `using Console = ...`\n\
             NOT COVERED b said.rsfx:2: rsfx reports E0101 at line 4\n\
             NOT COVERED c said.rsfx:6: it calls `b`, which is not covered itself\n\
             VERIFIED (1 function(s): a), 2 NOT COVERED, 2 error(s) of rsfx\n",
        ),
        (
            "lost.rsfx",
            false,
            "warning[W0401] lost.rsfx:3: vacuous `requires` contract on function `b`: it does not reference any parameter or `self`\n\
             error[E0425] lost.rsfx:3: cannot find value\n",
        ),
    ] {
        assert_eq!(
            verify(&dir, Some(&bin), file),
            (ok, expected.to_string()),
            "{file}"
        );
    }
}

#[test]
#[ignore = "needs `verus` in PATH"]
fn verus_proves_true_contracts_and_rejects_false_ones() {
    let holds = "const MOST: &str = \"most\";\n\
         fn wait(tries: u64, seed: u64) -> u64\n    with {}\n    requires tries >= 1\n    ensures result <= 200\n\
         {\n    let most = (4u64 << tries.min(6)).min(200);\n    let half = most / 2;\n    half + seed % (most - half + 1)\n}\n\
         fn named() -> &'static str\n    requires true\n{ MOST }\n\
         fn unknown(n: u64) -> u64 { println_free(n) }\nfn println_free(n: u64) -> u64 { n + 1 }\n\
         fn asks(n: u64) -> u64\n    ensures result <= 9\n{ let m = unknown(n); if m > 9 { 9 } else { m } }\n\
         fn odd(n: f64) -> f64\n    ensures result.abs() >= n\n{ n }\nfn main() {}\n";
    let tighter = holds.replace("result <= 200", "result <= 199");
    // Nothing is assumed about the result of a function without a contract.
    let assumes = holds.replace("if m > 9 { 9 } else { m }", "m");
    let overflows = holds.replace("(most - half + 1)", "(most - half + 1) + seed");
    let mut files = FILES.to_vec();
    files.extend([
        ("holds.rsfx", holds),
        ("tighter.rsfx", &tighter),
        ("overflows.rsfx", &overflows),
        ("assumes.rsfx", &assumes),
    ]);
    let dir = write("real", &files);
    let (ok, output) = verify(&dir, None, "holds.rsfx");
    assert!(
        output.contains("NO CONTRACT, so nothing is assumed about: unknown\n"),
        "{output}"
    );
    assert!(
        ok && output.ends_with("VERIFIED (3 function(s): wait, named, asks), 1 NOT COVERED\n"),
        "{output}"
    );
    for (file, error) in [
        (
            "tighter.rsfx",
            "error[VERUS] tighter.rsfx:5: postcondition not satisfied",
        ),
        (
            "assumes.rsfx",
            "error[VERUS] assumes.rsfx:17: postcondition not satisfied",
        ),
        (
            "overflows.rsfx",
            "error[VERUS] overflows.rsfx:9: possible arithmetic underflow/overflow",
        ),
    ] {
        let (ok, output) = verify(&dir, None, file);
        assert!(!ok && output.contains(error), "{file}: {output}");
    }
    // A `cap` for Windows, a `cap` for other platforms, and a function that calls it.
    let cap = |most: u64| {
        format!(
            "pub fn cap(n: u64) -> u64 ensures result <= {most} {{ if n > {most} {{ {most} }} else {{ n }} }}"
        )
    };
    let uses = [
        "#[cfg(windows)]\nuse wide::cap;\n",
        "#[cfg(not(windows))]\nuse one::cap;\n",
    ];
    for (nth, uses) in [uses.concat(), [uses[1], uses[0]].concat()]
        .iter()
        .enumerate()
    {
        let text = format!(
            "pub mod one {{ {} }}\npub mod wide {{ {} }}\n{uses}pub fn f(n: u64) -> u64\n    ensures result <= 10\n{{ cap(n) }}\nfn main() {{}}\n",
            cap(10),
            cap(20)
        );
        let file = format!("cap{nth}.rsfx");
        std::fs::write(dir.join(&file), text).unwrap();
        let (ok, output) = verify(&dir, None, &file);
        let error = format!("error[VERUS] {file}:8: postcondition not satisfied (where `windows`)");
        assert!(!ok && output.contains(&error), "{output}");
    }
    // A program with many modules is verified without rustc errors.
    let (_, output) = verify(&dir, None, "main.rsfx");
    assert!(!output.contains("error[E"), "{output}");
}

#[test]
#[ignore = "needs `verus` in PATH"]
fn verus_proves_postconditions_on_mut_arguments() {
    let holds = "fn set(n: &mut u32) ensures *n == 3 { *n = 3; }\n\
         struct Counter { n: u64 }\n\
         impl Counter {\n    fn reset(&mut self) ensures self.n == 0 { self.n = 0; }\n}\n\
         fn add(v: &mut Vec<u64>)\n    ensures v.len() > 0\n{ v.push(1); }\n\
         fn sets() -> u32 ensures result == 3 { let mut n = 0; set(&mut n); n }\n\
         fn fills() -> usize ensures result > 0 { let mut v: Vec<u64> = Vec::new(); add(&mut v); v.len() }\n\
         fn main() {}\n";
    let wrong = holds.replace("*n == 3", "*n == 4");
    let dir = write("lent", &[("holds.rsfx", holds), ("wrong.rsfx", &wrong)]);
    let (ok, output) = verify(&dir, None, "holds.rsfx");
    assert!(
        ok && output.ends_with("VERIFIED (5 function(s): set, Counter::reset, add, sets, fills)\n"),
        "{output}"
    );
    let (ok, output) = verify(&dir, None, "wrong.rsfx");
    assert!(
        !ok && output.contains("error[VERUS] wrong.rsfx:1: postcondition not satisfied"),
        "{output}"
    );
}

#[test]
#[ignore = "needs `verus` in PATH"]
fn verus_proves_postconditions_that_use_old() {
    let holds = "fn bump(n: &mut u32) requires *n < 10 ensures *n == old(*n) + 1 { *n += 1; }\n\
         fn add(v: &mut Vec<u64>)\n    ensures v.len() == old(v.len()) + 1\n{ v.push(1); }\n\
         struct Two { a: u64, b: u64 }\n\
         impl Two {\n    fn join(&mut self)\n        requires self.a < 100, self.b < 100\n        ensures self.a == old(self.a + self.b)\n    { self.a = self.a + self.b; }\n}\n\
         fn swap(a: &mut u32, b: &mut u32) ensures *a == old(*b), *b == old(*a) { let was = *a; *a = *b; *b = was; }\n\
         struct Findings { all: Vec<u64> }\n\
         fn count(findings: Findings) -> usize ensures result == old(findings.all.len()) { findings.all.len() }\n\
         fn main() {}\n";
    let wrong = holds.replace("old(*n) + 1", "old(*n) + 2");
    let option_mut = "fn is_there(o: Option<&mut u32>) -> bool ensures result == old(o.is_some()) { o.is_some() }\nfn main() {}\n";
    let files = [
        ("holds.rsfx", holds),
        ("wrong.rsfx", &wrong),
        ("lent.rsfx", option_mut),
    ];
    let dir = write("before", &files);
    let (ok, output) = verify(&dir, None, "holds.rsfx");
    assert!(
        ok && output.ends_with("VERIFIED (5 function(s): bump, add, Two::join, swap, count)\n"),
        "{output}"
    );
    let (ok, output) = verify(&dir, None, "wrong.rsfx");
    assert!(
        !ok && output.contains("error[VERUS] wrong.rsfx:1: postcondition not satisfied"),
        "{output}"
    );
    let (ok, output) = verify(&dir, None, "lent.rsfx");
    let why = "NOT COVERED is_there lent.rsfx:1: its contract has an `old(..)` of `o`, which contains a `&mut`\n";
    assert!(!ok && output.contains(why), "{output}");
}

/// Verus evaluates `#[cfg(..)]` for the host only: a proof there proves nothing about other
/// configurations.
#[cfg(unix)]
#[test]
fn error_in_any_cfg_configuration_fails_verification() {
    use std::os::unix::fs::PermissionsExt;
    let program_with = |cfg: &str| {
        let [one, other] = [cfg.to_string(), format!("not({cfg})")];
        // In both configurations, each item has its own `#[cfg(..)]`.
        format!(
            "struct T {{ #[cfg({one})] n: u64, #[cfg({other})] m: u64 }}\n#[cfg({one})]\nimpl T {{\n    fn a(&self, #[cfg({one})] n: u64) -> u64 ensures result == 3 {{ #[cfg({one})] {{ n }} }}\n}}\n\
             #[cfg({other})]\nfn b(n: u64) -> u64 ensures result == n {{ n }}\nfn main() {{}}\n"
        )
    };
    let many: String = (0..11)
        .map(|nth| format!("    #[cfg(feature = \"f{nth}\")]\n    {{ n += 1; }}\n"))
        .collect();
    let files = [
        ("windows.rsfx", program_with("windows")),
        ("feature.rsfx", program_with("feature = \"a\"")),
        (
            "same.rsfx",
            "#[cfg(windows)]\nfn w() {}\nfn a(n: u64) -> u64 ensures result == n { n }\n#[cfg(test)]\nmod tests {}\nfn main() {}\n"
                .to_string(),
        ),
        (
            "others.rsfx",
            "#[cfg(unix)]\nfn u() {}\n#[cfg(not(windows))] fn a(n: u64) -> u64 ensures result == 3 { n }\nfn b(n: u64) -> u64 ensures result == n { n }\nfn main() {}\n"
                .to_string(),
        ),
        (
            "odd.rsfx",
            "fn a(n: u64) -> u64 ensures result == n { #[cfg(windows)] let odd = n; n }\nfn b(n: u64) -> u64 ensures result == n { n }\nfn main() {}\n"
                .to_string(),
        ),
        (
            "many.rsfx",
            format!("fn a() -> u64\n    ensures result <= 11\n{{\n    let mut n = 0;\n{many}    n\n}}\nfn main() {{}}\n"),
        ),
        // Exactly one of eleven features is enabled, so there are exactly eleven configurations.
        ("one.rsfx", {
            let all: Vec<String> = (0..11).map(|nth| format!("feature = \"c{nth}\"")).collect();
            let size = |nth: usize| format!("#[cfg({})]\nconst SIZE: u64 = {nth};\n", all[nth]);
            let sizes: String = (0..11).map(size).collect();
            let two = (0..11).flat_map(|a| (0..a).map(move |b| (a, b)));
            let two = two.map(|(a, b)| format!("#[cfg(all({}, {}))]\ncompile_error!(\"one\");\n", all[a], all[b]));
            let two: String = two.collect();
            format!(
                "{sizes}{two}#[cfg(not(any({})))]\ncompile_error!(\"one\");\nfn a() -> u64 ensures result <= 11 {{ SIZE }}\nfn main() {{}}\n",
                all.join(", ")
            )
        }),
        // A crate written for two platforms only, which does not declare that.
        (
            "third.rsfx",
            "#[cfg(unix)]\nmod imp { pub fn cap() -> u64 ensures result == 1 { 1 } }\n#[cfg(windows)]\nmod imp { pub fn cap() -> u64 ensures result == 2 { 2 } }\n\
             #[cfg(not(any(unix, windows)))]\nfn a() -> u64\n    ensures result == 3\n{ 4 }\nfn b(n: u64) -> u64 ensures result == n { let _ = imp::cap(); n }\nfn main() {}\n"
                .to_string(),
        ),
        ("bin/verus", VERUS.to_string()),
    ];
    let files = files.each_ref().map(|(file, text)| (*file, text.as_str()));
    let dir = write("ways", &files);
    let bin = dir.join("bin");
    std::fs::set_permissions(bin.join("verus"), std::fs::Permissions::from_mode(0o755)).unwrap();
    for (file, ok, expected) in [
        (
            "windows.rsfx",
            false,
            "error[VERUS] windows.rsfx:4: postcondition not satisfied (where `windows`)\n",
        ),
        (
            "feature.rsfx",
            false,
            "error[VERUS] feature.rsfx:4: postcondition not satisfied (where `feature = \"a\"`)\n",
        ),
        ("same.rsfx", true, "VERIFIED (1 function(s): a)\n"),
        ("one.rsfx", true, "VERIFIED (1 function(s): a)\n"),
        (
            "third.rsfx",
            false,
            "error[VERUS] third.rsfx:7: postcondition not satisfied (where `not(unix)` and `not(windows)`); there `imp::cap` is unresolved (third.rsfx:9), so this configuration is probably invalid: reject it with a `compile_error!`, or fix the name\n\
             NOT COVERED b third.rsfx:9: it uses `imp::cap`, which is from another crate (where `not(unix)` and `not(windows)`); there `imp::cap` is unresolved (third.rsfx:9), so this configuration is probably invalid: reject it with a `compile_error!`, or fix the name\n",
        ),
        // Two configurations give the same program, so the error is reported once for both.
        (
            "others.rsfx",
            false,
            "error[VERUS] others.rsfx:3: postcondition not satisfied (where `not(windows)`)\n",
        ),
        (
            "odd.rsfx",
            true,
            "NOT COVERED a odd.rsfx:1: Verus reports: odd is not supported (where `windows`)\n\
             VERIFIED (1 function(s): b), 1 NOT COVERED\n",
        ),
    ] {
        assert_eq!(
            verify(&dir, Some(&bin), file),
            (ok, expected.to_string()),
            "{file}"
        );
    }
    // Unchecked configurations are not reported as verified.
    let (ok, output) = verify(&dir, Some(&bin), "many.rsfx");
    assert!(
        !ok && output.starts_with("PROVED in ")
            && output.ends_with(
                " of at most 2048 `#[cfg(..)]` configurations, and not verified (1 function(s): a)\n"
            ),
        "{output}"
    );
}

/// A fake Verus that fails with a plain-text error, in addition to the diagnostics that the program
/// triggers.
#[cfg(unix)]
const STOPPED_VERUS: &str = r#"#!/bin/sh
for last; do case "$last" in *.rs) file=$last;; esac; done
say() {
    at=$(grep -n "$1" "$file" | head -1 | cut -d: -f1)
    [ -z "$at" ] && return
    echo "{\"level\":\"error\",\"message\":\"$2\",\"code\":$3,\"spans\":[{\"is_primary\":true,\"line_start\":$at}],\"rendered\":\"error: $2\"}" >&2
}
case "$*" in
    *--no-verify*)
        grep -q "lost\|odd" "$file" || exit 0
        echo "reading" >&2
        say "lost" "cannot find value" '{"code":"E0425"}'
        say "odd" "odd is not supported" null;;
    *)
        echo '{"level":"warning","message":"a warning","code":null,"spans":[],"rendered":"warning: a warning"}' >&2
        say "result == 3" "postcondition not satisfied" null;;
esac
echo "error: the solver stopped: out of memory" >&2
echo '{"level":"error","message":"no line","code":null,"spans":[],"rendered":"error: no line"}' >&2
echo '{"level":"error","message":"aborting due to 2 previous errors","code":null,"spans":[],"rendered":"error: aborting due to 2 previous errors"}' >&2
echo 42 >&2
exit 1
"#;

#[cfg(unix)]
#[test]
fn shows_plain_text_output_when_verus_fails() {
    use std::os::unix::fs::PermissionsExt;
    let files = [
        ("bin/verus", STOPPED_VERUS),
        (
            "stopped.rsfx",
            "fn a(n: u64) -> u64 ensures result == n { n }\nfn main() {}\n",
        ),
        (
            "wrong.rsfx",
            "fn a(n: u64) -> u64\n    ensures result == 3\n{ n }\nfn main() {}\n",
        ),
        (
            "lost.rsfx",
            "fn a(n: u64)\n    requires lost > 0\n{}\nfn main() {}\n",
        ),
        // The only function is excluded, so there is nothing left to run Verus on again.
        (
            "odd.rsfx",
            "fn a(n: u64) requires n > 0\n{\n    let odd = n;\n}\nfn main() {}\n",
        ),
    ];
    let dir = write("stopped", &files);
    let bin = dir.join("bin");
    std::fs::set_permissions(bin.join("verus"), std::fs::Permissions::from_mode(0o755)).unwrap();
    let rest = "error: the solver stopped: out of memory\nerror: no line\n42\n";
    for (file, expected) in [
        (
            "stopped.rsfx",
            "warning: a warning\nerror: the solver stopped: out of memory\nerror: no line\n\
             error: aborting due to 2 previous errors\n42\n"
                .to_string(),
        ),
        (
            "wrong.rsfx",
            format!("error[VERUS] wrong.rsfx:2: postcondition not satisfied\n{rest}"),
        ),
        (
            "lost.rsfx",
            format!(
                "warning[W0401] lost.rsfx:2: vacuous `requires` contract on function `a`: it does not reference any parameter or `self`\n\
                 error[E0425] lost.rsfx:2: cannot find value\nreading\n{rest}"
            ),
        ),
        (
            "odd.rsfx",
            format!(
                "NOT COVERED a odd.rsfx:1: Verus reports: odd is not supported\nNOTHING VERIFIED\nreading\n{rest}"
            ),
        ),
    ] {
        assert_eq!(verify(&dir, Some(&bin), file), (false, expected), "{file}");
    }
}

/// Checks the guide's example and the results that the guide states for it.
#[test]
#[ignore = "needs `verus` in PATH"]
fn verified_limits_example_matches_the_guide() {
    let example = include_str!("../examples/verified_limits.rsfx");
    let no_requires = example.replace("    requires n < 1_000\n", "");
    let uncapped = example.replace("    cap(scaled(n))", "    scaled(n)");
    let dir = write(
        "limits",
        &[
            ("main.rsfx", example),
            ("unbound.rsfx", &no_requires),
            ("unknown.rsfx", &uncapped),
        ],
    );
    let proved = "NOT COVERED show main.rsfx:32: it has the effect `Console`\n\
         NO CONTRACT, so nothing is assumed about: scaled\n\
         VERIFIED (3 function(s): half_up, cap, limited), 1 NOT COVERED\n";
    assert_eq!(verify(&dir, None, "main.rsfx"), (true, proved.to_string()));
    for (file, error) in [
        ("unbound.rsfx", "possible arithmetic underflow/overflow"),
        ("unknown.rsfx", "postcondition not satisfied"),
    ] {
        let (ok, output) = verify(&dir, None, file);
        assert!(!ok && output.contains(error), "{file}: {output}");
    }
}
