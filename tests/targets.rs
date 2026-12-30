//! The target table in `src/domain/targets.rs` matches the output of the `rustc` of
//! `rust-toolchain.toml`.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::process::Command;

const FROM: &str = "pub const TARGETS: &[Target] = &[\n";
const TO: &str = "];\n";

/// Targets listed first, so that each represents the other targets with the same `cfg` values.
const FIRST: [&str; 4] = [
    "x86_64-unknown-linux-gnu",
    "aarch64-apple-darwin",
    "x86_64-pc-windows-msvc",
    "wasm32-unknown-unknown",
];

fn rustc(args: &[&str]) -> String {
    let out = Command::new("rustc").args(args).output().unwrap();
    assert!(out.status.success(), "rustc {args:?}");
    String::from_utf8(out.stdout).unwrap()
}

/// The table row of a target.
fn row(target: &str) -> String {
    let output = rustc(&["--print", "cfg", "--target", target]);
    let mut all: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for line in output.lines() {
        let (key, value) = line.split_once('=').unwrap_or((line, ""));
        all.entry(key).or_default().insert(value.trim_matches('"'));
    }
    let mut take = |key: &str| -> Vec<&str> {
        let mut values: Vec<&str> = all.remove(key).into_iter().flatten().collect();
        values.sort_by_key(|value| value.parse::<u32>().unwrap_or(u32::MAX));
        values
    };
    let row = format!(
        "Target {{ os: {:?}, families: &{:?}, arch: {:?}, env: {:?}, vendor: {:?}, abi: {:?}, endian: {:?}, width: {:?}, atomics: &{:?} }},",
        take("target_os")[0],
        take("target_family"),
        take("target_arch")[0],
        take("target_env")[0],
        take("target_vendor")[0],
        take("target_abi")[0],
        take("target_endian")[0],
        take("target_pointer_width")[0],
        take("target_has_atomic"),
    );
    // A key that is new in rustc would be treated as a predicate that does not depend on the target.
    let known = [
        "debug_assertions",
        "panic",
        "target_feature",
        "unix",
        "windows",
    ];
    all.retain(|key, _| !known.contains(key));
    assert!(all.is_empty(), "unexpected atoms for {target}: {all:?}");
    row
}

#[test]
fn target_table_matches_rustc() {
    let list = rustc(&["--print", "target-list"]);
    let others = list.lines().filter(|name| !FIRST.contains(name));
    let names: Vec<&str> = FIRST.into_iter().chain(others).collect();
    let count = std::thread::available_parallelism().map_or(4, usize::from);
    let rows: Vec<String> = std::thread::scope(|scope| {
        let parts = names.chunks(names.len().div_ceil(count));
        let read = |part: &[&str]| part.iter().map(|name| row(name)).collect::<Vec<_>>();
        let all: Vec<_> = parts.map(|part| scope.spawn(move || read(part))).collect();
        all.into_iter()
            .flat_map(|one| one.join().unwrap())
            .collect()
    });
    let mut seen = BTreeSet::new();
    let table: String = names
        .iter()
        .zip(&rows)
        .filter(|(_, row)| seen.insert(*row))
        .map(|(name, row)| format!("    {row} // {name}\n"))
        .collect();

    let file = Path::new(env!("CARGO_MANIFEST_DIR")).join("src/domain/targets.rs");
    let text = std::fs::read_to_string(&file).unwrap();
    let start = text.find(FROM).unwrap() + FROM.len();
    let end = start + text[start..].find(TO).unwrap();
    if std::env::var_os("RSFX_WRITE_TARGETS").is_some() {
        std::fs::write(&file, format!("{}{table}{}", &text[..start], &text[end..])).unwrap();
        return;
    }
    assert!(
        text[start..end] == table,
        "`src/domain/targets.rs` does not match the output of this rustc: run `just targets`"
    );
}
