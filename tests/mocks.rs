//! `#[mock(Effect)]` marks a type of the program as a handler for `rsfx test`: its values are
//! generated like those of any type, so a use case is tested with many states of its store.

use std::path::Path;
use std::process::Command;

fn rsfx(name: &str, command: &str, program: &str) -> (bool, String) {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("mocks")
        .join(name);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("main.rsfx"),
        format!("{program}\nfn main() {{}}\n"),
    )
    .unwrap();
    let args = ["--work-dir", "work", command, "main.rsfx"];
    let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .current_dir(dir)
        .args(args)
        .output()
        .unwrap();
    (
        out.status.success(),
        String::from_utf8([out.stdout, out.stderr].concat()).unwrap(),
    )
}

/// The Rust generated from the `main.rsfx` that [`rsfx`] wrote under `name`. `--force` generates it
/// even when there are errors.
fn emitted(name: &str) -> String {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("mocks")
        .join(name);
    let args = ["--work-dir", "work", "emit-rust", "--force", "main.rsfx"];
    let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .current_dir(dir)
        .args(args)
        .output()
        .unwrap();
    String::from_utf8(out.stdout).unwrap()
}

const BANK: &str = r#"
mod ports {
    #[effect] pub trait Read { fn balance(&self, of: &str) -> Option<u64>; }
    #[effect] pub trait Store: Read { fn put(&mut self, of: &str, n: u64); }
    #[effect] pub trait Clock { fn now(&self) -> u64; fn zone(&self) -> String; }
}
mod bank {
    use crate::ports::{Clock, Read, Store};
    type Work = { mut Store, Clock };
    fn known(of: &str) -> Result<u64, String> with { Read } { Read::balance(of).ok_or(format!("no {of}")) }
    pub fn pay(from: &str, to: &str, n: u64) -> Result<u64, String>
        with Work
        ensures result.as_ref().map_or(true, |left| left.checked_add(n).is_some())
    {
        let _ = (Clock::now(), Clock::zone());
        let has = known(from)?;
        let left = has.checked_sub(n).ok_or("too little")?;
        let then = known(to)?.checked_add(n).ok_or("too much")?;
        Store::put(from, left);
        Store::put(to, then);
        Ok(left)
    }
    fn total(a: &str, b: &str) -> u128 with { Read } {
        Read::balance(a).unwrap_or(0) as u128 + Read::balance(b).unwrap_or(0) as u128
    }
    // What the store holds afterwards is asked by a property.
    #[property]
    fn nothing_is_lost(a: &str, b: &str, n: u64) -> bool with Work requires APART {
        let before = total(a, b);
        let _ = pay(a, b, n);
        total(a, b) == before
    }
}
#[cfg(test)]
mod tests {
    mod memory {
        use std::collections::BTreeMap;
        use crate::ports::{Read, Store};
        /// Accounts and nothing else.
        #[mock(Store)]
        struct Memory { all: BTreeMap<String, u64> }
        impl Memory {
            pub fn new() -> Self { Self { all: BTreeMap::new() } }
            pub fn open(mut self, name: String, n: u64) -> Self { self.all.insert(name, n); self }
        }
        impl Read for Memory { fn balance(&self, of: &str) -> Option<u64> { self.all.get(of).copied() } }
        impl Store for Memory { fn put(&mut self, of: &str, n: u64) { self.all.insert(of.to_string(), n); } }
    }
    #[mock(crate::ports::Clock)] #[derive(Debug)] struct Still(pub u64);
    impl crate::ports::Clock for Still { fn now(&self) -> u64 { self.0 } fn zone(&self) -> String { "utc".into() } }
}
"#;

#[test]
fn use_case_is_tested_with_many_store_states() {
    let (ok, text) = rsfx("bank", "test", &BANK.replace("APART", "a != b"));
    assert!(
        ok && text.contains("PASS bank::pay (1000 cases")
            && text.contains("PASS bank::nothing_is_lost (1000 cases"),
        "{text}"
    );
    assert_eq!(
        rsfx("bank-check", "check", &BANK.replace("APART", "a != b")),
        (true, "OK\n".to_string())
    );
    // Paying yourself creates money: the counterexample shows the required store state with the
    // arguments.
    let (ok, text) = rsfx("same", "test", &BANK.replace("APART", "true"));
    let counterexample =
        "a=\"\", b=\"\", n=1, Clock=Still(0), Store=Memory::open(Memory::new(), \"\", 1))";
    assert!(
        !ok && text.contains(&format!("minimal counterexample: {counterexample}")),
        "{text}"
    );
}

#[test]
fn mock_of_a_program_effect_does_not_handle_the_std_effect_of_the_same_name() {
    let program = "#[effect] trait Clock { fn now(&self) -> u64; }\nfn f(n: u64) -> u64 with { std::Clock } ensures result == n { let _ = std::time::SystemTime::now(); n }";
    let (_, text) = rsfx("std-name", "test", program);
    assert!(
        text.contains("SKIPPED f: it has the effect `std::Clock`, for which there is no mock"),
        "{text}"
    );
}

#[test]
fn unusable_mock_is_reported() {
    let ports = "#[effect] trait A { fn a(&self) -> u64; }\n#[effect] trait B { fn b(&mut self) -> u64; }\n";
    let uses = "fn f() -> u64 with { A, mut B } ensures result < 9 { A::a() + B::b() }\n";
    let handlers = "impl A for M { fn a(&self) -> u64 { 1 } }\nimpl B for M { fn b(&mut self) -> u64 { 1 } }\n";
    for (name, mock, expected) in [
        (
            "none",
            "struct M;",
            "SKIPPED f: it has the effect `A`, for which there is no mock (add `#[mock(A)]` to a type that handles it)",
        ),
        (
            "both",
            "#[mock(A, B)] struct M;",
            "SKIPPED f: its mock `M` handles both `A` and `B`, and each would get a separate value of it",
        ),
        (
            "closed",
            "#[mock(A, B)] pub struct M(u64);",
            "SKIPPED f: for its mock, cannot generate a value of type `M`: its fields are private",
        ),
    ] {
        let (_, text) = rsfx(name, "test", &format!("{ports}{uses}{mock}\n{handlers}"));
        assert!(text.contains(expected), "{name}: {text}");
    }
    let left_out = "#[cfg(windows)] #[mock(A)] struct M;\n#[cfg(windows)] impl A for M { fn a(&self) -> u64 { 1 } }\nfn g() -> u64 with { A } ensures result < 9 { A::a() }\n";
    let (_, text) = rsfx("cfg", "test", &format!("{ports}{left_out}"));
    assert!(
        text.contains("SKIPPED g: its mock is excluded by `#[cfg]`"),
        "{text}"
    );
    let (ok, text) = rsfx(
        "typo",
        "check",
        &format!("{ports}\n#[mock(\n  C)]\nstruct M;\nfn x() {{ let n: u64 = \"\"; }}"),
    );
    assert!(!ok && text.contains("error[E0103] main.rsfx:4: `M` is marked as a mock of `C`, which is not an `#[effect] trait`"), "{text}");
}

#[test]
fn mock_attribute_arguments_are_parsed_or_reported() {
    let no_effect = "`#[mock]` on `Fixed` names no effect: write `#[mock(Effect)]`";
    // No effect is declared, so every parsed name is reported.
    let clock = "`Fixed` is marked as a mock of `Clock`, which is not an `#[effect] trait`";
    let store = "`Fixed` is marked as a mock of `Store`, which is not an `#[effect] trait`";
    // The reason comes from `syn`, except for type arguments.
    let unparsable = "`#[mock(..)]` on `Fixed` cannot be parsed (";
    let type_arguments = "`#[mock(..)]` on `Fixed` cannot be parsed (an effect takes no type arguments): write `#[mock(Effect)]`, or `#[mock(One, Two)]`";
    let after_attributes = "#[derive(Debug)]\n#[allow(dead_code)]\n#[mock(\"Clock\")]";
    for (at, (mark, line, messages)) in [
        ("#[mock]", 2, &[no_effect][..]),
        ("#[mock()]", 2, &[no_effect]),
        ("#[mock(Clock)]", 2, &[clock]),
        ("#[mock(a::Clock, Store,)]", 2, &[clock, store]),
        ("#[mock{Clock}]", 2, &[clock]),
        ("#[mock = \"Clock\"]", 2, &[unparsable]),
        ("#[mock(1 + 2)]", 2, &[unparsable]),
        ("#[mock(\"Clock\")]", 2, &[unparsable]),
        ("#[mock(Clock Store)]", 2, &[unparsable]),
        ("#[mock(Clock<u8>)]", 2, &[type_arguments]),
        (after_attributes, 4, &[unparsable]),
    ]
    .into_iter()
    .enumerate()
    {
        let name = format!("mark-{at}");
        let (ok, text) = rsfx(&name, "check", &format!("\n{mark}\nstruct Fixed;"));
        assert!(!ok, "{mark}: {text}");
        for message in messages {
            let diagnostic = format!("error[E0103] main.rsfx:{line}: {message}");
            assert!(text.contains(&diagnostic), "{mark}: {text}");
            // A reason is present, whatever its wording, followed by the form to write.
            if let Some((_, reason)) = text.split_once(unparsable) {
                assert!(!reason.starts_with(')'), "{mark}: {text}");
                let form = "): write `#[mock(Effect)]`, or `#[mock(One, Two)]`\n";
                assert!(reason.contains(form), "{mark}: {text}");
            }
        }
        assert_eq!(
            text.matches("error[").count(),
            messages.len(),
            "{mark}: {text}"
        );
        let rust = emitted(&name);
        assert!(
            rust.contains("struct Fixed") && !rust.contains("mock"),
            "{mark}: {rust}"
        );
    }
}

/// Checks the guide's example and the results that the guide states for it.
#[test]
fn mocked_store_example_passes_and_finds_a_seeded_bug() {
    let example = include_str!("../examples/mocked_store.rsfx");
    let (program, _) = example.split_once("\nfn main()").unwrap();
    let (ok, text) = rsfx("example", "test", program);
    assert!(
        ok && text.contains("PASS bank::withdraw (1000 cases")
            && text.contains("covered `result.is_ok()` in ")
            && text.contains("PASS bank::an_error_takes_nothing (1000 cases"),
        "{text}"
    );

    let target_line = "        let left = has.checked_sub(amount)";
    let buggy = format!("        Accounts::put(from, 0);\n{target_line}");
    let (ok, text) = rsfx(
        "example-wrong",
        "test",
        &program.replace(target_line, &buggy),
    );
    let counterexample = "minimal counterexample: from=\"\", amount=2, Accounts=Memory::open(Memory::new(), \"\", 1)): property returned false";
    assert!(!ok && text.contains(counterexample), "{text}");
}
