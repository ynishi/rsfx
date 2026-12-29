//! `#[mock(Effect)]` marks a type of the program as a handler for `rsfx test`: values of it are
//! made as any are, so a usecase is tried on many states of its store.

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

/// The Rust made of the `main.rsfx` that [`rsfx`] left under `name`, also where there are errors.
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
fn a_usecase_is_tried_on_many_states_of_its_store() {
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
    // Paying oneself makes money: the state it takes is said with the arguments.
    let (ok, text) = rsfx("same", "test", &BANK.replace("APART", "true"));
    let state = "a=\"\", b=\"\", n=1, Clock=Still(0), Store=Memory::open(Memory::new(), \"\", 1))";
    assert!(
        !ok && text.contains(&format!("minimal counterexample: {state}")),
        "{text}"
    );
}

#[test]
fn the_mock_of_an_effect_of_the_program_is_none_for_the_one_of_rsfx_with_its_name() {
    let program = "#[effect] trait Clock { fn now(&self) -> u64; }\nfn f(n: u64) -> u64 with { std::Clock } ensures result == n { let _ = std::time::SystemTime::now(); n }";
    let (_, text) = rsfx("std-name", "test", program);
    assert!(
        text.contains("SKIPPED f: it has the effect `std::Clock`, for which there is no mock"),
        "{text}"
    );
}

#[test]
fn a_mock_that_cannot_stand_for_its_effect_is_said() {
    let ports = "#[effect] trait A { fn a(&self) -> u64; }\n#[effect] trait B { fn b(&mut self) -> u64; }\n";
    let uses = "fn f() -> u64 with { A, mut B } ensures result < 9 { A::a() + B::b() }\n";
    let handlers = "impl A for M { fn a(&self) -> u64 { 1 } }\nimpl B for M { fn b(&mut self) -> u64 { 1 } }\n";
    for (name, mock, said) in [
        (
            "none",
            "struct M;",
            "SKIPPED f: it has the effect `A`, for which there is no mock (`#[mock(A)]` marks a type as one)",
        ),
        (
            "both",
            "#[mock(A, B)] struct M;",
            "SKIPPED f: its mock `M` would stand for `A` and for `B` as two values",
        ),
        (
            "closed",
            "#[mock(A, B)] pub struct M(u64);",
            "SKIPPED f: of its mock, there is no way to make a `M`: its fields are private",
        ),
    ] {
        let (_, text) = rsfx(name, "test", &format!("{ports}{uses}{mock}\n{handlers}"));
        assert!(text.contains(said), "{name}: {text}");
    }
    let left_out = "#[cfg(windows)] #[mock(A)] struct M;\n#[cfg(windows)] impl A for M { fn a(&self) -> u64 { 1 } }\nfn g() -> u64 with { A } ensures result < 9 { A::a() }\n";
    let (_, text) = rsfx("cfg", "test", &format!("{ports}{left_out}"));
    assert!(
        text.contains("SKIPPED g: the `cfg` of its mock leaves it out"),
        "{text}"
    );
    let (ok, text) = rsfx(
        "typo",
        "check",
        &format!("{ports}\n#[mock(\n  C)]\nstruct M;\nfn x() {{ let n: u64 = \"\"; }}"),
    );
    assert!(!ok && text.contains("error[E0103] main.rsfx:4: `M` is marked as a mock of `C`, which is no `#[effect] trait`"), "{text}");
}

#[test]
fn what_a_mark_names_is_read_or_said_to_be_unreadable() {
    let nothing = "`Fixed` is marked as a mock of nothing: write `#[mock(Effect)]`";
    // No effect is declared, so that each name that is read is said.
    let clock = "`Fixed` is marked as a mock of `Clock`, which is no `#[effect] trait`";
    let store = "`Fixed` is marked as a mock of `Store`, which is no `#[effect] trait`";
    // Why it cannot be read is in the words of `syn`, but for the type arguments.
    let unreadable = "`#[mock(..)]` on `Fixed` cannot be read (";
    let typed = "`#[mock(..)]` on `Fixed` cannot be read (an effect takes no type arguments): write `#[mock(Effect)]`, or `#[mock(One, Two)]`";
    let behind = "#[derive(Debug)]\n#[allow(dead_code)]\n#[mock(\"Clock\")]";
    for (at, (mark, line, said)) in [
        ("#[mock]", 2, &[nothing][..]),
        ("#[mock()]", 2, &[nothing]),
        ("#[mock(Clock)]", 2, &[clock]),
        ("#[mock(a::Clock, Store,)]", 2, &[clock, store]),
        ("#[mock{Clock}]", 2, &[clock]),
        ("#[mock = \"Clock\"]", 2, &[unreadable]),
        ("#[mock(1 + 2)]", 2, &[unreadable]),
        ("#[mock(\"Clock\")]", 2, &[unreadable]),
        ("#[mock(Clock Store)]", 2, &[unreadable]),
        ("#[mock(Clock<u8>)]", 2, &[typed]),
        (behind, 4, &[unreadable]),
    ]
    .into_iter()
    .enumerate()
    {
        let name = format!("mark-{at}");
        let (ok, text) = rsfx(&name, "check", &format!("\n{mark}\nstruct Fixed;"));
        assert!(!ok, "{mark}: {text}");
        for said in said {
            let said = format!("error[E0103] main.rsfx:{line}: {said}");
            assert!(text.contains(&said), "{mark}: {text}");
            // The reason is there, whatever its words, and the form to write behind it.
            if let Some((_, reason)) = text.split_once(unreadable) {
                assert!(!reason.starts_with(')'), "{mark}: {text}");
                let form = "): write `#[mock(Effect)]`, or `#[mock(One, Two)]`\n";
                assert!(reason.contains(form), "{mark}: {text}");
            }
        }
        assert_eq!(text.matches("error[").count(), said.len(), "{mark}: {text}");
        let rust = emitted(&name);
        assert!(
            rust.contains("struct Fixed") && !rust.contains("mock"),
            "{mark}: {rust}"
        );
    }
}

/// The example of the guide, and what the guide says of it.
#[test]
fn the_example_of_the_store_holds_and_finds_what_is_wrong() {
    let example = include_str!("../examples/mocked_store.rsfx");
    let (program, _) = example.split_once("\nfn main()").unwrap();
    let (ok, text) = rsfx("example", "test", program);
    assert!(
        ok && text.contains("PASS bank::withdraw (1000 cases")
            && text.contains("covered `result.is_ok()` in ")
            && text.contains("PASS bank::an_error_takes_nothing (1000 cases"),
        "{text}"
    );

    let looks = "        let left = has.checked_sub(amount)";
    let empties = format!("        Accounts::put(from, 0);\n{looks}");
    let (ok, text) = rsfx("example-wrong", "test", &program.replace(looks, &empties));
    let state = "minimal counterexample: from=\"\", amount=2, Accounts=Memory::open(Memory::new(), \"\", 1)): property returned false";
    assert!(!ok && text.contains(state), "{text}");
}
