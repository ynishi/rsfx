use std::process::Command;

fn rsfx_bin() -> &'static str {
    env!("CARGO_BIN_EXE_rsfx")
}

#[test]
fn runs_chemistry_pbt_example_deterministically() {
    let out = Command::new(rsfx_bin())
        .args([
            "--work-dir",
            "target/rsfx-test-pbt-ok",
            "test",
            "examples/pbt_chemistry.rsfx",
        ])
        .output()
        .expect("run rsfx test");

    assert!(
        out.status.success(),
        "stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("PASS mix_conserves_mass (200 cases, base_seed=42)"));
    assert!(stdout.contains("PASS swap_preserves_nutrient (200 cases, base_seed=99)"));
    assert!(stdout.contains("PASS seeded_sample_stays_in_range (100 cases, base_seed=7)"));
    assert!(stdout.contains("ALL 3 PROPERTY TEST(S) PASSED"));
}

#[test]
fn shrinks_failing_property_to_minimal_counterexample() {
    let dir = std::path::Path::new("target/rsfx-test-pbt-fail");
    std::fs::create_dir_all(dir).unwrap();
    let file = dir.join("broken_prop.rsfx");
    std::fs::write(
        &file,
        r#"
#[property(cases = 100, seed = 1)]
fn fails_above_ten(x: u64) -> bool with {} {
    x < 10
}
"#,
    )
    .unwrap();

    let out = Command::new(rsfx_bin())
        .args([
            "--work-dir",
            "target/rsfx-test-pbt-fail",
            "test",
            file.to_str().unwrap(),
        ])
        .output()
        .expect("run rsfx test on failing property");

    assert!(!out.status.success(), "broken property must fail");
    let combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        combined.contains("minimal counterexample: x=10"),
        "expected shrunk counterexample x=10, got:\n{combined}"
    );
}

/// Whether `rsfx test` passes on this source, and what it says.
fn tested(name: &str, src: &str, args: &[&str]) -> (bool, String) {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("pbt")
        .join(name);
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("props.rsfx");
    std::fs::write(&file, src).unwrap();
    let out = Command::new(rsfx_bin())
        .arg("--work-dir")
        .arg(&dir)
        .arg("test")
        .arg(&file)
        .args(args)
        .output()
        .unwrap();
    let said = [out.stdout, out.stderr].concat();
    (
        out.status.success(),
        String::from_utf8_lossy(&said).into_owned(),
    )
}

#[test]
fn what_was_never_tried_does_not_pass() {
    let never = "#[property]\nfn never(a: u64) -> bool with {} requires a > 5 && a < 5 { false }\n";
    let (ok, said) = tested("never", never, &[]);
    assert!(!ok, "{said}");
    assert!(
        said.contains("NOT TESTED never: none of the inputs"),
        "{said}"
    );
    assert!(said.contains("`a > 5 && a < 5`"), "{said}");

    let bad = "#[property]\nfn bad(a: u64) -> bool with {} { false }\n";
    let (ok, said) = tested("no_cases", bad, &["--cases", "0"]);
    assert!(!ok && said.contains("0 cases were asked for"), "{said}");

    // A condition with quotes and braces is said as it is written.
    let quoted =
        "#[property]\nfn q(a: u64) -> bool with {} requires format!(\"{a}\") == \"x\" { false }\n";
    let (ok, said) = tested("quoted", quoted, &[]);
    assert!(
        !ok && said.contains("`format!(\"{a}\") == \"x\"`"),
        "{said}"
    );
}

#[test]
fn a_property_may_say_nothing_of_an_input() {
    let some = "#[property]\nfn some(a: u64) -> Option<bool> with {} { if a < 500 { return None; } Some(a >= 500) }\n";
    let (ok, said) = tested("some_said", some, &[]);
    assert!(ok && said.contains("PASS some (1000 cases"), "{said}");
    let rare = "#[property]\nfn rare(a: u64) -> Option<bool> with {} { (a > 5000 && a % 100 == 7).then_some(true) }\n";
    let (ok, said) = tested("rare", rare, &[]);
    assert!(
        ok && said.contains(" of 1000 cases were such that it says something"),
        "{said}"
    );
    // What speaks of nothing did not pass.
    let none = "#[property]\nfn none(a: u64) -> Option<bool> with {} { let _ = a; None }\n";
    let (ok, said) = tested("none_said", none, &[]);
    assert!(
        !ok && said.contains("NOT TESTED none: it says nothing (`None`) of any of the"),
        "{said}"
    );
    fails_at(
        "wrong_said",
        "#[property]\nfn wrong(a: u64) -> Option<bool> with {} { (a > 700).then_some(false) }\n",
        "a=701",
        "returned false",
    );
}

#[test]
fn what_no_case_came_to_is_said() {
    let src = r#"
fn open(key: u64) -> Result<u64, String> { if key % 1_000_003 == 77 && key > 9_000_000 { Ok(key) } else { Err("shut".into()) } }
#[property]
fn hollow(key: u64) -> bool with {} {
    let Ok(open) = open(key) else {
        return true;
    };
    let half = open / 2;
    half < open
}
#[property]
fn sound(a: u64, b: Option<bool>) -> bool with {} {
    let most = [a, 1].iter().max().map(|n| { let n = *n; n });
    match b {
        Some(true) => { assert!(most.is_some()); true }
        Some(false) if a == a => most >= Some(1),
        Some(_) => unreachable!(),
        None => return true,
    }
}
#[property]
fn seldom(a: u64) -> bool with {} {
    if a > 2_000_000 && a % 600 == 7 {
        let near = a;
        return near > 0;
    }
    a == a
}
#[property]
fn shy(a: u64) -> Option<bool> with {} {
    if a % 2 == 1 {
        let _ = a;
        return None;
    }
    Some(a == a)
}
fn refuses(key: u64) -> Result<u64, String> ensures result.as_ref().map_or(true, |n| *n > 9) { open(key) }
fn finds(n: u8) -> Option<u8> ensures result != Some(3) { (n > 3).then_some(n) }
"#;
    let (ok, said) = tested("came_to", src, &["--seed", "5"]);
    assert!(ok, "{said}");
    assert!(
        said.contains("PASS hollow (1000 cases, base_seed=5); no case came to line 8\n"),
        "{said}"
    );
    assert!(
        said.contains("PASS sound (1000 cases, base_seed=5)\n"),
        "{said}"
    );
    assert!(
        said.contains("PASS seldom (1000 cases, base_seed=5); few came to line 24 ("),
        "{said}"
    );
    // What it came to before it said nothing counts, too.
    assert!(
        said.contains("PASS shy (1000 cases, base_seed=5)\n"),
        "{said}"
    );
    assert!(
        said.contains("PASS refuses (1000 cases, base_seed=5); it gave `Err` each time\n"),
        "{said}"
    );
    assert!(
        said.contains("PASS finds (1000 cases, base_seed=5)\n"),
        "{said}"
    );
}

#[test]
fn few_cases_are_said_to_be_few() {
    let few =
        "#[property]\nfn few(a: u64) -> bool with {} requires a > 5000 && a % 100 == 7 { true }\n";
    let (ok, said) = tested("few", few, &[]);
    assert!(ok, "{said}");
    let met = said
        .split_once("PASS few (only ")
        .and_then(|(_, rest)| rest.split_once(" of 1000 cases met"));
    let met: u32 = met.expect(&said).0.parse().unwrap();
    assert!((1..1000).contains(&met), "{said}");
}

#[test]
fn a_property_that_is_not_run_is_said() {
    let not = r#"
pub struct A(u64);
impl A {
    #[property]
    fn own(&self, a: u64) -> bool with {} { false }
}
mod low {
    trait Known {}
    struct Of<T>(T);
    impl<T: Known> Of<T> {
        #[property]
        fn of(a: u64) -> bool with {} { false }
    }
    #[property]
    fn any<T>(a: u64) -> bool with {} where T: Known + Clone { false }
    #[property]
    fn all<T: Known>(a: u64) -> bool with {} { false }
    #[cfg(windows)]
    #[property]
    fn there(a: u64) -> bool with {} { false }
}
"#;
    let (ok, said) = tested("not", not, &[]);
    assert!(!ok, "{said}");
    assert!(
        said.contains("SKIPPED A::own: there is no way to make a `A`: its fields"),
        "{said}"
    );
    assert!(
        said.contains("SKIPPED low::Of::of: it is generic"),
        "{said}"
    );
    assert!(
        said.contains("SKIPPED low::any: it is generic, and there is no type to try as `T: Known`"),
        "{said}"
    );
    assert!(
        said.contains("SKIPPED low::there: its `cfg` leaves it out"),
        "{said}"
    );

    let fine = "#[property]\nfn fine(a: u64) -> bool with {} { a == a }\n";
    let (ok, said) = tested("some", &format!("{fine}{not}"), &[]);
    assert!(
        ok && said.contains("1 PROPERTY TEST(S) PASSED, 5 SKIPPED"),
        "{said}"
    );

    let (ok, said) = tested("none", "fn f() {}\n", &[]);
    assert!(ok && said.contains("NO PROPERTY TESTS"), "{said}");
}

#[test]
fn a_property_in_a_module_or_an_impl_is_run() {
    // What it names is private to where it stands.
    let src = r#"
type Seen = { Clock, mut Draw };
mod ports {
    #[effect]
    pub trait Clock: Send { fn now(&self) -> u64; }
    #[effect]
    pub trait Draw { fn next_u64(&mut self) -> u64; }
}
mod outer {
    mod inner {
        use crate::ports::{Clock, Draw};
        const LIMIT: u64 = 7_654_321;
        struct Page(u64);
        fn fits(a: u64) -> bool { a <= LIMIT }

        #[property]
        fn same(a: u64) -> bool with {} { a == a }

        impl Page {
            const MOST: u64 = 100;
            #[property]
            fn new(a: u64) -> Self with {}
                requires fits(a)
                ensures result.0 <= Self::MOST
            { Self(a.min(Self::MOST)) }

            #[property]
            fn same(a: u64) -> bool with {} { a <= LIMIT }
        }

        #[property]
        fn drawn(most: Option<u64>) -> bool with Seen {
            let _ = Clock::now();
            Draw::next_u64();
            most != Some(77)
        }
    }
    #[cfg(test)]
    mod tests {
        use super::*;
        #[property]
        fn in_tests(a: u64) -> bool with {} { a < 5 }
        #[test]
        fn not_a_property() {}
    }
}
"#;
    let (ok, said) = tested("inside", src, &[]);
    assert!(!ok, "{said}");
    assert!(
        said.contains("PASS outer::inner::same (1000 cases"),
        "{said}"
    );
    assert!(
        said.contains("PASS outer::inner::Page::new (1000 cases"),
        "{said}"
    );
    assert!(
        said.contains("FAILED outer::inner::Page::same") && said.contains("a=7654322)"),
        "{said}"
    );
    assert!(
        said.contains("FAILED outer::inner::drawn") && said.contains("most=Some(77))"),
        "{said}"
    );
    assert!(
        said.contains("FAILED outer::tests::in_tests") && said.contains("a=5)"),
        "{said}"
    );
    assert!(!said.contains("SKIPPED"), "{said}");
}

#[test]
fn what_cannot_be_given_is_said() {
    let other = "mod m {\n    #[effect]\n    pub trait Clock { fn millis(&self) -> i64; }\n    #[property]\n    fn p(a: u64) -> bool with { Clock } { Clock::millis() == 0 }\n}\n";
    let (ok, said) = tested("other_clock", other, &[]);
    assert!(
        !ok && said.contains("property `m::p` requires effect `Clock`"),
        "{said}"
    );

    let made = "pub struct Id(u64);\n#[property]\nfn p(id: Id) -> bool with {} { true }\n";
    let (ok, said) = tested("no_input", made, &[]);
    assert!(
        !ok && said.contains("SKIPPED p: there is no way to make a `Id`"),
        "{said}"
    );
}

/// The property fails, and this is the smallest that makes it fail.
fn fails_at(name: &str, src: &str, smallest: &str, why: &str) {
    let (ok, said) = tested(name, src, &[]);
    assert!(!ok, "{said}");
    assert!(
        said.contains(&format!("minimal counterexample: {smallest}): ")),
        "{said}"
    );
    assert!(said.contains(why), "{said}");
}

#[test]
fn what_fails_only_for_large_numbers_is_found() {
    fails_at(
        "sum",
        "#[property]\nfn sum(a: u64, b: u64) -> u64 with {} ensures result >= a { a + b }\n",
        "a=9223372036854775808, b=9223372036854775808",
        "attempt to add with overflow",
    );
    fails_at(
        "abs",
        "#[property]\nfn abs(a: i64) -> i64 with {} ensures result >= 0 { a.abs() }\n",
        "a=-9223372036854775808",
        "overflow",
    );
    fails_at(
        "cut",
        "#[property]\nfn cut(a: u64) -> bool with {} { a as u32 as u64 == a }\n",
        "a=4294967296",
        "returned false",
    );
    fails_at(
        "small",
        "#[property]\nfn small(a: u8, b: i16) -> bool with {} requires b == 0 { a < 200 }\n",
        "a=200, b=0",
        "returned false",
    );
}

#[test]
fn what_requires_bounds_does_not_overflow() {
    let bound = "const MOST: u64 = 1_000_000;\n#[property]\nfn sum(a: u64, b: u64) -> u64 with {} requires a <= MOST && b <= MOST ensures result >= a { a + b }\n";
    let (ok, said) = tested("bound", bound, &[]);
    assert!(ok && said.contains("PASS sum (1000 cases"), "{said}");

    // A condition that itself does not fit is not met.
    let fits = "#[property]\nfn sum(a: u64, b: u64) -> u64 with {} requires a + b < u64::MAX ensures result >= a { a + b }\n";
    let (ok, said) = tested("fits", fits, &[]);
    assert!(ok && said.contains("PASS sum (1000 cases"), "{said}");
}

#[test]
fn the_numbers_of_the_property_are_tried() {
    fails_at(
        "literal",
        "#[property]\nfn literal(a: u64) -> bool with {} requires a > 5000 { a != 123_456_789 }\n",
        "a=123456789",
        "returned false",
    );
    fails_at(
        "constant",
        "const LIMIT: u64 = 7_654_321;\n#[property]\nfn constant(a: u64) -> bool with {} { a <= LIMIT }\n",
        "a=7654322",
        "returned false",
    );
    fails_at(
        "same",
        "#[property]\nfn same(a: u64, b: u64) -> bool with {} requires a > 5000 { a != b }\n",
        "a=5001, b=5001",
        "returned false",
    );
    fails_at(
        "float",
        "#[property]\nfn float(a: f64) -> bool with {} { a < 25000.0 }\n",
        "a=25000.0",
        "returned false",
    );
}

#[test]
fn the_same_seed_says_the_same() {
    let src = "#[property]\nfn p(a: u64, b: i32) -> bool with {} { a < 77_000 || b > -300 }\n";
    let first = tested("again", src, &["--seed", "11"]);
    assert!(
        !first.0 && first.1.contains("a=77000, b=-300"),
        "{}",
        first.1
    );
    assert_eq!(first, tested("again", src, &["--seed", "11"]));
}
