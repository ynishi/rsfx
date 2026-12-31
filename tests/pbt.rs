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

/// Runs `rsfx test` on `src` and returns whether it passes, and its output.
fn run_test(name: &str, src: &str, args: &[&str]) -> (bool, String) {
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
    let output = [out.stdout, out.stderr].concat();
    (
        out.status.success(),
        String::from_utf8_lossy(&output).into_owned(),
    )
}

#[test]
fn property_with_no_tested_case_does_not_pass() {
    let never = "#[property]\nfn never(a: u64) -> bool with {} requires a > 5 && a < 5 { false }\n";
    let (ok, output) = run_test("never", never, &[]);
    assert!(!ok, "{output}");
    assert!(
        output.contains("NOT TESTED never: no generated input"),
        "{output}"
    );
    assert!(output.contains("`a > 5 && a < 5`"), "{output}");

    let bad = "#[property]\nfn bad(a: u64) -> bool with {} { false }\n";
    let (ok, output) = run_test("no_cases", bad, &["--cases", "0"]);
    assert!(!ok && output.contains("0 cases were requested"), "{output}");

    // A condition with quotes and braces is printed verbatim.
    let quoted =
        "#[property]\nfn q(a: u64) -> bool with {} requires format!(\"{a}\") == \"x\" { false }\n";
    let (ok, output) = run_test("quoted", quoted, &[]);
    assert!(
        !ok && output.contains("`format!(\"{a}\") == \"x\"`"),
        "{output}"
    );
}

#[test]
fn property_may_discard_inputs() {
    let some = "#[property]\nfn some(a: u64) -> Option<bool> with {} { if a < 500 { return None; } Some(a >= 500) }\n";
    let (ok, output) = run_test("some_said", some, &[]);
    assert!(ok && output.contains("PASS some (1000 cases"), "{output}");
    let rare = "#[property]\nfn rare(a: u64) -> Option<bool> with {} { (a > 5000 && a % 100 == 7).then_some(true) }\n";
    let (ok, output) = run_test("rare", rare, &[]);
    assert!(
        ok && output.contains(" of 1000 cases were not discarded"),
        "{output}"
    );
    // A property that discards every input does not pass.
    let none = "#[property]\nfn none(a: u64) -> Option<bool> with {} { let _ = a; None }\n";
    let (ok, output) = run_test("none_said", none, &[]);
    assert!(
        !ok && output.contains(
            "NOT TESTED none: the property discarded all 50000 inputs it was called with"
        ),
        "{output}"
    );
    fails_at(
        "wrong_said",
        "#[property]\nfn wrong(a: u64) -> Option<bool> with {} { (a > 700).then_some(false) }\n",
        "a=701",
        "returned false",
    );
}

#[test]
fn reports_lines_no_case_covered() {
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
    let (ok, output) = run_test("came_to", src, &["--seed", "5"]);
    assert!(ok, "{output}");
    assert!(
        output.contains(
            "PASS hollow (1000 cases, base_seed=5); line 8 was not covered by any case\n"
        ),
        "{output}"
    );
    assert!(
        output.contains("PASS sound (1000 cases, base_seed=5)\n"),
        "{output}"
    );
    assert!(
        output.contains("PASS seldom (1000 cases, base_seed=5); covered by few cases: line 24 ("),
        "{output}"
    );
    // Lines covered before a case is discarded count, too.
    assert!(
        output.contains("PASS shy (1000 cases, base_seed=5)\n"),
        "{output}"
    );
    assert!(
        output
            .contains("PASS refuses (1000 cases, base_seed=5); it returned `Err` in every case\n"),
        "{output}"
    );
    assert!(
        output.contains("PASS finds (1000 cases, base_seed=5)\n"),
        "{output}"
    );
}

#[test]
fn reports_a_low_number_of_satisfying_cases() {
    let few =
        "#[property]\nfn few(a: u64) -> bool with {} requires a > 5000 && a % 100 == 7 { true }\n";
    let (ok, output) = run_test("few", few, &[]);
    assert!(ok, "{output}");
    let satisfied = output
        .split_once("PASS few (only ")
        .and_then(|(_, rest)| rest.split_once(" of 1000 cases satisfied"));
    let satisfied: u32 = satisfied.expect(&output).0.parse().unwrap();
    assert!((1..1000).contains(&satisfied), "{output}");
}

#[test]
fn skipped_properties_are_reported() {
    let skipped = r#"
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
    let (ok, output) = run_test("not", skipped, &[]);
    assert!(!ok, "{output}");
    assert!(
        output.contains("SKIPPED A::own: cannot generate a value of type `A`: its fields"),
        "{output}"
    );
    assert!(
        output.contains("SKIPPED low::Of::of: it is generic"),
        "{output}"
    );
    assert!(
        output.contains(
            "SKIPPED low::any: it is generic, and `rsfx test` has no concrete type for `T: Known`"
        ),
        "{output}"
    );
    assert!(
        output.contains("SKIPPED low::there: it is excluded by `#[cfg]`"),
        "{output}"
    );

    let fine = "#[property]\nfn fine(a: u64) -> bool with {} { a == a }\n";
    let (ok, output) = run_test("some", &format!("{fine}{skipped}"), &[]);
    assert!(
        ok && output.contains("1 PROPERTY TEST(S) PASSED, 5 SKIPPED"),
        "{output}"
    );

    let (ok, output) = run_test("none", "fn f() {}\n", &[]);
    assert!(ok && output.contains("NO PROPERTY TESTS"), "{output}");
}

#[test]
fn a_property_in_a_module_or_an_impl_is_run() {
    // The items that a property names are private to its module.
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
    let (ok, output) = run_test("inside", src, &[]);
    assert!(!ok, "{output}");
    assert!(
        output.contains("PASS outer::inner::same (1000 cases"),
        "{output}"
    );
    assert!(
        output.contains("PASS outer::inner::Page::new (1000 cases"),
        "{output}"
    );
    assert!(
        output.contains("FAILED outer::inner::Page::same") && output.contains("a=7654322)"),
        "{output}"
    );
    assert!(
        output.contains("FAILED outer::inner::drawn") && output.contains("most=Some(77))"),
        "{output}"
    );
    assert!(
        output.contains("FAILED outer::tests::in_tests") && output.contains("a=5)"),
        "{output}"
    );
    assert!(!output.contains("SKIPPED"), "{output}");
}

#[test]
fn unsupported_inputs_are_reported() {
    let other_clock = "mod m {\n    #[effect]\n    pub trait Clock { fn millis(&self) -> i64; }\n    #[property]\n    fn p(a: u64) -> bool with { Clock } { Clock::millis() == 0 }\n}\n";
    let (ok, output) = run_test("other_clock", other_clock, &[]);
    assert!(
        !ok && output.contains("property `m::p` has effect `Clock`"),
        "{output}"
    );

    let no_generator = "pub struct Id(u64);\n#[property]\nfn p(id: Id) -> bool with {} { true }\n";
    let (ok, output) = run_test("no_input", no_generator, &[]);
    assert!(
        !ok && output.contains("SKIPPED p: cannot generate a value of type `Id`"),
        "{output}"
    );
}

/// Asserts that the property fails for the reason `why`, with `smallest` as the minimal
/// counterexample.
fn fails_at(name: &str, src: &str, smallest: &str, why: &str) {
    let (ok, output) = run_test(name, src, &[]);
    assert!(!ok, "{output}");
    assert!(
        output.contains(&format!("minimal counterexample: {smallest}): ")),
        "{output}"
    );
    assert!(output.contains(why), "{output}");
}

#[test]
fn finds_failures_that_need_large_numbers() {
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
fn inputs_bounded_by_requires_do_not_overflow() {
    let bound = "const MOST: u64 = 1_000_000;\n#[property]\nfn sum(a: u64, b: u64) -> u64 with {} requires a <= MOST && b <= MOST ensures result >= a { a + b }\n";
    let (ok, output) = run_test("bound", bound, &[]);
    assert!(ok && output.contains("PASS sum (1000 cases"), "{output}");

    // A condition that itself overflows counts as not satisfied.
    let fits = "#[property]\nfn sum(a: u64, b: u64) -> u64 with {} requires a + b < u64::MAX ensures result >= a { a + b }\n";
    let (ok, output) = run_test("fits", fits, &[]);
    assert!(ok && output.contains("PASS sum (1000 cases"), "{output}");
}

#[test]
fn generates_the_literals_of_the_property() {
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
fn same_seed_gives_the_same_output() {
    let src = "#[property]\nfn p(a: u64, b: i32) -> bool with {} { a < 77_000 || b > -300 }\n";
    let first = run_test("again", src, &["--seed", "11"]);
    assert!(
        !first.0 && first.1.contains("a=77000, b=-300"),
        "{}",
        first.1
    );
    assert_eq!(first, run_test("again", src, &["--seed", "11"]));
}

#[test]
fn generates_128_bit_integers() {
    let src = "pub fn half(n: u128) -> u128\n    ensures result <= n\n{\n    n / 2\n}\n\npub fn same(n: i128) -> i128\n    ensures result == n\n{\n    n\n}\n\nfn main() {}\n";
    let (ok, output) = run_test("wide", src, &[]);
    assert!(ok, "{output}");
    assert!(output.contains("PASS half (1000 cases"), "{output}");
    assert!(output.contains("PASS same (1000 cases"), "{output}");
}

#[test]
fn finds_failures_beyond_64_bits() {
    fails_at(
        "above_u64",
        "pub fn fits(n: u128) -> bool ensures result { n <= u64::MAX as u128 }\n",
        "n=18446744073709551616",
        "fits",
    );
    fails_at(
        "below_i64",
        "pub fn fits(n: i128) -> bool ensures result { n >= i64::MIN as i128 }\n",
        "n=-9223372036854775809",
        "fits",
    );
    fails_at(
        "negated_min",
        "pub fn negates(n: i128) -> bool ensures result { n.checked_neg().is_some() }\n",
        "n=-170141183460469231731687303715884105728",
        "negates",
    );
    fails_at(
        "wide_literal",
        "pub fn differs(a: u128) -> bool ensures result { a != 123456789012345678901234567890 }\n",
        "a=123456789012345678901234567890",
        "differs",
    );
}

#[test]
fn generates_the_ends_of_the_128_bit_types() {
    let src = r#"
pub fn ends(a: u128, b: i128) -> bool
    ensures result
    covers a == u128::MIN
    covers a == u128::MAX
    covers b == i128::MIN
    covers b == i128::MAX
{ a <= u128::MAX && b <= i128::MAX }
"#;
    let (ok, output) = run_test("wide_ends", src, &[]);
    assert!(ok && output.contains("PASS ends (1000 cases"), "{output}");
}

#[test]
fn repeats_the_values_of_a_case_beyond_i128() {
    // The ends of the range are excluded, so that only a value generated before can match.
    let large = r#"
pub fn large(a: u128, b: u128) -> bool
    ensures result
    covers a == b && a > i128::MAX as u128 + 1 && a < u128::MAX - 1
{ a == b || a != b }
"#;
    let (ok, output) = run_test("wide_repeat", large, &["--cases", "500000"]);
    assert!(
        ok && output.contains("PASS large (500000 cases"),
        "{output}"
    );

    let mixed = r#"
pub fn mixed(a: u64, b: u128) -> bool
    ensures result
    covers a > 1000 && b == a as u128
{ b == a as u128 || b != a as u128 }
"#;
    let (ok, output) = run_test("wide_mixed", mixed, &[]);
    assert!(ok && output.contains("PASS mixed (1000 cases"), "{output}");
}

#[test]
fn values_at_the_ends_of_i128_do_not_overflow() {
    let src = "pub fn order(a: i128, b: i128, c: i64) -> bool ensures result { let _ = c; a <= b || a > b }\n";
    // An overflow needs a value at an end, repeated with one more or one less: 1000 cases have none.
    let (ok, output) = run_test("wide_order", src, &["--cases", "5000"]);
    assert!(ok && output.contains("PASS order (5000 cases"), "{output}");
    assert!(!output.contains("internal error in"), "{output}");
}

#[test]
fn same_seed_gives_the_same_128_bit_values() {
    let src = "#[property]\nfn p(a: u128, b: i128) -> bool with {} { a < 77_000 || b > -300 }\n";
    let first = run_test("wide_again", src, &["--seed", "11"]);
    assert!(
        !first.0 && first.1.contains("a=77000, b=-300"),
        "{}",
        first.1
    );
    assert_eq!(first, run_test("wide_again", src, &["--seed", "11"]));
}

/// Without 128-bit arguments, a seed generates the inputs that it always has.
#[test]
fn inputs_without_128_bit_integers_are_unchanged() {
    let src = r#"const LIMIT: u64 = 7_654_321;
pub fn unsigned(a: u64, b: u64, c: u8) -> bool
    ensures result
    covers a > 5000
    covers a > LIMIT
    covers a == b
    covers a % 7 == 3
    covers c > 200
{ a <= LIMIT || a > LIMIT }
pub fn signed(a: i64, b: i64, c: i8) -> bool
    ensures result
    covers a < 0
    covers a < -5000
    covers a == b
    covers a % 7 == 3
    covers c == -128
{ a <= 77_000 || a > 77_000 }
pub fn nested(all: Vec<u32>, one: Option<i16>, f: f64) -> bool
    ensures result
    covers all.len() > 3
    covers all.iter().any(|n| n % 7 == 3)
    covers one == Some(500)
    covers one.is_none()
    covers f > 100.0
{ all.len() < 500 || one != Some(500) }

fn main() {}
"#;
    let cases: [(&[&str], [&str; 3]); 2] = [
        (
            &[],
            [
                "PASS unsigned (1000 cases, base_seed=1); covered `a > 5000` in 231 cases, `a > LIMIT` in 135, `a == b` in 41, `a % 7 == 3` in 172, `c > 200` in 87\n",
                "PASS signed (1000 cases, base_seed=1); covered `a < 0` in 446 cases, `a < -5000` in 128, `a == b` in 42, `a % 7 == 3` in 107, `c == -128` in 36\n",
                "PASS nested (1000 cases, base_seed=1); covered `all.len() > 3` in 658 cases, `all.iter().any(|n| n % 7 == 3)` in 584, `one == Some(500)` in 12, `one.is_none()` in 264, `f > 100.0` in 397\n",
            ],
        ),
        (
            &["--seed", "11"],
            [
                "PASS unsigned (1000 cases, base_seed=11); covered `a > 5000` in 255 cases, `a > LIMIT` in 142, `a == b` in 41, `a % 7 == 3` in 185, `c > 200` in 96\n",
                "PASS signed (1000 cases, base_seed=11); covered `a < 0` in 461 cases, `a < -5000` in 126, `a == b` in 33, `a % 7 == 3` in 84, `c == -128` in 38\n",
                "PASS nested (1000 cases, base_seed=11); covered `all.len() > 3` in 625 cases, `all.iter().any(|n| n % 7 == 3)` in 573, `one == Some(500)` in 4, `one.is_none()` in 244, `f > 100.0` in 400\n",
            ],
        ),
    ];
    for (args, lines) in cases {
        let (ok, output) = run_test("narrow_stream", src, args);
        assert!(ok, "{output}");
        for line in lines {
            assert!(output.contains(line), "{line}: {output}");
        }
    }
}
