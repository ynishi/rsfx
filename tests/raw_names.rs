//! Names are compared without `r#`, as `rustc` compares them: `r#now` and `now` are one name. Each
//! program here is also checked with its `r#`s removed, and has the same diagnostics. The matcher
//! of a macro is the exception, for `rsfx` as for `rustc`.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;

fn rsfx(name: &str, command: &str, program: &str) -> (bool, String) {
    let dir: PathBuf = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("raw_names")
        .join(name);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("main.rsfx"), program).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .current_dir(dir)
        .args(["--work-dir", "work", command, "main.rsfx"])
        .output()
        .unwrap();
    (
        out.status.success(),
        String::from_utf8([out.stdout, out.stderr].concat()).unwrap(),
    )
}

/// The error codes that `rsfx check` reports.
fn codes(name: &str, program: &str) -> BTreeSet<String> {
    let (ok, output) = rsfx(name, "check", program);
    let codes: BTreeSet<String> = output
        .split("error[")
        .skip(1)
        .filter_map(|rest| rest.split(']').next())
        .map(str::to_string)
        .collect();
    assert_eq!(ok, codes.is_empty(), "{name}: {output}");
    codes
}

/// The program without `r#`, except before a keyword, where it is needed.
fn plain(program: &str) -> String {
    const KEYWORDS: [&str; 5] = ["type", "fn", "mod", "in", "match"];
    let mut parts = program.split("r#");
    let mut out = parts.next().unwrap_or_default().to_string();
    for part in parts {
        let word: String = part
            .chars()
            .take_while(|ch| ch.is_alphanumeric() || *ch == '_')
            .collect();
        if KEYWORDS.contains(&word.as_str()) {
            out.push_str("r#");
        }
        out.push_str(part);
    }
    out
}

/// Asserts that `program`, and the same without `r#`, have exactly the diagnostic `expected`
/// (`""`: none).
fn assert_same(name: &str, program: &str, expected: &str) {
    let program = format!("{program}\nfn main() {{}}\n");
    let expected: BTreeSet<String> = expected.split_whitespace().map(str::to_string).collect();
    assert_eq!(codes(name, &program), expected, "{name}:\n{program}");
    let plain = plain(&program);
    assert_eq!(
        codes(&format!("{name}_plain"), &plain),
        expected,
        "{name} without `r#`:\n{plain}"
    );
}

const NOW: &str = "fn now() -> u32 with { Clock } { let _ = std::time::Instant::now(); 1 }\n";
const TOKEN: &str = "#[linear]\nstruct Token { id: u32 }\n\
    fn spend(token: Token) -> u32 with {} { let Token { id } = token; id }\n";
const OWNS: &str = "#[owns(Order, Line)]\n\
    mod order { pub struct Order { pub lines: Vec<Line> } pub struct Line { pub n: u32 } }\n";
const SEAL: &str = "#[seal_fields(Bill::total)]\nmod bill { pub struct Bill { pub total: u32 } }\n";
const LOG: &str = "#[effect]\ntrait Log { fn emit(&self, n: u32); }\n";
const WATCH: &str = "struct Watch;\n\
    impl Watch { fn start(&self) -> u32 with { Clock } { let _ = std::time::Instant::now(); 1 } }\n";

/// Asserts each case: a name, what precedes the code, the code, and the diagnostic.
fn assert_all(cases: &[(&str, &str, &str, &str)]) {
    for (name, before, code, expected) in cases {
        assert_same(name, &format!("{before}{code}"), expected);
    }
}

#[test]
fn a_raw_name_does_not_construct_an_owned_type_or_use_a_sealed_field() {
    let read = "fn f(bill: &bill::Bill) -> u32 { bill.r#total }";
    assert_all(&[
        (
            "raw_type",
            OWNS,
            "fn f() -> u32 { order::r#Line { n: 1 }.n }",
            "E0405",
        ),
        ("raw_field", SEAL, read, "E0412"),
        (
            "raw_variable",
            TOKEN,
            "fn f(token: Token) -> u32 with {} { spend(r#token) }",
            "",
        ),
    ]);
}

#[test]
fn an_effect_and_an_allocation_are_found_through_a_raw_name() {
    let grow = "fn r#grow() -> usize { vec![1u8].len() }\n";
    assert_all(&[
        ("call", NOW, "fn raw() -> u32 with {} { r#now() }", "E0101"),
        (
            "declared",
            &NOW.replace("fn now", "fn r#now"),
            "fn raw() -> u32 with {} { now() }",
            "E0101",
        ),
        (
            "alloc_declared",
            grow,
            "#[no_alloc]\nfn f() -> usize { grow() }",
            "E0404",
        ),
        (
            "alloc_call",
            &grow.replace("r#", ""),
            "#[no_alloc]\nfn f() -> usize { r#grow() }",
            "E0404",
        ),
        (
            "alloc_std",
            "",
            "#[no_alloc]\nfn f() -> usize { r#Vec::<u8>::r#with_capacity(4).len() }",
            "E0404",
        ),
        (
            "alloc_macro",
            "",
            "#[no_alloc]\nfn f() -> usize { r#vec![1u8].len() }",
            "E0404",
        ),
        (
            "alloc_method",
            "",
            "#[no_alloc]\nfn f(s: &str) -> usize { s.r#to_string().len() }",
            "E0404",
        ),
        (
            "std_path",
            "",
            "fn f() -> u32 with {} { let _ = r#std::time::r#Instant::r#now(); 1 }",
            "E0101",
        ),
        (
            "std_macro",
            "",
            "fn f() with {} { r#println!(\"x\") }",
            "E0101",
        ),
    ]);
}

#[test]
fn variables_and_labels() {
    let spend = "spend(token)";
    assert_all(&[
        (
            "declared_raw",
            TOKEN,
            &format!("fn f(r#token: Token) -> u32 with {{}} {{ {spend} }}"),
            "",
        ),
        (
            "let_raw",
            TOKEN,
            "fn f() -> u32 with {} { let r#t = Token { id: 1 }; spend(t) }",
            "",
        ),
        (
            "captured",
            TOKEN,
            "fn f(r#token: Token) -> String with { Console } { let r#m = spend(token); println!(\"{m}\"); format!(\"{m}\") }",
            "",
        ),
        // The `break` leaves the outer loop, past the consumption.
        (
            "label",
            TOKEN,
            "fn f(t: Token, stop: bool) -> u32 with {} { 'r#a: loop { loop { if stop { break 'a; } return spend(t); } } 0 }",
            "E0201",
        ),
    ]);
}

#[test]
fn types_fields_variants_and_methods() {
    let slots = "enum Slot { Full(Token), Empty }\n";
    assert_all(&[
        (
            "type_declared_raw",
            &OWNS.replace("struct Line", "struct r#Line"),
            "fn f() -> u32 { order::Line { n: 1 }.n }",
            "E0405",
        ),
        (
            "field_declared_raw",
            &SEAL.replace("pub total", "pub r#total"),
            "fn f(bill: &bill::Bill) -> u32 { bill.total }",
            "E0412",
        ),
        (
            "linear_field",
            TOKEN,
            "struct Pair { left: Token }\nfn f(p: Pair) -> u32 with {} { let Pair { r#left } = p; spend(left) }",
            "",
        ),
        (
            "linear_type",
            TOKEN,
            "fn f(t: r#Token) -> u32 with {} { 0 }",
            "E0201",
        ),
        (
            "variants",
            &format!("{TOKEN}{slots}"),
            "fn f(s: Slot) -> u32 with {} { match s { Slot::r#Full(t) => spend(t), Slot::r#Empty => 0 } }",
            "",
        ),
        (
            "wildcard",
            "enum K { A, B }\n",
            "#[no_wildcard_match]\nfn f(k: r#K) -> u32 { match k { r#K::r#A => 1, _ => 0 } }",
            "E0410",
        ),
        (
            "method",
            WATCH,
            "fn f(w: Watch) -> u32 with {} { w.r#start() }",
            "E0101",
        ),
        (
            "method_declared_raw",
            &WATCH.replace("fn start", "fn r#start"),
            "fn f(w: Watch) -> u32 with {} { w.start() }",
            "E0101",
        ),
        (
            "alias",
            WATCH,
            "type r#V = Watch;\nfn f(w: V) -> u32 with {} { w.r#start() }",
            "E0101",
        ),
    ]);
}

#[test]
fn modules_and_the_lists_of_the_module_rules() {
    let clock = "mod clock { pub fn now() -> u32 with { Clock } { 1 } }\n";
    assert_all(&[
        (
            "module_path",
            clock,
            "fn f() -> u32 with {} { r#clock::now() }",
            "E0101",
        ),
        (
            "module_declared_raw",
            &clock.replace("mod clock", "mod r#clock"),
            "fn f() -> u32 with {} { clock::now() }",
            "E0101",
        ),
        (
            "use_raw",
            clock,
            "use clock::r#now as tick;\nfn f() -> u32 with {} { r#tick() }",
            "E0101",
        ),
        (
            "owns_list",
            "",
            "#[owns(r#Order, r#Line)]\nmod order { pub struct Order { pub lines: Vec<Line> } pub struct Line { pub n: u32 } }\nfn f() -> u32 { order::Line { n: 1 }.n }",
            "E0405",
        ),
        (
            "seal_list",
            &SEAL.replace("Bill::total", "r#Bill::r#total"),
            "fn f(bill: &bill::Bill) -> u32 { bill.total }",
            "E0412",
        ),
        (
            "deps_list",
            "mod low { pub fn f() {} }\n",
            "#[deps(r#low)]\nmod high { pub fn g() { crate::low::f() } }",
            "",
        ),
        (
            "no_swallow_module",
            "",
            "#[no_swallow]\nmod r#m { fn g() -> Result<u32, u32> { Ok(1) } pub fn f() { let _ = g(); } }",
            "E0408",
        ),
    ]);
}

#[test]
fn effects() {
    let handler = "struct Q;\nimpl Log for Q { fn emit(&self, n: u32) {} }\nfn one() with { Log } { Log::emit(1) }\n";
    assert_all(&[
        (
            "with_raw",
            LOG,
            "fn one() with { r#Log } { Log::emit(1) }",
            "",
        ),
        (
            "builtin_raw",
            NOW,
            "fn f() -> u32 with { r#Clock } { now() }",
            "",
        ),
        (
            "operation",
            LOG,
            "fn f() with {} { r#Log::r#emit(1) }",
            "E0101",
        ),
        (
            "using",
            &format!("{LOG}{handler}"),
            "fn run() with {} { using r#Log = Q; one() }",
            "",
        ),
        (
            "declared_twice",
            "",
            "mod a { #[effect]\npub trait Log { fn emit(&self); } }\nmod b { #[effect]\npub trait r#Log { fn emit(&self); } }",
            "E0114",
        ),
    ]);
}

#[test]
fn macros_and_their_arguments() {
    assert_all(&[
        (
            "macro_called_raw",
            NOW,
            "macro_rules! tick { () => { now() }; }\nfn f() -> u32 with {} { r#tick!() }",
            "E0101",
        ),
        (
            "macro_defined_raw",
            NOW,
            "macro_rules! r#tick { () => { now() }; }\nfn f() -> u32 with {} { tick!() }",
            "E0101",
        ),
        (
            "macro_body_raw",
            NOW,
            "macro_rules! tick { () => { r#now() }; }\nfn f() -> u32 with {} { tick!() }",
            "E0101",
        ),
        (
            "macro_argument",
            TOKEN,
            "macro_rules! use_it { ($e:expr) => { spend($e) }; }\nfn f(token: Token) -> u32 with {} { use_it!(r#token) }",
            "",
        ),
        (
            "metavariable",
            TOKEN,
            "macro_rules! use_it { ($r#e:expr) => { spend($e) }; }\nfn f(token: Token) -> u32 with {} { use_it!(token) }",
            "",
        ),
    ]);
}

#[test]
fn standard_names_and_built_in_attributes() {
    let result = "fn g() -> Result<u32, u32> { Ok(1) }\n";
    assert_all(&[
        (
            "swallow_ok",
            result,
            "#[no_swallow]\nfn f() { let _ = g().r#ok(); }",
            "E0408",
        ),
        (
            "swallow_pattern",
            result,
            "#[no_swallow]\nfn f() -> u32 { match g() { r#Ok(n) => n, r#Err(_) => 0 } }",
            "E0408",
        ),
        (
            "drop",
            TOKEN,
            "fn f(t: Token) with {} { r#drop(t) }",
            "E0201",
        ),
        (
            "none",
            TOKEN,
            "fn f(t: Option<Token>) -> u32 with {} { match t { r#Some(t) => spend(t), r#None => 0 } }",
            "",
        ),
        (
            "derive",
            &TOKEN.replace("#[linear]\n", "#[linear]\n#[r#derive(r#Clone)]\n"),
            "fn f(t: Token) -> u32 with {} { spend(t) }",
            "E0202",
        ),
        (
            "cfg",
            NOW,
            "#[r#cfg(any())]\nfn f() -> u32 with {} { now() }",
            "",
        ),
    ]);
}

/// `rustc` takes `r#x` and `x` for different tokens in the matcher of a macro.
#[test]
fn a_matcher_tells_a_raw_name_from_a_plain_one() {
    let pick = "macro_rules! pick { (r#x) => { now() }; (x) => { 1 }; }\n";
    let forwarded = "macro_rules! inner { (x) => { now() }; ($o:tt) => { 1 }; }\n\
        macro_rules! pick { ($i:ident) => { inner!($i) }; }\n";
    let check = |name: &str, rules: &str, call: &str| {
        let program = format!("{NOW}{rules}fn f() -> u32 with {{}} {{ {call} }}\nfn main() {{}}\n");
        codes(name, &program).into_iter().collect::<Vec<_>>()
    };
    assert_eq!(
        check("matcher_plain", pick, "pick!(x)"),
        Vec::<String>::new()
    );
    assert_eq!(check("matcher_raw", pick, "pick!(r#x)"), ["E0101"]);
    assert_eq!(
        check("matcher_forwarded", forwarded, "pick!(r#x)"),
        Vec::<String>::new()
    );
    assert_eq!(
        check("matcher_forwarded_plain", forwarded, "pick!(x)"),
        ["E0101"]
    );
}

/// A keyword is a name only with `r#`, which the generated Rust keeps, and an identifier that
/// `rsfx` builds from the name has none.
const KEYWORD_NAMES: &str = r#"#[effect]
trait r#type { fn r#match(&self, r#in: u32) -> u32; }
struct Q;
impl r#type for Q { fn r#match(&self, r#in: u32) -> u32 { r#in } }
fn one() -> u32 with { r#type } { r#type::r#match(1) }
mod r#mod { pub fn r#fn(r#in: u32) -> u32 ensures result == r#in { r#in } }
trait Len { fn r#loop(&self, r#in: String) -> usize; }
impl Len for Q {
    fn r#loop(&self, mut r#in: String) -> usize
    ensures result == r#in.len()
    { r#in.len() }
}
fn main() { using r#type = Q; one(); r#mod::r#fn(1); }
"#;

#[test]
fn a_keyword_as_a_name_is_still_generated() {
    let (ok, output) = rsfx("keywords", "check", KEYWORD_NAMES);
    assert!(ok, "{output}");
    let (ok, rust) = rsfx("keywords_emitted", "emit-rust", KEYWORD_NAMES);
    assert!(ok, "{rust}");
    assert!(!rust.contains("_r#"), "{rust}");
    insta::assert_snapshot!(rust);
}

/// The path of a module with a keyword as its name is written out for a mock.
const KEYWORD_PROPERTY: &str = r#"mod r#mod {
    #[effect]
    pub trait Store { fn get(&self) -> u32; }
}
use r#mod::Store;
#[mock(Store)]
struct Fixed { n: u32 }
impl Store for Fixed { fn get(&self) -> u32 { self.n } }
#[property]
fn r#type(r#in: u32) -> bool with { Store } { Store::get() >= 0 || r#in == 0 }
fn main() {}
"#;

#[test]
fn a_property_with_a_keyword_as_its_name_is_tested() {
    let (ok, output) = rsfx("property", "test", KEYWORD_PROPERTY);
    assert!(ok && output.contains("PASS r#type"), "{output}");
}

/// The name alone does not make it a macro of the standard library: what a `use` imports by it where
/// it is called does.
#[test]
fn a_macro_imported_by_the_name_of_a_console_macro_needs_no_console() {
    let noted = "mod m {\n\
        macro_rules! note { ({ #[$m:meta] $b:block $e:expr }) => {{ $b $e }}; }\n\
        pub(crate) use note;\n}\n";
    let quiet = "r#dbg!({ #[cfg(any())] { } n })";
    let in_module = format!("use m::note as dbg;\nfn f(n: u32) -> u32 {{ {quiet} }}");
    let in_body = format!("fn f(n: u32) -> u32 {{ use m::note as dbg; {quiet} }}");
    let in_other_body = "fn g() -> u32 { use m::note as dbg; 1 }\n\
        fn f(n: u32) -> u32 { r#dbg!(n) }";
    let after_block = "fn f(n: u32) -> u32 { { use m::note as dbg; } r#dbg!(n) }";
    let in_rules = "mod other { macro_rules! unused { () => { use crate::m::note as dbg; }; } }\n\
        fn f(n: u32) -> u32 { r#dbg!(n) }";
    let exported = "mod m { pub(crate) use std::println as note; }\nuse m::note as print;\n";
    let function = "mod m { pub fn note() {} }\nuse m::note as dbg;\n";
    let call = "fn f(n: u32) -> u32 { r#dbg!(n) }";
    assert_all(&[
        ("console_renamed", noted, &in_module, ""),
        ("console_in_body", noted, &in_body, ""),
        ("console_other_body", noted, in_other_body, "E0101"),
        ("console_after_block", noted, after_block, "E0101"),
        ("console_in_rules", noted, in_rules, "E0101"),
        (
            "console_exported",
            exported,
            "fn f() { r#print!() }",
            "E0101",
        ),
        ("console_function", function, call, "E0101"),
        ("console_std", "", call, "E0101"),
        ("console_std_use", "use std::dbg;\n", call, "E0101"),
        (
            "console_std_as",
            "use std::eprintln as println;\n",
            "fn f() { r#println!() }",
            "E0101",
        ),
    ]);
}

/// Two configurations may write one name in two ways.
#[test]
fn configurations_are_compared_without_raw_prefixes() {
    let run = "#[effect]\ntrait Log { fn put(&mut self, n: u64); }\n\
        fn run() -> u64 with { mut Log } { Log::put(1); 3 }\nstruct S;\n";
    let call = "#[cfg(unix)]\nimpl S { fn go(&self) -> u64 with { mut Log } { run() } }\n\
        #[cfg(windows)]\nimpl r#S { fn go(&self) -> u64 with { mut Log } { run() + 1 } }\n\
        fn f(s: &S) -> u64 with { mut Log } { s.r#go() }";
    let twice = "#[cfg(feature = \"a\")]\nimpl S { fn go(&self) {} }\n\
        #[cfg(unix)]\nimpl r#S { fn go(&self) {} }\nfn f(s: &S) { s.go() }";
    let message = "#[cfg(unix)]\nfn now() -> u32 with { Clock } { let _ = std::time::Instant::now(); 1 }\n\
        #[cfg(not(unix))]\nfn now() -> u32 with { Clock } { let _ = std::time::Instant::now(); 2 }\n\
        fn f() -> u32 with { std::r#Clock } { now() }";
    assert_all(&[
        ("cfg_method", run, call, ""),
        ("cfg_twice", "struct S;\n", twice, ""),
        ("cfg_std_effect", "", message, ""),
    ]);

    // One error, not one for each way to write the type.
    let lost = "mod m { #[linear]\npub struct Token { pub id: u32 } }\n\
        #[cfg(unix)]\nuse m::r#Token;\n#[cfg(not(unix))]\nuse m::Token;\n\
        fn lose(token: Token) {}\nfn main() {}\n";
    let (_, output) = rsfx("cfg_message", "check", lost);
    assert_eq!(output.matches("error[E0201]").count(), 1, "{output}");

    // Two ways to write a property: none of them is left out.
    let property = "#[cfg(unix)]\nmod imp { pub fn r#cap() -> u64 ensures result <= 10 { 5 } }\n\
        #[cfg(not(unix))]\nmod imp { pub fn cap() -> u64 ensures result <= 10 { 5 } }\n\
        fn main() {}\n";
    let (ok, output) = rsfx("cfg_property", "test", property);
    assert!(ok && !output.contains("SKIPPED"), "{output}");
}
