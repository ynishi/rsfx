//! Compares what [`callees`](crate::domain::callees) finds for a call with the function that
//! `rustc` resolves it to, as `rustc --emit=mir` prints it. The form of that text may change with
//! each release, which this test can take because its toolchain is fixed: each probe states the
//! whole list of the calls in its function, so that a change of the form fails it.
//!
//! ```text
//! the program --> rustc --emit=mir --> the calls of each `fn probe_..`  == what the probe states
//!            \--> the call in the same function --> callees            == what the probe states
//! ```

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::Command;

use anyhow::{Context, Result, anyhow, ensure};
use syn::visit::{self, Visit};

use crate::domain::callees::{PathUse, Site, Target, of_method, of_path};
use crate::domain::macros::Configured;
use crate::domain::members::Members;
use crate::domain::parser::parse_program;
use crate::domain::scopes::Scopes;
use crate::domain::symbols::{FnId, Open, Placed, Source, Symbols, Ty, names_of_expr};
use crate::domain::type_facts::TypeFacts;
use crate::domain::types::{BodyTypes, infer_expanded};
use crate::domain::word::{Word, joined};

/// A program of plain Rust, which is also one of rsfx. `//@name` marks the line of a declaration.
const PROGRAM: &str = r#"#![allow(unused, unconditional_recursion)]
use std::ops::Deref;

fn free(x: u32) -> u32 { x } //@free

mod m {
    pub fn inside(x: u32) -> u32 { x } //@inside
    pub struct M;
    impl M {
        pub fn go(&self) {} //@go
    }
    pub trait T {
        fn t(&self) {} //@t
    }
    impl T for M {}
}

#[derive(Clone)]
struct Label {
    text: u32,
}

struct Inner;

impl Inner {
    fn tick(&self) -> u32 { 1 } //@tick
    fn make() -> Inner { Inner } //@make
}

trait Tock {
    fn tock(&self) -> u32 { 2 } //@tock
    fn name(&self) -> u32;
}

impl Tock for Inner {
    fn name(&self) -> u32 { 3 } //@name
}

trait Every {
    fn every(&self) -> u32 { 4 } //@every
}

impl<T> Every for T {}

struct Middle(Inner);

impl Deref for Middle {
    type Target = Inner;
    fn deref(&self) -> &Inner { &self.0 }
}

struct Outer(Middle);

impl Deref for Outer {
    type Target = Middle;
    fn deref(&self) -> &Middle { &self.0 }
}

type Alias = Inner;

struct Wide<T>(T);

impl Wide<u8> {
    fn width(&self) -> u32 { 1 }
}

impl Wide<u16> {
    fn width(&self) -> u32 { 2 } //@width16
}

unsafe extern "C" {
    fn abs(x: i32) -> i32;
}

fn probe_free() { free(1); }
fn probe_module() { m::inside(1); }
fn probe_in_module(x: &m::M) { x.go(); }
fn probe_in_module_default(x: &m::M) { use m::T; x.t(); }
fn probe_method(x: &Inner) { x.tick(); }
fn probe_type_path(x: &Inner) { Inner::tick(x); }
fn probe_associated() { Inner::make(); }
fn probe_alias(x: &Alias) { Alias::tick(x); }
fn probe_default(x: &Inner) { x.tock(); }
fn probe_default_path(x: &Inner) { Inner::tock(x); }
fn probe_written(x: &Inner) { x.name(); }
fn probe_trait_path(x: &Inner) { Tock::name(x); }
fn probe_qualified(x: &Inner) { <Inner as Tock>::name(x); }
fn probe_trait_default(x: &Inner) { Tock::tock(x); }
fn probe_blanket(x: &Inner) { x.every(); }
fn probe_one_deref(x: &Middle) { x.tick(); }
fn probe_two_derefs(x: &Outer) { x.tick(); }
fn probe_narrowed(x: &Wide<u16>) { x.width(); }
fn probe_bound<T: Tock>(x: &T) { x.name(); }
fn probe_derived(x: &Label) { x.clone(); }
fn probe_clone_path(x: &Label) { Clone::clone(x); }
fn probe_passed(x: Option<u32>) { x.map(free); }
fn probe_passed_clone(x: Option<&Label>) { x.map(Clone::clone); }
fn probe_std(x: Result<u32, u32>) { Result::ok(x); }
fn probe_extern() { unsafe { abs(1) }; }
fn probe_body() {
    fn within() -> u32 { 1 }
    within();
}
fn probe_body_type() {
    struct Here;
    impl Here {
        fn here(&self) -> u32 { 1 }
    }
    Here.here();
}

fn main() {}
"#;

/// What rsfx is to find.
#[derive(Debug, Clone, Copy, PartialEq)]
enum Expect {
    /// The one function declared on the line with this mark.
    Decl(&'static str),
    Derived(&'static str),
    Outside(&'static str),
    OfBody,
    Foreign,
}

struct Probe {
    name: &'static str,
    /// The calls that the MIR of the function has, with each function that is passed on to one.
    mir: &'static [&'static str],
    /// Whether the function that is asked about is the one passed on to the call.
    is_passed: bool,
    rsfx: Expect,
}

const fn call(name: &'static str, mir: &'static [&'static str], rsfx: Expect) -> Probe {
    Probe {
        name,
        mir,
        is_passed: false,
        rsfx,
    }
}

const fn passed(name: &'static str, mir: &'static [&'static str], rsfx: Expect) -> Probe {
    Probe {
        name,
        mir,
        is_passed: true,
        rsfx,
    }
}

const PROBES: &[Probe] = &[
    call("probe_free", &["free"], Expect::Decl("free")),
    call("probe_module", &["inside"], Expect::Decl("inside")),
    call("probe_in_module", &["M::go"], Expect::Decl("go")),
    call(
        "probe_in_module_default",
        &["<M as T>::t"],
        Expect::Decl("t"),
    ),
    call("probe_method", &["Inner::tick"], Expect::Decl("tick")),
    call("probe_type_path", &["Inner::tick"], Expect::Decl("tick")),
    call("probe_associated", &["Inner::make"], Expect::Decl("make")),
    call("probe_alias", &["Inner::tick"], Expect::Decl("tick")),
    call(
        "probe_default",
        &["<Inner as Tock>::tock"],
        Expect::Decl("tock"),
    ),
    call(
        "probe_default_path",
        &["<Inner as Tock>::tock"],
        Expect::Decl("tock"),
    ),
    call(
        "probe_written",
        &["<Inner as Tock>::name"],
        Expect::Decl("name"),
    ),
    call(
        "probe_trait_path",
        &["<Inner as Tock>::name"],
        Expect::Decl("name"),
    ),
    call(
        "probe_qualified",
        &["<Inner as Tock>::name"],
        Expect::Decl("name"),
    ),
    call(
        "probe_trait_default",
        &["<Inner as Tock>::tock"],
        Expect::Decl("tock"),
    ),
    call(
        "probe_blanket",
        &["<Inner as Every>::every"],
        Expect::Decl("every"),
    ),
    call(
        "probe_one_deref",
        &["<Middle as Deref>::deref", "Inner::tick"],
        Expect::Decl("tick"),
    ),
    call(
        "probe_two_derefs",
        &[
            "<Outer as Deref>::deref",
            "<Middle as Deref>::deref",
            "Inner::tick",
        ],
        Expect::Decl("tick"),
    ),
    call(
        "probe_narrowed",
        &["Wide::<u16>::width"],
        Expect::Decl("width16"),
    ),
    call("probe_bound", &["<T as Tock>::name"], Expect::Decl("name")),
    call(
        "probe_derived",
        &["<Label as Clone>::clone"],
        Expect::Derived("Label"),
    ),
    call(
        "probe_clone_path",
        &["<Label as Clone>::clone"],
        Expect::Derived("Label"),
    ),
    passed(
        "probe_passed",
        &[
            "Option::<u32>::map::<u32, fn(u32) -> u32 {free}>",
            "passed free",
        ],
        Expect::Decl("free"),
    ),
    passed(
        "probe_passed_clone",
        &[
            "Option::<&Label>::map::<Label, for<'a> fn(&'a Label) -> Label {<Label as Clone>::clone}>",
            "passed <Label as Clone>::clone",
        ],
        Expect::Derived("Label"),
    ),
    call(
        "probe_std",
        &["Result::<u32, u32>::ok"],
        Expect::Outside("Result::ok"),
    ),
    call("probe_extern", &["abs"], Expect::Foreign),
    call("probe_body", &["within"], Expect::OfBody),
    call("probe_body_type", &["Here::here"], Expect::OfBody),
];

/// The calls in each `fn probe_..` of a MIR text, in order: the callee, and after it each argument
/// that is a function.
fn calls_of(mir: &str) -> BTreeMap<String, Vec<String>> {
    let mut all = BTreeMap::new();
    let mut current: Option<String> = None;
    for line in mir.lines() {
        if let Some(rest) = line.strip_prefix("fn ") {
            let name = rest.split('(').next().unwrap_or_default();
            let is_probe = name.starts_with("probe_") && !name.contains("::");
            current = is_probe.then(|| name.to_string());
            if let Some(name) = &current {
                all.insert(name.clone(), Vec::new());
            }
            continue;
        }
        let Some(calls) = current.as_ref().and_then(|name| all.get_mut(name)) else {
            continue;
        };
        let Some((call, _)) = line.split_once(" -> [return: ") else {
            continue;
        };
        let Some((_, call)) = call.split_once(" = ") else {
            continue;
        };
        let Some(open) = opening_paren(call) else {
            continue;
        };
        calls.push(call[..open].to_string());
        let args = &call[open + 1..call.len() - 1];
        let is_value = |arg: &&str| {
            ["copy ", "move ", "const "]
                .iter()
                .any(|kind| arg.starts_with(kind))
        };
        let functions = args
            .split(", ")
            .filter(|arg| !arg.is_empty() && !is_value(arg));
        calls.extend(functions.map(|arg| format!("passed {arg}")));
    }
    all
}

/// The `(` that the `)` at the end of the text closes.
fn opening_paren(call: &str) -> Option<usize> {
    let mut depth = 0usize;
    for (at, ch) in call.char_indices().rev() {
        match ch {
            ')' => depth += 1,
            '(' => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return Some(at);
                }
            }
            _ => {}
        }
    }
    None
}

fn output_dir(test: &str) -> Result<PathBuf> {
    let exe = std::env::current_exe().context("the path of the test binary")?;
    let dir = exe.parent().context("its directory")?;
    let dir = dir.join("callee-oracle").join(test);
    std::fs::create_dir_all(&dir).context("the output directory")?;
    Ok(dir)
}

fn mir_of(program: &str, test: &str) -> Result<String> {
    let dir = output_dir(test)?;
    let source = dir.join("probe.rs");
    let mir = dir.join("probe.mir");
    std::fs::write(&source, program).context("the source file")?;
    let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".to_string());
    let done = Command::new(rustc)
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .args([
            "--emit=mir",
            "--edition",
            "2024",
            "--crate-name",
            "probe",
            "-o",
        ])
        .arg(&mir)
        .arg(&source)
        .output()
        .context("rustc runs")?;
    let errors = String::from_utf8_lossy(&done.stderr);
    ensure!(done.status.success(), "{errors}");
    std::fs::read_to_string(&mir).context("the MIR")
}

/// The first call in a function body, outside the items that it declares.
#[derive(Default)]
struct FirstCall<'t>(Option<&'t syn::Expr>);

impl<'t> Visit<'t> for FirstCall<'t> {
    fn visit_item(&mut self, _: &'t syn::Item) {}

    fn visit_expr(&mut self, expr: &'t syn::Expr) {
        match expr {
            syn::Expr::Call(_) | syn::Expr::MethodCall(_) => {
                self.0.get_or_insert(expr);
            }
            _ => visit::visit_expr(self, expr),
        }
    }
}

struct Program {
    symbols: Symbols,
    facts: TypeFacts,
}

impl Program {
    fn of(source: &str) -> Result<(Self, crate::domain::ast::Program)> {
        let parsed = parse_program(source).map_err(|error| anyhow!("{error:?}"))?;
        let configured = Configured::of(&parsed, None);
        let symbols = Symbols::of(&configured);
        let facts = TypeFacts::of_program(&configured.expanded, &symbols);
        let expanded = (*configured.expanded).clone();
        Ok((Self { symbols, facts }, expanded))
    }

    /// What `callees` finds for the call in `placed`.
    fn target(&self, placed: &Placed<'_>, is_passed: bool) -> Result<Target> {
        let symbols = &self.symbols;
        let code = symbols.expanded_body(placed).context("the body parses")?;
        let types: BodyTypes = infer_expanded(&code, placed, symbols, symbols);
        let scopes = || Scopes::new(symbols, &placed.module, code.text());
        let block = &code.body.block;
        let members = Members::of_body(block, scopes());
        let mut here = scopes();
        here.enter_block(block, 0);
        let mut first = FirstCall::default();
        first.visit_block(block);
        let first = first.0.context("a call in the probe")?;
        let bounds = crate::domain::symbols::params_of(&placed.func).bounds;
        let open = Open::new();
        let owner = placed.owner_type();
        let site = Site {
            symbols,
            facts: &self.facts,
            module: &placed.module,
            scopes: Some(&here),
            members: Some(&members),
            owner: owner.as_ref(),
            bounds: &bounds,
            open: &open,
        };
        let path_target = |expr: &syn::Expr, args: &[Option<&Ty>]| {
            let syn::Expr::Path(path) = expr else {
                return Err(anyhow!("a path is called or passed on"));
            };
            let names = names_of_expr(path);
            let qualified = path.qself.as_ref().filter(|qself| qself.position > 0);
            let qualified = qualified.map(|qself| Ty::of(&qself.ty));
            let path_use = PathUse {
                names: &names,
                qualified: qualified.as_ref(),
                args,
                expected: None,
            };
            Ok(of_path(&site, &path_use))
        };
        let found = match first {
            syn::Expr::Call(call) => {
                let args: Vec<Option<&Ty>> = call.args.iter().map(|arg| types.expr(arg)).collect();
                path_target(&call.func, &args)?
            }
            syn::Expr::MethodCall(call) => {
                let at = call.method.span().byte_range().start;
                let on = types.receivers.get(&at);
                let on = on.or_else(|| types.expr(&call.receiver));
                if is_passed {
                    // A function passed on to `Option::map` is called with the payload.
                    let payload = on.and_then(Ty::payload);
                    let passed = call
                        .args
                        .first()
                        .context("the function that is passed on")?;
                    path_target(passed, &[payload.as_ref()])?
                } else {
                    of_method(&site, on, &Word::of(&call.method))
                }
            }
            _ => return Err(anyhow!("only calls are collected")),
        };
        std::rc::Rc::try_unwrap(found).map_err(|_| anyhow!("the only holder"))
    }
}

fn line_of(mark: &str) -> Result<usize> {
    let mark = format!("//@{mark}");
    let mut lines = PROGRAM.lines();
    let at = lines.position(|line| line.ends_with(&mark));
    Ok(at.context("the mark is in the program")? + 1)
}

#[test]
fn each_call_leads_where_rustc_resolves_it_to() -> Result<()> {
    let calls = calls_of(&mir_of(PROGRAM, "each_call")?);
    assert_eq!(calls.len(), PROBES.len(), "the probe functions in the MIR");
    let (program, expanded) = Program::of(PROGRAM)?;
    let (code, unreadable) = program.symbols.code_of(&expanded);
    assert!(unreadable.is_empty(), "{unreadable:?}");
    let code: Vec<Placed<'_>> = code.into_iter().filter(|placed| !placed.nameless).collect();
    // The functions with code are the first of the list, in the same order.
    let position = |id: FnId| {
        let mut all = program.symbols.sigs();
        all.position(|(one, _)| one == id).context("in the list")
    };
    let mut wrong = Vec::new();
    for probe in PROBES {
        let mir = calls.get(probe.name).context("the probe is in the MIR")?;
        assert_eq!(mir, probe.mir, "the calls of `{}`", probe.name);
        let placed = code
            .iter()
            .find(|placed| placed.func.name.written() == probe.name)
            .context("rsfx has the probe")?;
        let target = program.target(placed, probe.is_passed)?;
        let holds = match (&target, probe.rsfx) {
            (Target::Functions { all, .. }, Expect::Decl(mark)) => match all.as_slice() {
                [one] => {
                    let sig = program.symbols.sig(*one);
                    sig.source == Source::Code
                        && code[position(*one)?].func.span.line == line_of(mark)?
                }
                _ => false,
            },
            (Target::Functions { all, .. }, Expect::Foreign) => match all.as_slice() {
                [one] => program.symbols.sig(*one).source == Source::Foreign,
                _ => false,
            },
            (Target::DerivedClone(ty), Expect::Derived(name)) => ty.name == name,
            (Target::Outside { path, .. }, Expect::Outside(expected)) => joined(path) == expected,
            (Target::OfBody { .. }, Expect::OfBody) => true,
            _ => false,
        };
        if !holds {
            wrong.push(format!(
                "{}: expected {:?}, found {target:?}",
                probe.name, probe.rsfx
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    Ok(())
}

#[test]
fn a_mir_of_another_form_gives_no_calls() {
    let known = "fn probe_free() -> () {\n    _1 = free(const 1_u32) -> [return: bb1];\n}\n";
    assert_eq!(calls_of(known)["probe_free"], ["free"]);
    let other = "fn probe_free() -> () {\n    _1 = call free(const 1_u32) => bb1;\n}\n";
    assert_eq!(calls_of(other)["probe_free"], Vec::<String>::new());
}
