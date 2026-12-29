pub mod port;
pub mod report_json;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::Mutex;

use anyhow::{Result, anyhow};
use serde::Serialize;

use crate::app::port::{ExecOutput, RustCompiler, SourceStore, VerusVerifier};
use crate::domain::ast::{Diagnostic, Item, Program};
use crate::domain::cfg::On;
use crate::domain::cfg_strip::{strip, without_cfgs};
use crate::domain::cfg_ways::{Doubt, OneWay, Package, apart, has_cfg, ways};
use crate::domain::effect_check::{check_effects, effects_declared_twice};
use crate::domain::effect_names;
use crate::domain::judged::{Judged, Lacks, Looked, doubted, judge};
use crate::domain::lower::{CoversIn, LoweredRust, lower_to_rust, lower_with};
use crate::domain::old;
use crate::domain::parser::read_source;
use crate::domain::pbt_lower::{Asked, LeftOut, LoweredPbt, lower_to_pbt};
use crate::domain::symbols::{Lines, lines_of_functions};
use crate::domain::test_code::{tests_hold_something_to_try, without_tests};
use crate::domain::verus_lower::{LoweredVerus, Refused, Uncovered, lower_to_verus};

#[derive(Debug, Clone, Serialize)]
pub struct CheckReport {
    pub ok: bool,
    #[serde(serialize_with = "report_json::diagnostics")]
    pub diagnostics: Vec<Diagnostic>,
    pub rustc_stderr: String,
    pub looked: Looked,
}

#[derive(Debug, Clone)]
pub struct BuildReport {
    pub check: CheckReport,
    pub output_bin: Option<PathBuf>,
}

#[derive(Debug, Clone)]
pub struct RunReport {
    pub check: CheckReport,
    pub exec: Option<ExecOutput>,
}

/// Load an `.rsfx` entry file and put the file of every `mod foo;` in its place.
pub fn load_program(store: &dyn SourceStore, entry: &Path) -> Result<Program> {
    read_program(store, entry).map(settled)
}

/// The same before the names of its effects are settled, and what an `old(..)` stands for.
fn read_program(store: &dyn SourceStore, entry: &Path) -> Result<Program> {
    read_file(store, entry, dir_of(entry), &mut Vec::new())
}

fn settled(mut program: Program) -> Program {
    effect_names::resolve(&mut program);
    old::resolve(&mut program);
    program
}

/// Read a file whose child modules are in `below`. `open` are the files that led here.
fn read_file(
    store: &dyn SourceStore,
    file: &Path,
    below: &Path,
    open: &mut Vec<PathBuf>,
) -> Result<Program> {
    let source = store.read_source(file)?;
    let mut program =
        read_source(&source).map_err(|error| anyhow!("{}: {error}", file.display()))?;
    program.file = Some(file.display().to_string());
    open.push(file.to_path_buf());
    read_modules(store, &mut program, below, dir_of(file), open)?;
    open.pop();
    Ok(program)
}

/// Read the modules of a program whose child modules are in `below`; what a `#[path]` says starts
/// from `beside`.
fn read_modules(
    store: &dyn SourceStore,
    program: &mut Program,
    below: &Path,
    beside: &Path,
    open: &mut Vec<PathBuf>,
) -> Result<()> {
    for item in &mut program.items {
        let (docs, attrs, visibility, name, contract, missing, span) = match item {
            Item::ModDecl {
                docs,
                attrs,
                visibility,
                name,
                contract,
                missing,
                span,
            } => (docs, attrs, visibility, name, contract, missing, span),
            Item::ModInline { name, program, .. } => {
                let below = below.join(bare(name));
                read_modules(store, program, &below, &below, open)?;
                continue;
            }
            _ => continue,
        };
        let (path, inner) = match module_file(attrs, bare(name), below, beside) {
            Ok(found) => found,
            Err(why) => {
                *missing = Some(why);
                continue;
            }
        };
        if open.contains(&path) {
            *missing = Some(format!("`{}` is a module of itself", path.display()));
            continue;
        }
        let read = read_file(store, &path, &inner, open)?;
        *item = Item::ModInline {
            docs: docs.clone(),
            attrs: attrs.clone(),
            visibility: visibility.clone(),
            name: name.clone(),
            contract: contract.clone(),
            program: read,
            span: *span,
        };
    }
    Ok(())
}

/// The file of `mod name;` and the directory its own child modules are in, as rustc looks for them.
fn module_file(
    attrs: &str,
    name: &str,
    below: &Path,
    beside: &Path,
) -> std::result::Result<(PathBuf, PathBuf), String> {
    if let Some(said) = path_attr(attrs) {
        let path = beside.join(said);
        if !path.exists() {
            return Err(format!("there is no file `{}`", path.display()));
        }
        let inner = dir_of(&path).to_path_buf();
        return Ok((path, inner));
    }
    let direct = below.join(format!("{name}.rsfx"));
    let inner = below.join(name);
    let nested = inner.join("mod.rsfx");
    match (direct.exists(), nested.exists()) {
        (true, false) => Ok((direct, inner)),
        (false, true) => Ok((nested, inner)),
        (true, true) => Err(format!(
            "its file is `{}` or `{}`, and both are there",
            direct.display(),
            nested.display()
        )),
        (false, false) => Err(format!(
            "there is no file `{}` or `{}`",
            direct.display(),
            nested.display()
        )),
    }
}

/// What `#[path = ".."]` says.
fn path_attr(attrs: &str) -> Option<String> {
    let read = syn::parse_str::<syn::ItemMod>(&format!("{attrs}\nmod m;")).ok()?;
    let said = read
        .attrs
        .into_iter()
        .find(|attr| attr.path().is_ident("path"))?;
    match said.meta {
        syn::Meta::NameValue(syn::MetaNameValue {
            value:
                syn::Expr::Lit(syn::ExprLit {
                    lit: syn::Lit::Str(path),
                    ..
                }),
            ..
        }) => Some(path.value()),
        _ => None,
    }
}

fn dir_of(file: &Path) -> &Path {
    file.parent().unwrap_or_else(|| Path::new("."))
}

/// The name of `r#type` in a path.
fn bare(name: &str) -> &str {
    name.strip_prefix("r#").unwrap_or(name)
}

/// Do some work on each of these, several at once, and give the results in their order.
fn at_once<T: Send, R: Send>(all: Vec<T>, work: &(dyn Fn(T) -> R + Sync)) -> Vec<R> {
    /// As much as a main thread has, and more: a program that fits there fits here.
    const STACK: usize = 16 << 20;
    let threads = std::thread::available_parallelism().map_or(1, usize::from);
    let threads = threads.min(all.len());
    if threads < 2 {
        return all.into_iter().map(work).collect();
    }
    let left = Mutex::new(all.into_iter().enumerate());
    let next = || left.lock().map_or(None, |mut left| left.next());
    let take = || std::iter::from_fn(next).map(|(at, one)| (at, work(one)));
    let mut done: Vec<(usize, R)> = std::thread::scope(|scope| {
        let start = |_| {
            let thread = std::thread::Builder::new().stack_size(STACK);
            thread.spawn_scoped(scope, || take().collect::<Vec<_>>())
        };
        let started: Vec<_> = (0..threads).map_while(|nth| start(nth).ok()).collect();
        // What no thread took is done here.
        let mut done: Vec<_> = take().collect();
        for thread in started {
            match thread.join() {
                Ok(some) => done.extend(some),
                Err(panicked) => std::panic::resume_unwind(panicked),
            }
        }
        done
    });
    done.sort_by_key(|(at, _)| *at);
    done.into_iter().map(|(_, one)| one).collect()
}

/// What there is to say of a program that `compiler` is to compile.
fn judged(program: &Program, compiler: &dyn RustCompiler) -> Result<Judged> {
    Ok(judge(program, &compiler.package()?, &at_once))
}

/// Generated Rust, with what is said of the program.
pub struct Emitted {
    pub code: String,
    pub diagnostics: Vec<Diagnostic>,
    pub looked: Looked,
}

/// Parse, check effects, and return the lowered standard Rust source.
pub fn emit_rust(
    store: &dyn SourceStore,
    compiler: &dyn RustCompiler,
    input: &Path,
) -> Result<Emitted> {
    let program = load_program(store, input)?;
    let judged = judged(&program, compiler)?;
    let lowered = lower_to_rust(&program, &judged.changes);
    Ok(Emitted {
        code: lowered.code,
        diagnostics: judged.said,
        looked: judged.looked,
    })
}

/// Run effect/STM checking followed by `rustc` metadata checking with span reverse-mapping.
pub fn check_source(
    store: &dyn SourceStore,
    compiler: &dyn RustCompiler,
    input: &Path,
    work_dir: &Path,
) -> Result<CheckReport> {
    let program = load_program(store, input)?;
    let judged = judged(&program, compiler)?;
    let mut said = judged.said;
    // What is said of the body of a function leaves the rest as it is, for rustc to look at.
    let errors: Vec<&Diagnostic> = said.iter().filter(|d| d.is_error()).collect();
    let wrong: Option<Vec<Lines>> = match errors.is_empty() {
        true => Some(Vec::new()),
        false => {
            let functions = lines_of_functions(&program);
            errors
                .iter()
                .map(|one| functions.iter().find(|function| function.has(one)).cloned())
                .collect()
        }
    };
    // rustc would speak of effects that are mixed up, too. The line does not tell: an operation
    // with a body may stand on that of its declaration.
    let Some(wrong) = wrong.filter(|_| effects_declared_twice(&program).is_empty()) else {
        return Ok(CheckReport {
            ok: false,
            diagnostics: said,
            rustc_stderr: String::new(),
            looked: judged.looked,
        });
    };

    let lowered = lower_with(&program, &judged.changes, CoversIn::Typed, &BTreeMap::new());
    let gen_rs = work_dir.join(generated_rs_name(input));
    store.write_generated(&gen_rs, &lowered.code)?;
    let is_lib = !program
        .items
        .iter()
        .any(|item| matches!(item, Item::Function(f) if f.name == "main"));
    let rustc = compiler.check(&gen_rs, work_dir, is_lib)?;
    let mut report = rustc_report(rustc, &lowered);
    report.looked = judged.looked;
    let has_errors = said.iter().any(Diagnostic::is_error);
    if has_errors {
        report.ok = false;
        // A call without its capability is wrong for rustc, too, in words that help nobody.
        report
            .diagnostics
            .retain(|one| !wrong.iter().any(|function| function.has(one)));
    }
    if !said.is_empty() {
        said.append(&mut report.diagnostics);
        report.diagnostics = said;
    }
    Ok(report)
}

/// What `rustc` said of the generated Rust, said of the `.rsfx` files.
fn rustc_report(rustc: ExecOutput, lowered: &LoweredRust) -> CheckReport {
    let diagnostics = parse_rustc_json_diagnostics(&rustc.stderr, lowered);
    let rustc_stderr = if rustc.success || !diagnostics.is_empty() {
        String::new()
    } else {
        rustc.stderr
    };
    CheckReport {
        ok: rustc.success,
        diagnostics,
        rustc_stderr,
        looked: Looked::default(),
    }
}

fn parse_rustc_json_diagnostics(stderr: &str, lowered: &LoweredRust) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for line in stderr.lines() {
        let Ok(val) = serde_json::from_str::<serde_json::Value>(line) else {
            continue;
        };
        if val.get("level").and_then(|v| v.as_str()) != Some("error") {
            continue;
        }
        let code = val
            .get("code")
            .and_then(|c| c.get("code"))
            .and_then(|c| c.as_str())
            .unwrap_or("RUSTC")
            .to_string();
        let message = val
            .get("message")
            .and_then(|m| m.as_str())
            .unwrap_or("rustc error")
            .to_string();
        // The count at the end is about no line.
        if message.starts_with("aborting due to") {
            continue;
        }
        let span = val.get("spans").and_then(|s| s.as_array()).and_then(|arr| {
            arr.iter()
                .find(|sp| sp.get("is_primary").and_then(|p| p.as_bool()) == Some(true))
                .or_else(|| arr.first())
        });
        let label = span
            .and_then(|sp| sp.get("label"))
            .and_then(|label| label.as_str());
        let message = explained(message, label);
        let gen_line = span
            .and_then(|sp| sp.get("line_start"))
            .and_then(|l| l.as_u64())
            .unwrap_or(1) as usize;
        let (file, line) = lowered.map_to_source(gen_line);
        let said = Diagnostic::other(code, message, line).in_file(file);
        // A head that is written twice is wrong once.
        if !out.contains(&said) {
            out.push(said);
        }
    }
    out
}

/// What rustc says of the place adds to what it says of the error: the type it found there.
fn explained(message: String, label: Option<&str>) -> String {
    let mut said = message;
    if let Some(label) = label.filter(|label| !label.is_empty() && !said.contains(label)) {
        said.push_str(&format!(": {label}"));
    }
    let found = said
        .strip_prefix("expected value, found trait `")
        .and_then(|rest| rest.split('`').next());
    if let Some(name) = found.map(str::to_string) {
        said.push_str(&format!(
            " (an effect is no value: `{name}::operation(..)` uses it, `&{name}` and `&mut {name}` lend it)"
        ));
    }
    said
}

/// Check, lower, and compile `.rsfx` to a native binary via `rustc`.
pub fn build_source(
    store: &dyn SourceStore,
    compiler: &dyn RustCompiler,
    input: &Path,
    work_dir: &Path,
    output_bin: &Path,
) -> Result<BuildReport> {
    let program = load_program(store, input)?;
    let judged = judged(&program, compiler)?;
    let mut diagnostics = judged.said;
    if diagnostics.iter().any(Diagnostic::is_error) {
        return Ok(BuildReport {
            check: CheckReport {
                ok: false,
                diagnostics,
                rustc_stderr: String::new(),
                looked: judged.looked,
            },
            output_bin: None,
        });
    }

    let lowered = lower_to_rust(&program, &judged.changes);
    let gen_rs = work_dir.join(generated_rs_name(input));
    store.write_generated(&gen_rs, &lowered.code)?;
    let mut check = rustc_report(compiler.build(&gen_rs, output_bin)?, &lowered);
    check.looked = judged.looked;
    if !diagnostics.is_empty() {
        diagnostics.append(&mut check.diagnostics);
        check.diagnostics = diagnostics;
    }
    let output_bin = check.ok.then(|| output_bin.to_path_buf());
    Ok(BuildReport { check, output_bin })
}

/// Check, compile, and execute an `.rsfx` program.
pub fn run_source(
    store: &dyn SourceStore,
    compiler: &dyn RustCompiler,
    input: &Path,
    work_dir: &Path,
) -> Result<RunReport> {
    let bin_path = work_dir.join(binary_name(input));
    let build = build_source(store, compiler, input, work_dir, &bin_path)?;
    if !build.check.ok {
        return Ok(RunReport {
            check: build.check,
            exec: None,
        });
    }

    let exec = compiler.run_binary(&bin_path)?;
    Ok(RunReport {
        check: build.check,
        exec: Some(exec),
    })
}

fn generated_rs_name(input: &Path) -> String {
    let stem = input.file_stem().and_then(|s| s.to_str()).unwrap_or("main");
    let sanitized: String = stem
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect();
    format!("{sanitized}_gen.rs")
}

#[derive(Debug, Clone, Serialize)]
pub struct VerifyReport {
    /// Whether all that could be proved was, in every way the `#[cfg(..)]`s can go, and rsfx has
    /// nothing to say of the program.
    pub ok: bool,
    /// Whether Verus proved `verified_functions`, in every way that was looked at.
    pub proved: bool,
    /// Each in every way that has it.
    pub verified_functions: Vec<String>,
    /// The functions without a contract that those call: nothing is assumed of what they give, and
    /// whether they come to an end is not looked at.
    pub unseen: Vec<String>,
    /// The functions whose contracts Verus was not given.
    pub uncovered: Vec<Uncovered>,
    #[serde(serialize_with = "report_json::diagnostics")]
    pub diagnostics: Vec<Diagnostic>,
    pub verus_stdout: String,
    pub verus_stderr: String,
    pub looked: Looked,
}

/// A text for Verus, and the ways of the program that it stands for.
struct VerusText {
    /// None where the program has no `#[cfg(..)]`.
    ways: Vec<OneWay>,
    program: Program,
    lowered: LoweredVerus,
}

/// What Verus is given of a program: a text for all the ways that have the same.
struct VerusTexts<'a> {
    all: Vec<VerusText>,
    looked: Looked,
    program: &'a Program,
    lacks: Lacks<'a>,
}

impl<'a> VerusTexts<'a> {
    /// How the ways differ is asked of the texts, so that more of them can be looked at than are
    /// proved.
    fn of(program: &'a Program, package: &'a Package, refused: &Refused) -> Self {
        const MOST: usize = 1024;
        let text = |program: Program, ways| VerusText {
            lowered: lower_to_verus(&program, refused),
            program,
            ways,
        };
        let mut texts = Self {
            all: Vec::new(),
            looked: Looked::default(),
            program,
            lacks: Lacks::new(program, package),
        };
        let Some(chosen) = ways(program, package, MOST) else {
            texts.looked.ways = 1;
            texts.all.push(text(program.clone(), Vec::new()));
            return texts;
        };
        texts.looked.ways = chosen.all.len();
        texts.looked.part = chosen.part;
        let all = at_once(chosen.all, &|way: OneWay| {
            text(there_for_verus(program, &way), vec![way])
        });
        for one in all {
            let is_same = |other: &&mut VerusText| {
                let (one, other) = (&one.lowered, &other.lowered);
                one.code() == other.code() && one.uncovered == other.uncovered
            };
            match texts.all.iter_mut().find(is_same) {
                Some(same) => same.ways.extend(one.ways),
                None => texts.all.push(one),
            }
        }
        texts
    }

    /// Where the ways of these texts are, of all.
    fn place(&self, is_of: &dyn Fn(usize) -> bool) -> Option<String> {
        let ways = |is: bool| -> Vec<&On> {
            let texts = self.all.iter().enumerate();
            let texts = texts.filter(|(at, _)| is_of(*at) == is);
            let ways = texts.flat_map(|(_, text)| &text.ways);
            ways.flat_map(|way| &way.on).collect()
        };
        apart(&ways(true), &ways(false))
    }

    /// What to add to what is said of these texts: where they are, and why each of their ways is
    /// likely to be no program, if it is.
    fn said_of(&self, is_of: &dyn Fn(usize) -> bool) -> String {
        let place = self.place(is_of);
        let texts = self.all.iter().enumerate().filter(|(at, _)| is_of(*at));
        let mut ways = texts.flat_map(|(_, text)| &text.ways);
        let doubt = |way: &OneWay| {
            let missing = || self.lacks.of(&there_for_verus(self.program, way));
            way.doubt.clone().or_else(missing)
        };
        let doubts: Option<Vec<Doubt>> = ways.by_ref().map(doubt).collect();
        let there = place.as_ref().map_or("wherever this is,", |_| "there");
        let doubt = doubts.and_then(|all| all.into_iter().next());
        let doubt = doubt.map(|one| doubted(&one, there)).unwrap_or_default();
        match place {
            Some(place) => format!(" ({place}){doubt}"),
            None => doubt,
        }
    }
}

/// The program in one of its ways, of which nothing is left to be asked where Verus runs.
fn there_for_verus(program: &Program, way: &OneWay) -> Program {
    let on = way.on.first().cloned().unwrap_or_default();
    without_cfgs(strip(program, &on).0)
}

/// What Verus is given of a program, with what is said of it.
pub struct EmittedVerus {
    /// Each with where it is (`None`: wherever the program is compiled).
    pub texts: Vec<(Option<String>, LoweredVerus)>,
    pub diagnostics: Vec<Diagnostic>,
    pub looked: Looked,
}

/// Parse, check effects, and return the lowered Verus verification source: one for each of the
/// ways the `#[cfg(..)]`s can go that differ in it.
pub fn emit_verus(
    store: &dyn SourceStore,
    compiler: &dyn RustCompiler,
    input: &Path,
) -> Result<EmittedVerus> {
    let program = load_program(store, input)?;
    let diagnostics = judged(&program, compiler)?.said;
    let package = compiler.package()?;
    let texts = VerusTexts::of(&program, &package, &Refused::by_rsfx(&diagnostics));
    let places = (0..texts.all.len()).map(|at| texts.place(&|one| one == at));
    let places: Vec<Option<String>> = places.collect();
    let lowered = texts.all.into_iter().map(|text| text.lowered);
    Ok(EmittedVerus {
        texts: places.into_iter().zip(lowered).collect(),
        diagnostics,
        looked: texts.looked,
    })
}

/// Run Layer 1 effect/linear/protocol checks followed by Layer 2 Verus verification. What the
/// checks say of one function does not keep the others from being proved.
pub fn verify_source(
    store: &dyn SourceStore,
    compiler: &dyn RustCompiler,
    verifier: &dyn VerusVerifier,
    input: &Path,
    work_dir: &Path,
) -> Result<VerifyReport> {
    let program = load_program(store, input)?;
    let said = judged(&program, compiler)?.said;
    let mut report = VerifyReport {
        ok: false,
        proved: false,
        verified_functions: Vec::new(),
        unseen: Vec::new(),
        uncovered: Vec::new(),
        diagnostics: said,
        verus_stdout: String::new(),
        verus_stderr: String::new(),
        looked: Looked::default(),
    };
    // Nothing is proved of a mixture of effects.
    if !effects_declared_twice(&program).is_empty() {
        return Ok(report);
    }
    let refused = Refused::by_rsfx(&report.diagnostics);
    let verus_rs = work_dir.join(verus_rs_name(input));
    let package = compiler.package()?;
    let mut texts = VerusTexts::of(&program, &package, &refused);
    let mut went = Vec::new();
    for text in &mut texts.all {
        went.push(prove(store, verifier, &verus_rs, text, refused.clone())?);
    }
    report.looked = texts.looked.clone();
    report.ok = report.looked.part.is_none()
        && went.iter().all(|one| one.ok)
        && !report.diagnostics.iter().any(Diagnostic::is_error);

    // What holds in some ways alone is said with where it does.
    for one in went.iter().flat_map(|one| &one.said) {
        let mut said = one.clone();
        let is_of = |at: usize| went[at].said.contains(one);
        said.message.push_str(&texts.said_of(&is_of));
        if !report.diagnostics.contains(&said) {
            report.diagnostics.push(said);
        }
    }
    for one in texts.all.iter().flat_map(|text| &text.lowered.uncovered) {
        let mut said = one.clone();
        let is_of = |at: usize| texts.all[at].lowered.uncovered.contains(one);
        said.reason.push_str(&texts.said_of(&is_of));
        if !report.uncovered.contains(&said) {
            report.uncovered.push(said);
        }
    }
    let is_left_out = |name: &String| report.uncovered.iter().any(|one| one.function == *name);
    for (text, one) in texts.all.iter().zip(&went) {
        for name in &text.lowered.verified_functions {
            if !is_left_out(name) && !report.verified_functions.contains(name) {
                report.verified_functions.push(name.clone());
            }
        }
        for name in &text.lowered.unseen {
            if !report.unseen.contains(name) {
                report.unseen.push(name.clone());
            }
        }
        if !report.verus_stderr.contains(&one.stderr) {
            report.verus_stderr.push_str(&one.stderr);
        }
    }
    for (nth, one) in went.iter().enumerate() {
        // Of many texts, what went well is said once, at the end.
        if one.ok && went.len() > 1 {
            continue;
        }
        let place = texts.place(&|at| at == nth);
        let place = place.map_or(String::new(), |place| format!(" ({place})"));
        let lines = one.stdout.lines().filter(|line| !line.trim().is_empty());
        let lines = lines.map(|line| format!("{line}{place}\n"));
        report.verus_stdout.extend(lines);
    }
    report.proved = went.iter().all(|one| one.ok) && !report.verified_functions.is_empty();
    Ok(report)
}

/// How the proof of one text went.
struct Went {
    /// Whether all that could be proved was.
    ok: bool,
    /// What Verus said of lines of the program.
    said: Vec<Diagnostic>,
    stdout: String,
    stderr: String,
}

impl Went {
    fn without_a_run(ok: bool, stderr: String) -> Self {
        Self {
            ok,
            said: Vec::new(),
            stdout: String::new(),
            stderr,
        }
    }
}

/// Prove one text, without what Verus cannot read of it, which is left out of `text`.
fn prove(
    store: &dyn SourceStore,
    verifier: &dyn VerusVerifier,
    verus_rs: &Path,
    text: &mut VerusText,
    mut refused: Refused,
) -> Result<Went> {
    // What Verus said when it was last run, but for what is reported as left out.
    let mut unsaid = String::new();
    loop {
        let lowered = &text.lowered;
        // With nothing to prove there is nothing to run; that is no proof of what was left out.
        if lowered.verified_functions.is_empty() {
            return Ok(Went::without_a_run(lowered.uncovered.is_empty(), unsaid));
        }
        store.write_generated(verus_rs, lowered.code())?;
        let read = verifier.verify(verus_rs, false)?;
        if read.success {
            break;
        }
        // What Verus cannot read keeps it from proving the rest: it is left out, and said.
        let lines = verus_lines(&read.stderr);
        let errors = verus_errors(&lines);
        let wrong = errors
            .iter()
            .filter(|error| error.is_wrong() && error.is_in_contract(lowered));
        let wrong: Vec<Diagnostic> = wrong.map(|error| error.of_source(lowered)).collect();
        if !wrong.is_empty() {
            return Ok(Went {
                said: wrong,
                ..Went::without_a_run(false, verus_text(&lines, true))
            });
        }
        let mut left_out = false;
        for error in &errors {
            let why = format!("Verus says: {}", error.message);
            left_out |= error
                .lines
                .iter()
                .any(|line| refused.add(lowered, *line, &why));
        }
        if !left_out {
            return Ok(Went {
                stdout: read.stdout,
                ..Went::without_a_run(false, verus_text(&lines, false))
            });
        }
        unsaid = verus_text(&lines, true);
        text.lowered = lower_to_verus(&text.program, &refused);
    }
    let out = verifier.verify(verus_rs, true)?;
    let lines = verus_lines(&out.stderr);
    let said: Vec<Diagnostic> = verus_errors(&lines)
        .iter()
        .map(|error| error.of_source(&text.lowered))
        .collect();
    let stderr = match out.success {
        true => String::new(),
        false => verus_text(&lines, !said.is_empty()),
    };
    Ok(Went {
        ok: out.success,
        said,
        stdout: out.stdout,
        stderr,
    })
}

/// An error of Verus, by the lines of the generated code.
struct VerusError {
    message: String,
    code: String,
    /// The line it is about comes first.
    lines: Vec<usize>,
}

impl VerusError {
    /// `None`: the message is no error, or about no line.
    fn read(said: &serde_json::Value) -> Option<Self> {
        if said["level"] != "error" {
            return None;
        }
        let mut spans = said["spans"].as_array()?.clone();
        spans.sort_by_key(|span| span["is_primary"] != true);
        let lines: Vec<usize> = spans
            .iter()
            .filter_map(|span| Some(span["line_start"].as_u64()? as usize))
            .collect();
        // Behind the first note it says how Verus could be taught.
        let message = said["message"].as_str()?.split(" (note: ").next()?;
        let code = said["code"]["code"].as_str().unwrap_or("VERUS");
        (!lines.is_empty()).then(|| Self {
            message: message.to_string(),
            code: code.to_string(),
            lines,
        })
    }

    /// A name that is wrong in any reading. Others may be fine as Rust: numbers are of other types
    /// in a contract of Verus, and it has two kinds of functions.
    fn is_wrong(&self) -> bool {
        matches!(self.code.as_str(), "E0425" | "E0433")
    }

    fn is_in_contract(&self, lowered: &LoweredVerus) -> bool {
        self.lines
            .first()
            .and_then(|line| lowered.source(*line))
            .is_some_and(|source| source.in_contract)
    }

    fn of_source(&self, lowered: &LoweredVerus) -> Diagnostic {
        let source = self.lines.iter().find_map(|line| lowered.source(*line));
        let said = Diagnostic::other(
            &self.code,
            &self.message,
            source.map_or(0, |source| source.line),
        );
        said.in_file(source.and_then(|source| source.file.as_deref()))
    }
}

/// A line of the error output of Verus.
enum VerusLine<'a> {
    /// A message in JSON, as `rustc` writes them.
    Message(serde_json::Value),
    /// Anything else: what a crash says, or a solver that cannot run.
    Plain(&'a str),
}

fn verus_lines(stderr: &str) -> Vec<VerusLine<'_>> {
    let lines = stderr.lines().filter(|line| !line.trim().is_empty());
    lines
        .map(|line| match serde_json::from_str(line) {
            Ok(said) if is_message(&said) => VerusLine::Message(said),
            _ => VerusLine::Plain(line),
        })
        .collect()
}

fn is_message(said: &serde_json::Value) -> bool {
    said["level"].is_string() && said["message"].is_string()
}

/// The errors that are about a line.
fn verus_errors(lines: &[VerusLine<'_>]) -> Vec<VerusError> {
    lines
        .iter()
        .filter_map(|line| match line {
            VerusLine::Message(said) => VerusError::read(said),
            VerusLine::Plain(_) => None,
        })
        .collect()
}

/// What it wrote, as a person reads it and in the order it was written. `is_reported`: rsfx says
/// itself what the errors about a line are; left is what has no other place, without the count of
/// the errors and without the warnings, which are about the generated code.
fn verus_text(lines: &[VerusLine<'_>], is_reported: bool) -> String {
    let mut text = String::new();
    for line in lines {
        let said = match line {
            VerusLine::Plain(line) => *line,
            VerusLine::Message(said) => {
                let message = said["message"].as_str().unwrap_or_default();
                let has_no_other_place = said["level"] == "error"
                    && VerusError::read(said).is_none()
                    && !message.starts_with("aborting due to");
                if is_reported && !has_no_other_place {
                    continue;
                }
                said["rendered"].as_str().unwrap_or(message)
            }
        };
        text.push_str(said);
        if !said.ends_with('\n') {
            text.push('\n');
        }
    }
    text
}

fn verus_rs_name(input: &Path) -> String {
    let stem = input.file_stem().and_then(|s| s.to_str()).unwrap_or("main");
    let sanitized: String = stem
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect();
    format!("{sanitized}_verus.rs")
}

#[derive(Debug, Clone, Serialize)]
pub struct TestReport {
    pub ok: bool,
    pub properties: Vec<String>,
    #[serde(serialize_with = "report_json::diagnostics")]
    pub diagnostics: Vec<Diagnostic>,
    pub stdout: String,
    pub stderr: String,
}

/// Emit the generated deterministic PBT runner Rust source: of the program that is there where the
/// runner is compiled.
pub fn emit_test(
    store: &dyn SourceStore,
    compiler: &dyn RustCompiler,
    input: &Path,
    work_dir: &Path,
    asked: &Asked,
) -> Result<(LoweredPbt, Vec<Diagnostic>)> {
    let read = read_program(store, input)?;
    let on = match has_cfg(&read) {
        true => Some(compiler.test_cfg(work_dir)?),
        false => None,
    };
    let checked = |program: Program| {
        let whole = settled(program);
        let there = match &on {
            Some(on) => strip(&whole, on).0,
            None => whole.clone(),
        };
        // One effect is one in every way.
        let mut said = effects_declared_twice(&whole);
        if said.is_empty() {
            said = check_effects(&there);
        }
        (whole, there, said)
    };
    // Test code has a part in it only where it holds something to try, or to try with. Where it
    // has none, no name may stand for what it declares: what is wrong there is not said.
    let all = tests_hold_something_to_try(&read).then(|| checked(read.clone()));
    let (whole, there, diagnostics) = match all {
        Some((whole, there, said)) if !said.iter().any(Diagnostic::is_error) => {
            (whole, there, said)
        }
        _ => checked(without_tests(&read)),
    };
    let left_out = LeftOut::of(&whole, &there);
    let lowered = lower_to_pbt(&there, &left_out, asked)?;
    Ok((lowered, diagnostics))
}

/// Run Layer 1 checks, compile the deterministic PBT runner, and execute all `#[property]` tests.
pub fn test_source(
    store: &dyn SourceStore,
    compiler: &dyn RustCompiler,
    input: &Path,
    work_dir: &Path,
    asked: &Asked,
) -> Result<TestReport> {
    let (
        LoweredPbt {
            code,
            base,
            properties,
        },
        diagnostics,
    ) = emit_test(store, compiler, input, work_dir, asked)?;
    if diagnostics.iter().any(Diagnostic::is_error) {
        return Ok(TestReport {
            ok: false,
            properties,
            diagnostics,
            stdout: String::new(),
            stderr: String::new(),
        });
    }

    let test_rs = work_dir.join(pbt_rs_name(input));
    let test_bin = work_dir.join(pbt_bin_name(input));
    store.write_generated(&test_rs, &code)?;
    let build = compiler.build_test(&test_rs, &test_bin)?;
    if !build.success {
        let mut mapped = rustc_report(build, &base);
        let mut all_diagnostics = diagnostics;
        all_diagnostics.append(&mut mapped.diagnostics);
        return Ok(TestReport {
            ok: false,
            properties,
            diagnostics: all_diagnostics,
            stdout: String::new(),
            stderr: mapped.rustc_stderr,
        });
    }

    let exec = compiler.run_binary(&test_bin)?;
    Ok(TestReport {
        ok: exec.success,
        properties,
        diagnostics,
        stdout: exec.stdout,
        stderr: exec.stderr,
    })
}

fn pbt_rs_name(input: &Path) -> String {
    let stem = input.file_stem().and_then(|s| s.to_str()).unwrap_or("main");
    let sanitized: String = stem
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect();
    format!("{sanitized}_pbt.rs")
}

fn pbt_bin_name(input: &Path) -> String {
    let stem = input.file_stem().and_then(|s| s.to_str()).unwrap_or("main");
    format!("{stem}_pbt.bin")
}

fn binary_name(input: &Path) -> String {
    let stem = input.file_stem().and_then(|s| s.to_str()).unwrap_or("main");
    format!("{stem}.bin")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::changes::Changes;
    use crate::domain::parser::parse_program;

    #[test]
    fn what_is_done_at_once_keeps_its_order() {
        let all: Vec<u64> = (0..200).collect();
        let squares = at_once(all.clone(), &|one| {
            // The first take the longest.
            std::thread::sleep(std::time::Duration::from_micros(200 - one));
            one * one
        });
        assert_eq!(squares, all.iter().map(|one| one * one).collect::<Vec<_>>());
        assert!(at_once(Vec::<u64>::new(), &|one| one).is_empty());
    }

    #[test]
    fn maps_rustc_json_error_back_to_rsfx_source_line() {
        let src = "\n\nfn broken() -> u64 with {} {\n    \"not a number\"\n}\n";
        let program = parse_program(src).unwrap();
        let lowered = lower_to_rust(&program, &Changes::default());
        // Find the line in generated Rust containing `"not a number"`.
        let gen_line = lowered
            .code
            .lines()
            .enumerate()
            .find(|(_, l)| l.contains("not a number"))
            .map(|(i, _)| i + 1)
            .unwrap();
        let fake_rustc_json = format!(
            r#"{{"level":"error","code":{{"code":"E0308"}},"message":"mismatched types","spans":[{{"line_start":{gen_line},"is_primary":true}}]}}"#
        );

        let diags = parse_rustc_json_diagnostics(&fake_rustc_json, &lowered);
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].code.to_string(), "E0308");
        assert_eq!(diags[0].line, 4);
    }
}
