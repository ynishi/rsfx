pub mod fmt;
mod mutants_toml;
pub mod mutate;
pub mod port;
pub mod report_json;

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::time::Duration;

use anyhow::{Result, anyhow};
use serde::Serialize;

use crate::app::port::{ExecOutput, RustCompiler, SourceStore, VerusVerifier};
use crate::domain::ast::{Diagnostic, Item, Program};
use crate::domain::cfg::{Atom, CfgSet, KnownCfg};
use crate::domain::cfg_strip::{strip, without_cfgs};
use crate::domain::cfg_ways::{
    Configuration, Package, SuspectedError, configurations, distinguishing_condition, has_cfg,
};
use crate::domain::code::RsfxCode;
use crate::domain::effect_check::{check_effects_in, effects_declared_twice};
use crate::domain::effect_names;
use crate::domain::judged::{CheckResult, Coverage, UnresolvedNames, doubt_note, judge};
use crate::domain::lower::{CoversIn, LoweredRust, lower_to_rust, lower_with};
use crate::domain::macros::Configured;
use crate::domain::old;
use crate::domain::parser::read_source;
use crate::domain::pbt_lower::{
    LeftOut, LiteralsByName, LoweredPbt, LoweringError, RunnerOptions, TestOptions, has_timed_out,
    lower_to_pbt,
};
use crate::domain::symbols::{Lines, Symbols, lines_of_functions};
use crate::domain::test_code::{has_testable_test_code, without_tests};
use crate::domain::verus_lower::{LoweredVerus, Refused, Uncovered, lower_to_verus};

#[derive(Debug, Clone, Serialize)]
pub struct CheckReport {
    pub ok: bool,
    #[serde(serialize_with = "report_json::diagnostics")]
    pub diagnostics: Vec<Diagnostic>,
    pub rustc_stderr: String,
    #[serde(rename = "looked")]
    pub coverage: Coverage,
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

/// Loads an `.rsfx` entry file and replaces every `mod foo;` with the contents of its file.
pub fn load_program(store: &dyn SourceStore, entry: &Path) -> Result<Program> {
    read_program(store, entry).map(resolve_names)
}

/// Like [`load_program`], but before the effect names and the `old(..)` expressions are resolved.
fn read_program(store: &dyn SourceStore, entry: &Path) -> Result<Program> {
    read_file(store, entry, dir_of(entry), &mut Vec::new())
}

fn resolve_names(mut program: Program) -> Program {
    effect_names::resolve(&mut program);
    old::resolve(&mut program);
    program
}

/// Reads a file whose child modules are in `below`. `stack` is the files whose `mod` declarations
/// led to this one.
fn read_file(
    store: &dyn SourceStore,
    file: &Path,
    below: &Path,
    stack: &mut Vec<PathBuf>,
) -> Result<Program> {
    let source = store.read_source(file)?;
    let mut program =
        read_source(&source).map_err(|error| anyhow!("{}: {error}", file.display()))?;
    program.file = Some(file.display().to_string());
    stack.push(file.to_path_buf());
    read_modules(store, &mut program, below, dir_of(file), stack)?;
    stack.pop();
    Ok(program)
}

/// Reads the modules of a program whose child modules are in `below`; a `#[path]` is relative to
/// `beside`.
fn read_modules(
    store: &dyn SourceStore,
    program: &mut Program,
    below: &Path,
    beside: &Path,
    stack: &mut Vec<PathBuf>,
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
                let below = below.join(unraw(name));
                read_modules(store, program, &below, &below, stack)?;
                continue;
            }
            _ => continue,
        };
        let (path, inner) = match module_file(attrs, unraw(name), below, beside) {
            Ok(found) => found,
            Err(why) => {
                *missing = Some(why);
                continue;
            }
        };
        if stack.contains(&path) {
            *missing = Some(format!(
                "circular modules: `{}` includes itself",
                path.display()
            ));
            continue;
        }
        let module = read_file(store, &path, &inner, stack)?;
        *item = Item::ModInline {
            docs: docs.clone(),
            attrs: attrs.clone(),
            visibility: visibility.clone(),
            name: name.clone(),
            contract: contract.clone(),
            program: module,
            span: *span,
        };
    }
    Ok(())
}

/// The file of `mod name;` and the directory of its child modules, found as rustc finds them.
fn module_file(
    attrs: &str,
    name: &str,
    below: &Path,
    beside: &Path,
) -> std::result::Result<(PathBuf, PathBuf), String> {
    if let Some(value) = path_attr(attrs) {
        let path = beside.join(value);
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
            "the module has two files, `{}` and `{}`: remove one of them",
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

/// The value of `#[path = ".."]`.
fn path_attr(attrs: &str) -> Option<String> {
    let item = syn::parse_str::<syn::ItemMod>(&format!("{attrs}\nmod m;")).ok()?;
    let attr = item
        .attrs
        .into_iter()
        .find(|attr| attr.path().is_ident("path"))?;
    match attr.meta {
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

/// The name without the `r#` prefix, as in a file path.
fn unraw(name: &str) -> &str {
    name.strip_prefix("r#").unwrap_or(name)
}

/// Runs `work` on each item in parallel and returns the results in the order of the items.
fn parallel_map<T: Send, R: Send>(all: Vec<T>, work: &(dyn Fn(T) -> R + Sync)) -> Vec<R> {
    /// At least the stack size of a main thread, so that a program that does not overflow there
    /// does not overflow here.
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
        // The current thread processes the items that no other thread has taken.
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

/// Checks every configuration of a program that `compiler` is to compile.
fn judged(program: &Program, compiler: &dyn RustCompiler) -> Result<CheckResult> {
    Ok(judge(program, &compiler.package()?, &parallel_map))
}

/// Generated Rust, with the diagnostics of the program.
pub struct Emitted {
    pub code: String,
    pub diagnostics: Vec<Diagnostic>,
    pub coverage: Coverage,
}

/// Parses, checks effects, and returns the lowered standard Rust source.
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
        diagnostics: judged.diagnostics,
        coverage: judged.coverage,
    })
}

/// Runs effect/STM checking, then `rustc` metadata checking with the spans mapped back.
pub fn check_source(
    store: &dyn SourceStore,
    compiler: &dyn RustCompiler,
    input: &Path,
    work_dir: &Path,
) -> Result<CheckReport> {
    let program = load_program(store, input)?;
    let judged = judged(&program, compiler)?;
    let mut diagnostics = judged.diagnostics;
    // If every error is within a function, rustc can still check the rest of the program.
    let errors: Vec<&Diagnostic> = diagnostics.iter().filter(|d| d.is_error()).collect();
    let failed: Option<Vec<(Lines, &Diagnostic)>> = match errors.is_empty() {
        true => Some(Vec::new()),
        false => {
            let functions = lines_of_functions(&program);
            let function_of = |one: &Diagnostic| {
                let mut functions = functions.iter();
                functions.find(|function| function.has(one)).cloned()
            };
            let errors = errors.iter();
            errors.map(|one| Some((function_of(one)?, *one))).collect()
        }
    };
    // With a duplicate effect definition, rustc would report errors about the conflated effects,
    // too. The line numbers cannot filter them out: an operation with a body may be on the line of
    // its declaration.
    let Some(failed) = failed.filter(|_| effects_declared_twice(&program).is_empty()) else {
        return Ok(CheckReport {
            ok: false,
            diagnostics,
            rustc_stderr: String::new(),
            coverage: judged.coverage,
        });
    };

    let symbols = Symbols::of(&Configured::of(&program, None));
    let lowered = lower_with(
        &program,
        &symbols,
        &judged.changes,
        CoversIn::Typed,
        &BTreeMap::new(),
    );
    let gen_rs = work_dir.join(generated_rs_name(input));
    store.write_generated(&gen_rs, &lowered.code)?;
    let is_lib = !program
        .items
        .iter()
        .any(|item| matches!(item, Item::Function(f) if f.name == "main"));
    let rustc = compiler.check(&gen_rs, work_dir, is_lib)?;
    // rustc rejects a call without its capability, too, with a message that does not help. If the call
    // is in the rules of a macro, rustc reports it there: as a wrong number of arguments, or as
    // another error where rsfx could not write the capability (`E0107`).
    let is_known = |one: &RustcError<'_>| {
        let lacks_capability = one.diagnostic.code.to_string() == "E0061";
        failed.iter().any(|(function, error)| {
            function.has(&one.diagnostic)
                || (lacks_capability || error.code == RsfxCode::E0107)
                    && one.is_called_from(function)
        })
    };
    let mut report = rustc_report(rustc, &lowered, &is_known);
    report.coverage = judged.coverage;
    if diagnostics.iter().any(Diagnostic::is_error) {
        report.ok = false;
    }
    if !diagnostics.is_empty() {
        diagnostics.append(&mut report.diagnostics);
        report.diagnostics = diagnostics;
    }
    Ok(report)
}

/// An error of `rustc` about the generated Rust, mapped to the `.rsfx` files.
struct RustcError<'l> {
    diagnostic: Diagnostic,
    /// The file and the line of each macro call that leads to the code of the error.
    calls: Vec<(Option<&'l str>, usize)>,
}

impl RustcError<'_> {
    /// Whether the code of the error is generated by a macro call in this function.
    fn is_called_from(&self, function: &Lines) -> bool {
        let mut calls = self.calls.iter();
        calls.any(|(file, line)| function.has_line(*file, *line))
    }
}

/// The diagnostics of `rustc` about the generated Rust, mapped to the `.rsfx` files, without those
/// that rsfx has reported already (`is_known`).
fn rustc_report(
    rustc: ExecOutput,
    lowered: &LoweredRust,
    is_known: &dyn Fn(&RustcError<'_>) -> bool,
) -> CheckReport {
    let errors = parse_rustc_json_diagnostics(&rustc.stderr, lowered);
    let rustc_stderr = if rustc.success || !errors.is_empty() {
        String::new()
    } else {
        rustc.stderr
    };
    let mut diagnostics = Vec::new();
    for error in errors.iter().filter(|error| !is_known(error)) {
        // A signature that is generated twice reports each error once.
        if !diagnostics.contains(&error.diagnostic) {
            diagnostics.push(error.diagnostic.clone());
        }
    }
    CheckReport {
        ok: rustc.success,
        diagnostics,
        rustc_stderr,
        coverage: Coverage::default(),
    }
}

fn parse_rustc_json_diagnostics<'l>(stderr: &str, lowered: &'l LoweredRust) -> Vec<RustcError<'l>> {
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
        // The final error count refers to no line.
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
        let message = with_label(message, label);
        let source_of = |span: &serde_json::Value| {
            let line = span.get("line_start").and_then(|l| l.as_u64());
            lowered.map_to_source(line.unwrap_or(1) as usize)
        };
        let (file, line) = span.map_or_else(|| lowered.map_to_source(1), source_of);
        let call_of = |span: &serde_json::Value| span.get("expansion")?.get("span").cloned();
        let calls = std::iter::successors(span.and_then(call_of), call_of);
        out.push(RustcError {
            diagnostic: Diagnostic::other(code, message, line).in_file(file),
            calls: calls.map(|call| source_of(&call)).collect(),
        });
    }
    out
}

/// Appends the label of the primary span, which adds to the message, such as the type that rustc
/// found there.
fn with_label(message: String, label: Option<&str>) -> String {
    let mut text = message;
    if let Some(label) = label.filter(|label| !label.is_empty() && !text.contains(label)) {
        text.push_str(&format!(": {label}"));
    }
    let found = text
        .strip_prefix("expected value, found trait `")
        .and_then(|rest| rest.split('`').next());
    if let Some(name) = found.map(str::to_string) {
        text.push_str(&format!(
            " (an effect is not a value: call `{name}::operation(..)` to use it, or pass `&{name}` or `&mut {name}` to borrow it)"
        ));
    }
    text
}

/// Checks, lowers, and compiles `.rsfx` to a native binary with `rustc`.
pub fn build_source(
    store: &dyn SourceStore,
    compiler: &dyn RustCompiler,
    input: &Path,
    work_dir: &Path,
    output_bin: &Path,
) -> Result<BuildReport> {
    let program = load_program(store, input)?;
    let judged = judged(&program, compiler)?;
    let mut diagnostics = judged.diagnostics;
    if diagnostics.iter().any(Diagnostic::is_error) {
        return Ok(BuildReport {
            check: CheckReport {
                ok: false,
                diagnostics,
                rustc_stderr: String::new(),
                coverage: judged.coverage,
            },
            output_bin: None,
        });
    }

    let lowered = lower_to_rust(&program, &judged.changes);
    let gen_rs = work_dir.join(generated_rs_name(input));
    store.write_generated(&gen_rs, &lowered.code)?;
    let mut check = rustc_report(compiler.build(&gen_rs, output_bin)?, &lowered, &|_| false);
    check.coverage = judged.coverage;
    if !diagnostics.is_empty() {
        diagnostics.append(&mut check.diagnostics);
        check.diagnostics = diagnostics;
    }
    let output_bin = check.ok.then(|| output_bin.to_path_buf());
    Ok(BuildReport { check, output_bin })
}

/// Checks, compiles, and executes an `.rsfx` program.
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
    /// Whether everything that Verus was given was verified, in every configuration, and rsfx
    /// reports no error.
    pub ok: bool,
    /// Whether Verus verified `verified_functions`, in every configuration that was checked.
    pub proved: bool,
    /// Each verified in every configuration that has it.
    pub verified_functions: Vec<String>,
    /// The functions without a contract that those call: nothing is assumed about their return
    /// values, and their termination is not checked.
    #[serde(rename = "unseen")]
    pub external_body: Vec<String>,
    /// The functions whose contracts Verus was not given.
    pub uncovered: Vec<Uncovered>,
    #[serde(serialize_with = "report_json::diagnostics")]
    pub diagnostics: Vec<Diagnostic>,
    pub verus_stdout: String,
    pub verus_stderr: String,
    #[serde(rename = "looked")]
    pub coverage: Coverage,
}

/// A Verus source, and the configurations of the program that lower to it.
struct VerusText {
    /// Empty where the program has no `#[cfg(..)]`.
    configurations: Vec<Configuration>,
    /// The first of them, in which `program` is expanded.
    cfg: Option<KnownCfg>,
    program: Program,
    lowered: LoweredVerus,
}

/// The Verus sources of a program: one for all configurations that lower to the same code.
struct VerusTexts<'a> {
    all: Vec<VerusText>,
    coverage: Coverage,
    program: &'a Program,
    lacks: UnresolvedNames<'a>,
}

impl<'a> VerusTexts<'a> {
    /// Configurations are compared by their Verus sources, so that more of them can be covered than
    /// are verified separately.
    fn of(program: &'a Program, package: &'a Package, refused: &Refused) -> Self {
        const MOST: usize = 1024;
        let text = |program: Program, configurations, cfg: Option<KnownCfg>| {
            let lowered = lower_to_verus(&Configured::of(&program, cfg.as_ref()), refused);
            VerusText {
                configurations,
                cfg,
                program,
                lowered,
            }
        };
        let texts = |options: BTreeSet<Atom>| Self {
            all: Vec::new(),
            coverage: Coverage::default(),
            program,
            lacks: UnresolvedNames::new(program, package, options),
        };
        let chosen = configurations(&Configured::of(program, None), package, MOST);
        let Some(chosen) = chosen else {
            let mut texts = texts(BTreeSet::new());
            texts.coverage.configurations = 1;
            texts.all.push(text(program.clone(), Vec::new(), None));
            return texts;
        };
        let options = chosen.options;
        let mut texts = texts(options.clone());
        texts.coverage.configurations = chosen.all.len();
        texts.coverage.part = chosen.part;
        let all = parallel_map(chosen.all, &|way: Configuration| {
            let cfg = KnownCfg::among(first_of(&way), options.clone());
            text(configured_for_verus(program, &cfg), vec![way], Some(cfg))
        });
        for one in all {
            let is_same = |other: &&mut VerusText| {
                let (one, other) = (&one.lowered, &other.lowered);
                one.code() == other.code() && one.uncovered == other.uncovered
            };
            match texts.all.iter_mut().find(is_same) {
                Some(same) => same.configurations.extend(one.configurations),
                None => texts.all.push(one),
            }
        }
        texts
    }

    /// The condition that distinguishes the configurations of the selected texts from the others.
    fn condition(&self, is_selected: &dyn Fn(usize) -> bool) -> Option<String> {
        let on = |selected: bool| -> Vec<&CfgSet> {
            let texts = self.all.iter().enumerate();
            let texts = texts.filter(|(at, _)| is_selected(*at) == selected);
            let configurations = texts.flat_map(|(_, text)| &text.configurations);
            configurations.flat_map(|way| &way.on).collect()
        };
        distinguishing_condition(&on(true), &on(false))
    }

    /// The note to append to a diagnostic about the selected texts: their condition, and why their
    /// configurations are probably invalid, if all of them are.
    fn note_for(&self, is_selected: &dyn Fn(usize) -> bool) -> String {
        let place = self.condition(is_selected);
        let texts = self
            .all
            .iter()
            .enumerate()
            .filter(|(at, _)| is_selected(*at));
        let mut configurations = texts.flat_map(|(_, text)| &text.configurations);
        let doubt = |way: &Configuration| {
            let missing = || {
                let on = first_of(way);
                let program = configured_for_verus(self.program, &self.lacks.known(&on));
                self.lacks.of(&program, &on)
            };
            way.doubt.clone().or_else(missing)
        };
        let doubts: Option<Vec<SuspectedError>> = configurations.by_ref().map(doubt).collect();
        let there = place.as_ref().map_or("wherever this is,", |_| "there");
        let doubt = doubts.and_then(|all| all.into_iter().next());
        let doubt = doubt.map(|one| doubt_note(&one, there)).unwrap_or_default();
        match place {
            Some(place) => format!(" ({place}){doubt}"),
            None => doubt,
        }
    }
}

/// The program in one configuration, with every `#[cfg]` removed, so that nothing depends on where
/// Verus runs.
fn configured_for_verus(program: &Program, cfg: &KnownCfg) -> Program {
    without_cfgs(strip(program, cfg).0, cfg)
}

/// One set of enabled options of a configuration: every `#[cfg(..)]` has the same value in all.
fn first_of(way: &Configuration) -> CfgSet {
    way.on.first().cloned().unwrap_or_default()
}

/// The Verus sources of a program, with its diagnostics.
pub struct EmittedVerus {
    /// Each with its `cfg` condition (`None`: in every configuration).
    pub texts: Vec<(Option<String>, LoweredVerus)>,
    pub diagnostics: Vec<Diagnostic>,
    pub coverage: Coverage,
}

/// Parses, checks effects, and returns the lowered Verus source: one for each group of
/// configurations that lower to the same code.
pub fn emit_verus(
    store: &dyn SourceStore,
    compiler: &dyn RustCompiler,
    input: &Path,
) -> Result<EmittedVerus> {
    let program = load_program(store, input)?;
    let diagnostics = judged(&program, compiler)?.diagnostics;
    let package = compiler.package()?;
    let texts = VerusTexts::of(&program, &package, &Refused::by_rsfx(&diagnostics));
    let places = (0..texts.all.len()).map(|at| texts.condition(&|one| one == at));
    let places: Vec<Option<String>> = places.collect();
    let lowered = texts.all.into_iter().map(|text| text.lowered);
    Ok(EmittedVerus {
        texts: places.into_iter().zip(lowered).collect(),
        diagnostics,
        coverage: texts.coverage,
    })
}

/// Runs the Layer 1 effect/linear/protocol checks, then the Layer 2 Verus verification. An error of
/// the checks in one function does not prevent the verification of the others.
pub fn verify_source(
    store: &dyn SourceStore,
    compiler: &dyn RustCompiler,
    verifier: &dyn VerusVerifier,
    input: &Path,
    work_dir: &Path,
) -> Result<VerifyReport> {
    let program = load_program(store, input)?;
    let diagnostics = judged(&program, compiler)?.diagnostics;
    let mut report = VerifyReport {
        ok: false,
        proved: false,
        verified_functions: Vec::new(),
        external_body: Vec::new(),
        uncovered: Vec::new(),
        diagnostics,
        verus_stdout: String::new(),
        verus_stderr: String::new(),
        coverage: Coverage::default(),
    };
    // Nothing is verified when two declarations define one effect.
    if !effects_declared_twice(&program).is_empty() {
        return Ok(report);
    }
    let refused = Refused::by_rsfx(&report.diagnostics);
    let verus_rs = work_dir.join(verus_rs_name(input));
    let package = compiler.package()?;
    let mut texts = VerusTexts::of(&program, &package, &refused);
    let mut outcomes = Vec::new();
    for text in &mut texts.all {
        outcomes.push(prove(store, verifier, &verus_rs, text, refused.clone())?);
    }
    report.coverage = texts.coverage.clone();
    report.ok = report.coverage.part.is_none()
        && outcomes.iter().all(|one| one.ok)
        && !report.diagnostics.iter().any(Diagnostic::is_error);

    // A result that holds in only some configurations states their condition.
    for one in outcomes.iter().flat_map(|one| &one.diagnostics) {
        let mut diagnostic = one.clone();
        let is_selected = |at: usize| outcomes[at].diagnostics.contains(one);
        diagnostic.message.push_str(&texts.note_for(&is_selected));
        if !report.diagnostics.contains(&diagnostic) {
            report.diagnostics.push(diagnostic);
        }
    }
    for one in texts.all.iter().flat_map(|text| &text.lowered.uncovered) {
        let mut uncovered = one.clone();
        let is_selected = |at: usize| texts.all[at].lowered.uncovered.contains(one);
        uncovered.reason.push_str(&texts.note_for(&is_selected));
        if !report.uncovered.contains(&uncovered) {
            report.uncovered.push(uncovered);
        }
    }
    let is_uncovered = |name: &String| report.uncovered.iter().any(|one| one.function == *name);
    for (text, one) in texts.all.iter().zip(&outcomes) {
        for name in &text.lowered.verified_functions {
            if !is_uncovered(name) && !report.verified_functions.contains(name) {
                report.verified_functions.push(name.clone());
            }
        }
        for name in &text.lowered.external_body {
            if !report.external_body.contains(name) {
                report.external_body.push(name.clone());
            }
        }
        if !report.verus_stderr.contains(&one.stderr) {
            report.verus_stderr.push_str(&one.stderr);
        }
    }
    for (nth, one) in outcomes.iter().enumerate() {
        // With several texts, success is reported once, by the final summary.
        if one.ok && outcomes.len() > 1 {
            continue;
        }
        let place = texts.condition(&|at| at == nth);
        let place = place.map_or(String::new(), |place| format!(" ({place})"));
        let lines = one.stdout.lines().filter(|line| !line.trim().is_empty());
        let lines = lines.map(|line| format!("{line}{place}\n"));
        report.verus_stdout.extend(lines);
    }
    report.proved = outcomes.iter().all(|one| one.ok) && !report.verified_functions.is_empty();
    Ok(report)
}

/// The result of verifying one text.
struct ProofOutcome {
    /// Whether everything that Verus was given was verified.
    ok: bool,
    /// The errors of Verus about lines of the program.
    diagnostics: Vec<Diagnostic>,
    stdout: String,
    stderr: String,
}

impl ProofOutcome {
    fn without_a_run(ok: bool, stderr: String) -> Self {
        Self {
            ok,
            diagnostics: Vec::new(),
            stdout: String::new(),
            stderr,
        }
    }
}

/// Verifies one text. The parts that Verus rejects are removed from `text`.
fn prove(
    store: &dyn SourceStore,
    verifier: &dyn VerusVerifier,
    verus_rs: &Path,
    text: &mut VerusText,
    mut refused: Refused,
) -> Result<ProofOutcome> {
    // The output of the previous run of Verus, except the errors that are reported as uncovered.
    let mut earlier_stderr = String::new();
    loop {
        let lowered = &text.lowered;
        // With nothing to verify, Verus is not run; that does not verify the uncovered functions.
        if lowered.verified_functions.is_empty() {
            return Ok(ProofOutcome::without_a_run(
                lowered.uncovered.is_empty(),
                earlier_stderr,
            ));
        }
        store.write_generated(verus_rs, lowered.code())?;
        let parsed = verifier.verify(verus_rs, false)?;
        if parsed.success {
            break;
        }
        // A construct that Verus rejects prevents it from verifying the rest: the part that
        // contains it is removed and reported.
        let lines = verus_lines(&parsed.stderr);
        let errors = verus_errors(&lines);
        let unresolved = errors
            .iter()
            .filter(|error| error.is_unresolved_name() && error.is_in_contract(lowered));
        let unresolved: Vec<Diagnostic> = unresolved
            .map(|error| error.to_diagnostic(lowered))
            .collect();
        if !unresolved.is_empty() {
            return Ok(ProofOutcome {
                diagnostics: unresolved,
                ..ProofOutcome::without_a_run(false, verus_text(&lines, true))
            });
        }
        let mut removed = false;
        for error in &errors {
            let why = format!("Verus reports: {}", error.message);
            removed |= error
                .lines
                .iter()
                .any(|line| refused.add(lowered, *line, &why));
        }
        if !removed {
            return Ok(ProofOutcome {
                stdout: parsed.stdout,
                ..ProofOutcome::without_a_run(false, verus_text(&lines, false))
            });
        }
        earlier_stderr = verus_text(&lines, true);
        let configured = Configured::of(&text.program, text.cfg.as_ref());
        text.lowered = lower_to_verus(&configured, &refused);
    }
    let out = verifier.verify(verus_rs, true)?;
    let lines = verus_lines(&out.stderr);
    let diagnostics: Vec<Diagnostic> = verus_errors(&lines)
        .iter()
        .map(|error| error.to_diagnostic(&text.lowered))
        .collect();
    let stderr = match out.success {
        true => String::new(),
        false => verus_text(&lines, !diagnostics.is_empty()),
    };
    Ok(ProofOutcome {
        ok: out.success,
        diagnostics,
        stdout: out.stdout,
        stderr,
    })
}

/// An error of Verus, located by the lines of the generated code.
struct VerusError {
    message: String,
    code: String,
    /// The line of the primary span comes first.
    lines: Vec<usize>,
}

impl VerusError {
    /// `None`: the message is not an error, or has no line.
    fn read(json: &serde_json::Value) -> Option<Self> {
        if json["level"] != "error" {
            return None;
        }
        let mut spans = json["spans"].as_array()?.clone();
        spans.sort_by_key(|span| span["is_primary"] != true);
        let lines: Vec<usize> = spans
            .iter()
            .filter_map(|span| Some(span["line_start"].as_u64()? as usize))
            .collect();
        // The notes suggest how to add support to Verus; drop them.
        let message = json["message"].as_str()?.split(" (note: ").next()?;
        let code = json["code"]["code"].as_str().unwrap_or("VERUS");
        (!lines.is_empty()).then(|| Self {
            message: message.to_string(),
            code: code.to_string(),
            lines,
        })
    }

    /// An unresolved name, which is an error in Rust, too. Other errors may be valid as Rust:
    /// numbers have other types in a contract of Verus, and Verus has two kinds of functions.
    fn is_unresolved_name(&self) -> bool {
        matches!(self.code.as_str(), "E0425" | "E0433")
    }

    fn is_in_contract(&self, lowered: &LoweredVerus) -> bool {
        self.lines
            .first()
            .and_then(|line| lowered.source(*line))
            .is_some_and(|source| source.in_contract)
    }

    fn to_diagnostic(&self, lowered: &LoweredVerus) -> Diagnostic {
        let source = self.lines.iter().find_map(|line| lowered.source(*line));
        let diagnostic = Diagnostic::other(
            &self.code,
            &self.message,
            source.map_or(0, |source| source.line),
        );
        diagnostic.in_file(source.and_then(|source| source.file.as_deref()))
    }
}

/// A line of the error output of Verus.
enum VerusLine<'a> {
    /// A message in JSON, in the format of `rustc`.
    Message(serde_json::Value),
    /// Anything else, such as the output of a crash or of a solver that cannot run.
    Plain(&'a str),
}

fn verus_lines(stderr: &str) -> Vec<VerusLine<'_>> {
    let lines = stderr.lines().filter(|line| !line.trim().is_empty());
    lines
        .map(|line| match serde_json::from_str(line) {
            Ok(json) if is_message(&json) => VerusLine::Message(json),
            _ => VerusLine::Plain(line),
        })
        .collect()
}

fn is_message(json: &serde_json::Value) -> bool {
    json["level"].is_string() && json["message"].is_string()
}

/// The errors that have a line.
fn verus_errors(lines: &[VerusLine<'_>]) -> Vec<VerusError> {
    lines
        .iter()
        .filter_map(|line| match line {
            VerusLine::Message(json) => VerusError::read(json),
            VerusLine::Plain(_) => None,
        })
        .collect()
}

/// The output of Verus in human-readable form, in the original order. `errors_are_reported`: rsfx
/// reports the errors that have a line itself, so only the errors without a line are kept, without
/// the error count and without the warnings, which are about the generated code.
fn verus_text(lines: &[VerusLine<'_>], errors_are_reported: bool) -> String {
    let mut text = String::new();
    for line in lines {
        let rendered = match line {
            VerusLine::Plain(line) => *line,
            VerusLine::Message(json) => {
                let message = json["message"].as_str().unwrap_or_default();
                let has_no_line = json["level"] == "error"
                    && VerusError::read(json).is_none()
                    && !message.starts_with("aborting due to");
                if errors_are_reported && !has_no_line {
                    continue;
                }
                json["rendered"].as_str().unwrap_or(message)
            }
        };
        text.push_str(rendered);
        if !rendered.ends_with('\n') {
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

/// Returns the Rust source of the deterministic PBT runner, for the program as configured where the
/// runner is compiled.
pub fn emit_test(
    store: &dyn SourceStore,
    compiler: &dyn RustCompiler,
    input: &Path,
    work_dir: &Path,
    asked: &TestOptions,
) -> Result<(LoweredPbt, Vec<Diagnostic>)> {
    let source = read_program(store, input)?;
    let cfg = test_cfg(&source, compiler, work_dir)?;
    let runner = RunnerOptions::default();
    Ok(lower_tests(&source, cfg.as_ref(), asked, &runner)?)
}

/// The configuration that the tests of a program are compiled for. `None`: it has no
/// `#[cfg(..)]`.
fn test_cfg(
    source: &Program,
    compiler: &dyn RustCompiler,
    work_dir: &Path,
) -> Result<Option<KnownCfg>> {
    let on = match has_cfg(source) {
        true => Some(compiler.test_cfg(work_dir)?),
        false => None,
    };
    // The compiler lists every option that is set.
    Ok(on.map(KnownCfg::complete))
}

/// Checks a program that [`read_program`] returned, and generates its test runner.
fn lower_tests(
    source: &Program,
    cfg: Option<&KnownCfg>,
    asked: &TestOptions,
    runner: &RunnerOptions<'_>,
) -> Result<(LoweredPbt, Vec<Diagnostic>), LoweringError> {
    let checked = |program: Program| {
        let whole = resolve_names(program);
        let configured = match cfg {
            Some(cfg) => strip(&whole, cfg).0,
            None => whole.clone(),
        };
        // An effect must be defined once across all configurations.
        let mut diagnostics = effects_declared_twice(&whole);
        if diagnostics.is_empty() {
            diagnostics = check_effects_in(&configured, cfg);
        }
        (whole, configured, diagnostics)
    };
    // Test code is included only if it contains something to test, or to test with. Otherwise no
    // name outside may refer to its declarations, and its errors are not reported.
    let with_tests = has_testable_test_code(source).then(|| checked(source.clone()));
    let (whole, configured, diagnostics) = match with_tests {
        Some((whole, configured, found)) if !found.iter().any(Diagnostic::is_error) => {
            (whole, configured, found)
        }
        _ => checked(without_tests(source)),
    };
    let left_out = LeftOut::of(&whole, &configured, cfg);
    let lowered = lower_to_pbt(&configured, cfg, &left_out, asked, runner)?;
    Ok((lowered, diagnostics))
}

/// Where and how the tests of a program are built and run.
struct TestSetup<'a> {
    store: &'a dyn SourceStore,
    compiler: &'a dyn RustCompiler,
    cfg: Option<KnownCfg>,
    asked: &'a TestOptions,
    /// The generated runner, and its binary.
    test_rs: PathBuf,
    test_bin: PathBuf,
}

impl TestSetup<'_> {
    /// Checks a program that [`read_program`] returned, and generates its test runner. An error is
    /// about the program; one of [`run_tests`] is about the environment.
    fn lower(
        &self,
        source: &Program,
        runner: &RunnerOptions<'_>,
    ) -> Result<LoweredTests, LoweringError> {
        let (lowered, diagnostics) = lower_tests(source, self.cfg.as_ref(), self.asked, runner)?;
        Ok(LoweredTests {
            lowered,
            diagnostics,
            has_time_limit: runner.time_limit.is_some(),
        })
    }
}

/// The test runner of a program, for [`run_tests`].
struct LoweredTests {
    lowered: LoweredPbt,
    /// Those of `rsfx`. With an error among them, the runner is not compiled.
    diagnostics: Vec<Diagnostic>,
    has_time_limit: bool,
}

/// A run of the tests of a program.
struct TestedProgram {
    properties: Vec<String>,
    /// Those of `rsfx`, and those of `rustc` if it rejected the program.
    diagnostics: Vec<Diagnostic>,
    literals: LiteralsByName,
    run: TestRun,
}

enum TestRun {
    /// `rsfx` or `rustc` rejected the program. `stderr`: an error that has no diagnostic.
    Rejected { stderr: String },
    Finished {
        passed: bool,
        stdout: String,
        stderr: String,
        elapsed: Duration,
    },
    /// It reached the time limit of its [`RunnerOptions`].
    TimedOut,
}

/// Compiles the deterministic PBT runner, unless the Layer 1 checks found an error, and executes the
/// tests. It is an error if a file cannot be written, or the compiler or the runner not started.
fn run_tests(setup: &TestSetup<'_>, tests: LoweredTests) -> Result<TestedProgram> {
    let LoweredTests {
        lowered,
        diagnostics,
        has_time_limit,
    } = tests;
    let mut tested = TestedProgram {
        properties: lowered.properties,
        diagnostics,
        literals: lowered.literals,
        run: TestRun::Rejected {
            stderr: String::new(),
        },
    };
    if tested.diagnostics.iter().any(Diagnostic::is_error) {
        return Ok(tested);
    }

    setup.store.write_generated(&setup.test_rs, &lowered.code)?;
    let build = setup.compiler.build_test(&setup.test_rs, &setup.test_bin)?;
    if !build.success {
        let mut mapped = rustc_report(build, &lowered.base, &|_| false);
        tested.diagnostics.append(&mut mapped.diagnostics);
        tested.run = TestRun::Rejected {
            stderr: mapped.rustc_stderr,
        };
        return Ok(tested);
    }

    let exec = setup.compiler.run_binary(&setup.test_bin)?;
    tested.run = if has_time_limit && has_timed_out(&exec.stderr) {
        TestRun::TimedOut
    } else {
        TestRun::Finished {
            passed: exec.success,
            stdout: exec.stdout,
            stderr: exec.stderr,
            elapsed: exec.elapsed,
        }
    };
    Ok(tested)
}

impl From<TestedProgram> for TestReport {
    fn from(tested: TestedProgram) -> Self {
        let (ok, stdout, stderr) = match tested.run {
            TestRun::Rejected { stderr } => (false, String::new(), stderr),
            TestRun::Finished {
                passed,
                stdout,
                stderr,
                ..
            } => (passed, stdout, stderr),
            TestRun::TimedOut => (false, String::new(), "the tests timed out".to_string()),
        };
        Self {
            ok,
            properties: tested.properties,
            diagnostics: tested.diagnostics,
            stdout,
            stderr,
        }
    }
}

/// Runs the Layer 1 checks, compiles the deterministic PBT runner, and executes all `#[property]`
/// tests.
pub fn test_source(
    store: &dyn SourceStore,
    compiler: &dyn RustCompiler,
    input: &Path,
    work_dir: &Path,
    asked: &TestOptions,
) -> Result<TestReport> {
    let source = read_program(store, input)?;
    let setup = TestSetup {
        store,
        compiler,
        cfg: test_cfg(&source, compiler, work_dir)?,
        asked,
        test_rs: work_dir.join(pbt_rs_name(input)),
        test_bin: work_dir.join(pbt_bin_name(input)),
    };
    let tests = setup.lower(&source, &RunnerOptions::default())?;
    Ok(run_tests(&setup, tests)?.into())
}

/// The name of the input file as part of the names of generated files.
fn sanitized_stem(input: &Path) -> String {
    let stem = input.file_stem().and_then(|s| s.to_str()).unwrap_or("main");
    stem.chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect()
}

fn pbt_rs_name(input: &Path) -> String {
    format!("{}_pbt.rs", sanitized_stem(input))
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
    fn parallel_map_keeps_the_order() {
        let all: Vec<u64> = (0..200).collect();
        let squares = parallel_map(all.clone(), &|one| {
            // The first items take the longest.
            std::thread::sleep(std::time::Duration::from_micros(200 - one));
            one * one
        });
        assert_eq!(squares, all.iter().map(|one| one * one).collect::<Vec<_>>());
        assert!(parallel_map(Vec::<u64>::new(), &|one| one).is_empty());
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

        let errors = parse_rustc_json_diagnostics(&fake_rustc_json, &lowered);
        assert_eq!(errors.len(), 1);
        assert_eq!(errors[0].diagnostic.code.to_string(), "E0308");
        assert_eq!(errors[0].diagnostic.line, 4);
    }
}
