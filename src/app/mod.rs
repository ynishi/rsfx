pub mod port;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use anyhow::{Result, anyhow};
use serde::Serialize;

use crate::app::port::{ExecOutput, RustCompiler, SourceStore, VerusVerifier};
use crate::domain::ast::{Diagnostic, Item, Program};
use crate::domain::effect_check::{check_effects, effects_declared_twice};
use crate::domain::effect_names;
use crate::domain::lower::{CoversIn, LoweredRust, lower_to_rust, lower_with};
use crate::domain::parser::read_source;
use crate::domain::pbt_lower::{Asked, LoweredPbt, lower_to_pbt};
use crate::domain::symbols::{Lines, lines_of_functions};
use crate::domain::test_code::{tests_hold_something_to_try, without_tests};
use crate::domain::verus_lower::{LoweredVerus, Refused, Uncovered, lower_to_verus};

#[derive(Debug, Clone, Serialize)]
pub struct CheckReport {
    pub ok: bool,
    pub diagnostics: Vec<Diagnostic>,
    pub rustc_stderr: String,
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

/// The same before the names of its effects are settled.
fn read_program(store: &dyn SourceStore, entry: &Path) -> Result<Program> {
    read_file(store, entry, dir_of(entry), &mut Vec::new())
}

fn settled(mut program: Program) -> Program {
    effect_names::resolve(&mut program);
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

/// Parse, check effects, and return the lowered standard Rust source.
pub fn emit_rust(store: &dyn SourceStore, input: &Path) -> Result<(String, Vec<Diagnostic>)> {
    let program = load_program(store, input)?;
    let diagnostics = check_effects(&program);
    let lowered = lower_to_rust(&program);
    Ok((lowered.code, diagnostics))
}

/// Run effect/STM checking followed by `rustc` metadata checking with span reverse-mapping.
pub fn check_source(
    store: &dyn SourceStore,
    compiler: &dyn RustCompiler,
    input: &Path,
    work_dir: &Path,
) -> Result<CheckReport> {
    let program = load_program(store, input)?;
    let mut said = check_effects(&program);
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
        });
    };

    let lowered = lower_with(&program, CoversIn::Typed, &BTreeMap::new());
    let gen_rs = work_dir.join(generated_rs_name(input));
    store.write_generated(&gen_rs, &lowered.code)?;
    let is_lib = !program
        .items
        .iter()
        .any(|item| matches!(item, Item::Function(f) if f.name == "main"));
    let rustc = compiler.check(&gen_rs, work_dir, is_lib)?;
    let mut report = rustc_report(rustc, &lowered);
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
        let said = Diagnostic::new(code, message, line).in_file(file);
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
    let mut diagnostics = check_effects(&program);
    if diagnostics.iter().any(Diagnostic::is_error) {
        return Ok(BuildReport {
            check: CheckReport {
                ok: false,
                diagnostics,
                rustc_stderr: String::new(),
            },
            output_bin: None,
        });
    }

    let lowered = lower_to_rust(&program);
    let gen_rs = work_dir.join(generated_rs_name(input));
    store.write_generated(&gen_rs, &lowered.code)?;
    let mut check = rustc_report(compiler.build(&gen_rs, output_bin)?, &lowered);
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
    /// Whether all that could be proved was, and rsfx has nothing to say of the program.
    pub ok: bool,
    /// Whether Verus proved `verified_functions`.
    pub proved: bool,
    pub verified_functions: Vec<String>,
    /// The functions without a contract that those call: nothing is assumed of what they give, and
    /// whether they come to an end is not looked at.
    pub unseen: Vec<String>,
    /// The functions whose contracts Verus was not given.
    pub uncovered: Vec<Uncovered>,
    pub diagnostics: Vec<Diagnostic>,
    pub verus_stdout: String,
    pub verus_stderr: String,
}

/// Parse, check effects, and return the lowered Verus verification source.
pub fn emit_verus(
    store: &dyn SourceStore,
    input: &Path,
) -> Result<(LoweredVerus, Vec<Diagnostic>)> {
    let program = load_program(store, input)?;
    let diagnostics = check_effects(&program);
    Ok((
        lower_to_verus(&program, &Refused::by_rsfx(&diagnostics)),
        diagnostics,
    ))
}

/// Run Layer 1 effect/linear/protocol checks followed by Layer 2 Verus verification. What the
/// checks say of one function does not keep the others from being proved.
pub fn verify_source(
    store: &dyn SourceStore,
    verifier: &dyn VerusVerifier,
    input: &Path,
    work_dir: &Path,
) -> Result<VerifyReport> {
    let program = load_program(store, input)?;
    let said = check_effects(&program);
    // Nothing is proved of a mixture of effects.
    if !effects_declared_twice(&program).is_empty() {
        return Ok(VerifyReport {
            ok: false,
            proved: false,
            verified_functions: Vec::new(),
            unseen: Vec::new(),
            uncovered: Vec::new(),
            diagnostics: said,
            verus_stdout: String::new(),
            verus_stderr: String::new(),
        });
    }
    let report = |lowered: LoweredVerus,
                  went_well: bool,
                  more: Vec<Diagnostic>,
                  out: ExecOutput| VerifyReport {
        ok: went_well && !said.iter().any(Diagnostic::is_error),
        proved: went_well && !lowered.verified_functions.is_empty(),
        verified_functions: lowered.verified_functions,
        unseen: lowered.unseen,
        uncovered: lowered.uncovered,
        diagnostics: said.iter().cloned().chain(more).collect(),
        verus_stdout: out.stdout,
        verus_stderr: out.stderr,
    };
    let nothing = || ExecOutput {
        success: true,
        stdout: String::new(),
        stderr: String::new(),
    };
    let mut refused = Refused::by_rsfx(&said);
    let mut lowered = lower_to_verus(&program, &refused);
    let verus_rs = work_dir.join(verus_rs_name(input));
    // What Verus said when it was last run, but for what is reported as left out.
    let mut unsaid = String::new();
    loop {
        // With nothing to prove there is nothing to run; that is no proof of what was left out.
        if lowered.verified_functions.is_empty() {
            let ok = lowered.uncovered.is_empty();
            let out = ExecOutput {
                stderr: unsaid,
                ..nothing()
            };
            return Ok(report(lowered, ok, Vec::new(), out));
        }
        store.write_generated(&verus_rs, lowered.code())?;
        let read = verifier.verify(&verus_rs, false)?;
        if read.success {
            break;
        }
        // What Verus cannot read keeps it from proving the rest: it is left out, and said.
        let lines = verus_lines(&read.stderr);
        let errors = verus_errors(&lines);
        let wrong = errors
            .iter()
            .filter(|error| error.is_wrong() && error.is_in_contract(&lowered));
        let wrong: Vec<Diagnostic> = wrong.map(|error| error.of_source(&lowered)).collect();
        if !wrong.is_empty() {
            let out = ExecOutput {
                stderr: verus_text(&lines, true),
                ..nothing()
            };
            return Ok(report(lowered, false, wrong, out));
        }
        let mut left_out = false;
        for error in &errors {
            let why = format!("Verus says: {}", error.message);
            left_out |= error
                .lines
                .iter()
                .any(|line| refused.add(&lowered, *line, &why));
        }
        if !left_out {
            let out = ExecOutput {
                stderr: verus_text(&lines, false),
                ..read
            };
            return Ok(report(lowered, false, Vec::new(), out));
        }
        unsaid = verus_text(&lines, true);
        lowered = lower_to_verus(&program, &refused);
    }
    let out = verifier.verify(&verus_rs, true)?;
    let lines = verus_lines(&out.stderr);
    let failed: Vec<Diagnostic> = verus_errors(&lines)
        .iter()
        .map(|error| error.of_source(&lowered))
        .collect();
    let stderr = if out.success {
        String::new()
    } else {
        verus_text(&lines, !failed.is_empty())
    };
    let ok = out.success;
    Ok(report(lowered, ok, failed, ExecOutput { stderr, ..out }))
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
        let said = Diagnostic::new(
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
    pub diagnostics: Vec<Diagnostic>,
    pub stdout: String,
    pub stderr: String,
}

/// Emit the generated deterministic PBT runner Rust source.
pub fn emit_test(
    store: &dyn SourceStore,
    input: &Path,
    asked: &Asked,
) -> Result<(LoweredPbt, Vec<Diagnostic>)> {
    let read = read_program(store, input)?;
    let checked = |program: Program| {
        let program = settled(program);
        let said = check_effects(&program);
        (program, said)
    };
    // Test code has a part in it only where it holds something to try, or to try with. Where it
    // has none, no name may stand for what it declares: what is wrong there is not said.
    let all = tests_hold_something_to_try(&read).then(|| checked(read.clone()));
    let (program, diagnostics) = match all {
        Some((program, said)) if !said.iter().any(Diagnostic::is_error) => (program, said),
        _ => checked(without_tests(&read)),
    };
    let lowered = lower_to_pbt(&program, asked)?;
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
    ) = emit_test(store, input, asked)?;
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
    use crate::domain::parser::parse_program;

    #[test]
    fn maps_rustc_json_error_back_to_rsfx_source_line() {
        let src = "\n\nfn broken() -> u64 with {} {\n    \"not a number\"\n}\n";
        let program = parse_program(src).unwrap();
        let lowered = lower_to_rust(&program);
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
        assert_eq!(diags[0].code, "E0308");
        assert_eq!(diags[0].line, 4);
    }
}
