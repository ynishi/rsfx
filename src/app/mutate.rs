//! `rsfx mutate`: runs the tests of a program on its mutants ([`mutants`](crate::domain::mutants)),
//! and reports those that no test detects.
//!
//! ```text
//!  program --(read once)--> sources
//!    |--> the tests of the unchanged program --fail--> no mutant is tested
//!    |--> the tests of the program with marks --> the functions that a test calls
//!    |
//!  mutants_of --> Mutant --> MutatedSource (the edited file in memory) --> run_tests --> Outcome
//! ```
//!
//! | Outcome | Meaning |
//! |---|---|
//! | `DETECTED` | A test failed. |
//! | `SURVIVED` | Every test passed. Only this makes the command fail. |
//! | `NO COVERAGE` | No test calls the function. The mutant is not built, except in a `const fn`. |
//! | `TIMEOUT` | The tests did not finish within the time limit. |
//! | `COMPILE ERROR` | `rsfx` or `rustc` rejected the mutant. |
//! | `NOT RUN` | Another mutant of the same line survived: the same stronger contract may detect both. |
//!
//! Invariants:
//!
//! - No source file is written. A change of one during the run has no effect.
//! - A mutant is tested with the inputs of the unchanged program, and with those from the literals
//!   that it adds. Otherwise `if n == 4242` replaced with `if false` would also lose the input 4242,
//!   and survive every contract.
//! - A function whose calls cannot be determined counts as called.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::time::Duration;

use anyhow::{Result, bail};
use serde::Serialize;

use crate::app::port::{RustCompiler, SourceStore};
use crate::app::{
    TestReport, TestRun, TestSetup, read_program, report_json, run_tests, sanitized_stem, test_cfg,
};
use crate::domain::ast::Program;
use crate::domain::mutants::{
    Edit, Mutant, Outcome, WrittenFunction, folded, mutants_of, written_functions,
};
use crate::domain::pbt_lower::{
    LiteralsByName, RunnerOptions, TestOptions, entered_functions, failed_tests,
};
use crate::domain::reach::{Mark, MarkedFunctions};

/// The shortest default of the time limit.
const LEAST_TIME: Duration = Duration::from_secs(20);
/// The default of the time limit, as a multiple of the time that the unchanged program takes.
const TIME_FACTOR: u32 = 5;

/// The options of `rsfx mutate`.
#[derive(Debug, Clone, Default)]
pub struct MutateOptions {
    /// Its `only` selects the tests that are run.
    pub tests: TestOptions,
    /// Test only the mutants in functions whose name contains this.
    pub only: Option<String>,
    /// The time limit of the tests of one mutant.
    pub timeout: Option<Duration>,
}

/// The result of one mutant.
#[derive(Debug, Clone)]
pub struct MutantReport {
    pub outcome: Outcome,
    pub file: String,
    pub line: usize,
    pub function: String,
    /// The changed code before and after.
    pub original: String,
    pub replacement: String,
    /// The number of mutants of its line that are not run because it survived.
    pub not_run: usize,
}

#[derive(Debug, Clone, Serialize)]
pub struct MutateReport {
    pub ok: bool,
    /// The tests of the unchanged program, if they failed; no mutant is tested then.
    pub baseline: Option<TestReport>,
    #[serde(serialize_with = "report_json::mutants")]
    pub mutants: Vec<MutantReport>,
}

/// The files of a program, each read once. If there is an edit, its file is returned with it.
struct MutatedSource<'a> {
    store: &'a dyn SourceStore,
    /// By their folded paths.
    sources: &'a RefCell<BTreeMap<String, String>>,
    edit: Option<&'a Edit>,
}

impl SourceStore for MutatedSource<'_> {
    fn read_source(&self, path: &Path) -> Result<String> {
        let file = folded(&path.display().to_string());
        let known = self.sources.borrow().get(&file).cloned();
        let source = match known {
            Some(source) => source,
            None => {
                let source = self.store.read_source(path)?;
                let mut sources = self.sources.borrow_mut();
                sources.insert(file.clone(), source.clone());
                source
            }
        };
        Ok(match self.edit {
            Some(edit) if folded(&edit.file) == file => edit.apply(&source),
            _ => source,
        })
    }

    fn write_generated(&self, path: &Path, content: &str) -> Result<()> {
        self.store.write_generated(path, content)
    }
}

/// Tests the mutants of a program. `on_result` gets the result of each as soon as there is one, in
/// the order of the report.
pub fn mutate_source(
    store: &dyn SourceStore,
    compiler: &dyn RustCompiler,
    input: &Path,
    work_dir: &Path,
    asked: &MutateOptions,
    on_result: &mut dyn FnMut(&MutantReport),
) -> Result<MutateReport> {
    let sources = RefCell::new(BTreeMap::new());
    let unchanged = MutatedSource {
        store,
        sources: &sources,
        edit: None,
    };
    let program = read_program(&unchanged, input)?;
    let functions = written_functions(&program);
    let mut mutants = mutants_of(&functions, &sources.borrow());
    if let Some(only) = &asked.only {
        let is_selected = |number: &usize| functions[*number].name.contains(only.as_str());
        mutants.retain(|mutant| mutant.functions.iter().any(is_selected));
        if mutants.is_empty() {
            bail!("no function with a mutant has `{only}` in its name");
        }
    }

    let stem = sanitized_stem(input);
    let setup = TestSetup {
        store,
        compiler,
        cfg: test_cfg(&program, compiler, work_dir)?,
        asked: &asked.tests,
        test_rs: work_dir.join(format!("{stem}_mutant.rs")),
        test_bin: work_dir.join(format!("{stem}_mutant.bin")),
    };
    let baseline = run_tests(&setup, &program, &RunnerOptions::default())?;
    let elapsed = match &baseline.run {
        TestRun::Finished {
            passed: true,
            elapsed,
            ..
        } => *elapsed,
        _ => {
            return Ok(MutateReport {
                ok: false,
                baseline: Some(baseline.into()),
                mutants: Vec::new(),
            });
        }
    };
    let default_limit = elapsed.saturating_mul(TIME_FACTOR).max(LEAST_TIME);
    let mut session = Session {
        setup,
        input,
        sources: &sources,
        program: &program,
        functions: &functions,
        literals: &baseline.literals,
        time_limit: asked.timeout.unwrap_or(default_limit),
        is_called: BTreeMap::new(),
    };
    let changed: BTreeSet<usize> = mutants
        .iter()
        .flat_map(|mutant| mutant.functions.iter().copied())
        .collect();
    // Whether a `const fn` is called is determined where one of its mutants survives.
    let changed = changed.into_iter().filter(|one| !functions[*one].is_const);
    session.find_calls(changed.collect(), Mark::Record)?;

    let place = |mutant: &Mutant| (folded(&mutant.edit.file), mutant.line);
    let mut survived = BTreeSet::new();
    let mut reports = Vec::new();
    for (at, mutant) in mutants.iter().enumerate() {
        let outcome = match survived.contains(&place(mutant)) {
            true => Outcome::NotRun,
            false => session.test(mutant)?,
        };
        let mut not_run = 0;
        if matches!(outcome, Outcome::Survived) {
            let rest = mutants[at + 1..].iter();
            not_run = rest.filter(|other| place(other) == place(mutant)).count();
            survived.insert(place(mutant));
        }
        let function = mutant.functions.first().map(|number| &functions[*number]);
        let report = MutantReport {
            outcome,
            file: mutant.edit.file.clone(),
            line: mutant.line,
            function: function.map_or_else(String::new, |function| function.name.clone()),
            original: mutant.original.clone(),
            replacement: mutant.edit.replacement.clone(),
            not_run,
        };
        on_result(&report);
        reports.push(report);
    }
    Ok(MutateReport {
        ok: !reports.iter().any(|report| report.outcome.fails()),
        baseline: None,
        mutants: reports,
    })
}

/// The program whose mutants are tested, and what is known about its tests.
struct Session<'a> {
    setup: TestSetup<'a>,
    input: &'a Path,
    sources: &'a RefCell<BTreeMap<String, String>>,
    program: &'a Program,
    functions: &'a [WrittenFunction],
    literals: &'a LiteralsByName,
    time_limit: Duration,
    /// For the functions for which it is determined: whether a test calls the function.
    is_called: BTreeMap<usize, bool>,
}

impl Session<'_> {
    /// Determines whether a test calls each of these functions, by a run of the unchanged program
    /// with marks in them. If it does not run to its end, they count as called: a mark that panics
    /// fails the build where the value of a `const` calls the function.
    fn find_calls(&mut self, numbers: Vec<usize>, mark: Mark) -> Result<()> {
        if numbers.is_empty() {
            return Ok(());
        }
        let functions = numbers.iter().map(|one| (*one, &self.functions[*one]));
        let runner = RunnerOptions {
            time_limit: Some(self.time_limit),
            literals: None,
            marked: Some(MarkedFunctions {
                functions: functions.collect(),
                mark,
            }),
        };
        let entered = match run_tests(&self.setup, self.program, &runner)?.run {
            TestRun::Finished { stdout, .. } => entered_functions(&stdout),
            TestRun::Rejected { .. } | TestRun::TimedOut => None,
        };
        let is_called = |number: &usize| entered.as_ref().is_none_or(|all| all.contains(number));
        let found = numbers.iter().map(|number| (*number, is_called(number)));
        self.is_called.extend(found);
        Ok(())
    }

    /// Whether it is determined that no test calls a function that the mutant changes.
    fn is_uncovered(&self, mutant: &Mutant) -> bool {
        let is_uncalled = |number: &usize| self.is_called.get(number) == Some(&false);
        mutant.functions.iter().all(is_uncalled)
    }

    fn test(&mut self, mutant: &Mutant) -> Result<Outcome> {
        if self.is_uncovered(mutant) {
            return Ok(Outcome::NoCoverage);
        }
        let outcome = self.run(mutant)?;
        if !matches!(outcome, Outcome::Survived) {
            return Ok(outcome);
        }
        for number in &mutant.functions {
            if !self.is_called.contains_key(number) {
                self.find_calls(vec![*number], Mark::Panic)?;
            }
        }
        Ok(match self.is_uncovered(mutant) {
            true => Outcome::NoCoverage,
            false => outcome,
        })
    }

    /// Runs the tests on a mutant.
    fn run(&self, mutant: &Mutant) -> Result<Outcome> {
        let source = MutatedSource {
            store: self.setup.store,
            sources: self.sources,
            edit: Some(&mutant.edit),
        };
        let program = match read_program(&source, self.input) {
            Ok(program) => program,
            Err(error) => {
                return Ok(Outcome::CompileError {
                    diagnostics: Vec::new(),
                    stderr: error.to_string(),
                });
            }
        };
        let runner = RunnerOptions {
            time_limit: Some(self.time_limit),
            literals: Some(self.literals),
            marked: None,
        };
        let tested = run_tests(&self.setup, &program, &runner)?;
        Ok(match tested.run {
            TestRun::Rejected { stderr } => Outcome::CompileError {
                diagnostics: tested.diagnostics,
                stderr,
            },
            TestRun::TimedOut => Outcome::Timeout,
            TestRun::Finished { passed: true, .. } => Outcome::Survived,
            TestRun::Finished { stderr, .. } => Outcome::Detected {
                failed_tests: failed_tests(&stderr, &tested.properties),
            },
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct OneFile;

    impl SourceStore for OneFile {
        fn read_source(&self, path: &Path) -> Result<String> {
            if path != Path::new("dir/main.rsfx") {
                bail!("read again as {}", path.display());
            }
            Ok("one two".to_string())
        }

        fn write_generated(&self, _: &Path, _: &str) -> Result<()> {
            Ok(())
        }
    }

    #[test]
    fn a_file_is_read_once_and_edited_in_memory() {
        let sources = RefCell::new(BTreeMap::new());
        let edit = Edit {
            file: "dir/main.rsfx".to_string(),
            range: 0..3,
            replacement: "three".to_string(),
        };
        let read = |edit: Option<&Edit>, path: &str| {
            let source = MutatedSource {
                store: &OneFile,
                sources: &sources,
                edit,
            };
            source.read_source(Path::new(path)).unwrap()
        };
        assert_eq!(read(None, "dir/main.rsfx"), "one two");
        // Another spelling of the same path.
        assert_eq!(read(Some(&edit), "dir/sub/../main.rsfx"), "three two");
        assert_eq!(read(None, "dir/main.rsfx"), "one two");
    }
}
