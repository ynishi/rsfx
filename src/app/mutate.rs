//! `rsfx mutate`: runs the tests of a program on its mutants ([`mutants`](crate::domain::mutants)),
//! and reports those that no test detects.
//!
//! ```text
//!  program --(read once)--> sources
//!    |--> the tests of the unchanged program --fail--> no mutant is tested
//!    |--> the tests of the program with marks --> the functions that a test calls
//!    |
//!  mutants_of --(--only, --in-diff)--> Mutant --> MutatedSource (the edited file in memory)
//!                                                   --> run_tests, or check_source --> Outcome
//! ```
//!
//! | Outcome | Meaning | Fails |
//! |---|---|---|
//! | `DETECTED` | A test failed. With `detected_by = "check"`: `rsfx check` rejected the mutant. | no |
//! | `SURVIVED` | Every test passed, or `rsfx check` did. | yes |
//! | `NO COVERAGE` | No test calls the function. The mutant is not built, except in a `const fn`. | user-defined |
//! | `TIMEOUT` | The tests did not finish within the time limit. | no |
//! | `COMPILE ERROR` | `rsfx` or `rustc` rejected the mutant. | user-defined |
//! | `NOT RUN` | Another mutant of the same line survived: the same stronger contract may detect both. | no |
//! | `EQUIVALENT` | The user excluded it with a reason. | no |
//!
//! "user-defined": it makes the command fail for a user-defined mutant only.
//!
//! Invariants:
//!
//! - An error in the file of `--mutants` or in the diff is reported before anything is run.
//! - No source file is written. A change of one during the run has no effect.
//! - A mutant is tested with the inputs of the unchanged program, and with those from the literals
//!   that it adds. Otherwise `if n == 4242` replaced with `if false` would also lose the input 4242,
//!   and survive every contract.
//! - A function whose calls cannot be determined counts as called.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::time::Duration;

use anyhow::{Context, Result, bail};
use serde::Serialize;

use crate::app::port::{RustCompiler, SourceStore};
use crate::app::{
    CheckReport, TestReport, TestRun, TestSetup, check_source, dir_of, mutants_toml, read_program,
    report_json, run_tests, sanitized_stem, test_cfg,
};
use crate::domain::ast::Program;
use crate::domain::mutants::{
    Edit, Mutant, Origin, Outcome, UserMutants, WrittenFunction, folded, mutants_of,
    written_functions,
};
use crate::domain::pbt_lower::{
    LiteralsByName, RunnerOptions, TestOptions, entered_functions, failed_tests,
};
use crate::domain::reach::{Mark, MarkedFunctions};
use crate::domain::unified_diff::UnifiedDiff;

/// The shortest default of the time limit.
pub const LEAST_TIME: Duration = Duration::from_secs(20);
/// The default of the time limit, as a multiple of the time that the unchanged program takes.
pub const TIME_FACTOR: u32 = 5;

/// The time limit of the tests of one mutant if the user sets none. `elapsed`: what the tests of the
/// unchanged program took.
fn default_time_limit(elapsed: Duration) -> Duration {
    elapsed.saturating_mul(TIME_FACTOR).max(LEAST_TIME)
}

/// The options of `rsfx mutate`.
#[derive(Debug, Clone, Default)]
pub struct MutateOptions {
    /// Its `only` selects the tests that are run.
    pub tests: TestOptions,
    /// Test only the mutants in functions whose name contains this, and the user-defined ones whose
    /// own name does.
    pub only: Option<String>,
    /// The TOML file with the user-defined mutants and the equivalent ones.
    pub mutants: Option<PathBuf>,
    /// The text of a unified diff: test only the built-in mutants of what it changed.
    pub in_diff: Option<String>,
    /// The time limit of the tests of one mutant.
    pub timeout: Option<Duration>,
}

/// The result of one mutant.
#[derive(Debug, Clone)]
pub struct MutantReport {
    pub outcome: Outcome,
    pub origin: Origin,
    pub file: String,
    pub line: usize,
    /// Empty for a user-defined mutant that changes no function body.
    pub function: String,
    /// The changed code before and after.
    pub original: String,
    pub replacement: String,
    pub entry: Entry,
}

/// What the output has about a mutant, besides the summary, which counts every one.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Entry {
    /// Nothing: it needs no attention, or the entry of an earlier mutant stands for it.
    None,
    /// The change and its outcome. `not_run`: the number of later mutants of its line that are not
    /// run because it survived.
    Mutant { not_run: usize },
    /// The function, which no test calls. `mutants`: the number of its mutants, with this one.
    UncalledFunction { mutants: usize },
}

#[derive(Debug, Clone, Serialize)]
pub struct MutateReport {
    pub ok: bool,
    /// The tests of the unchanged program, or its check, if they failed; no mutant is tested then.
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

    fn write_source(&self, path: &Path, _: &str) -> Result<()> {
        bail!("`rsfx mutate` does not change {}", path.display())
    }

    fn current_dir(&self) -> Result<PathBuf> {
        self.store.current_dir()
    }

    fn is_file(&self, path: &Path) -> bool {
        self.store.is_file(path)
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
    let by_user = match &asked.mutants {
        Some(file) => mutants_toml::read(&store.read_source(file)?, dir_of(input))
            .with_context(|| format!("failed to read {}", file.display()))?,
        None => UserMutants::default(),
    };
    let mut mutants = mutants_of(&functions, &sources.borrow(), &by_user)?;
    if let Some(only) = &asked.only {
        let is_selected = |number: &usize| functions[*number].name.contains(only.as_str());
        mutants.retain(|mutant| {
            let own_name = match &mutant.origin {
                Origin::UserDefined { name, .. } => name.contains(only.as_str()),
                Origin::BuiltIn => false,
            };
            own_name || mutant.functions.iter().any(is_selected)
        });
        if mutants.is_empty() {
            bail!(
                "no function with a mutant has `{only}` in its name{}",
                match by_user.mutants.is_empty() {
                    true => "",
                    false => ", and neither has a user-defined mutant",
                }
            );
        }
    }
    if let Some(diff) = &asked.in_diff {
        let diff = UnifiedDiff::parse(diff)?;
        let is_there = |path: &&str| store.is_file(Path::new(path));
        let existing: BTreeSet<&str> = diff.paths().filter(is_there).collect();
        let sources = sources.borrow();
        let changes = diff.changes_of(&sources, &store.current_dir()?, &existing)?;
        mutants.retain(|one| {
            one.origin != Origin::BuiltIn || one.is_in(&changes, &functions, &sources)
        });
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
    let baseline = run_tests(&setup, setup.lower(&program, &RunnerOptions::default())?)?;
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
    if let Some(limit) = asked.timeout.filter(|limit| *limit < elapsed) {
        bail!(
            "the tests of the unchanged program took {:.1} seconds, more than the time limit of {} for a mutant",
            elapsed.as_secs_f64(),
            limit.as_secs()
        );
    }
    if mutants.iter().any(Mutant::is_for_check) {
        let checked = check_source(&unchanged, compiler, input, work_dir)?;
        if !checked.ok {
            return Ok(MutateReport {
                ok: false,
                baseline: Some(checked.into()),
                mutants: Vec::new(),
            });
        }
    }
    let mut session = Session {
        setup,
        input,
        work_dir,
        sources: &sources,
        program: &program,
        functions: &functions,
        literals: &baseline.literals,
        time_limit: asked.timeout.unwrap_or_else(|| default_time_limit(elapsed)),
        is_called: BTreeMap::new(),
    };
    let changed: BTreeSet<usize> = mutants
        .iter()
        .filter(|mutant| mutant.needs_coverage())
        .flat_map(|mutant| mutant.functions.iter().copied())
        .collect();
    // Whether a `const fn` is called is determined where one of its mutants survives.
    let changed = changed.into_iter().filter(|one| !functions[*one].is_const);
    session.find_calls(changed.collect(), Mark::Record)?;

    let place = |mutant: &Mutant| (folded(&mutant.edit.file), mutant.line);
    let mut survived = BTreeSet::new();
    let mut uncovered: BTreeSet<&[usize]> = BTreeSet::new();
    let mut reports = Vec::new();
    for (at, mutant) in mutants.iter().enumerate() {
        let is_built_in = mutant.origin == Origin::BuiltIn;
        let outcome = if let Some(reason) = mutant.equivalent.clone() {
            Outcome::Equivalent { reason }
        } else if is_built_in && survived.contains(&place(mutant)) {
            Outcome::NotRun
        } else {
            session.test(mutant)?
        };
        let rest = mutants[at + 1..].iter();
        let rest = rest.filter(|one| one.origin == Origin::BuiltIn && one.equivalent.is_none());
        let entry = match &outcome {
            Outcome::Detected { .. } | Outcome::NotRun | Outcome::Equivalent { .. } => Entry::None,
            Outcome::Survived if is_built_in => {
                survived.insert(place(mutant));
                let not_run = rest.filter(|one| place(one) == place(mutant)).count();
                Entry::Mutant { not_run }
            }
            Outcome::NoCoverage if is_built_in => match uncovered.insert(&mutant.functions) {
                true => {
                    let later = rest.filter(|one| one.functions == mutant.functions);
                    Entry::UncalledFunction {
                        mutants: 1 + later.count(),
                    }
                }
                false => Entry::None,
            },
            Outcome::Survived
            | Outcome::NoCoverage
            | Outcome::Timeout
            | Outcome::CompileError { .. } => Entry::Mutant { not_run: 0 },
        };
        let function = mutant.functions.first().map(|number| &functions[*number]);
        let report = MutantReport {
            outcome,
            origin: mutant.origin.clone(),
            file: mutant.edit.file.clone(),
            line: mutant.line,
            function: function.map_or_else(String::new, |function| function.name.clone()),
            original: mutant.original.clone(),
            replacement: mutant.edit.replacement.clone(),
            entry,
        };
        on_result(&report);
        reports.push(report);
    }
    let fails = |report: &MutantReport| report.outcome.fails(&report.origin);
    Ok(MutateReport {
        ok: !reports.iter().any(fails),
        baseline: None,
        mutants: reports,
    })
}

impl From<CheckReport> for TestReport {
    fn from(checked: CheckReport) -> Self {
        Self {
            ok: checked.ok,
            properties: Vec::new(),
            diagnostics: checked.diagnostics,
            stdout: String::new(),
            stderr: checked.rustc_stderr,
        }
    }
}

/// The program whose mutants are tested, and what is known about its tests.
struct Session<'a> {
    setup: TestSetup<'a>,
    input: &'a Path,
    work_dir: &'a Path,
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
        let tests = self.setup.lower(self.program, &runner)?;
        let entered = match run_tests(&self.setup, tests)?.run {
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
        mutant.needs_coverage() && mutant.functions.iter().all(is_uncalled)
    }

    fn test(&mut self, mutant: &Mutant) -> Result<Outcome> {
        if self.is_uncovered(mutant) {
            return Ok(Outcome::NoCoverage);
        }
        let outcome = self.run(mutant)?;
        if !matches!(outcome, Outcome::Survived) || !mutant.needs_coverage() {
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

    /// Runs the tests, or `rsfx check`, on a mutant.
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
        if mutant.is_for_check() {
            let checked = check_source(&source, self.setup.compiler, self.input, self.work_dir)?;
            return Ok(match checked.ok {
                true => Outcome::Survived,
                false => Outcome::Detected {
                    failed_tests: Vec::new(),
                    diagnostics: checked.diagnostics,
                },
            });
        }
        let runner = RunnerOptions {
            time_limit: Some(self.time_limit),
            literals: Some(self.literals),
            marked: None,
        };
        let tests = match self.setup.lower(&program, &runner) {
            Ok(tests) => tests,
            Err(error) => {
                return Ok(Outcome::CompileError {
                    diagnostics: Vec::new(),
                    stderr: error.to_string(),
                });
            }
        };
        let tested = run_tests(&self.setup, tests)?;
        Ok(match tested.run {
            TestRun::Rejected { stderr } => Outcome::CompileError {
                diagnostics: tested.diagnostics,
                stderr,
            },
            TestRun::TimedOut => Outcome::Timeout,
            TestRun::Finished { passed: true, .. } => Outcome::Survived,
            TestRun::Finished { stderr, .. } => Outcome::Detected {
                failed_tests: failed_tests(&stderr, &tested.properties),
                diagnostics: Vec::new(),
            },
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::app::port::ExecOutput;
    use crate::domain::cfg::CfgSet;
    use crate::domain::cfg_ways::Package;

    /// Its only program, of which every run passes after 3 seconds.
    struct Slow;

    impl Slow {
        fn output() -> Result<ExecOutput> {
            Ok(ExecOutput {
                success: true,
                stdout: String::new(),
                stderr: String::new(),
                elapsed: Duration::from_secs(3),
            })
        }
    }

    impl SourceStore for Slow {
        fn read_source(&self, _: &Path) -> Result<String> {
            Ok("pub fn f() -> bool ensures result { true }".to_string())
        }

        fn write_generated(&self, _: &Path, _: &str) -> Result<()> {
            Ok(())
        }

        fn write_source(&self, path: &Path, _: &str) -> Result<()> {
            bail!("wrote {}", path.display())
        }

        fn current_dir(&self) -> Result<PathBuf> {
            Ok(PathBuf::from("/"))
        }

        fn is_file(&self, _: &Path) -> bool {
            true
        }
    }

    impl RustCompiler for Slow {
        fn check(&self, _: &Path, _: &Path, _: bool) -> Result<ExecOutput> {
            Self::output()
        }

        fn build(&self, _: &Path, _: &Path) -> Result<ExecOutput> {
            Self::output()
        }

        fn build_test(&self, _: &Path, _: &Path) -> Result<ExecOutput> {
            Self::output()
        }

        fn test_cfg(&self, _: &Path) -> Result<CfgSet> {
            bail!("the program has no `#[cfg(..)]`")
        }

        fn package(&self) -> Result<Package> {
            Ok(Package::default())
        }

        fn run_binary(&self, _: &Path) -> Result<ExecOutput> {
            Self::output()
        }
    }

    #[test]
    fn a_time_limit_that_the_unchanged_program_exceeds_is_an_error() {
        let run = |seconds: u64| {
            let asked = MutateOptions {
                timeout: Some(Duration::from_secs(seconds)),
                ..MutateOptions::default()
            };
            let mut tested = 0;
            let mut count = |_: &MutantReport| tested += 1;
            let [input, work_dir] = ["main.rsfx", "work"].map(Path::new);
            let report = mutate_source(&Slow, &Slow, input, work_dir, &asked, &mut count);
            (report.map(|report| report.ok), tested)
        };
        let (report, tested) = run(2);
        assert_eq!(
            report.unwrap_err().to_string(),
            "the tests of the unchanged program took 3.0 seconds, more than the time limit of 2 for a mutant"
        );
        assert_eq!(tested, 0);
        let (report, tested) = run(3);
        assert_eq!((report.unwrap(), tested), (false, 1));
    }

    #[test]
    fn the_default_time_limit_is_a_multiple_of_the_time_of_the_unchanged_program() {
        let limit = |seconds: u64| default_time_limit(Duration::from_secs(seconds)).as_secs();
        // At least 20 seconds.
        assert_eq!([0, 1, 4].map(limit), [20, 20, 20]);
        assert_eq!([5, 60].map(limit), [25, 300]);
    }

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

        fn write_source(&self, path: &Path, _: &str) -> Result<()> {
            bail!("wrote {}", path.display())
        }

        fn current_dir(&self) -> Result<PathBuf> {
            Ok(PathBuf::from("/"))
        }

        fn is_file(&self, path: &Path) -> bool {
            path == Path::new("dir/main.rsfx")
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
