//! Pure Rust-based language with typed effects, STM, and Verus contracts.

mod adapter;
mod app;
#[cfg(test)]
mod callee_oracle;
mod domain;

use std::path::PathBuf;
use std::process::ExitCode;
use std::time::Duration;

use anyhow::Result;
use clap::{Parser, Subcommand};

use adapter::cargo::CargoRustc;
use adapter::cli_view::{
    render_check_report, render_mutant, render_mutate_report, render_test_report,
    render_verify_report,
};
use adapter::fs_store::{FsStore, read_diff};
use adapter::rustc::SystemRustc;
use adapter::rustfmt::SystemRustfmt;
use adapter::verus::SystemVerus;
use app::mutate::{LEAST_TIME, MutantReport, MutateOptions, TIME_FACTOR};
use app::port::RustCompiler;
use domain::ast::Diagnostic;
use domain::judged::Coverage;
use domain::pbt_lower::TestOptions;

#[derive(Parser)]
#[command(
    name = "rsfx",
    version,
    about = "Minimal Pure-Rust-based effect, linear, and Verus contract compiler"
)]
struct Cli {
    /// Directory for intermediate generated Rust and binaries.
    #[arg(long, global = true, default_value = "target/rsfx-work")]
    work_dir: PathBuf,
    /// Optional Cargo.toml whose `[dependencies]` are linked via `cargo` during check/build/run/test,
    /// including the ones inherited from its workspace; `test` also links its `[dev-dependencies]`.
    #[arg(long, global = true)]
    manifest_path: Option<PathBuf>,
    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    /// Check effects, linear consumption, transitions, STM isolation, and rustc types.
    Check {
        file: PathBuf,
        #[arg(long)]
        json: bool,
    },
    /// Compile an `.rsfx` file into a native binary.
    Build {
        file: PathBuf,
        #[arg(short, long)]
        output: PathBuf,
    },
    /// Check, compile, and execute an `.rsfx` file.
    Run { file: PathBuf },
    /// Print lowered standard Rust code (exits non-zero on violations unless `--force`).
    EmitRust {
        file: PathBuf,
        #[arg(long)]
        force: bool,
    },
    /// Print selectively lowered Verus verification code (`verus! { ... }`).
    EmitVerus { file: PathBuf },
    /// Run Layer 1 checks and Layer 2 Verus SMT proofs.
    Verify {
        file: PathBuf,
        #[arg(long)]
        json: bool,
    },
    /// Print generated deterministic PBT runner Rust code.
    EmitTest {
        file: PathBuf,
        #[arg(long)]
        cases: Option<usize>,
        #[arg(long)]
        seed: Option<u64>,
        /// Include only the functions whose name contains this (`domain::page::Window::cut`).
        #[arg(long)]
        only: Option<String>,
    },
    /// Test each function that has a `#[property]`, an `ensures` or a `covers` with generated
    /// inputs, the same on every run; each `covers` must hold for at least one of them.
    Test {
        file: PathBuf,
        #[arg(long)]
        cases: Option<usize>,
        #[arg(long)]
        seed: Option<u64>,
        /// Test only the functions whose name contains this (`domain::page::Window::cut`).
        #[arg(long)]
        only: Option<String>,
        #[arg(long)]
        json: bool,
    },
    /// Change the program in one place at a time, run the tests of `rsfx test` on each changed
    /// program (a mutant), and report the mutants that no test detects.
    ///
    /// Exits non-zero if a mutant survives, if a mutant of `--mutants` could not be tested, or if the
    /// tests of the unchanged program fail. The source files are not changed. Every mutant is
    /// compiled, so a run takes much longer than `rsfx test`: use `--in-diff` for daily work.
    Mutate {
        file: PathBuf,
        /// Test only the built-in mutants on the lines that this unified diff added or changed, and
        /// those of the functions whose contracts it changed or from whose bodies it only removed
        /// lines. `-` reads the standard input:
        /// `git diff main | rsfx mutate lib.rsfx --in-diff -`.
        #[arg(long, value_name = "DIFF")]
        in_diff: Option<PathBuf>,
        /// A TOML file with mutants of your own (`[[mutant]]`), and with the built-in ones that no
        /// test can detect (`[[equivalent]]`).
        #[arg(long, value_name = "TOML")]
        mutants: Option<PathBuf>,
        /// The number of inputs for each test, as for `rsfx test`.
        #[arg(long)]
        cases: Option<usize>,
        /// The seed of the inputs, as for `rsfx test`.
        #[arg(long)]
        seed: Option<u64>,
        /// Change only the functions whose name contains this (`domain::page::Window::cut`); it also
        /// selects a mutant of `--mutants` by its own name. All tests are run.
        #[arg(long)]
        only: Option<String>,
        #[arg(long, value_parser = clap::value_parser!(u64).range(1..), help = timeout_help())]
        timeout: Option<u64>,
        /// Print all mutants with their outcomes as JSON, at the end.
        #[arg(long)]
        json: bool,
    },
    /// Format files in place, with the module files that they include, and print the name of each
    /// file that changes.
    ///
    /// `rustfmt` lays out the Rust, with the `rustfmt.toml` that applies to the file, and `rsfx`
    /// lays out its own syntax. If one file cannot be formatted, no file is changed.
    Fmt {
        #[arg(required = true, value_name = "FILE")]
        files: Vec<PathBuf>,
        /// Change nothing: print the name of each file that is not formatted, and exit non-zero if
        /// there is one.
        #[arg(long)]
        check: bool,
    },
}

/// The help of `rsfx mutate --timeout`.
fn timeout_help() -> String {
    format!(
        "The time limit for the tests of one mutant, in seconds (default: {TIME_FACTOR} times what the unchanged program takes, and at least {})",
        LEAST_TIME.as_secs()
    )
}

/// Prints the diagnostics and the configuration coverage to stderr.
fn print_diagnostics(diagnostics: &[Diagnostic], coverage: &Coverage) {
    for d in diagnostics {
        eprintln!("{d}");
    }
    for line in coverage.lines() {
        eprintln!("{line}");
    }
}

fn main() -> Result<ExitCode> {
    let cli = Cli::parse();
    let store = FsStore;
    let compiler: Box<dyn RustCompiler> = match cli.manifest_path {
        Some(manifest) => Box::new(CargoRustc::new(manifest)),
        None => Box::new(SystemRustc),
    };
    let verifier = SystemVerus;

    match cli.command {
        Command::Check { file, json } => {
            let report = app::check_source(&store, compiler.as_ref(), &file, &cli.work_dir)?;
            println!("{}", render_check_report(&report, json));
            Ok(if report.ok {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            })
        }
        Command::Build { file, output } => {
            let report =
                app::build_source(&store, compiler.as_ref(), &file, &cli.work_dir, &output)?;
            if !report.check.ok {
                eprintln!("{}", render_check_report(&report.check, false));
                return Ok(ExitCode::FAILURE);
            }
            print_diagnostics(&report.check.diagnostics, &report.check.coverage);
            if let Some(bin) = report.output_bin {
                println!("Built {}", bin.display());
            }
            Ok(ExitCode::SUCCESS)
        }
        Command::Run { file } => {
            let report = app::run_source(&store, compiler.as_ref(), &file, &cli.work_dir)?;
            if !report.check.ok {
                eprintln!("{}", render_check_report(&report.check, false));
                return Ok(ExitCode::FAILURE);
            }
            print_diagnostics(&report.check.diagnostics, &report.check.coverage);
            if let Some(exec) = report.exec {
                print!("{}", exec.stdout);
                eprint!("{}", exec.stderr);
                return Ok(if exec.success {
                    ExitCode::SUCCESS
                } else {
                    ExitCode::FAILURE
                });
            }
            Ok(ExitCode::SUCCESS)
        }
        Command::EmitRust { file, force } => {
            let emitted = app::emit_rust(&store, compiler.as_ref(), &file)?;
            print_diagnostics(&emitted.diagnostics, &emitted.coverage);
            if emitted.diagnostics.iter().any(Diagnostic::is_error) && !force {
                return Ok(ExitCode::FAILURE);
            }
            print!("{}", emitted.code);
            Ok(ExitCode::SUCCESS)
        }
        Command::EmitVerus { file } => {
            let emitted = app::emit_verus(&store, compiler.as_ref(), &file)?;
            print_diagnostics(&emitted.diagnostics, &emitted.coverage);
            for (place, lowered) in &emitted.texts {
                for one in &lowered.uncovered {
                    match place {
                        Some(place) => eprintln!("{one} ({place})"),
                        None => eprintln!("{one}"),
                    }
                }
                if let Some(place) = place {
                    println!("// {place}");
                }
                print!("{}", lowered.code());
            }
            Ok(ExitCode::SUCCESS)
        }
        Command::Verify { file, json } => {
            let report =
                app::verify_source(&store, compiler.as_ref(), &verifier, &file, &cli.work_dir)?;
            println!("{}", render_verify_report(&report, json));
            Ok(if report.ok {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            })
        }
        Command::EmitTest {
            file,
            cases,
            seed,
            only,
        } => {
            let asked = TestOptions { cases, seed, only };
            let (lowered, diagnostics) =
                app::emit_test(&store, compiler.as_ref(), &file, &cli.work_dir, &asked)?;
            for d in diagnostics {
                eprintln!("{d}");
            }
            print!("{}", lowered.code);
            Ok(ExitCode::SUCCESS)
        }
        Command::Test {
            file,
            cases,
            seed,
            only,
            json,
        } => {
            let asked = TestOptions { cases, seed, only };
            let report = app::test_source(&store, compiler.as_ref(), &file, &cli.work_dir, &asked)?;
            println!("{}", render_test_report(&report, json));
            Ok(if report.ok {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            })
        }
        Command::Mutate {
            file,
            in_diff,
            mutants,
            cases,
            seed,
            only,
            timeout,
            json,
        } => {
            let asked = MutateOptions {
                tests: TestOptions {
                    cases,
                    seed,
                    only: None,
                },
                only,
                mutants,
                in_diff: in_diff.as_deref().map(read_diff).transpose()?,
                timeout: timeout.map(Duration::from_secs),
            };
            let mut on_result = |report: &MutantReport| {
                if let Some(line) = render_mutant(report).filter(|_| !json) {
                    println!("{line}");
                }
            };
            let report = app::mutate::mutate_source(
                &store,
                compiler.as_ref(),
                &file,
                &cli.work_dir,
                &asked,
                &mut on_result,
            )?;
            println!("{}", render_mutate_report(&report, json));
            Ok(if report.ok {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            })
        }
        Command::Fmt { files, check } => {
            let report = app::fmt::format_sources(&store, &SystemRustfmt, &files, !check)?;
            for line in &report.missing {
                eprintln!("{line}");
            }
            for file in &report.changed {
                println!("{file}");
            }
            Ok(if check && !report.changed.is_empty() {
                ExitCode::FAILURE
            } else {
                ExitCode::SUCCESS
            })
        }
    }
}

#[cfg(test)]
mod tests {
    use clap::CommandFactory;

    use super::*;

    #[test]
    fn the_help_of_mutate_shows_the_default_time_limit() {
        let command = Cli::command();
        let mutate = command.find_subcommand("mutate").unwrap();
        let mut args = mutate.get_arguments();
        let timeout = args.find(|arg| arg.get_id() == "timeout").unwrap();
        let help = timeout.get_help().unwrap().to_string();
        let least = LEAST_TIME.as_secs();
        assert!(help.contains(&format!("{TIME_FACTOR} times")), "{help}");
        assert!(help.contains(&format!("at least {least}")), "{help}");
    }
}
