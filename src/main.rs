//! Pure Rust-based language with typed effects, STM, and Verus contracts.

mod adapter;
mod app;
mod domain;

use std::path::PathBuf;
use std::process::ExitCode;

use anyhow::Result;
use clap::{Parser, Subcommand};

use adapter::cargo::CargoRustc;
use adapter::cli_view::{render_check_report, render_test_report, render_verify_report};
use adapter::fs_store::FsStore;
use adapter::rustc::SystemRustc;
use adapter::verus::SystemVerus;
use app::port::RustCompiler;
use domain::ast::Diagnostic;
use domain::pbt_lower::Asked;

#[derive(Parser)]
#[command(
    name = "rsfx",
    about = "Minimal Pure-Rust-based effect, linear, and Verus contract compiler"
)]
struct Cli {
    /// Directory for intermediate generated Rust and binaries.
    #[arg(long, global = true, default_value = "target/rsfx-work")]
    work_dir: PathBuf,
    /// Optional Cargo.toml whose `[dependencies]` are linked via `cargo` during check/build/run/test,
    /// also those inherited from its workspace; `test` links its `[dev-dependencies]`, too.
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
        /// Try only what has this in its name (`domain::page::Window::cut`).
        #[arg(long)]
        only: Option<String>,
    },
    /// Try what has a `#[property]`, an `ensures` or a `covers` with inputs that are made, the same
    /// each time; what it `covers` has to be met by at least one of them.
    Test {
        file: PathBuf,
        #[arg(long)]
        cases: Option<usize>,
        #[arg(long)]
        seed: Option<u64>,
        /// Try only what has this in its name (`domain::page::Window::cut`).
        #[arg(long)]
        only: Option<String>,
        #[arg(long)]
        json: bool,
    },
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
            for d in &report.check.diagnostics {
                eprintln!("{d}");
            }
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
            for d in &report.check.diagnostics {
                eprintln!("{d}");
            }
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
            let (code, diagnostics) = app::emit_rust(&store, &file)?;
            let has_errors = diagnostics.iter().any(Diagnostic::is_error);
            for d in diagnostics {
                eprintln!("{d}");
            }
            if has_errors && !force {
                return Ok(ExitCode::FAILURE);
            }
            print!("{code}");
            Ok(ExitCode::SUCCESS)
        }
        Command::EmitVerus { file } => {
            let (lowered, diagnostics) = app::emit_verus(&store, &file)?;
            for d in diagnostics {
                eprintln!("{d}");
            }
            for one in &lowered.uncovered {
                eprintln!("{one}");
            }
            print!("{}", lowered.code());
            Ok(ExitCode::SUCCESS)
        }
        Command::Verify { file, json } => {
            let report = app::verify_source(&store, &verifier, &file, &cli.work_dir)?;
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
            let asked = Asked { cases, seed, only };
            let (lowered, diagnostics) = app::emit_test(&store, &file, &asked)?;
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
            let asked = Asked { cases, seed, only };
            let report = app::test_source(&store, compiler.as_ref(), &file, &cli.work_dir, &asked)?;
            println!("{}", render_test_report(&report, json));
            Ok(if report.ok {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            })
        }
    }
}
