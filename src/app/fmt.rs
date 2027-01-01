//! Formats the files of a program in place, or finds those that are not formatted (`rsfx fmt`).
//!
//! ```text
//! file --> layout::hide --> RustFormatter --> Hidden::restore --> SourceStore::write_source
//! ```
//!
//! The files are written after all of them are formatted. An error in one of them, such as a syntax
//! error, leaves every file unchanged.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use anyhow::{Result, anyhow, bail};

use crate::app::port::{RustFormatter, SourceStore};
use crate::app::{dir_of, read_program};
use crate::domain::ast::{Item, Program};
use crate::domain::layout::hide;
use crate::domain::mutants::folded;

#[derive(Debug, Default)]
pub struct FmtReport {
    /// The files whose formatted text differs from what they have.
    pub changed: Vec<String>,
    /// The `mod` declarations whose files were not found, each with the reason. Such a module may be
    /// absent on purpose, if a `#[cfg(..)]` excludes it.
    pub missing: Vec<String>,
}

/// Formats each entry file and the module files that it includes. It changes a file only if
/// `writes`.
pub fn format_sources(
    store: &dyn SourceStore,
    formatter: &dyn RustFormatter,
    entries: &[PathBuf],
    writes: bool,
) -> Result<FmtReport> {
    let current = store.current_dir()?;
    let mut files = Vec::new();
    let mut report = FmtReport::default();
    for entry in entries {
        let program = read_program(store, entry)?;
        let file = entry.display().to_string();
        collect_files(&program, &file, &mut files, &mut report.missing);
    }
    let mut seen = BTreeSet::new();
    files.retain(|file| {
        let path = current.join(file).display().to_string();
        seen.insert(folded(&path))
    });

    let mut formatted = Vec::new();
    let mut errors = Vec::new();
    for file in files {
        let source = store.read_source(Path::new(&file))?;
        match format_source(formatter, &source, dir_of(&current.join(&file)))? {
            Ok(text) if text == source => {}
            Ok(text) => formatted.push((file, text)),
            Err(error) => errors.push(format!("{file}: {error}")),
        }
    }
    if !errors.is_empty() {
        bail!("{}", errors.join("\n"));
    }
    for (file, text) in formatted {
        if writes {
            store.write_source(Path::new(&file), &text)?;
        }
        report.changed.push(file);
    }
    Ok(report)
}

/// Appends the files of a program, and its modules without one. `enclosing` is the file of the
/// enclosing module.
fn collect_files(
    program: &Program,
    enclosing: &str,
    files: &mut Vec<String>,
    missing: &mut Vec<String>,
) {
    let file = program.file.as_deref().unwrap_or(enclosing);
    if program.file.is_some() {
        files.push(file.to_string());
    }
    for item in &program.items {
        match item {
            Item::ModInline { program, .. } => collect_files(program, file, files, missing),
            Item::ModDecl {
                name,
                missing: Some(why),
                span,
                ..
            } => {
                let line = format!(
                    "{file}:{}: `mod {}` is not formatted: {why}",
                    span.line,
                    name.written()
                );
                if !missing.contains(&line) {
                    missing.push(line);
                }
            }
            _ => {}
        }
    }
}

/// Formats the text of a file in `dir`. The inner error is about the text.
fn format_source(
    formatter: &dyn RustFormatter,
    source: &str,
    dir: &Path,
) -> Result<Result<String>> {
    let Some(style) = formatter.style(dir)? else {
        return Ok(Ok(source.to_string()));
    };
    let hidden = match hide(source) {
        Ok(hidden) => hidden,
        Err(error) => return Ok(Err(error)),
    };
    Ok(match formatter.format(hidden.rust(), dir)? {
        Ok(rust) => hidden.restore(&rust, &style),
        Err(error) => Err(match error.line {
            Some(line) => anyhow!("line {}: {}", hidden.source_line(line), error.message),
            None => anyhow!("{}", error.message),
        }),
    })
}

#[cfg(test)]
mod tests {
    use std::cell::RefCell;

    use super::*;
    use crate::app::port::NotFormatted;
    use crate::domain::layout::{LineStyle, Newline};

    /// One source for each file, with the files that were written.
    struct Memory {
        sources: Vec<(&'static str, &'static str)>,
        written: RefCell<Vec<(PathBuf, String)>>,
    }

    impl SourceStore for Memory {
        fn read_source(&self, path: &Path) -> Result<String> {
            let mut all = self.sources.iter();
            let known = all.find(|(name, _)| Path::new(name) == path);
            let (_, source) = known.ok_or_else(|| anyhow!("no file {}", path.display()))?;
            Ok(source.to_string())
        }

        fn write_generated(&self, path: &Path, _: &str) -> Result<()> {
            bail!("{} is not generated", path.display())
        }

        fn write_source(&self, path: &Path, content: &str) -> Result<()> {
            let written = (path.to_path_buf(), content.to_string());
            self.written.borrow_mut().push(written);
            Ok(())
        }

        fn current_dir(&self) -> Result<PathBuf> {
            Ok(PathBuf::from("/work"))
        }

        fn is_file(&self, _: &Path) -> bool {
            true
        }
    }

    /// Replaces one text in the Rust. `None`: formatting is disabled.
    struct Replacing(Option<(&'static str, &'static str)>);

    impl RustFormatter for Replacing {
        fn style(&self, dir: &Path) -> Result<Option<LineStyle>> {
            assert!(dir.starts_with("/work"), "{}", dir.display());
            Ok(self.0.map(|_| LineStyle {
                max_width: 100,
                tab_spaces: 4,
                indent: "    ".to_string(),
                newline: Newline::Auto,
            }))
        }

        fn format(
            &self,
            rust: &str,
            _: &Path,
        ) -> Result<std::result::Result<String, NotFormatted>> {
            let (from, to) = self.0.unwrap_or_default();
            if rust.contains("wrong") {
                return Ok(Err(NotFormatted {
                    line: Some(2),
                    message: "it is wrong".to_string(),
                }));
            }
            Ok(Ok(rust.replace(from, to)))
        }
    }

    const PLAIN: &str = "fn f() { g(1) }\n";
    const CLAUSE: &str = "fn f() with {} { g(1) }\n";
    const WRONG: &str = "fn f() {}\nfn wrong(;) {}\n";

    type Written = Vec<(PathBuf, String)>;

    /// The changed files or the error, and the files that were written.
    fn run(
        sources: &[(&'static str, &'static str)],
        replacing: Option<(&'static str, &'static str)>,
        writes: bool,
    ) -> (Result<Vec<String>, String>, Written) {
        let store = Memory {
            sources: sources.to_vec(),
            written: RefCell::default(),
        };
        let entries: Vec<PathBuf> = sources.iter().map(|(name, _)| name.into()).collect();
        let report = format_sources(&store, &Replacing(replacing), &entries, writes);
        let changed = report
            .map(|report| report.changed)
            .map_err(|error| error.to_string());
        (changed, store.written.into_inner())
    }

    #[test]
    fn a_changed_file_is_written_unless_it_is_only_checked() {
        let sources = [("a.rsfx", PLAIN), ("b.rsfx", "fn g(n: u8) {}\n")];
        let changed = Ok(vec!["a.rsfx".to_string()]);
        let text = "fn f() { g(2) }\n".to_string();
        let written = vec![(PathBuf::from("a.rsfx"), text)];
        let replacing = Some(("g(1)", "g(2)"));
        assert_eq!(run(&sources, replacing, true), (changed.clone(), written));
        assert_eq!(run(&sources, replacing, false), (changed, Vec::new()));
        assert_eq!(run(&sources, None, true), (Ok(Vec::new()), Vec::new()));
    }

    #[test]
    fn an_error_in_one_file_leaves_every_file_unchanged() {
        let sources = [("a.rsfx", PLAIN), ("sub/b.rsfx", WRONG)];
        let error = "sub/b.rsfx: line 2: it is wrong".to_string();
        assert_eq!(
            run(&sources, Some(("g(1)", "g(2)")), true),
            (Err(error), Vec::new())
        );
    }

    /// The formatter must not lose, repeat or change what stands in for the syntax of rsfx.
    #[test]
    fn a_file_is_not_written_if_its_syntax_cannot_be_restored() {
        for (from, to) in [("zz1;", ""), ("zz1;", "zz1; zz1;"), ("zz1;", "(zz1);")] {
            let (changed, written) = run(&[("a.rsfx", CLAUSE)], Some((from, to)), true);
            let error = changed.unwrap_err();
            assert!(error.starts_with("a.rsfx: line 1: "), "{error}");
            assert!(written.is_empty(), "{to}");
        }
    }

    /// Every stand-in comes back once, but on the module of another one.
    #[test]
    fn a_file_is_not_written_if_its_attributes_change_places() {
        let source = "#[allow_effects(A)]\nmod a {}\n#[allow_effects(B)]\nmod b {}\n";
        let rust = "#[ zz0 ]\nmod a {}\n#[ zz1 ]\nmod b {}\n";
        let swapped = "#[ zz1 ]\nmod a {}\n#[ zz0 ]\nmod b {}\n";
        let sources = [("a.rsfx", source)];
        assert_eq!(
            run(&sources, Some((rust, rust)), true),
            (Ok(Vec::new()), Vec::new())
        );
        let error = "a.rsfx: line 1: formatting would change this syntax of rsfx: \
            `#[allow_effects] a { A }`";
        assert_eq!(
            run(&sources, Some((rust, swapped)), true),
            (Err(error.to_string()), Vec::new())
        );
    }

    #[test]
    fn a_file_that_is_named_twice_is_formatted_once() {
        let sources = [("a.rsfx", PLAIN), ("a.rsfx", PLAIN)];
        let (changed, written) = run(&sources, Some(("g(1)", "g(2)")), true);
        assert_eq!(changed, Ok(vec!["a.rsfx".to_string()]));
        assert_eq!(written.len(), 1);
    }
}
