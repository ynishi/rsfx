//! The JSON forms of a diagnostic and of a mutant in a report.

use serde::{Serialize, Serializer};

use crate::app::mutate::MutantReport;
use crate::domain::ast::Diagnostic;
use crate::domain::mutants::{Origin, Outcome};

/// A diagnostic as serialized in reports, with the JSON keys in this order.
#[derive(Serialize)]
struct DiagnosticJson<'a> {
    severity: &'static str,
    code: String,
    message: &'a str,
    file: Option<&'a str>,
    line: usize,
}

impl<'a> From<&'a Diagnostic> for DiagnosticJson<'a> {
    fn from(diagnostic: &'a Diagnostic) -> Self {
        Self {
            severity: diagnostic.severity.as_str(),
            code: diagnostic.code.to_string(),
            message: &diagnostic.message,
            file: diagnostic.file.as_deref(),
            line: diagnostic.line,
        }
    }
}

/// For `#[serde(serialize_with = "..")]` on the diagnostics of a report.
pub fn diagnostics<S: Serializer>(all: &[Diagnostic], serializer: S) -> Result<S::Ok, S::Error> {
    serializer.collect_seq(all.iter().map(DiagnosticJson::from))
}

/// A mutant as serialized in reports, with the JSON keys in this order.
#[derive(Serialize)]
struct MutantJson<'a> {
    outcome: &'static str,
    /// Of a user-defined mutant.
    name: Option<&'a str>,
    file: &'a str,
    line: usize,
    function: &'a str,
    original: &'a str,
    replacement: &'a str,
    /// Why it is `EQUIVALENT`.
    reason: Option<&'a str>,
    /// Empty unless it is `DETECTED` by tests.
    failed_tests: &'a [String],
    /// Empty unless it is a `COMPILE ERROR`, or `DETECTED` by `rsfx check`.
    diagnostics: Vec<DiagnosticJson<'a>>,
    /// Empty unless it is a `COMPILE ERROR`.
    stderr: &'a str,
}

impl<'a> From<&'a MutantReport> for MutantJson<'a> {
    fn from(report: &'a MutantReport) -> Self {
        let mut json = Self {
            outcome: report.outcome.name(),
            name: match &report.origin {
                Origin::UserDefined { name, .. } => Some(name),
                Origin::BuiltIn => None,
            },
            file: &report.file,
            line: report.line,
            function: &report.function,
            original: &report.original,
            replacement: &report.replacement,
            reason: None,
            failed_tests: &[],
            diagnostics: Vec::new(),
            stderr: "",
        };
        match &report.outcome {
            Outcome::Detected {
                failed_tests,
                diagnostics,
            } => {
                json.failed_tests = failed_tests;
                json.diagnostics = diagnostics.iter().map(DiagnosticJson::from).collect();
            }
            Outcome::Equivalent { reason } => json.reason = Some(reason),
            Outcome::CompileError {
                diagnostics,
                stderr,
            } => {
                json.diagnostics = diagnostics.iter().map(DiagnosticJson::from).collect();
                json.stderr = stderr;
            }
            Outcome::Survived | Outcome::NoCoverage | Outcome::Timeout | Outcome::NotRun => {}
        }
        json
    }
}

/// For `#[serde(serialize_with = "..")]` on the mutants of a report.
pub fn mutants<S: Serializer>(all: &[MutantReport], serializer: S) -> Result<S::Ok, S::Error> {
    serializer.collect_seq(all.iter().map(MutantJson::from))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::code::RsfxCode;

    #[test]
    fn a_diagnostic_is_serialized_field_by_field_without_its_about_field() {
        #[derive(Serialize)]
        struct Report {
            #[serde(serialize_with = "diagnostics")]
            diagnostics: Vec<Diagnostic>,
        }
        let report = Report {
            diagnostics: vec![
                Diagnostic::new(RsfxCode::W0401, "says nothing", 3).in_file(Some("main.rsfx")),
                Diagnostic::other("E0308", "mismatched types", 4),
            ],
        };
        assert_eq!(
            serde_json::to_string(&report).unwrap(),
            r#"{"diagnostics":[{"severity":"warning","code":"W0401","message":"says nothing","file":"main.rsfx","line":3},{"severity":"error","code":"E0308","message":"mismatched types","file":null,"line":4}]}"#
        );
    }
}
