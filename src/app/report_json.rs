//! The form of a diagnostic in the JSON of a report.

use serde::{Serialize, Serializer};

use crate::domain::ast::Diagnostic;

/// A diagnostic as the reports write it, its fields in this order.
#[derive(Serialize)]
struct DiagnosticJson<'a> {
    severity: &'static str,
    code: String,
    message: &'a str,
    file: Option<&'a str>,
    line: usize,
}

impl<'a> From<&'a Diagnostic> for DiagnosticJson<'a> {
    fn from(said: &'a Diagnostic) -> Self {
        Self {
            severity: said.severity.as_str(),
            code: said.code.to_string(),
            message: &said.message,
            file: said.file.as_deref(),
            line: said.line,
        }
    }
}

/// For `#[serde(serialize_with = "..")]` on the diagnostics of a report.
pub fn diagnostics<S: Serializer>(said: &[Diagnostic], serializer: S) -> Result<S::Ok, S::Error> {
    serializer.collect_seq(said.iter().map(DiagnosticJson::from))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::code::RsfxCode;

    #[test]
    fn a_diagnostic_is_written_field_by_field_without_what_it_is_about() {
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
