//! The JSON form of a diagnostic in a report.

use serde::{Serialize, Serializer};

use crate::domain::ast::Diagnostic;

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
