use crate::app::{CheckReport, TestReport, VerifyReport};

pub fn render_check_report(report: &CheckReport, json: bool) -> String {
    if json {
        return serde_json::to_string_pretty(report).unwrap_or_else(|_| "{}".to_string());
    }
    let mut lines: Vec<String> = report.diagnostics.iter().map(|d| d.to_string()).collect();
    lines.extend(report.coverage.lines());
    if report.ok {
        lines.push("OK".to_string());
        return lines.join("\n");
    }
    if !report.rustc_stderr.trim().is_empty() {
        lines.push(report.rustc_stderr.trim_end().to_string());
    }
    lines.join("\n")
}

pub fn render_verify_report(report: &VerifyReport, json: bool) -> String {
    if json {
        return serde_json::to_string_pretty(report).unwrap_or_else(|_| "{}".to_string());
    }
    let diagnostics = report.diagnostics.iter().map(|one| one.to_string());
    let mut lines: Vec<String> = diagnostics
        .chain(report.uncovered.iter().map(|one| one.to_string()))
        .collect();
    let left_out = report.uncovered.len();
    if report.proved {
        let functions = &report.verified_functions;
        // With unchecked configurations, the program is not verified as a whole.
        let how = match &report.coverage.part {
            None => "VERIFIED".to_string(),
            Some(part) => format!(
                "PROVED in {}, and not verified",
                report.coverage.how_many(part)
            ),
        };
        let mut summary = format!(
            "{how} ({} function(s): {})",
            functions.len(),
            functions.join(", ")
        );
        if left_out > 0 {
            summary.push_str(&format!(", {left_out} NOT COVERED"));
        }
        let errors = report.diagnostics.iter().filter(|d| d.is_error()).count();
        if errors > 0 {
            summary.push_str(&format!(", {errors} error(s) of rsfx"));
        }
        if !report.external_body.is_empty() {
            lines.push(format!(
                "NO CONTRACT, so nothing is assumed about: {}",
                report.external_body.join(", ")
            ));
        }
        lines.push(summary);
        return lines.join("\n");
    }
    if report.verified_functions.is_empty() {
        lines.push(
            if left_out == 0 {
                "NO CONTRACTS"
            } else {
                "NOTHING VERIFIED"
            }
            .to_string(),
        );
    }
    for text in [&report.verus_stdout, &report.verus_stderr] {
        if !text.trim().is_empty() {
            lines.push(text.trim_end().to_string());
        }
    }
    lines.join("\n")
}

pub fn render_test_report(report: &TestReport, json: bool) -> String {
    if json {
        return serde_json::to_string_pretty(report).unwrap_or_else(|_| "{}".to_string());
    }
    let mut lines = Vec::new();
    for d in &report.diagnostics {
        lines.push(d.to_string());
    }
    if !report.stdout.trim().is_empty() {
        lines.push(report.stdout.trim_end().to_string());
    }
    if !report.stderr.trim().is_empty() {
        lines.push(report.stderr.trim_end().to_string());
    }
    lines.join("\n")
}
