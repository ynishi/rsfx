use crate::app::mutate::{Entry, MutantReport, MutateReport};
use crate::app::{CheckReport, TestReport, VerifyReport};
use crate::domain::mutants::{Origin, Outcome};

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

/// The line of the [`Entry`] of a mutant.
pub fn render_mutant(report: &MutantReport) -> Option<String> {
    let name = report.outcome.name();
    let mut place = format!("{}:{}", report.file, report.line);
    if !report.function.is_empty() {
        place.push_str(&format!(" {}", report.function));
    }
    let mut end = match report.entry {
        Entry::None => return None,
        Entry::UncalledFunction { mutants } => {
            let noun = if mutants == 1 { "mutant" } else { "mutants" };
            return Some(format!(
                "{name} {place}: no test calls it ({mutants} {noun})"
            ));
        }
        Entry::Mutant { not_run: 0 } => String::new(),
        Entry::Mutant { not_run } => format!(" ({not_run} more on this line)"),
    };
    if let Outcome::CompileError {
        diagnostics,
        stderr,
    } = &report.outcome
    {
        let error = diagnostics.iter().find(|one| one.is_error());
        let error = error.map(|error| error.to_string());
        let error = error.or_else(|| stderr.lines().next().map(str::to_string));
        if let Some(error) = error {
            end.push_str(&format!(": {error}"));
        }
    }
    let original = on_one_line(&report.original);
    let change = match &report.origin {
        Origin::UserDefined { name, .. } => format!("`{original}` -> {name}"),
        Origin::BuiltIn if report.replacement.is_empty() => format!("`{original}` deleted"),
        Origin::BuiltIn => format!("`{original}` -> `{}`", on_one_line(&report.replacement)),
    };
    Some(format!("{name} {place}: {change}{end}"))
}

/// Source code on one line; the end of a long one is cut off.
fn on_one_line(code: &str) -> String {
    const MOST: usize = 80;
    let line = code.split_whitespace().collect::<Vec<_>>().join(" ");
    match line.char_indices().nth(MOST) {
        Some((end, _)) => format!("{}..", &line[..end]),
        None => line,
    }
}

/// The end of the output, after the lines of [`render_mutant`], or all of it as JSON.
pub fn render_mutate_report(report: &MutateReport, json: bool) -> String {
    if json {
        return serde_json::to_string_pretty(report).unwrap_or_else(|_| "{}".to_string());
    }
    if let Some(baseline) = &report.baseline {
        return render_test_report(baseline, false);
    }
    if report.mutants.is_empty() {
        return "NO MUTANTS".to_string();
    }
    let counts = Outcome::NAMES.iter().filter_map(|name| {
        let outcomes = report.mutants.iter().map(|mutant| mutant.outcome.name());
        let count = outcomes.filter(|outcome| outcome == name).count();
        (count > 0).then(|| format!("{count} {name}"))
    });
    format!(
        "{} MUTANT(S): {}",
        report.mutants.len(),
        counts.collect::<Vec<_>>().join(", ")
    )
}
