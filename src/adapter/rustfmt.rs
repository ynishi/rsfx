//! Runs the `rustfmt` in the `PATH`.
//!
//! The text is passed on the standard input, so `rustfmt` does not follow a `mod foo;`. It then
//! searches for its configuration from the working directory upwards, so that is the directory of
//! the source.

use std::io::{ErrorKind, Write};
use std::path::Path;
use std::process::{Command, Output, Stdio};

use anyhow::{Context, Error, Result, anyhow, bail};
use serde::Deserialize;

use crate::adapter::EDITION;
use crate::app::port::{NotFormatted, RustFormatter};
use crate::domain::layout::{LineStyle, Newline};

pub struct SystemRustfmt;

/// The options of `rustfmt --print-config current` that rsfx uses.
#[derive(Deserialize)]
struct Config {
    max_width: usize,
    hard_tabs: bool,
    tab_spaces: usize,
    newline_style: String,
    disable_all_formatting: bool,
}

impl RustFormatter for SystemRustfmt {
    fn style(&self, dir: &Path) -> Result<Option<LineStyle>> {
        let mut command = Command::new("rustfmt");
        let out = command
            .args(["--print-config", "current", "."])
            .current_dir(dir)
            .output()
            .map_err(not_started)?;
        if !out.status.success() {
            bail!(
                "failed to read the configuration of `rustfmt`: {}",
                stderr_of(&out)
            );
        }
        read_style(&String::from_utf8_lossy(&out.stdout))
    }

    fn format(&self, rust: &str, dir: &Path) -> Result<std::result::Result<String, NotFormatted>> {
        let mut child = Command::new("rustfmt")
            .args(["--edition", EDITION, "--color", "never"])
            .args(["--config", "newline_style=Unix"])
            .current_dir(dir)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(not_started)?;
        // `rustfmt` reads all of it before it writes anything. It is closed at the end of the block.
        let sent = {
            let mut stdin = child
                .stdin
                .take()
                .context("`rustfmt` has no standard input")?;
            stdin.write_all(rust.as_bytes())
        };
        let out = child
            .wait_with_output()
            .context("failed to read the output of `rustfmt`")?;
        if !out.status.success() {
            return Ok(Err(read_error(&stderr_of(&out))));
        }
        sent.context("failed to pass a source to `rustfmt`")?;
        let formatted = String::from_utf8(out.stdout);
        Ok(Ok(formatted.context("`rustfmt` returned invalid UTF-8")?))
    }
}

fn not_started(error: std::io::Error) -> Error {
    match error.kind() {
        ErrorKind::NotFound => {
            anyhow!("`rustfmt` is not in the PATH: install it with `rustup component add rustfmt`")
        }
        _ => Error::new(error).context("failed to invoke rustfmt"),
    }
}

fn stderr_of(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).trim().to_string()
}

fn read_style(config: &str) -> Result<Option<LineStyle>> {
    let config: Config =
        toml::from_str(config).context("cannot parse the configuration of `rustfmt`")?;
    if config.disable_all_formatting {
        return Ok(None);
    }
    Ok(Some(LineStyle {
        max_width: config.max_width,
        tab_spaces: config.tab_spaces,
        indent: if config.hard_tabs {
            "\t".to_string()
        } else {
            " ".repeat(config.tab_spaces)
        },
        newline: match config.newline_style.as_str() {
            "Auto" => Newline::Auto,
            "Unix" => Newline::Unix,
            "Windows" => Newline::Windows,
            "Native" if cfg!(windows) => Newline::Windows,
            "Native" => Newline::Unix,
            other => bail!("unknown `newline_style` of `rustfmt`: `{other}`"),
        },
    }))
}

/// Reads the first error of `rustfmt`: `error: <message>`, and ` --> <stdin>:<line>:<column>` on a
/// line after it.
fn read_error(stderr: &str) -> NotFormatted {
    let mut lines = stderr.lines();
    let syntax_error = lines.find_map(|line| {
        let after = line.strip_prefix("error")?;
        // The line of an `error[internal]` is one of the formatted text.
        let (code, message) = after.split_once(": ")?;
        (!code.contains("internal")).then_some(message)
    });
    let Some(message) = syntax_error else {
        return NotFormatted {
            line: None,
            message: format!("`rustfmt` failed: {stderr}"),
        };
    };
    let line = lines.find_map(|line| {
        let (_, place) = line.split_once("--> <stdin>:")?;
        place.split(':').next()?.parse().ok()
    });
    NotFormatted {
        line,
        message: message.to_string(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_first_error_is_read_with_its_line() {
        let stderr = "error: expected `;`, found `x`\n --> <stdin>:3:13\n  |\n3 | fn f( { 1 }\n\n\
            error: another\n --> <stdin>:5:1\n";
        let expected = NotFormatted {
            line: Some(3),
            message: "expected `;`, found `x`".to_string(),
        };
        assert_eq!(read_error(stderr), expected);
    }

    #[test]
    fn an_error_about_the_formatted_text_has_no_line() {
        let stderr = "error[internal]: left behind trailing whitespace\n --> <stdin>:3:3:1";
        let error = read_error(stderr);
        assert_eq!(error.line, None);
        assert!(error.message.contains("trailing whitespace"));
    }

    #[test]
    fn the_style_is_read_from_the_configuration() {
        let config = |tabs: bool, newline: &str, disabled: bool| {
            format!(
                "max_width = 40\nhard_tabs = {tabs}\ntab_spaces = 2\nnewline_style = \"{newline}\"\n\
                 edition = \"2024\"\ndisable_all_formatting = {disabled}\n"
            )
        };
        let read = |config: String| {
            let style = read_style(&config).unwrap();
            style.map(|style| (style.max_width, style.indent, style.newline))
        };
        assert_eq!(
            read(config(false, "Auto", false)),
            Some((40, "  ".to_string(), Newline::Auto))
        );
        assert_eq!(
            read(config(true, "Windows", false)),
            Some((40, "\t".to_string(), Newline::Windows))
        );
        assert_eq!(read(config(false, "Auto", true)), None);
    }
}
