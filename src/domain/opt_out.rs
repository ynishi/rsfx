//! Opt-outs that give a reason (`#[<name> = "<non-empty reason>"]` on a function or method):
//! how one is written, that it is written once, and the warning for one that is not needed.
//! Whether it is needed is for the rule it opts out of to say.

use crate::domain::ast::{About, Diagnostic, FnDecl};
use crate::domain::code::RsfxCode;
use crate::domain::contract_check::{ReasonAttr, parse_reason_attr};

/// The opt-out attribute of one rule, with the codes said about it.
pub struct OptOutRule {
    /// The name of the attribute.
    pub attr: &'static str,
    /// The error for an empty reason or a malformed attribute.
    pub invalid_code: RsfxCode,
    /// The warning for a duplicate or an unnecessary attribute.
    pub unneeded_code: RsfxCode,
}

/// What the attributes of a function say about one opt-out.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OptOut {
    /// No attribute with a valid reason: the rule holds.
    Absent,
    /// The function is let off, needed or not.
    Exempt,
}

/// Checks every attribute of `func` that is `rule`'s opt-out. `unneeded` says why the function
/// needs none (`None`: it is needed), and is warned about at the first valid one.
pub fn check(
    func: &FnDecl,
    file: Option<&str>,
    rule: &OptOutRule,
    unneeded: Option<&str>,
    diagnostics: &mut Vec<Diagnostic>,
) -> OptOut {
    let OptOutRule {
        attr: name,
        invalid_code,
        unneeded_code,
    } = *rule;
    let mut found = OptOut::Absent;
    for attr in &func.attrs {
        let line = attr.span.line;
        let said = match parse_reason_attr(attr, name) {
            None => continue,
            Some(ReasonAttr::EmptyReason) => Diagnostic::new(
                invalid_code,
                format!(
                    "`#[{name}]` on function `{}` requires a non-empty reason string, e.g. `#[{name} = \"reason\"]`",
                    func.name
                ),
                line,
            ),
            Some(ReasonAttr::Malformed) => Diagnostic::new(
                invalid_code,
                format!(
                    "malformed `#[{name}]` on function `{}`; write `#[{name} = \"<reason>\"]`",
                    func.name
                ),
                line,
            ),
            Some(ReasonAttr::Valid(_)) => match found {
                OptOut::Exempt => Diagnostic::new(
                    unneeded_code,
                    format!("duplicate `#[{name}]` on function `{}`", func.name),
                    line,
                ),
                OptOut::Absent => {
                    found = OptOut::Exempt;
                    let Some(why) = unneeded else {
                        continue;
                    };
                    Diagnostic::new(
                        unneeded_code,
                        format!("unnecessary `#[{name}]` on function `{}`: {why}", func.name),
                        line,
                    )
                    .about(About::Need)
                }
            },
        };
        diagnostics.push(said.in_file(file));
    }
    found
}
