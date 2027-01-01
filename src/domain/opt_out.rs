//! Opt-outs that give a reason (`#[<name> = "<non-empty reason>"]` on a function or method):
//! their names, their syntax, the rule that each appears once, and the warning for an unnecessary
//! one. The rule that is opted out of decides whether the attribute is necessary.
//!
//! An opt-out is read on the functions and methods of a module, also in Rust that rsfx passes
//! through (the `impl` of a trait, a default method, an `extern "C" fn`), and left out of the
//! generated Rust. A function without a body never needs one. Not read, so that `rustc` rejects
//! them, are one on a function inside a body, whose code counts as that of the enclosing function,
//! and one in the code that a macro generates, which is passed to `rustc` as it is.

use syn::spanned::Spanned;

use crate::domain::ast::{About, Attr, Diagnostic, FnDecl, Item, Program, Span};
use crate::domain::code::RsfxCode;
use crate::domain::contract_check::{ReasonAttr, parse_reason_attr, passed_functions};
use crate::domain::symbols::{Symbols, macro_at, submodule};
use crate::domain::word::Word;

/// The opt-out attribute of one rule, with the diagnostic codes for it.
pub struct OptOutRule {
    /// The name of the attribute.
    pub attr: &'static str,
    /// The error for an empty reason or a malformed attribute.
    pub invalid_code: RsfxCode,
    /// The warning for a duplicate or an unnecessary attribute.
    pub unneeded_code: RsfxCode,
}

/// `#[no_contract = "..."]`, the opt-out of `#[require_contracts]`.
pub const NO_CONTRACT: OptOutRule = OptOutRule {
    attr: "no_contract",
    invalid_code: RsfxCode::E0407,
    unneeded_code: RsfxCode::W0402,
};

/// `#[allow_swallow = "..."]`, the opt-out of `#[no_swallow]`.
pub const ALLOW_SWALLOW: OptOutRule = OptOutRule {
    attr: "allow_swallow",
    invalid_code: RsfxCode::E0409,
    unneeded_code: RsfxCode::W0403,
};

/// `#[allow_wildcard_match = "..."]`, the opt-out of `#[no_wildcard_match]`.
pub const ALLOW_WILDCARD_MATCH: OptOutRule = OptOutRule {
    attr: "allow_wildcard_match",
    invalid_code: RsfxCode::E0411,
    unneeded_code: RsfxCode::W0404,
};

/// Every opt-out. What is not in this list is an unknown attribute to `rustc`.
const ALL: [&OptOutRule; 3] = [&NO_CONTRACT, &ALLOW_SWALLOW, &ALLOW_WILDCARD_MATCH];

/// Whether it is an outer attribute with the name of an opt-out, well formed or not.
pub fn is_opt_out(attr: &syn::Attribute) -> bool {
    matches!(attr.style, syn::AttrStyle::Outer)
        && ALL.iter().any(|rule| attr.path().is_ident(rule.attr))
}

/// The same for an attribute of a function that rsfx parses. One that does not parse is none, so
/// it stays in the generated Rust and `rustc` rejects it.
pub fn is_written_opt_out(attr: &Attr) -> bool {
    ALL.iter()
        .any(|rule| parse_reason_attr(attr, rule.attr).is_some())
}

/// Whether the name of an opt-out occurs in a text. If not, there is no need to parse the text.
pub fn occurs_in(text: &str) -> bool {
    ALL.iter().any(|rule| text.contains(rule.attr))
}

/// Whether the program may have an opt-out of this rule. In Rust that rsfx passes through, the
/// name alone counts: the check then finds that there is none.
pub fn may_occur(program: &Program, rule: &OptOutRule) -> bool {
    let is_written = |func: &FnDecl| {
        func.attrs
            .iter()
            .any(|attr| parse_reason_attr(attr, rule.attr).is_some())
    };
    program.items.iter().any(|item| match item {
        Item::Function(func) => is_written(func),
        Item::ImplBlock(block) => {
            block.methods.iter().any(is_written)
                || block
                    .raw_items
                    .iter()
                    .any(|member| member.text.contains(rule.attr))
        }
        Item::RawRust { text, .. } => text.contains(rule.attr),
        Item::EffectTrait(decl) => decl.raw_trait.contains(rule.attr),
        Item::ModInline { program, .. } => may_occur(program, rule),
        _ => false,
    })
}

/// Checks this opt-out on the functions without a body: no rule applies to them, so none needs it.
/// `unneeded` says so of the rule.
pub fn check_declarations(
    program: &Program,
    symbols: &Symbols,
    rule: &OptOutRule,
    unneeded: &str,
    diagnostics: &mut Vec<Diagnostic>,
) {
    check_module_declarations(program, "", symbols, rule, unneeded, diagnostics);
}

fn check_module_declarations(
    program: &Program,
    module: &str,
    symbols: &Symbols,
    rule: &OptOutRule,
    unneeded: &str,
    diagnostics: &mut Vec<Diagnostic>,
) {
    for item in &program.items {
        let (text, first_line, members_from) = match item {
            Item::RawRust {
                text,
                span,
                expanded_from: None,
                members_from,
                ..
            } => (text, span.line, members_from),
            Item::EffectTrait(decl) => (&decl.raw_trait, decl.span.line, &decl.members_from),
            Item::ModInline { name, program, .. } => {
                let path = submodule(module, name.key());
                check_module_declarations(program, &path, symbols, rule, unneeded, diagnostics);
                continue;
            }
            _ => continue,
        };
        if !text.contains(rule.attr) {
            continue;
        }
        // `Symbols::code_of` reports text that does not parse.
        let Ok(read) = syn::parse_str::<syn::File>(text) else {
            continue;
        };
        for func in passed_functions(&read.items) {
            if func.has_body || macro_at(members_from, func.name.span()).is_some() {
                continue;
            }
            let opt_outs = func.attrs.iter().filter(|attr| is_opt_out(attr));
            let attrs: Vec<Attr> = opt_outs
                .map(|attr| Attr {
                    text: text[attr.span().byte_range()].to_string(),
                    span: Span::new(first_line + attr.span().start().line - 1),
                    is_inner: false,
                })
                .collect();
            let (name, file) = (
                Word::of(&func.name).written().to_string(),
                symbols.file_of(module),
            );
            check(&name, &attrs, file, rule, Some(unneeded), diagnostics);
        }
    }
}

/// Whether the attributes of a function opt out of one rule.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OptOut {
    /// No attribute with a valid reason: the rule applies.
    Absent,
    /// The function is exempt, whether or not the attribute is necessary.
    Exempt,
}

/// Checks every one of the attributes `attrs` of the function `func` that is `rule`'s opt-out.
/// `unneeded` is the reason why the function needs none (`None`: it needs one). If it is given, a
/// warning is reported at the first valid attribute.
pub fn check(
    func: &str,
    attrs: &[Attr],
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
    for attr in attrs {
        let line = attr.span.line;
        let diagnostic = match parse_reason_attr(attr, name) {
            None => continue,
            Some(ReasonAttr::EmptyReason) => Diagnostic::new(
                invalid_code,
                format!(
                    "`#[{name}]` on function `{func}` requires a non-empty reason string, e.g. `#[{name} = \"reason\"]`"
                ),
                line,
            ),
            Some(ReasonAttr::Malformed) => Diagnostic::new(
                invalid_code,
                format!(
                    "malformed `#[{name}]` on function `{func}`; write `#[{name} = \"<reason>\"]`"
                ),
                line,
            ),
            Some(ReasonAttr::Valid(_)) => match found {
                OptOut::Exempt => Diagnostic::new(
                    unneeded_code,
                    format!("duplicate `#[{name}]` on function `{func}`"),
                    line,
                ),
                OptOut::Absent => {
                    found = OptOut::Exempt;
                    let Some(why) = unneeded else {
                        continue;
                    };
                    Diagnostic::new(
                        unneeded_code,
                        format!("unnecessary `#[{name}]` on function `{func}`: {why}"),
                        line,
                    )
                    .about(About::Unused)
                }
            },
        };
        diagnostics.push(diagnostic.in_file(file));
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_written_opt_out_is_an_outer_attribute_of_the_list_that_parses() {
        let mk = |text: &str, is_inner: bool| Attr {
            text: text.to_string(),
            span: Span::new(1),
            is_inner,
        };
        for rule in ALL {
            let name = rule.attr;
            for text in [
                format!(r#"#[{name} = "a reason"]"#),
                format!(r#"#[{name} = ""]"#),
                format!("#[{name}]"),
                format!("#[{name} = 42]"),
            ] {
                assert!(is_written_opt_out(&mk(&text, false)), "{text}");
            }
            let broken = format!("#[{name} = ]");
            assert!(!is_written_opt_out(&mk(&broken, false)), "{broken}");
            let inner = format!(r#"#![{name} = "inner"]"#);
            assert!(!is_written_opt_out(&mk(&inner, true)), "{inner}");
        }
        assert!(!is_written_opt_out(&mk("#[must_use]", false)));
    }
}
