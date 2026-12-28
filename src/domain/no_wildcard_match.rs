//! `#[no_wildcard_match]`: static rejection of a catch-all `match` arm that hides variants of an
//! enum of the program (`E0410`), paired with reason-bearing opt-out
//! `#[allow_wildcard_match = "<non-empty reason>"]` (`E0411` / `W0404`).
//!
//! ## Scope and inheritance
//!
//! `#[no_wildcard_match]` may be placed on a `mod` (inheriting to all functions, methods, and
//! nested submodules, including external `mod sub;` files) or on an individual function / `impl`
//! method. The `match`es in the closures and blocks of a body are looked at too.
//!
//! ## What is reported
//!
//! A `match` of two arms or more that tells an enum of the program apart, by the type of what is
//! matched or by a variant in one of its patterns, and has an arm without a guard whose whole
//! pattern takes any value (`_`, `other`, `x @ _`, `&_`, `(_, _)`, `A | _`). A guarded arm is
//! never reported: `rustc` does not count it towards exhaustiveness.
//!
//! A variant in a pattern is looked for at its head, behind references, parentheses, or-patterns
//! and `x @`, in tuples, in `Some` / `Ok` / `Err`, and in the fields of the structs and variants
//! of the program.
//!
//! ## Diagnostics
//!
//! - `E0410`: a function or method in a `#[no_wildcard_match]` scope hides variants behind a
//!   catch-all arm. Fix by writing the variants out, or by adding an explicit
//!   `#[allow_wildcard_match = "<non-empty reason>"]` when the catch-all is justified.
//! - `E0411`: `#[allow_wildcard_match]` has an empty/whitespace reason or malformed syntax.
//!   Fix by writing `#[allow_wildcard_match = "<non-empty reason>"]`.
//! - `W0404`: `#[allow_wildcard_match = "..."]` is unnecessary (outside any
//!   `#[no_wildcard_match]` scope, duplicated on the same function, or placed on a body with no
//!   `match` to report). Fix by removing the redundant attribute.
//!
//! ## Limitations
//!
//! These are not looked at:
//!
//! - enums from outside the program: their variants are not known, and a `#[non_exhaustive]` one
//!   requires `_`;
//! - a catch-all in part of an arm (`(Token::Ident, _)`, `Some(_)`), and a struct pattern that
//!   cannot fail (`S { .. }`, `Wrapper(_)`);
//! - `if let`, `let else`, `matches!`, and a `match` in the arguments of a macro;
//! - attributes of a function inside a raw Rust item (those of a module still reach it);
//! - a variant that stands only inside a slice pattern (`[Token::Ident, ..]`);
//! - a `match` on a value of an unread type with no variant in its arms;
//! - enums defined inside a function body;
//! - the initializers of `const` and `static`, and the expressions of contracts.
//!
//! An enum is known by its name alone: two of one name in different modules, or one of the
//! program and one from outside, are not told apart.

use std::collections::BTreeSet;

use proc_macro2::{Span as ProcSpan, TokenStream};
use syn::Pat;
use syn::spanned::Spanned;
use syn::visit::Visit;

use crate::domain::ast::{Attr, Diagnostic, Program};
use crate::domain::body::parse_body;
use crate::domain::contract_check::{ReasonAttr, parse_reason_attr};
use crate::domain::no_alloc::{ProgramReturns, uses_and_names};
use crate::domain::opt_out::{self, OptOut, OptOutRule};
use crate::domain::pattern::takes_any;
use crate::domain::rule_scope::{RuleScope, any_function};
use crate::domain::symbols::{
    Imports, Placed, Symbols, Variant, names_of, names_of_expr, params_of,
};
use crate::domain::types::{self, Place, Reading, Returns};

/// `#[allow_wildcard_match = "..."]`, the opt-out of `#[no_wildcard_match]`.
const ALLOW_WILDCARD_MATCH: OptOutRule = OptOutRule {
    attr: "allow_wildcard_match",
    invalid_code: "E0411",
    unneeded_code: "W0404",
};

/// A `match` that hides variants behind a catch-all arm.
struct Hit {
    /// The line of the catch-all arm.
    line: usize,
    /// What is hidden, as the diagnostic says it.
    hidden: String,
}

/// Parse an outer `#[allow_wildcard_match ...]` attribute.
///
/// Returns `None` for inner attributes, other attributes, or syntactically invalid attributes
/// (which remain in the lowered Rust so `rustc` rejects them).
pub fn parse_allow_wildcard_match(attr: &Attr) -> Option<ReasonAttr> {
    parse_reason_attr(attr, ALLOW_WILDCARD_MATCH.attr)
}

/// Enforce `#[no_wildcard_match]` (`E0410`) and validate `#[allow_wildcard_match]` (`E0411`,
/// `W0404`) across the program.
pub fn check_no_wildcard_match(
    program: &Program,
    symbols: &Symbols,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let scope = RuleScope::of(
        program,
        |module| module.no_wildcard_match,
        Attr::is_no_wildcard_match,
    );
    let has_opt_out = any_function(program, |func| {
        func.attrs
            .iter()
            .any(|attr| parse_allow_wildcard_match(attr).is_some())
    });
    if scope.is_empty() && !has_opt_out {
        return;
    }
    let (code, _) = symbols.code_of(program);
    let returns = ProgramReturns::new(code, symbols);
    for placed in returns.iter_placed() {
        if placed.is_contract {
            continue;
        }
        check_fn(placed, scope.covers(placed), symbols, &returns, diagnostics);
    }
}

fn check_fn(
    placed: &Placed<'_>,
    in_scope: bool,
    symbols: &Symbols,
    returns: &dyn Returns,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let func = &*placed.func;
    let file = symbols.file_of(&placed.module);

    // `None` out of scope, where the body is not read.
    let hits = in_scope.then(|| scan_matches(placed, symbols, returns));
    let unneeded = match &hits {
        None => Some("not in a `#[no_wildcard_match]` scope"),
        Some(hits) if hits.is_empty() => {
            Some("body contains no match that hides variants behind a catch-all arm")
        }
        Some(_) => None,
    };
    if opt_out::check(func, file, &ALLOW_WILDCARD_MATCH, unneeded, diagnostics) == OptOut::Exempt {
        return;
    }

    for hit in hits.into_iter().flatten() {
        diagnostics.push(
            Diagnostic::new(
                "E0410",
                format!(
                    "function `{}` is in a `#[no_wildcard_match]` scope and hides {} behind a catch-all arm",
                    func.name, hit.hidden
                ),
                hit.line,
            )
            .in_file(file),
        );
    }
}

/// The `match`es of a function or method body that hide variants behind a catch-all arm.
fn scan_matches(placed: &Placed<'_>, symbols: &Symbols, returns: &dyn Returns) -> Vec<Hit> {
    let func = &*placed.func;
    let Ok(body) = parse_body(&func.body, func.body_span.line) else {
        return Vec::new();
    };
    let mut uses = Imports::default();
    let mut names = BTreeSet::new();
    if let Ok(tokens) = func.body.parse::<TokenStream>() {
        uses_and_names(tokens, &mut uses, &mut names);
    }
    let params = params_of(func);
    let mut bounds = placed.bounds.clone();
    bounds.extend(params.bounds);
    let place = Place {
        func,
        module: &placed.module,
        owner: placed.owner.as_deref(),
        uses: &uses,
        bounds: &bounds,
    };
    let reading = types::read(place, symbols, returns);
    let mut scanner = MatchScanner {
        first_line: func.body_span.line,
        symbols,
        module: &placed.module,
        owner: placed.owner.as_deref(),
        uses: &uses,
        reading,
        hits: Vec::new(),
    };
    scanner.visit_block(&body.block);
    scanner.hits
}

struct MatchScanner<'a> {
    first_line: usize,
    symbols: &'a Symbols,
    module: &'a str,
    owner: Option<&'a str>,
    uses: &'a Imports,
    reading: Reading,
    hits: Vec<Hit>,
}

impl MatchScanner<'_> {
    fn line(&self, span: ProcSpan) -> usize {
        self.first_line + span.start().line.saturating_sub(1)
    }

    /// The enum of the program that what is matched is a value of, if its type says so.
    fn scrutinee_enum(&self, choice: &syn::ExprMatch) -> Option<&str> {
        let name = &self.reading.expr(choice.expr.span())?.name;
        self.symbols.variants_of(name).map(|_| name.as_str())
    }

    /// The variant the head of `pat` names.
    fn variant_of(&self, pat: &Pat, scrutinee: Option<&str>) -> Option<Variant> {
        let names = match pat {
            Pat::Path(path) => names_of_expr(path),
            Pat::TupleStruct(parts) => names_of(&parts.path),
            Pat::Struct(parts) => names_of(&parts.path),
            Pat::Ident(ident)
                if ident.subpat.is_none()
                    && ident.by_ref.is_none()
                    && ident.mutability.is_none() =>
            {
                let name = ident.ident.to_string();
                // A name alone is a variant of what is matched, or one that is imported.
                if let Some(of) = scrutinee.filter(|of| self.symbols.has_variant(of, &name)) {
                    return Some(Variant {
                        of: of.to_string(),
                        name,
                    });
                }
                vec![name]
            }
            _ => return None,
        };
        let found = self.symbols.expand_with(&names, self.module, self.uses);
        self.symbols.variant_among(&found, self.owner)
    }

    /// Whether the fields of what `path` names are looked into: a variant or a struct of the
    /// program, or `Some` / `Ok` / `Err`.
    fn looks_into(&self, path: &syn::Path) -> bool {
        let names = names_of(path);
        if matches!(
            names.last().map(String::as_str),
            Some("Some" | "Ok" | "Err")
        ) {
            return true;
        }
        let found = self.symbols.expand_with(&names, self.module, self.uses);
        if self.symbols.variant_among(&found, self.owner).is_some() {
            return true;
        }
        found.iter().any(|found| {
            found.path.last().is_some_and(|last| {
                let name = self.owner.filter(|_| last == "Self").unwrap_or(last);
                self.symbols.types.contains(name) && self.symbols.variants_of(name).is_none()
            })
        })
    }

    /// The enums of the program that stand anywhere a variant is looked for in `pat`.
    fn enums_in(&self, pat: &Pat, scrutinee: Option<&str>, out: &mut BTreeSet<String>) {
        if let Some(variant) = self.variant_of(pat, scrutinee) {
            out.insert(variant.of);
        }
        let inner: Vec<&Pat> = match pat {
            Pat::Ident(ident) => ident.subpat.iter().map(|(_, sub)| &**sub).collect(),
            Pat::Reference(inner) => vec![&inner.pat],
            Pat::Paren(inner) => vec![&inner.pat],
            Pat::Or(cases) => cases.cases.iter().collect(),
            Pat::Tuple(tuple) => tuple.elems.iter().collect(),
            Pat::TupleStruct(parts) if self.looks_into(&parts.path) => parts.elems.iter().collect(),
            Pat::Struct(parts) if self.looks_into(&parts.path) => {
                parts.fields.iter().map(|field| &*field.pat).collect()
            }
            _ => Vec::new(),
        };
        for pat in inner {
            self.enums_in(pat, scrutinee, out);
        }
    }

    /// The enums of the program a `match` tells apart (none: it is not looked at).
    fn enums_told_apart(&self, choice: &syn::ExprMatch) -> BTreeSet<String> {
        let scrutinee = self.scrutinee_enum(choice);
        let mut enums: BTreeSet<String> = scrutinee.map(str::to_string).into_iter().collect();
        for arm in &choice.arms {
            self.enums_in(&arm.pat, scrutinee, &mut enums);
        }
        enums
    }

    /// What the catch-all arm of `choice` hides, of the `enums` it tells apart. The variants left
    /// out are named where one enum is what the whole patterns are matched against; a
    /// combination hides what cannot be named that way.
    fn hidden(&self, choice: &syn::ExprMatch, enums: &BTreeSet<String>) -> String {
        let scrutinee = self.scrutinee_enum(choice);
        let mut arm_heads = Vec::new();
        for arm in &choice.arms {
            let mut of_arm = Vec::new();
            heads(&arm.pat, &mut of_arm);
            arm_heads.extend(of_arm.into_iter().map(|head| (arm.guard.is_none(), head)));
        }
        let whole = scrutinee.map(str::to_string).or_else(|| {
            arm_heads
                .iter()
                .find_map(|(_, head)| self.variant_of(head, scrutinee))
                .map(|variant| variant.of)
        });
        let Some(of) = whole else {
            let said: Vec<String> = enums.iter().map(|of| format!("`{of}`")).collect();
            return format!("variants of {}", said.join(", "));
        };
        let covered: BTreeSet<String> = arm_heads
            .iter()
            .filter(|(unguarded, head)| *unguarded && takes_whole_payload(head))
            .filter_map(|(_, head)| self.variant_of(head, scrutinee))
            .filter(|variant| variant.of == of)
            .map(|variant| variant.name)
            .collect();
        let missing: Vec<String> = self
            .symbols
            .variants_of(&of)
            .unwrap_or_default()
            .iter()
            .filter(|name| !covered.contains(*name))
            .map(|name| format!("`{of}::{name}`"))
            .collect();
        if missing.is_empty() {
            format!("any variant added to `{of}` later")
        } else {
            missing.join(", ")
        }
    }

    /// Whether `pat` takes any value. By its syntax alone a variant with a small letter that is
    /// written without its enum looks like a name that does.
    fn is_catch_all(&self, pat: &Pat, scrutinee: Option<&str>) -> bool {
        let mut all = Vec::new();
        heads(pat, &mut all);
        all.into_iter().any(|head| {
            let mut enums = BTreeSet::new();
            self.enums_in(head, scrutinee, &mut enums);
            takes_any(head) && enums.is_empty()
        })
    }

    fn check_match(&mut self, choice: &syn::ExprMatch) {
        // A `match` of a catch-all alone sorts nothing.
        if choice.arms.len() < 2 {
            return;
        }
        let scrutinee = self.scrutinee_enum(choice);
        let Some(catch_all) = choice
            .arms
            .iter()
            .find(|arm| arm.guard.is_none() && self.is_catch_all(&arm.pat, scrutinee))
        else {
            return;
        };
        let enums = self.enums_told_apart(choice);
        if enums.is_empty() {
            return;
        }
        let hit = Hit {
            line: self.line(catch_all.pat.span()),
            hidden: self.hidden(choice, &enums),
        };
        self.hits.push(hit);
    }
}

impl<'ast> Visit<'ast> for MatchScanner<'_> {
    fn visit_expr_match(&mut self, choice: &'ast syn::ExprMatch) {
        self.check_match(choice);
        syn::visit::visit_expr_match(self, choice);
    }
}

/// The patterns `pat` is made of once references, parentheses, or-patterns and `x @` are taken
/// off: each is matched against the whole value.
fn heads<'p>(pat: &'p Pat, out: &mut Vec<&'p Pat>) {
    match pat {
        Pat::Reference(inner) => heads(&inner.pat, out),
        Pat::Paren(inner) => heads(&inner.pat, out),
        Pat::Or(cases) => cases.cases.iter().for_each(|case| heads(case, out)),
        Pat::Ident(ident) => match &ident.subpat {
            Some((_, sub)) => heads(sub, out),
            None => out.push(pat),
        },
        _ => out.push(pat),
    }
}

/// Whether a pattern that names a variant takes every value of that variant.
fn takes_whole_payload(pat: &Pat) -> bool {
    match pat {
        Pat::TupleStruct(parts) => parts.elems.iter().all(takes_any),
        Pat::Struct(parts) => parts.fields.iter().all(|field| takes_any(&field.pat)),
        _ => true,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::ast::Span;
    use crate::domain::effect_check::check_effects;
    use crate::domain::parser::parse_program;

    #[test]
    fn parses_allow_wildcard_match_attributes() {
        let mk = |text: &str, is_inner: bool| Attr {
            text: text.to_string(),
            span: Span::new(1),
            is_inner,
        };
        assert_eq!(
            parse_allow_wildcard_match(&mk(r#"#[allow_wildcard_match = "a default"]"#, false)),
            Some(ReasonAttr::Valid("a default".to_string()))
        );
        assert_eq!(
            parse_allow_wildcard_match(&mk(r#"#[allow_wildcard_match = " "]"#, false)),
            Some(ReasonAttr::EmptyReason)
        );
        assert_eq!(
            parse_allow_wildcard_match(&mk("#[allow_wildcard_match]", false)),
            Some(ReasonAttr::Malformed)
        );
        assert_eq!(
            parse_allow_wildcard_match(&mk(r#"#![allow_wildcard_match = "inner"]"#, true)),
            None
        );
        assert_eq!(parse_allow_wildcard_match(&mk("#[must_use]", false)), None);
    }

    #[test]
    fn reports_one_hit_per_match_that_hides_variants() {
        let src = r#"
enum Token { Ident, Number, Punct }

#[no_wildcard_match]
fn f(t: Token, n: u8) -> u8 {
    let a = match n { 0 => 1, _ => 2 };
    let b = match t { Token::Ident => 1, _ => 2 };
    a + b
}
"#;
        let program = parse_program(src).unwrap();
        let diags = check_effects(&program);
        assert_eq!(diags.len(), 1, "{diags:?}");
        assert_eq!(diags[0].code, "E0410");
        assert_eq!(diags[0].line, 7);
        assert!(
            diags[0]
                .message
                .contains("hides `Token::Number`, `Token::Punct` behind"),
            "{diags:?}"
        );
    }
}
