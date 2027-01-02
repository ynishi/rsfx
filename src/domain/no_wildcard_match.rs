//! `#[no_wildcard_match]`: static rejection of a catch-all `match` arm that hides variants of an
//! enum of the program ([`E0410`](crate::domain::code::RsfxCode::E0410)), paired with
//! reason-bearing opt-out `#[allow_wildcard_match = "<non-empty reason>"]`
//! ([`E0411`](crate::domain::code::RsfxCode::E0411) /
//! [`W0404`](crate::domain::code::RsfxCode::W0404)).
//!
//! ## Scope and inheritance
//!
//! `#[no_wildcard_match]` may be placed on a `mod` (inheriting to all functions, methods, and
//! nested submodules, including external `mod sub;` files) or on an individual function / `impl`
//! method. The `match`es in the closures and blocks of a body are checked too.
//!
//! ## What is reported
//!
//! A `match` with two or more arms that matches on an enum of the program, as shown by the type of
//! the scrutinee or by a variant in one of its patterns, and has an arm without a guard whose whole
//! pattern matches any value (`_`, `other`, `x @ _`, `&_`, `(_, _)`, `A | _`). A guarded arm is
//! never reported: `rustc` does not count it towards exhaustiveness.
//!
//! An enum of the program is one that a module or a function body declares. A path is resolved to
//! its declaration in the block that it is written in ([`scopes`](crate::domain::scopes)), so an
//! enum of the same name in another module, body or crate is another one.
//!
//! A variant is searched for at the top of a pattern, through references, parentheses, or-patterns
//! and `x @`, in tuples, in `Some` / `Ok` / `Err`, and in the fields of the structs and variants
//! of the program.
//!
//! ## Macro calls
//!
//! The check reads the body with the code of its macro calls in their place
//! ([`ExpandedBody`](crate::domain::expanded_body::ExpandedBody)). It reports a `match` once for each
//! place of its catch-all arm in the source.
//!
//! ## Diagnostics
//!
//! - [`E0410`](crate::domain::code::RsfxCode::E0410): see [What is reported](#what-is-reported).
//!   Fix by writing the variants out, or by adding an explicit
//!   `#[allow_wildcard_match = "<non-empty reason>"]` when the catch-all is justified.
//! - [`E0411`](crate::domain::code::RsfxCode::E0411): an empty or whitespace reason, or malformed
//!   syntax. Fix by writing `#[allow_wildcard_match = "<non-empty reason>"]`.
//! - [`W0404`](crate::domain::code::RsfxCode::W0404): the attribute is outside any
//!   `#[no_wildcard_match]` scope, duplicated on the same function, or on a body with no
//!   `match` to report. Fix by removing the redundant attribute.
//!
//! ## Limitations
//!
//! These are not checked:
//!
//! - enums from outside the program: their variants are not known, and a `#[non_exhaustive]` one
//!   requires `_`;
//! - a catch-all in part of an arm (`(Token::Ident, _)`, `Some(_)`), and a struct pattern that
//!   cannot fail (`S { .. }`, `Wrapper(_)`);
//! - `if let`, `let else`, `matches!`, and a `match` in the arguments of a macro that is none of the
//!   program, or in the arguments or the code of a call that
//!   [stays](crate::domain::expanded_body) in the body;
//! - `#[no_wildcard_match]` on a function in Rust that rsfx passes through, such as a method in the
//!   `impl` of a trait: `rustc` rejects it (that of a module still applies);
//! - a variant that appears only inside a slice pattern (`[Token::Ident, ..]`);
//! - a `match` on a value of unknown type with no variant in its arms;
//! - the initializers of `const` and `static`, and the expressions of contracts.

use std::collections::{BTreeSet, HashSet};
use std::rc::Rc;

use syn::Pat;
use syn::spanned::Spanned;
use syn::visit::Visit;

use crate::domain::ast::{Attr, Diagnostic};
use crate::domain::callees::{Callees, Known};
use crate::domain::code::RsfxCode;
use crate::domain::expanded_body::{CodeOfFn, Location, TextKind, warn_unread};
use crate::domain::opt_out::{self, ALLOW_WILDCARD_MATCH, OptOut};
use crate::domain::pattern::{is_irrefutable, is_plain};
use crate::domain::rule_scope::RuleScope;
use crate::domain::scopes::{Namespace, Scopes};
use crate::domain::symbols::{
    Declaration, Home, Placed, Shape, Symbols, Ty, names_of, names_of_expr,
};
use crate::domain::types::{self, Asking, BodyTypes, Returns};
use crate::domain::word::Word;

/// A `match` that hides variants behind a catch-all arm.
struct Hit {
    /// That of the catch-all arm.
    location: Location,
    /// The hidden variants, formatted for the diagnostic.
    hidden: String,
}

/// Enforce `#[no_wildcard_match]` ([`E0410`](crate::domain::code::RsfxCode::E0410)) and validate
/// `#[allow_wildcard_match]` ([`E0411`](crate::domain::code::RsfxCode::E0411),
/// [`W0404`](crate::domain::code::RsfxCode::W0404)) across the program of `callees`.
pub(crate) fn check_no_wildcard_match(callees: &Callees<'_>, diagnostics: &mut Vec<Diagnostic>) {
    let (program, symbols) = (callees.program(), callees.symbols());
    let scope = RuleScope::of(
        program,
        |module| module.no_wildcard_match,
        Attr::is_no_wildcard_match,
    );
    if scope.is_empty() && !opt_out::may_occur(program, &ALLOW_WILDCARD_MATCH) {
        return;
    }
    let (code, _) = symbols.code_of(program);
    for placed in code.iter().filter(|placed| !placed.nameless) {
        if placed.is_contract {
            continue;
        }
        check_fn(placed, scope.covers(placed), callees, diagnostics);
    }
    let unneeded = "not subject to `#[no_wildcard_match]`";
    opt_out::check_declarations(
        program,
        symbols,
        &ALLOW_WILDCARD_MATCH,
        unneeded,
        diagnostics,
    );
}

fn check_fn(
    placed: &Placed<'_>,
    in_scope: bool,
    callees: &Callees<'_>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let symbols = callees.symbols();
    let func = &*placed.func;
    let file = symbols.file_of(&placed.module);

    // `None` out of scope, where the body is not read.
    let hits = in_scope.then(|| scan_matches(placed, callees));
    let unneeded = match &hits {
        None => Some("not in a `#[no_wildcard_match]` scope"),
        Some(hits) if hits.is_empty() => {
            Some("body contains no match that hides variants behind a catch-all arm")
        }
        Some(_) => None,
    };
    let (name, attrs) = (&func.name, &func.attrs);
    let rule = &ALLOW_WILDCARD_MATCH;
    let opt_out = opt_out::check(name.written(), attrs, file, rule, unneeded, diagnostics);
    if opt_out == OptOut::Exempt {
        return;
    }

    let Some(hits) = hits else {
        return;
    };
    warn_unread(placed, symbols, diagnostics);
    for hit in hits {
        let message = format!(
            "function `{}` is in a `#[no_wildcard_match]` scope and hides {} behind a catch-all arm",
            func.name.written(),
            hit.hidden
        );
        let Location {
            line, macro_name, ..
        } = hit.location;
        let mut diagnostic = Diagnostic::new(RsfxCode::E0410, message, line).in_file(file);
        diagnostic.name_macro(macro_name.as_deref());
        diagnostics.push(diagnostic);
    }
}

/// The `match`es of a function or method body that hide variants behind a catch-all arm.
fn scan_matches(placed: &Placed<'_>, callees: &Callees<'_>) -> Vec<Hit> {
    let symbols = callees.symbols();
    // A body that cannot be parsed is reported elsewhere.
    let Some(code) = symbols.expanded_body(placed) else {
        return Vec::new();
    };
    let returns = Returns::Callees(Asking::new(callees, Known::All));
    let mut scanner = MatchScanner {
        code: CodeOfFn::new(placed, Rc::clone(&code), TextKind::Body),
        symbols,
        owner: placed.owner_type(),
        scopes: Scopes::new(symbols, &placed.module, code.text()),
        reading: types::infer_expanded(&code, placed, symbols, returns),
        hits: Vec::new(),
    };
    scanner.visit_block(&code.body.block);
    scanner.hits
}

/// A variant of an enum of the program.
struct Variant {
    of: Home,
    name: Word,
}

struct MatchScanner<'a> {
    code: CodeOfFn,
    symbols: &'a Symbols,
    /// The type that `Self` refers to.
    owner: Option<Ty>,
    /// The blocks and the `mod`s of the body around the current place.
    scopes: Scopes<'a>,
    reading: BodyTypes,
    hits: Vec<Hit>,
}

impl MatchScanner<'_> {
    /// The variants of an enum of the program, in declaration order.
    fn variants_of(&self, home: &Home) -> Option<Vec<&Word>> {
        match self.scopes.declaration(home)? {
            Declaration::Enum(variants) => Some(variants.iter().map(|(name, _)| name).collect()),
            Declaration::Struct(_) | Declaration::Other => None,
        }
    }

    /// The enum of the program that is the type of the scrutinee: none, or several if only the name
    /// of the type is known, and several enums have it.
    fn scrutinee_enums(&self, expr_match: &syn::ExprMatch) -> Vec<Home> {
        let Some(ty) = self.reading.expr(&expr_match.expr) else {
            return Vec::new();
        };
        match &ty.home {
            home @ (Home::Own { .. } | Home::Body { .. }) => {
                let is_enum = self.variants_of(home).is_some();
                is_enum.then(|| home.clone()).into_iter().collect()
            }
            Home::Outside => Vec::new(),
            Home::Unknown | Home::Written(_) | Home::Bound(_) => {
                let named = self.symbols.enums_of(ty);
                if named.is_empty() {
                    return named;
                }
                // The patterns that match the whole value show its type better than a name does.
                let mut whole = Vec::new();
                for arm in &expr_match.arms {
                    alternatives(&arm.pat, &mut whole);
                }
                if let Some(variant) = whole.iter().find_map(|pat| self.variant_of(pat, &[])) {
                    return vec![variant.of];
                }
                if whole.iter().any(|pat| self.is_of_another_crate(pat)) {
                    return Vec::new();
                }
                named
            }
        }
    }

    /// Whether the path of `pat` leads into another crate.
    fn is_of_another_crate(&self, pat: &Pat) -> bool {
        let Some((names, _)) = path_of(pat) else {
            return false;
        };
        let written = Ty::placed("", Vec::new(), Home::Written(names));
        self.scopes.resolve_type(written, self.owner.as_ref()).home == Home::Outside
    }

    /// The variant that `pat` names at its top level. `scrutinee` are the enums that the type of the
    /// value may be.
    fn variant_of(&self, pat: &Pat, scrutinee: &[Home]) -> Option<Variant> {
        let (names, namespace) = path_of(pat)?;
        match self.scopes.shape(&names, namespace, self.owner.as_ref()) {
            Shape::Variant { of, name } => Some(Variant { of, name }),
            Shape::Struct(_) | Shape::Other => None,
            // A bare name may be a variant that an unresolved `use` imports.
            Shape::Unknown => {
                let [name] = names.as_slice() else {
                    return None;
                };
                let has_it = |of: &&Home| {
                    let variants = self.variants_of(of).unwrap_or_default();
                    variants.contains(&name)
                };
                scrutinee.iter().find(has_it).map(|of| Variant {
                    of: of.clone(),
                    name: name.clone(),
                })
            }
        }
    }

    /// Whether the check descends into the fields of `path`: a variant or a struct of the program,
    /// or `Some` / `Ok` / `Err`.
    fn descends_into(&self, path: &syn::Path, namespace: Namespace) -> bool {
        let names = names_of(path);
        if matches!(names.last().map(Word::key), Some("Some" | "Ok" | "Err")) {
            return true;
        }
        let shape = self.scopes.shape(&names, namespace, self.owner.as_ref());
        matches!(shape, Shape::Struct(_) | Shape::Variant { .. })
    }

    /// Collects the enums of the program whose variants `pat` names, wherever a variant is searched
    /// for.
    fn enums_in(&self, pat: &Pat, scrutinee: &[Home], out: &mut HashSet<Home>) {
        if let Some(variant) = self.variant_of(pat, scrutinee) {
            out.insert(variant.of);
        }
        let inner: Vec<&Pat> = match pat {
            Pat::Ident(ident) => ident.subpat.iter().map(|(_, sub)| &**sub).collect(),
            Pat::Reference(inner) => vec![&inner.pat],
            Pat::Paren(inner) => vec![&inner.pat],
            Pat::Or(cases) => cases.cases.iter().collect(),
            Pat::Tuple(tuple) => tuple.elems.iter().collect(),
            Pat::TupleStruct(parts) if self.descends_into(&parts.path, Namespace::Value) => {
                parts.elems.iter().collect()
            }
            Pat::Struct(parts) if self.descends_into(&parts.path, Namespace::Type) => {
                parts.fields.iter().map(|field| &*field.pat).collect()
            }
            _ => Vec::new(),
        };
        for pat in inner {
            self.enums_in(pat, scrutinee, out);
        }
    }

    /// The enums of the program that a `match` matches on (none: it is not checked).
    fn matched_enums(&self, expr_match: &syn::ExprMatch, scrutinee: &[Home]) -> HashSet<Home> {
        let mut enums: HashSet<Home> = scrutinee.iter().cloned().collect();
        for arm in &expr_match.arms {
            self.enums_in(&arm.pat, scrutinee, &mut enums);
        }
        enums
    }

    /// What the catch-all arm of `expr_match` hides, among the matched `enums`. The missing
    /// variants are listed when the top-level patterns match one enum; otherwise, as for a tuple of
    /// enums, only the enums are named.
    fn hidden(
        &self,
        expr_match: &syn::ExprMatch,
        scrutinee: &[Home],
        enums: &HashSet<Home>,
    ) -> String {
        let mut arm_alternatives = Vec::new();
        for arm in &expr_match.arms {
            let mut of_arm = Vec::new();
            alternatives(&arm.pat, &mut of_arm);
            arm_alternatives.extend(
                of_arm
                    .into_iter()
                    .map(|alternative| (arm.guard.is_none(), alternative)),
            );
        }
        let matched = match scrutinee {
            [] => arm_alternatives
                .iter()
                .find_map(|(_, alternative)| self.variant_of(alternative, scrutinee))
                .map(|variant| variant.of),
            [of] => Some(of.clone()),
            _ => None,
        };
        let Some(of) = matched else {
            let names: BTreeSet<String> = enums
                .iter()
                .map(|of| format!("`{}`", name_of(of)))
                .collect();
            let names: Vec<String> = names.into_iter().collect();
            return format!("variants of {}", names.join(", "));
        };
        let covered: BTreeSet<Word> = arm_alternatives
            .iter()
            .filter(|(unguarded, alternative)| *unguarded && is_irrefutable_payload(alternative))
            .filter_map(|(_, alternative)| self.variant_of(alternative, scrutinee))
            .filter(|variant| variant.of == of)
            .map(|variant| variant.name)
            .collect();
        let name = name_of(&of);
        let missing: Vec<String> = self
            .variants_of(&of)
            .unwrap_or_default()
            .into_iter()
            .filter(|variant| !covered.contains(*variant))
            .map(|variant| format!("`{name}::{}`", variant.written()))
            .collect();
        if missing.is_empty() {
            format!("any variant added to `{name}` later")
        } else {
            missing.join(", ")
        }
    }

    /// Whether `pat` matches any value. Syntactically, a lowercase variant written without its enum
    /// looks like a binding that does.
    fn is_catch_all(&self, pat: &Pat, scrutinee: &[Home]) -> bool {
        let mut all = Vec::new();
        alternatives(pat, &mut all);
        all.into_iter().any(|alternative| {
            let mut enums = HashSet::new();
            self.enums_in(alternative, scrutinee, &mut enums);
            is_irrefutable(alternative) && enums.is_empty()
        })
    }

    fn check_match(&mut self, expr_match: &syn::ExprMatch) {
        // A `match` whose only arm is a catch-all distinguishes no cases.
        if expr_match.arms.len() < 2 {
            return;
        }
        let scrutinee = self.scrutinee_enums(expr_match);
        let Some(catch_all) = expr_match
            .arms
            .iter()
            .find(|arm| arm.guard.is_none() && self.is_catch_all(&arm.pat, &scrutinee))
        else {
            return;
        };
        let enums = self.matched_enums(expr_match, &scrutinee);
        if enums.is_empty() {
            return;
        }
        let at = catch_all.pat.span().byte_range().start;
        let location = self.code.location(at);
        let is_same = |hit: &Hit| hit.location.place == location.place;
        if !self.hits.iter().any(is_same) {
            let hidden = self.hidden(expr_match, &scrutinee, &enums);
            self.hits.push(Hit { location, hidden });
        }
    }
}

/// The name of an enum of the program, as the diagnostics show it.
fn name_of(of: &Home) -> &str {
    match of {
        Home::Own { name, .. } | Home::Body { name, .. } => name.written(),
        Home::Unknown | Home::Written(_) | Home::Bound(_) | Home::Outside => "_",
    }
}

/// The path of a pattern that may name a variant, and the namespace of its last segment.
fn path_of(pat: &Pat) -> Option<(Vec<Word>, Namespace)> {
    match pat {
        Pat::Path(path) => Some((names_of_expr(path), Namespace::Value)),
        Pat::TupleStruct(parts) => Some((names_of(&parts.path), Namespace::Value)),
        Pat::Struct(parts) => Some((names_of(&parts.path), Namespace::Type)),
        Pat::Ident(ident) if is_plain(ident) => {
            Some((vec![Word::of(&ident.ident)], Namespace::Value))
        }
        _ => None,
    }
}

impl<'ast> Visit<'ast> for MatchScanner<'_> {
    fn visit_block(&mut self, block: &'ast syn::Block) {
        self.scopes.enter_block(block, 0);
        syn::visit::visit_block(self, block);
        self.scopes.leave();
    }

    fn visit_item_mod(&mut self, item: &'ast syn::ItemMod) {
        if let Some((_, items)) = &item.content {
            self.scopes.enter_module(items, 0);
            syn::visit::visit_item_mod(self, item);
            self.scopes.leave();
        }
    }

    fn visit_item_impl(&mut self, item: &'ast syn::ItemImpl) {
        let owner = self.scopes.owner_in_impl(item, self.owner.as_ref());
        let outer = self.owner.replace(owner);
        syn::visit::visit_item_impl(self, item);
        self.owner = outer;
    }

    fn visit_item_trait(&mut self, item: &'ast syn::ItemTrait) {
        let outer = self.owner.replace(self.scopes.owner_in_trait(item));
        syn::visit::visit_item_trait(self, item);
        self.owner = outer;
    }

    fn visit_expr_match(&mut self, expr_match: &'ast syn::ExprMatch) {
        // First, so that the blocks in it are entered: one may declare the type of its value.
        self.visit_expr(&expr_match.expr);
        self.check_match(expr_match);
        for arm in &expr_match.arms {
            self.visit_arm(arm);
        }
    }
}

/// Collects the alternatives of `pat` after removing references, parentheses, or-patterns and
/// `x @`: each is matched against the whole value.
fn alternatives<'p>(pat: &'p Pat, out: &mut Vec<&'p Pat>) {
    match pat {
        Pat::Reference(inner) => alternatives(&inner.pat, out),
        Pat::Paren(inner) => alternatives(&inner.pat, out),
        Pat::Or(cases) => cases.cases.iter().for_each(|case| alternatives(case, out)),
        Pat::Ident(ident) => match &ident.subpat {
            Some((_, sub)) => alternatives(sub, out),
            None => out.push(pat),
        },
        _ => out.push(pat),
    }
}

/// Whether a pattern that names a variant matches every value of that variant.
fn is_irrefutable_payload(pat: &Pat) -> bool {
    match pat {
        Pat::TupleStruct(parts) => parts.elems.iter().all(is_irrefutable),
        Pat::Struct(parts) => parts.fields.iter().all(|field| is_irrefutable(&field.pat)),
        _ => true,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::effect_check::check_effects;
    use crate::domain::parser::parse_program;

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
        assert_eq!(diags[0].code, RsfxCode::E0410);
        assert_eq!(diags[0].line, 7);
        assert!(
            diags[0]
                .message
                .contains("hides `Token::Number`, `Token::Punct` behind"),
            "{diags:?}"
        );
    }
}
