//! Syntactic properties of a pattern, determined without types.

use syn::Pat;

/// Whether every value matches `pat`, as far as the syntax shows: the syntax does not show it for
/// an irrefutable struct pattern (`S { .. }`).
pub fn is_irrefutable(pat: &Pat) -> bool {
    match pat {
        // A capitalized name is a unit variant or a constant.
        Pat::Ident(ident) => {
            !Word::of(&ident.ident).key().starts_with(char::is_uppercase)
                && ident
                    .subpat
                    .as_ref()
                    .is_none_or(|(_, sub)| is_irrefutable(sub))
        }
        Pat::Wild(_) | Pat::Rest(_) => true,
        Pat::Paren(inner) => is_irrefutable(&inner.pat),
        Pat::Type(inner) => is_irrefutable(&inner.pat),
        Pat::Reference(inner) => is_irrefutable(&inner.pat),
        Pat::Tuple(tuple) => tuple.elems.iter().all(is_irrefutable),
        Pat::Or(cases) => cases.cases.iter().any(is_irrefutable),
        _ => false,
    }
}

/// Whether a name in a pattern has no `ref`, `mut` or `@`, so it may name an existing value
/// (`None`).
pub fn is_plain(name: &syn::PatIdent) -> bool {
    name.by_ref.is_none() && name.mutability.is_none() && name.subpat.is_none()
}

/// Whether a part of a pattern is `..`, including `name @ ..`.
pub fn is_rest(pat: &Pat) -> bool {
    match pat {
        Pat::Rest(_) => true,
        Pat::Ident(name) => name
            .subpat
            .as_ref()
            .is_some_and(|(_, sub)| matches!(**sub, Pat::Rest(_))),
        _ => false,
    }
}

/// The index of the field that the part at `idx` of `parts` consecutive parts matches, in a value
/// with `fields` fields: the parts after the `..` at `rest` are counted from the end.
pub fn field_at(idx: usize, rest: Option<usize>, parts: usize, fields: usize) -> usize {
    match rest {
        Some(rest) if idx > rest => (fields + idx).saturating_sub(parts),
        _ => idx,
    }
}
use crate::domain::word::Word;
