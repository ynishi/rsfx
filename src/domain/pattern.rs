//! What a pattern says by its syntax alone, with no types.

use syn::Pat;

/// Whether every value matches `pat`, as far as it shows: a struct pattern that cannot fail
/// (`S { .. }`) does not show it.
pub fn takes_any(pat: &Pat) -> bool {
    match pat {
        // A name with a capital is a unit variant or a constant.
        Pat::Ident(ident) => {
            !ident.ident.to_string().starts_with(char::is_uppercase)
                && ident.subpat.as_ref().is_none_or(|(_, sub)| takes_any(sub))
        }
        Pat::Wild(_) | Pat::Rest(_) => true,
        Pat::Paren(inner) => takes_any(&inner.pat),
        Pat::Type(inner) => takes_any(&inner.pat),
        Pat::Reference(inner) => takes_any(&inner.pat),
        Pat::Tuple(tuple) => tuple.elems.iter().all(takes_any),
        Pat::Or(cases) => cases.cases.iter().any(takes_any),
        _ => false,
    }
}

/// Whether a name in a pattern stands alone, and so may name a value there is (`None`).
pub fn is_plain(name: &syn::PatIdent) -> bool {
    name.by_ref.is_none() && name.mutability.is_none() && name.subpat.is_none()
}

/// Whether a part of a pattern is `..`, also as `name @ ..`.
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

/// The field that the part at `idx` of `parts` ones in a row stands for, of a value that has
/// `fields`: what is behind the `..` at `rest` is counted from the end.
pub fn field_at(idx: usize, rest: Option<usize>, parts: usize, fields: usize) -> usize {
    match rest {
        Some(rest) if idx > rest => (fields + idx).saturating_sub(parts),
        _ => idx,
    }
}
