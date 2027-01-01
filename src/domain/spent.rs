//! The linear structs that a pattern destructured out of a variable where the generated Rust has
//! no move for them, and whether a later use of the variable accesses one of them.
//!
//! ```text
//! a pattern destructures a linear struct
//!   +-- the walk writes a move -------> rustc rejects a second use
//!   +-- it cannot write one ----------> the location is recorded --> a use that accesses it: `E0206`
//! ```
//!
//! The walk ([`flow`](crate::domain::flow)) records a [`Destructured`] in the variable for each such
//! struct, on the control-flow path where the pattern matched, and calls [`Destructured::is_accessed`]
//! for each later use. A new value at the location, or at an enclosing one, removes the record.
//!
//! Its error:
//!
//! - [`E0206`](crate::domain::code::RsfxCode::E0206): also reported for a use in the next
//!   iteration of a loop. Destructure the value at its last use, or assign the variable a new
//!   value first. If the value must be kept, only read its fields (`token.id`).

use syn::punctuated::Punctuated;
use syn::{Pat, Token};

use crate::domain::pattern::{field_at, is_rest};
use crate::domain::word::Word;

/// A step of a path into a value.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Step {
    /// The field, by name or index, or the variant.
    pub name: Word,
    /// The arity of the tuple, tuple struct, variant or array that the step enters, used to count
    /// the positions after a `..`; `0` for a step by name.
    pub arity: usize,
}

/// A linear struct that a pattern destructured, with no move in the generated Rust.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Destructured {
    /// Its location in the variable: the fields and variants the pattern went through.
    pub at: Vec<Step>,
    /// The number of the text with the pattern, and the byte there where it starts.
    pub pattern_at: (usize, usize),
    /// The line where the pattern starts.
    pub line: usize,
}

/// How a place is used: which parts of it the use accesses.
pub enum Use<'a> {
    /// The whole value.
    Whole,
    /// All fields except these: `S { a, ..place }`.
    Without(&'a [Word]),
    /// The parts that matching against this pattern reads or moves.
    By(&'a Pat),
    /// The parts that an already matched pattern accesses where the guard of its arm is true: it
    /// binds its names and destructures the linear structs in it. The parts that decide whether
    /// it matches were read before the guard.
    Bound(&'a Pat),
}

/// Whether a value may be of another variant than the one that the path of a pattern names
/// (`None`: unknown).
pub type OtherVariants<'a> = dyn Fn(&syn::Path) -> Option<bool> + 'a;

impl Destructured {
    /// Whether a use of `place`, a place in the same variable, in the way `how` describes,
    /// accesses the destructured struct.
    pub fn is_accessed(
        &self,
        place: &[Word],
        how: &Use<'_>,
        other_variants: &OtherVariants<'_>,
    ) -> bool {
        // Neither contains the other.
        if self
            .at
            .iter()
            .zip(place)
            .any(|(step, other)| step.name != *other)
        {
            return false;
        }
        // The remaining path from the place to the destructured struct.
        let rest = &self.at[place.len().min(self.at.len())..];
        match how {
            Use::Whole => true,
            Use::Without(fields) => rest
                .first()
                .is_none_or(|field| !fields.contains(&field.name)),
            Use::By(pat) => accesses(pat, rest, false, other_variants),
            Use::Bound(pat) => accesses(pat, rest, true, other_variants),
        }
    }

    /// Whether a new value at `place` replaces the whole destructured struct.
    pub fn is_replaced_by(&self, place: &[Word]) -> bool {
        self.at.len() >= place.len()
            && self
                .at
                .iter()
                .zip(place)
                .all(|(step, other)| step.name == *other)
    }
}

/// Whether a pattern matched against a value accesses the part at `at`. For a pattern that
/// `has_matched`, only its bindings and destructurings count: see [`Use::Bound`].
fn accesses(pat: &Pat, at: &[Step], has_matched: bool, other_variants: &OtherVariants<'_>) -> bool {
    let again = |pat: &Pat| accesses(pat, at, has_matched, other_variants);
    // If there are other variants, the discriminant has to be read.
    let reads_discriminant = |path: &syn::Path| !has_matched && other_variants(path) != Some(false);
    match pat {
        Pat::Wild(_) | Pat::Rest(_) => false,
        Pat::Paren(inner) => again(&inner.pat),
        Pat::Type(inner) => again(&inner.pat),
        Pat::Reference(inner) => again(&inner.pat),
        Pat::Or(cases) => cases.cases.iter().any(again),
        Pat::Tuple(tuple) if !at.is_empty() => {
            part_accessed(&tuple.elems, at, has_matched, other_variants)
        }
        Pat::Slice(slice) if !at.is_empty() => {
            part_accessed(&slice.elems, at, has_matched, other_variants)
        }
        Pat::TupleStruct(parts) if !at.is_empty() => {
            let inside = after_path(&parts.path, at);
            reads_discriminant(&parts.path)
                || part_accessed(&parts.elems, inside, has_matched, other_variants)
        }
        Pat::Struct(parts) if !at.is_empty() => {
            reads_discriminant(&parts.path)
                || match after_path(&parts.path, at).split_first() {
                    None => true,
                    Some((field, inside)) => parts
                        .fields
                        .iter()
                        .filter(|part| is_member(&part.member, &field.name))
                        .any(|part| accesses(&part.pat, inside, has_matched, other_variants)),
                }
        }
        Pat::Lit(_) | Pat::Range(_) | Pat::Const(_) if has_matched => false,
        // A path pattern destructures a unit struct; a variant or a constant is only read.
        Pat::Path(_) if has_matched => at.is_empty(),
        // A pattern at the struct itself reads or moves it; a name, a literal or a constant
        // reads everything at its position.
        _ => true,
    }
}

/// Like [`accesses`], for the parts of a tuple, a tuple struct, a variant or an array.
fn part_accessed(
    parts: &Punctuated<Pat, Token![,]>,
    at: &[Step],
    has_matched: bool,
    other_variants: &OtherVariants<'_>,
) -> bool {
    let Some((step, inside)) = at.split_first() else {
        return true;
    };
    let Ok(field) = step.name.key().parse::<usize>() else {
        return true;
    };
    let rest = parts.iter().position(is_rest);
    parts.iter().enumerate().any(|(idx, part)| {
        let from = field_at(idx, rest, parts.len(), step.arity);
        // `name @ ..` binds all the elements that the other patterns do not match.
        let wide = if rest == Some(idx) {
            (step.arity + 1).saturating_sub(parts.len())
        } else {
            1
        };
        (from..from + wide).contains(&field) && accesses(part, inside, has_matched, other_variants)
    })
}

/// The rest of `at` after the path of a pattern: a variant adds a step, a struct adds none.
fn after_path<'s>(path: &syn::Path, at: &'s [Step]) -> &'s [Step] {
    let is_step = |step: &Step| {
        let segment = path.segments.last();
        segment.is_some_and(|segment| Word::of(&segment.ident) == step.name)
    };
    match at.split_first() {
        Some((step, inside)) if is_step(step) => inside,
        _ => at,
    }
}

fn is_member(member: &syn::Member, field: &Word) -> bool {
    match member {
        syn::Member::Named(name) => Word::of(name) == *field,
        syn::Member::Unnamed(idx) => field == idx.index.to_string().as_str(),
    }
}

#[cfg(test)]
mod tests {
    use crate::domain::word::Word;
    use syn::Pat;
    use syn::parse::Parser;

    use super::{Destructured, Step, Use};

    /// A struct destructured at these steps, each with the arity there.
    fn taken(at: &[(&str, usize)]) -> Destructured {
        let step = |(name, arity): &(&str, usize)| Step {
            name: Word::from_source(name),
            arity: *arity,
        };
        Destructured {
            at: at.iter().map(step).collect(),
            pattern_at: (0, 0),
            line: 1,
        }
    }

    fn place(steps: &[&str]) -> Vec<Word> {
        steps.iter().map(|step| Word::from_source(step)).collect()
    }

    /// `Some` is one of two variants; every other path names a struct, or the only variant.
    fn other_variants(path: &syn::Path) -> Option<bool> {
        Some(
            path.segments
                .last()
                .is_some_and(|last| last.ident == "Some"),
        )
    }

    #[test]
    fn a_place_touches_its_enclosing_and_inner_places() {
        let cases: [(&[&str], bool); 4] = [
            (&[], true),
            (&["0"], true),
            (&["0", "id"], true),
            (&["1"], false),
        ];
        for (at, is_accessed) in cases {
            let actual = taken(&[("0", 2)]).is_accessed(&place(at), &Use::Whole, &other_variants);
            assert_eq!(actual, is_accessed, "{at:?}");
        }
    }

    #[test]
    fn a_field_that_is_overwritten_is_not_used() {
        let fields = place(&["a"]);
        let without = Use::Without(&fields);
        assert!(!taken(&[("a", 0)]).is_accessed(&[], &without, &other_variants));
        assert!(taken(&[("b", 0)]).is_accessed(&[], &without, &other_variants));
        assert!(taken(&[]).is_accessed(&[], &without, &other_variants));
    }

    #[test]
    fn a_pattern_touches_only_what_it_accesses() {
        let first: &[(&str, usize)] = &[("0", 2)];
        let some: &[(&str, usize)] = &[("Some", 0), ("0", 1)];
        let variant: &[(&str, usize)] = &[("A", 0), ("0", 1)];
        let in_field: &[(&str, usize)] = &[("B", 0), ("t", 0)];
        let third: &[(&str, usize)] = &[("2", 3)];
        for (at, pat, is_accessed) in [
            (first, "_", false),
            (first, "p", true),
            (first, "(_, n)", false),
            (first, "(n, _)", true),
            (first, "(.., n)", false),
            (first, "(n, ..)", true),
            (first, "(T { .. }, _)", true),
            (&[], "_", false),
            (&[], "T { id: _ }", true),
            (some, "Some(_)", true),
            (some, "None", true),
            (variant, "E::A(_)", false),
            (variant, "E::A(t)", true),
            (in_field, "E::B { k, .. }", false),
            (in_field, "E::B { t: _ }", false),
            (in_field, "E::B { t }", true),
            (third, "[_, _, n]", true),
            (third, "[n, ..]", false),
            (third, "[_, tail @ ..]", true),
        ] {
            let parsed = Pat::parse_multi.parse_str(pat).unwrap();
            let actual = taken(at).is_accessed(&[], &Use::By(&parsed), &other_variants);
            assert_eq!(actual, is_accessed, "{at:?} {pat}");
        }
    }

    /// The discriminant and the literals were read before the guard.
    #[test]
    fn a_pattern_that_matched_touches_only_what_it_binds_and_destructures() {
        let first: &[(&str, usize)] = &[("0", 2)];
        let some: &[(&str, usize)] = &[("Some", 0), ("0", 1)];
        for (at, pat, is_accessed) in [
            (some, "Some(_)", false),
            (some, "Some(n)", true),
            (some, "Some(ref n)", true),
            (some, "Some(T { .. })", true),
            (some, "n", true),
            (first, "(_, 3)", false),
            (first, "(T { id: 3 }, 3)", true),
            (&[], "3", false),
            (&[], "1..=3", false),
            (&[], "m::P", true),
        ] {
            let parsed = Pat::parse_multi.parse_str(pat).unwrap();
            let actual = taken(at).is_accessed(&[], &Use::Bound(&parsed), &other_variants);
            assert_eq!(actual, is_accessed, "{at:?} {pat}");
        }
    }

    #[test]
    fn a_new_value_replaces_its_place_and_the_inner_places() {
        let cases: [(&[&str], bool); 4] = [
            (&[], true),
            (&["0"], true),
            (&["0", "id"], false),
            (&["1"], false),
        ];
        for (at, is_replaced) in cases {
            let actual = taken(&[("0", 2)]).is_replaced_by(&place(at));
            assert_eq!(actual, is_replaced, "{at:?}");
        }
    }
}
