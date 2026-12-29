//! What a pattern took apart of a variable where Rust was not told to move it, and whether a
//! later use of the variable touches that.
//!
//! ```text
//! a pattern takes a linear struct apart
//!   +-- the walk writes a move -------> rustc refuses a second use
//!   +-- it cannot write one ----------> the place is kept --> a use that touches it: `E0206`
//! ```
//!
//! The walk ([`flow`](crate::domain::flow)) keeps a [`Spent`] in the variable for each such
//! struct, on the way on which the pattern matched, and asks [`Spent::is_touched`] of each later
//! use. A new value at the place, or around it, ends what is kept of it.
//!
//! Its error:
//!
//! - `E0206`: a variable is used although a pattern took that part of it apart, also in the next
//!   round of a loop. Take it apart where it is used for the last time, give the variable a new
//!   value first, or, where the value is to be kept, only look at it (`token.id`).

use syn::punctuated::Punctuated;
use syn::{Pat, Token};

use crate::domain::flow::field_at;

/// A linear struct that a pattern took apart, and that Rust was not told to move.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Spent {
    /// Where it was in the variable: the fields and variants the pattern went through.
    pub at: Vec<String>,
    /// For each step of `at`, how many parts the tuple, tuple struct, variant or array has, so
    /// that what stands behind a `..` can be counted; `0` of a step by a name.
    pub among: Vec<usize>,
    /// The byte the pattern starts at.
    pub by: usize,
    /// The line the pattern starts on.
    pub line: usize,
}

/// How a place is used, as far as it says what of it.
pub enum Use<'a> {
    /// All that is in it.
    Whole,
    /// All but these fields: `S { a, ..place }`.
    Without(&'a [String]),
    /// What a pattern looks at.
    By(&'a Pat),
}

/// Whether a value may be of another variant than the one a path of a pattern names (`None`: not
/// known).
pub type OneOfMore<'a> = dyn Fn(&syn::Path) -> Option<bool> + 'a;

impl Spent {
    /// Whether a use of `place`, a place in the same variable, as `how` says, touches what was
    /// taken apart.
    pub fn is_touched(&self, place: &[String], how: &Use<'_>, one_of_more: &OneOfMore<'_>) -> bool {
        // Neither is inside of the other.
        if self.at.iter().zip(place).any(|(one, other)| one != other) {
            return false;
        }
        // What is left of the way from the place to what was taken.
        let from = place.len().min(self.at.len());
        match how {
            Use::Whole => true,
            Use::Without(fields) => self
                .at
                .get(place.len())
                .is_none_or(|field| !fields.contains(field)),
            Use::By(pat) => looks_at(pat, &self.at[from..], &self.among[from..], one_of_more),
        }
    }

    /// Whether a new value at `place` stands where all that was taken apart stood.
    pub fn is_replaced_by(&self, place: &[String]) -> bool {
        self.at.starts_with(place)
    }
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

/// Whether a pattern that is held against a value looks at what stands at `at` in it.
fn looks_at(pat: &Pat, at: &[String], among: &[usize], one_of_more: &OneOfMore<'_>) -> bool {
    let again = |pat: &Pat| looks_at(pat, at, among, one_of_more);
    match pat {
        Pat::Wild(_) | Pat::Rest(_) => false,
        Pat::Paren(inner) => again(&inner.pat),
        Pat::Type(inner) => again(&inner.pat),
        Pat::Reference(inner) => again(&inner.pat),
        Pat::Or(cases) => cases.cases.iter().any(again),
        Pat::Tuple(tuple) if !at.is_empty() => part_looked_at(&tuple.elems, at, among, one_of_more),
        Pat::Slice(slice) if !at.is_empty() => part_looked_at(&slice.elems, at, among, one_of_more),
        // Where there are other variants, which one it is has to be read.
        Pat::TupleStruct(parts) if !at.is_empty() => {
            one_of_more(&parts.path) != Some(false) || {
                let skip = way_steps(&parts.path, at);
                part_looked_at(&parts.elems, &at[skip..], &among[skip..], one_of_more)
            }
        }
        Pat::Struct(parts) if !at.is_empty() => {
            one_of_more(&parts.path) != Some(false) || {
                let skip = way_steps(&parts.path, at);
                at.get(skip).is_none_or(|field| {
                    let mut named = parts
                        .fields
                        .iter()
                        .filter(|part| is_member(&part.member, field));
                    named.any(|part| {
                        looks_at(&part.pat, &at[skip + 1..], &among[skip + 1..], one_of_more)
                    })
                })
            }
        }
        // What stands against the struct itself reads or takes it; a name, a literal or a
        // constant reads all that is where it stands.
        _ => true,
    }
}

/// The same for the parts of a tuple, a tuple struct, a variant or an array.
fn part_looked_at(
    parts: &Punctuated<Pat, Token![,]>,
    at: &[String],
    among: &[usize],
    one_of_more: &OneOfMore<'_>,
) -> bool {
    let step = at.first().and_then(|step| step.parse::<usize>().ok());
    let (Some(step), Some(&fields)) = (step, among.first()) else {
        return true;
    };
    let rest = parts.iter().position(is_rest);
    parts.iter().enumerate().any(|(idx, part)| {
        let from = field_at(idx, rest, parts.len(), fields);
        // `name @ ..` binds all that the others leave.
        let wide = if rest == Some(idx) {
            (fields + 1).saturating_sub(parts.len())
        } else {
            1
        };
        (from..from + wide).contains(&step) && looks_at(part, &at[1..], &among[1..], one_of_more)
    })
}

/// How many steps of `at` the path of a pattern is: one for a variant, none for a struct.
fn way_steps(path: &syn::Path, at: &[String]) -> usize {
    let way = path.segments.last();
    usize::from(way.is_some_and(|way| at.first().is_some_and(|step| way.ident == step)))
}

fn is_member(member: &syn::Member, field: &str) -> bool {
    match member {
        syn::Member::Named(name) => name == field,
        syn::Member::Unnamed(idx) => idx.index.to_string() == field,
    }
}

#[cfg(test)]
mod tests {
    use syn::Pat;
    use syn::parse::Parser;

    use super::{Spent, Use};

    /// What was taken at these steps, each with the number of parts there.
    fn taken(at: &[(&str, usize)]) -> Spent {
        Spent {
            at: at.iter().map(|(step, _)| step.to_string()).collect(),
            among: at.iter().map(|(_, among)| *among).collect(),
            by: 0,
            line: 1,
        }
    }

    fn place(steps: &[&str]) -> Vec<String> {
        steps.iter().map(ToString::to_string).collect()
    }

    /// `Some` is one of two variants; every other path is that of a struct, or of the one variant.
    fn one_of_more(path: &syn::Path) -> Option<bool> {
        Some(
            path.segments
                .last()
                .is_some_and(|last| last.ident == "Some"),
        )
    }

    #[test]
    fn a_place_touches_what_it_is_in_and_what_is_in_it() {
        let cases: [(&[&str], bool); 4] = [
            (&[], true),
            (&["0"], true),
            (&["0", "id"], true),
            (&["1"], false),
        ];
        for (at, is_touched) in cases {
            let said = taken(&[("0", 2)]).is_touched(&place(at), &Use::Whole, &one_of_more);
            assert_eq!(said, is_touched, "{at:?}");
        }
    }

    #[test]
    fn a_field_that_is_written_anew_is_not_used() {
        let fields = place(&["a"]);
        let without = Use::Without(&fields);
        assert!(!taken(&[("a", 0)]).is_touched(&[], &without, &one_of_more));
        assert!(taken(&[("b", 0)]).is_touched(&[], &without, &one_of_more));
        assert!(taken(&[]).is_touched(&[], &without, &one_of_more));
    }

    #[test]
    fn a_pattern_touches_only_what_it_looks_at() {
        let first: &[(&str, usize)] = &[("0", 2)];
        let some: &[(&str, usize)] = &[("Some", 0), ("0", 1)];
        let way: &[(&str, usize)] = &[("A", 0), ("0", 1)];
        let in_field: &[(&str, usize)] = &[("B", 0), ("t", 0)];
        let third: &[(&str, usize)] = &[("2", 3)];
        for (at, pat, is_touched) in [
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
            (way, "E::A(_)", false),
            (way, "E::A(t)", true),
            (in_field, "E::B { k, .. }", false),
            (in_field, "E::B { t: _ }", false),
            (in_field, "E::B { t }", true),
            (third, "[_, _, n]", true),
            (third, "[n, ..]", false),
            (third, "[_, tail @ ..]", true),
        ] {
            let parsed = Pat::parse_multi.parse_str(pat).unwrap();
            let said = taken(at).is_touched(&[], &Use::By(&parsed), &one_of_more);
            assert_eq!(said, is_touched, "{at:?} {pat}");
        }
    }

    #[test]
    fn a_new_value_replaces_what_is_at_its_place_and_inside_of_it() {
        let cases: [(&[&str], bool); 4] = [
            (&[], true),
            (&["0"], true),
            (&["0", "id"], false),
            (&["1"], false),
        ];
        for (at, is_replaced) in cases {
            let said = taken(&[("0", 2)]).is_replaced_by(&place(at));
            assert_eq!(said, is_replaced, "{at:?}");
        }
    }
}
