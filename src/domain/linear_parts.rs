//! The linear values inside one value: which of them are no longer there, because they were moved
//! out or because a test shows that the place holds none.
//!
//! ```text
//! a value of a variable                    Gone: the paths without a value
//!   moved out of a field       ----------> [held.0]
//!   `is_none()`, a pattern     ----------> [held] or [held.slot]
//!   `&mut`, a method that may refill ----> the marks on that path are forgotten
//!   a new value                ----------> the marks on that path are removed
//!
//! parts_left(type, Gone): the linear values that are left. None: the variable is consumed.
//! ```
//!
//! Every mark can be forgotten: `rustc` allows no `&mut` access to a value that was moved, so only
//! a place that was merely emptied can get a new value that way.
//!
//! Where something is not known (a type, the fields of a struct, a variant), the value counts as
//! still there.

use std::collections::BTreeSet;

use syn::Pat;

use crate::domain::pattern::is_irrefutable;
use crate::domain::symbols::{Callee, FieldsOf, Home, Symbols, Ty};
use crate::domain::types::is_container;
use crate::domain::word::Word;

/// A path of fields from a variable. The empty path is the variable.
pub type Path = Vec<Word>;

/// The places in the value of a variable that hold no value.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Gone {
    paths: BTreeSet<Path>,
    /// A place that still held a linear value got a new one. Moving the parts out does not consume
    /// the value any more: only moving it as a whole does.
    overwritten: bool,
}

impl Gone {
    pub fn add(&mut self, path: Path) {
        self.paths.insert(path);
    }

    /// Whether the place, or one around it, holds no value.
    pub fn covers(&self, path: &[Word]) -> bool {
        (0..=path.len()).any(|len| self.paths.contains(&path[..len]))
    }

    pub fn is_empty(&self) -> bool {
        self.paths.is_empty()
    }

    /// The place gets a new value.
    pub fn remove_at(&mut self, path: &[Word]) {
        self.paths.retain(|gone| !gone.starts_with(path));
    }

    /// The place may get a new value through `&mut`. Returns whether a mark was removed.
    pub fn forget(&mut self, path: &[Word]) -> bool {
        let before = self.paths.len();
        self.paths
            .retain(|gone| !gone.starts_with(path) && !path.starts_with(gone));
        self.paths.len() != before
    }

    pub fn overwrite(&mut self) {
        self.overwritten = true;
    }

    /// Where two paths of the control flow join and both still hold something: a place is gone if
    /// it is gone on both.
    pub fn join(&mut self, other: &Self) {
        let mut paths: BTreeSet<Path> = self
            .paths
            .iter()
            .filter(|path| other.covers(path))
            .cloned()
            .collect();
        paths.extend(other.paths.iter().filter(|path| self.covers(path)).cloned());
        self.paths = paths;
        self.overwritten |= other.overwritten;
    }

    /// Where two paths join and neither holds anything.
    pub fn union(&mut self, other: &Self) {
        self.paths.extend(other.paths.iter().cloned());
        self.overwritten |= other.overwritten;
    }

    /// Takes over the marks of `other`, the only one of two paths that still holds something.
    pub fn replace(&mut self, other: &Self) {
        let overwritten = self.overwritten;
        *self = other.clone();
        self.overwritten |= overwritten;
    }

    pub fn clear(&mut self) {
        *self = Self::default();
    }
}

/// The paths to the linear values in a value of `ty` that are still there. The empty path is the
/// value as a whole.
pub fn parts_left(symbols: &Symbols, ty: &Ty, gone: &Gone) -> Vec<Path> {
    let mut left = Vec::new();
    if gone.overwritten && !gone.covers(&[]) {
        left.push(Path::new());
    } else {
        collect_left(symbols, ty, gone, &mut Path::new(), &mut left);
    }
    left
}

fn collect_left(symbols: &Symbols, ty: &Ty, gone: &Gone, at: &mut Path, left: &mut Vec<Path>) {
    if gone.covers(at) {
        return;
    }
    if gone.paths.iter().any(|path| path.starts_with(at))
        && let Some(fields) = fields_of(symbols, ty)
        // Otherwise the value is linear for another reason than its fields.
        && fields.iter().any(|(_, ty)| symbols.is_linear(ty))
    {
        for (name, ty) in fields {
            at.push(name);
            collect_left(symbols, &ty, gone, at, left);
            at.pop();
        }
    } else if symbols.is_linear(ty) {
        left.push(at.clone());
    }
}

/// The type of the place at `path` in a value of `ty` (`None`: unknown).
pub fn type_at(symbols: &Symbols, ty: &Ty, path: &[Word]) -> Option<Ty> {
    let Some((first, rest)) = path.split_first() else {
        return Some(ty.clone());
    };
    let (_, field) = fields_of(symbols, ty)?
        .into_iter()
        .find(|(name, _)| name == first)?;
    type_at(symbols, &field, rest)
}

/// The fields of a value of `ty` with their types, if the value is no more than these fields: a
/// tuple, or a struct that is not `#[linear]` itself and has no `Drop`. `None` also if a type among
/// them is not fully known.
fn fields_of(symbols: &Symbols, ty: &Ty) -> Option<Vec<(Word, Ty)>> {
    if ty.by_ref || ty.home == Home::Outside {
        return None;
    }
    if ty.is_tuple() {
        let parts = ty.args.iter().enumerate();
        let parts = parts.map(|(at, ty)| (Word::from_source(&at.to_string()), ty.clone()));
        return Some(parts.collect()).filter(|_| ty.args.iter().all(is_fully_known));
    }
    if ty.name == "Box" && !symbols.types.contains(&ty.name) {
        return fields_of(symbols, ty.args.first()?);
    }
    let name = &ty.name;
    let is_plain = symbols.is_struct(name)
        && !symbols.is_marked(name)
        && !symbols.has_drop(name)
        && !symbols.is_shared_name(name)
        && ty.args.len() == symbols.type_param_count(name)
        && ty.args.iter().all(is_fully_known);
    if !is_plain {
        return None;
    }
    let owner = FieldsOf::of_struct(name);
    let fields = symbols.fields_of(&owner).iter().map(|field| {
        let field_ty = symbols
            .full_field(&owner, field, Some(ty))?
            .replace_self(name);
        is_fully_known(&field_ty).then(|| (field.clone(), field_ty))
    });
    fields.collect()
}

fn is_fully_known(ty: &Ty) -> bool {
    ty.is_known() && ty.args.iter().all(is_fully_known)
}

/// Whether a value of `ty` is certainly not `Clone`: a linear type of the program without a
/// `clone`, or a standard type that is `Clone` only if such a part of it is.
fn is_never_clone(symbols: &Symbols, ty: &Ty) -> bool {
    if ty.by_ref {
        return false;
    }
    if symbols.types.contains(&ty.name) {
        return symbols.is_linear(ty) && !symbols.may_be_clone(&ty.name);
    }
    let needs_its_parts =
        ty.is_tuple() || ty.is_wrapper() || ty.name == "Box" || is_container(ty.name.key());
    needs_its_parts && ty.args.iter().any(|part| is_never_clone(symbols, part))
}

/// Whether `.clone()` or `.to_owned()` on a value of `ty` copies a reference, as `rustc` resolves
/// it for a reference to a type that is not `Clone`.
pub fn clone_copies_reference(symbols: &Symbols, ty: &Ty) -> bool {
    let clone = Word::from_source("clone");
    ty.by_ref
        && is_never_clone(symbols, &ty.clone().owned())
        // A method of the program with this name may make a value.
        && matches!(symbols.method(Some(ty), &clone), Callee::Unknown)
        && symbols.method_of_traits(&[], false, &clone).is_none()
}

/// The variants of `Option` and `Result`.
pub fn variants_of(ty: &Ty) -> &'static [&'static str] {
    match ty.name.key() {
        "Option" => &["Some", "None"],
        "Result" => &["Ok", "Err"],
        _ => &[],
    }
}

/// Whether the variant of this `Option` or `Result` certainly holds no linear value.
fn holds_nothing(symbols: &Symbols, ty: &Ty, variant: &str) -> bool {
    let payload = match variant {
        "None" => return true,
        "Some" | "Ok" => ty.args.first(),
        "Err" => ty.args.get(1),
        _ => None,
    };
    payload.is_some_and(|ty| is_fully_known(ty) && !symbols.is_linear(ty))
}

/// Whether a value that is one of these variants certainly holds no linear value.
pub fn none_holds_linear(symbols: &Symbols, ty: &Ty, variants: &[&str]) -> bool {
    variants
        .iter()
        .all(|variant| holds_nothing(symbols, ty, variant))
}

/// The variants among `all` that `pat` may match.
pub fn may_match(pat: &Pat, all: &'static [&'static str]) -> Vec<&'static str> {
    let named = |name: &syn::Ident| all.iter().copied().find(|one| name == one);
    let one = match pat {
        Pat::Paren(inner) => return may_match(&inner.pat, all),
        Pat::Type(inner) => return may_match(&inner.pat, all),
        Pat::Reference(inner) => return may_match(&inner.pat, all),
        Pat::Or(cases) => {
            let found = cases.cases.iter().flat_map(|case| may_match(case, all));
            let found: Vec<_> = found.collect();
            return all
                .iter()
                .copied()
                .filter(|one| found.contains(one))
                .collect();
        }
        Pat::TupleStruct(parts) => parts.path.segments.last().and_then(|s| named(&s.ident)),
        Pat::Path(path) => path.path.segments.last().and_then(|s| named(&s.ident)),
        Pat::Ident(name) if name.subpat.is_none() => {
            named(&name.ident).filter(|one| *one == "None")
        }
        _ => None,
    };
    one.map_or_else(|| all.to_vec(), |one| vec![one])
}

/// The variants among `all` that may remain where `pat` did not match. `cannot_fail` tells the
/// patterns that match every value.
pub fn may_remain(
    pat: &Pat,
    all: &'static [&'static str],
    cannot_fail: &dyn Fn(&Pat) -> bool,
) -> Vec<&'static str> {
    let without = |variant: &str| all.iter().copied().filter(|one| *one != variant).collect();
    match pat {
        Pat::Paren(inner) => may_remain(&inner.pat, all, cannot_fail),
        Pat::Type(inner) => may_remain(&inner.pat, all, cannot_fail),
        Pat::Or(cases) => {
            let mut left = all.to_vec();
            for case in &cases.cases {
                let after = may_remain(case, all, cannot_fail);
                left.retain(|one| after.contains(one));
            }
            left
        }
        Pat::TupleStruct(parts) if parts.elems.iter().all(cannot_fail) => {
            match may_match(pat, all)[..] {
                [one] => without(one),
                _ => all.to_vec(),
            }
        }
        Pat::Ident(_) | Pat::Path(_) if may_match(pat, all) == ["None"] => without("None"),
        _ if is_irrefutable(pat) => Vec::new(),
        _ => all.to_vec(),
    }
}
