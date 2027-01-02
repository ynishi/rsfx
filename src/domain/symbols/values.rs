//! What holds for the values of a type: linear, inhabited, `Clone`, `Drop`, state.

use std::collections::BTreeSet;

use crate::domain::std_effects::is_cell;
use crate::domain::types::{COLLECTED, ITERATOR, is_container, is_primitive};
use crate::domain::word::Word;

use super::{
    ARRAY, FieldsOf, Home, LOCAL, MAX_STEPS, Meant, SLICE, Symbols, TUPLE, Ty, TypeKey, TypeRef,
};

impl Symbols {
    /// Whether the type may implement `Clone`: it derives it, or has an `impl` somewhere, or the
    /// code of a macro may have one. Where the type is not told apart from another of its name,
    /// this may be of that one.
    pub fn may_be_clone(&self, ty: &Ty) -> bool {
        self.has_clone_in_macro
            || self.clones.contains(&ty.name)
            || self
                .declarations(ty)
                .some(|key| self.infos[key].may_be_clone)
    }

    /// Whether the type may have an `impl Drop`, so that Rust does not allow moving out of its
    /// value.
    pub fn has_drop(&self, of: &TypeRef) -> bool {
        self.drops.contains(&of.name) || self.meant_by(of).some(|key| self.infos[key].has_drop)
    }

    /// Whether `ty` is inhabited, as rustc decides it for irrefutable patterns (`None`: unknown
    /// to rsfx).
    pub fn is_inhabited(&self, ty: &Ty) -> Option<bool> {
        self.is_inhabited_within(ty, 0)
    }

    fn is_inhabited_within(&self, ty: &Ty, depth: usize) -> Option<bool> {
        // For rustc, a reference may have a value whatever it refers to.
        if ty.by_ref {
            return Some(true);
        }
        if depth > MAX_STEPS {
            return None;
        }
        let of = |ty: &Ty| self.is_inhabited_within(ty, depth + 1);
        let meant = self.declarations(ty);
        if meant != Meant::Outside {
            let answer = meant.same(|key| {
                let mut whole = ty.clone();
                whole.home = key.home();
                let of_type = whole.type_ref();
                if let Some(variants) = &self.infos[key].variants {
                    return any_of(variants.iter().map(|variant| {
                        self.variant_is_inhabited_within(&of_type, variant, Some(&whole), depth + 1)
                    }));
                }
                let owner = FieldsOf::of_struct(&of_type);
                let fields = self.fields_of(&owner).iter();
                let all =
                    all_of(fields.map(|field| of(&self.full_field(&owner, field, Some(&whole))?)));
                // rustc does not examine the type of a private field.
                all.filter(|has| *has)
            });
            return answer.flatten();
        }
        match ty.std_key() {
            "Infallible" => Some(false),
            TUPLE => all_of(ty.args.iter().map(of)),
            "Result" if ty.args.len() == 2 => any_of(ty.args.iter().map(of)),
            // An empty array is a value, whatever the element type.
            ARRAY => ty.args.first().and_then(of).filter(|has| *has),
            "Option" | "String" | "Box" | "Rc" | "Arc" | "PhantomData" => Some(true),
            name => (is_primitive(name) || is_container(name)).then_some(true),
        }
    }

    /// Whether the variant of the enum `of`, in a value of type `whole`, is inhabited (`None`:
    /// unknown to rsfx).
    pub fn variant_is_inhabited(
        &self,
        of: &TypeRef,
        variant: &Word,
        whole: Option<&Ty>,
    ) -> Option<bool> {
        self.variant_is_inhabited_within(of, variant, whole, 0)
    }

    fn variant_is_inhabited_within(
        &self,
        of: &TypeRef,
        variant: &Word,
        whole: Option<&Ty>,
        depth: usize,
    ) -> Option<bool> {
        self.variants_of(of)?;
        let owner = FieldsOf::of_variant(of, variant);
        let fields = self.fields_of(&owner).iter();
        all_of(fields.map(|field| {
            self.is_inhabited_within(&self.full_field(&owner, field, whole)?, depth + 1)
        }))
    }

    /// Whether two types are known to be the same. A [`Ty`] does not record everything: the
    /// mutability of a reference, the length of an array, or the value of a `const` parameter.
    pub fn is_one_type(&self, one: &Ty, other: &Ty) -> bool {
        let is_told = |ty: &Ty| {
            let meant = self.declarations(ty);
            let has_all = |key: &TypeKey| self.infos[key].params.len() == ty.args.len();
            ty.is_known()
                && !ty.by_ref
                && !matches!(ty.name.key(), SLICE | ARRAY | COLLECTED | ITERATOR | LOCAL)
                && !matches!(ty.home, Home::Bound(_))
                && !meant.some(|key| self.infos[key].has_const_params)
                && meant.keys().iter().all(has_all)
        };
        let mut args = one.args.iter().zip(&other.args);
        is_told(one)
            && is_told(other)
            && one.name == other.name
            && one.home == other.home
            && one.args.len() == other.args.len()
            && args.all(|(one, other)| self.is_one_type(one, other))
    }

    /// The variants of the type of `ty`, each with whether it contains a linear value (`None`: it
    /// is not an enum).
    pub fn variants_with_linearity(&self, ty: &Ty) -> Option<Vec<(Word, bool)>> {
        let holds = |ty: Option<&Ty>| ty.is_some_and(|ty| self.is_linear(ty));
        let named = |name: &str, holds: bool| (Word::from_source(name), holds);
        let meant = self.declarations(ty);
        let is_std = meant == Meant::Outside || meant.or_outside();
        match ty.std_key() {
            "Result" if is_std => Some(vec![
                named("Ok", holds(ty.args.first())),
                named("Err", holds(ty.args.get(1))),
            ]),
            "Option" if is_std => Some(vec![
                named("Some", holds(ty.args.first())),
                named("None", false),
            ]),
            _ => {
                let of = ty.type_ref();
                let all = self.variants_of(&of)?.iter().map(|variant| {
                    let owner = FieldsOf::of_variant(&of, variant);
                    let mut fields = self.fields_of(&owner).iter();
                    let is_linear =
                        fields.any(|field| holds(self.field(&owner, field, Some(ty)).as_ref()));
                    (variant.clone(), is_linear)
                });
                Some(all.collect())
            }
        }
    }

    /// Whether a `static` of this type, written in `module`, is mutable state.
    pub(super) fn is_state(&self, ty: Option<Ty>, module: &str) -> bool {
        ty.is_none_or(|ty| self.holds_state(&self.resolve_type(ty, module)))
    }

    /// Whether a `static` of this resolved type is mutable state.
    pub fn holds_state(&self, ty: &Ty) -> bool {
        self.holds_cell(ty, &mut BTreeSet::new())
    }

    /// Whether a value has interior mutability: it may change behind a shared reference.
    fn holds_cell(&self, ty: &Ty, seen: &mut BTreeSet<TypeKey>) -> bool {
        if ty.args.iter().any(|arg| self.holds_cell(arg, seen)) {
            return true;
        }
        let meant = self.declarations(ty);
        if meant == Meant::Outside {
            return is_cell(ty.std_key());
        }
        if meant.or_outside() && !is_cell(ty.name.key()) {
            return false;
        }
        meant.keys().iter().all(|key| {
            if !seen.insert(key.clone()) {
                return false;
            }
            let variants = self.infos[key].variants.iter().flatten();
            let owners = variants.map(|variant| Some(variant.clone()));
            owners.chain([None]).any(|variant| {
                let owner = (key.clone(), variant);
                let fields = self.shapes.get(&owner).into_iter().flatten();
                let mut types = fields
                    .filter_map(|field| self.full_fields.get(&(owner.clone(), field.clone())));
                types.any(|ty| self.holds_cell(ty, seen))
            })
        })
    }

    /// Whether a value of `ty` must be consumed: a linear type, or a type that may contain one.
    pub fn is_linear(&self, ty: &Ty) -> bool {
        self.linear_kind(ty).is_some()
    }

    /// Whether a destructured value of `ty` is moved as a whole: it is linear, or it is a type of
    /// the program that has the name of a linear one. The name alone decides, so that the generated
    /// Rust is the same for each type of that name, among which a `#[cfg(..)]` on a `use` may
    /// choose.
    pub fn is_moved_whole(&self, ty: &Ty) -> bool {
        let is_named_linear = || {
            let all = self.by_name.get(&ty.name).into_iter().flatten();
            !ty.by_ref
                && self.is_program_type(ty)
                && all.into_iter().any(|key| self.infos[key].linear.is_some())
        };
        self.is_linear(ty) || is_named_linear()
    }

    /// Whether it is linear, and if so, whether it may be dropped when a function exits with an
    /// error.
    pub fn linear_kind(&self, ty: &Ty) -> Option<bool> {
        if ty.by_ref {
            return None;
        }
        // Linear if each type that may be meant is.
        let meant = self.declarations(ty);
        let own = (!meant.or_outside() && !meant.keys().is_empty()).then(|| {
            let mut all = meant.keys().iter().map(|key| self.infos[key].linear);
            all.try_fold(true, |all, one| one.map(|one| all && one))
        });
        let own = own.flatten();
        let parts = self
            .parts(ty)
            .into_iter()
            .filter_map(|part| self.linear_kind(part));
        own.into_iter()
            .chain(parts)
            .reduce(|one, other| one && other)
    }
}

/// Whether any of these holds (`None`: unknown, unless another one is true).
pub fn any_of(all: impl IntoIterator<Item = Option<bool>>) -> Option<bool> {
    let mut any = Some(false);
    for one in all {
        match one {
            Some(true) => return one,
            Some(false) => {}
            None => any = None,
        }
    }
    any
}

/// Whether all of these hold (`None`: unknown, unless one is false).
fn all_of(all: impl IntoIterator<Item = Option<bool>>) -> Option<bool> {
    any_of(all.into_iter().map(|one| one.map(|holds| !holds))).map(|any| !any)
}
