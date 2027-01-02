//! Which structs and enums a type may be, their variants and fields.

use std::collections::HashMap;
use std::fmt;

use quote::ToTokens;

use crate::domain::std_effects::is_std_type;
use crate::domain::types::is_container;
use crate::domain::word::Word;

use super::{
    Declaration, Fields, FieldsKey, FieldsOf, Form, Found, Home, Meant, Reference, Symbols, Ty,
    TypeKey, TypeRef, Variant,
};

impl<'a> Meant<'a> {
    /// The declarations of the program that may be meant.
    pub fn keys(self) -> &'a [TypeKey] {
        match self {
            Self::Outside => &[],
            Self::One(key) => std::slice::from_ref(key),
            Self::Any { of, .. } => of,
        }
    }

    /// Whether a type of the standard library may be meant although the program declares one of
    /// the name.
    pub fn or_outside(self) -> bool {
        matches!(
            self,
            Self::Any {
                or_outside: true,
                ..
            }
        )
    }

    /// What holds for each type that may be meant; `None` where they differ.
    pub fn same<T: PartialEq>(self, of: impl Fn(&'a TypeKey) -> T) -> Option<T> {
        if self.or_outside() {
            return None;
        }
        let (first, rest) = self.keys().split_first()?;
        let first = of(first);
        rest.iter().all(|key| of(key) == first).then_some(first)
    }

    /// Whether it holds for each type that may be meant, of which there is one.
    pub fn every(self, holds: impl Fn(&'a TypeKey) -> bool) -> bool {
        !self.or_outside() && !self.keys().is_empty() && self.keys().iter().all(holds)
    }

    /// Whether it holds for one of the types that may be meant.
    pub fn some(self, holds: impl Fn(&'a TypeKey) -> bool) -> bool {
        self.keys().iter().any(holds)
    }
}

impl Fields {
    pub fn of(fields: &syn::Fields) -> Self {
        let form = match fields {
            syn::Fields::Named(_) => Form::Named,
            syn::Fields::Unnamed(_) => Form::Tuple,
            syn::Fields::Unit => Form::Unit,
        };
        let names = fields.iter().enumerate();
        let names = names.map(|(at, field)| match &field.ident {
            Some(name) => Word::of(name),
            None => Word::from_source(&at.to_string()),
        });
        Self {
            form,
            names: names.collect(),
        }
    }

    /// Adds the names that another declaration has.
    fn join(&mut self, other: Self) {
        for name in other.names {
            if !self.names.contains(&name) {
                self.names.push(name);
            }
        }
    }
}

impl Declaration {
    pub fn of_enum(item: &syn::ItemEnum) -> Self {
        let variants = item.variants.iter();
        let variants = variants.map(|one| (Word::of(&one.ident), Fields::of(&one.fields)));
        Self::Enum(variants.collect())
    }

    /// The variant of this name, as declared (`None`: it is no `enum`, or has no such variant).
    pub fn variant(&self, name: &Word) -> Option<&(Word, Fields)> {
        match self {
            Self::Enum(variants) => variants.iter().find(|(one, _)| one == name),
            Self::Struct(_) | Self::Other => None,
        }
    }

    /// Adds another declaration of the same name, of which `#[cfg(..)]` removes one of the two.
    pub fn join(&mut self, other: Self) {
        match (self, other) {
            (Self::Struct(held), Self::Struct(other)) => held.join(other),
            (Self::Enum(held), Self::Enum(other)) => {
                for (name, fields) in other {
                    match held.iter_mut().find(|(one, _)| *one == name) {
                        Some((_, known)) => known.join(fields),
                        None => held.push((name, fields)),
                    }
                }
            }
            (held @ Self::Other, other) => *held = other,
            _ => {}
        }
    }
}

impl FieldsOf {
    pub fn of_struct(of: &TypeRef) -> Self {
        Self {
            of: of.clone(),
            variant: None,
        }
    }

    /// The key of the name, if it is that of a struct or of a variant written without its `enum`.
    pub fn alone(&self) -> &str {
        match self.variant {
            None => self.of.name.key(),
            Some(_) => "",
        }
    }

    pub fn of_variant(of: &TypeRef, variant: &Word) -> Self {
        Self {
            of: of.clone(),
            variant: Some(variant.clone()),
        }
    }
}

impl fmt::Display for Variant {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}::{}", self.of.name.written(), self.name.written())
    }
}

impl Symbols {
    /// Which structs and enums of the program `ty` may be: the one way from a type to its
    /// declaration.
    pub fn declarations(&self, ty: &Ty) -> Meant<'_> {
        self.meant(&ty.name, &ty.home)
    }

    /// [`Self::declarations`] for a type without its arguments.
    pub fn meant(&self, name: &Word, home: &Home) -> Meant<'_> {
        match home {
            // Asked for each expression: no key is made for it.
            Home::Own { module, name } => {
                let all = self.by_name.get(name).map_or(&[][..], Vec::as_slice);
                let found = all.iter().find(|key| key.module == *module);
                found.map_or(Meant::Outside, Meant::One)
            }
            Home::Body { .. } | Home::Outside => Meant::Outside,
            Home::Unknown | Home::Written(_) | Home::Bound(_) => {
                let Some(all) = self.by_name.get(name) else {
                    return Meant::Outside;
                };
                let or_outside = is_std_type(name.key());
                match all.as_slice() {
                    [one] if !or_outside => Meant::One(one),
                    of => Meant::Any { of, or_outside },
                }
            }
        }
    }

    pub(super) fn meant_by(&self, of: &TypeRef) -> Meant<'_> {
        self.meant(&of.name, &of.home)
    }

    /// Whether it may be a struct or an `enum` of the program.
    pub fn is_program_type(&self, ty: &Ty) -> bool {
        self.declarations(ty) != Meant::Outside
    }

    /// Whether the program declares a struct or an `enum` of this name.
    pub fn declares_type(&self, name: &Word) -> bool {
        self.by_name.contains_key(name)
    }

    /// The type of a field of a struct or of a variant (`Enum::Variant`), as written.
    pub fn field_decl(&self, owner: &FieldsOf, field: &Word) -> Option<&syn::Type> {
        let written = |key: &TypeKey| {
            let fields = (key.clone(), owner.variant.clone());
            self.field_decls.get(&(fields, field.clone()))
        };
        let meant = self.meant_by(&owner.of);
        meant.same(|key| written(key).map(|ty| ty.to_token_stream().to_string()))?;
        written(meant.keys().first()?)
    }

    /// The type arguments whose values are moved with the value, as far as linear values are
    /// tracked.
    pub(super) fn parts<'t>(&self, ty: &'t Ty) -> Vec<&'t Ty> {
        if ty.by_ref {
            return Vec::new();
        }
        if ty.std_key() == "Box" || ty.is_tuple() || is_container(ty.std_key()) {
            return ty.args.iter().collect();
        }
        if ty.is_wrapper() {
            return ty.args.iter().take(1).collect();
        }
        let meant = self.declarations(ty);
        let held = |idx: &usize| meant.every(|key| self.infos[key].holds_params.contains(idx));
        ty.args
            .iter()
            .enumerate()
            .filter(|(idx, _)| held(idx))
            .map(|(_, arg)| arg)
            .collect()
    }

    /// The type of a field of a struct or of a variant (`Enum::Variant`), in a value of type
    /// `whole`.
    pub fn field(&self, owner: &FieldsOf, field: &Word, whole: Option<&Ty>) -> Option<Ty> {
        self.field_among(&self.fields, owner, field, whole)
    }

    /// The same as `field`, including the element types of slices, arrays and iterators.
    pub fn full_field(&self, owner: &FieldsOf, field: &Word, whole: Option<&Ty>) -> Option<Ty> {
        self.field_among(&self.full_fields, owner, field, whole)
    }

    fn field_among(
        &self,
        fields: &HashMap<(FieldsKey, Word), Ty>,
        owner: &FieldsOf,
        field: &Word,
        whole: Option<&Ty>,
    ) -> Option<Ty> {
        let meant = self.meant_by(&owner.of);
        if meant.or_outside() {
            return None;
        }
        let args = whole.map_or(&[][..], |whole| &whole.args);
        let mut all: Option<Ty> = None;
        for key in meant.keys() {
            let fields_key = (key.clone(), owner.variant.clone());
            let ty = fields.get(&(fields_key, field.clone()))?.clone();
            let params = &self.infos[key].params;
            let mut ty = ty.with_args(params, args, owner.variant.is_some());
            if !ty.by_ref && whole.is_some_and(|whole| whole.by_ref) {
                ty = ty.referenced();
                // Only a pattern names a field of a variant.
                if owner.variant.is_none() {
                    ty.reference = Reference::Field;
                }
            }
            all = Some(match all {
                None => ty,
                Some(held) if held.same_shape(&ty) => held.common(&ty),
                Some(_) => return None,
            });
        }
        all
    }

    /// The fields of a struct, or of a variant (`Enum::Variant`).
    pub fn fields_of(&self, owner: &FieldsOf) -> &[Word] {
        let meant = self.meant_by(&owner.of);
        let names = meant.same(|key| self.shapes.get(&(key.clone(), owner.variant.clone())));
        names.flatten().map_or(&[], Vec::as_slice)
    }

    pub fn has_variant(&self, of: &TypeRef, variant: &Word) -> bool {
        self.variants_of(of)
            .is_some_and(|all| all.contains(variant))
    }

    /// The variants of an enum of the program, in declaration order (`None`: the program has no
    /// enum that this may be, or enums that differ).
    pub fn variants_of(&self, of: &TypeRef) -> Option<&[Word]> {
        let all = self
            .meant_by(of)
            .same(|key| self.infos[key].variants.as_ref());
        all.flatten().map(Vec::as_slice)
    }

    /// The type parameters of the type.
    pub fn params_of_type(&self, of: &TypeRef) -> &[Word] {
        let all = self.meant_by(of).same(|key| &self.infos[key].params);
        all.map_or(&[], Vec::as_slice)
    }

    /// Whether it is a struct of the program (not an enum or a variant).
    pub fn is_struct(&self, of: &TypeRef) -> bool {
        self.meant_by(of)
            .every(|key| self.shapes.contains_key(&(key.clone(), None)))
    }

    /// The fields of a struct of the program (`None`: the program has no such struct).
    pub fn fields_at(&self, module: &str, name: &Word) -> Option<&[Word]> {
        match self.declaration_at(module, name)? {
            Declaration::Struct(fields) => Some(&fields.names),
            Declaration::Enum(_) | Declaration::Other => None,
        }
    }

    /// The enums that a type may be.
    pub fn enums_of(&self, ty: &Ty) -> Vec<Home> {
        let keys = self.declarations(ty).keys().iter();
        let enums = keys.filter(|key| self.infos[*key].variants.is_some());
        enums.map(TypeKey::home).collect()
    }

    pub fn has_ghosts(&self) -> bool {
        self.marked.values().any(|mark| mark.ghost)
    }

    /// Whether a struct of the program is marked `#[linear]`.
    pub fn has_marked(&self) -> bool {
        !self.marked.is_empty()
    }

    /// Whether the struct `name` is itself marked `#[linear]`, and not only linear because of
    /// what it contains.
    pub fn is_marked(&self, of: &TypeRef) -> bool {
        self.meant_by(of).every(|key| {
            self.marked
                .contains_key(&(key.module.clone(), key.name.clone()))
        })
    }

    /// The number of type parameters of the type.
    pub fn type_param_count(&self, of: &TypeRef) -> usize {
        self.params_of_type(of).len()
    }

    /// Whether a name resolves to a `struct Name;` of the program: as a pattern it binds nothing,
    /// and it is the pattern that destructures that struct. (`struct Name {}` is not a value, and
    /// the pattern `Name` binds a new variable.)
    pub fn is_unit_struct(&self, found: &[Found]) -> bool {
        found.iter().any(|found| match found.path.as_slice() {
            [name] => self.units.contains(&(found.module.clone(), name.clone())),
            _ => false,
        })
    }

    /// The variant named by the first of these candidates that names one. `owner` is the type that
    /// `Self` refers to there.
    pub fn variant_among(&self, found: &[Found], owner: Option<&Ty>) -> Option<Variant> {
        found.iter().find_map(|found| {
            let [qualifiers @ .., variant] = found.path.as_slice() else {
                return None;
            };
            let of = self.qualifier_of(qualifiers, &found.module, owner)?;
            self.has_variant(&of, variant).then(|| Variant {
                of,
                name: variant.clone(),
            })
        })
    }

    /// The type or trait that the part of a path before its last name names, in `module`. `owner`
    /// is the type that `Self` refers to there.
    pub(super) fn qualifier_of(
        &self,
        qualifiers: &[Word],
        module: &str,
        owner: Option<&Ty>,
    ) -> Option<TypeRef> {
        let last = qualifiers.last()?;
        if let Some(owner) = owner.filter(|_| last == "Self") {
            return Some(owner.type_ref());
        }
        let ty = self.resolve_type(Ty::written(qualifiers.to_vec()), module);
        Some(ty.type_ref())
    }

    /// The type of a value constructed from these fields, with the type arguments they determine.
    pub fn constructed_type(&self, owner: &FieldsOf, given: &[(Word, Option<Ty>)]) -> Ty {
        let meant = self.meant_by(&owner.of);
        let home = match meant {
            Meant::One(key) => key.home(),
            _ => owner.of.home.clone(),
        };
        let name = owner.of.name.written();
        let of = |param: &Word| {
            given.iter().find_map(|(field, ty)| {
                let written = meant.keys().iter().find_map(|key| {
                    let fields = (key.clone(), owner.variant.clone());
                    self.fields.get(&(fields, field.clone()))
                })?;
                ty.clone()
                    .filter(|_| written.name == *param && !written.by_ref)
            })
        };
        let args = self.params_of_type(&owner.of).iter().map(of);
        let args: Vec<Option<Ty>> = args.collect();
        if args.iter().all(Option::is_none) {
            return Ty::placed(name, Vec::new(), home);
        }
        let args = args.into_iter().map(|arg| arg.unwrap_or_else(Ty::unknown));
        Ty::placed(name, args.collect(), home)
    }
}
