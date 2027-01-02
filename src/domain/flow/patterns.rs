//! In [`flow`](super): the type or variant that a path names, and what a pattern matches; it
//! changes no state.

use super::{BoundName, Meaning, Walk};
use crate::domain::pattern::{is_irrefutable, is_plain};
use crate::domain::scopes::{LocalItem, Namespace};
use crate::domain::symbols;
use crate::domain::symbols::{FieldsOf, Found, Meant, Ty, TypeRef, any_of, names_of};
use crate::domain::word::Word;
use quote::ToTokens;
use syn::Pat;

impl<'a> Walk<'a> {
    /// The number of fields of a tuple struct or a variant, and the type of each, for a value of
    /// type `whole`.
    pub(super) fn parts_of<'t>(
        &'t self,
        owner: &'t FieldsOf,
        whole: Option<&'t Ty>,
    ) -> (usize, impl Fn(usize) -> Option<Ty> + 't) {
        let argument = match owner.alone() {
            "Some" | "Ok" => Some(0),
            "Err" => Some(1),
            _ => None,
        };
        let count = argument.map_or_else(|| self.symbols.fields_of(owner).len(), |_| 1);
        let part = move |at: usize| match argument {
            Some(argument) => {
                let whole = whole.filter(|ty| ty.is_wrapper())?;
                let mut ty = whole.args.get(argument)?.clone();
                ty.by_ref |= whole.by_ref;
                Some(ty)
            }
            None => {
                let at = Word::from_source(&at.to_string());
                self.symbols.full_field(owner, &at, whole)
            }
        };
        (count, part)
    }

    /// The type of the field `member` of a value of `base`.
    pub(super) fn field_of(&self, base: &Ty, member: &Word) -> Option<Ty> {
        let mut ty = if base.is_tuple() {
            base.args.get(member.key().parse::<usize>().ok()?)?.clone()
        } else {
            let of = FieldsOf::of_struct(&base.type_ref());
            self.symbols.field(&of, member, Some(base))?
        };
        ty.by_ref |= base.by_ref;
        Some(self.bounded(ty))
    }

    /// The struct that a path in a pattern names, or else the result of [`Self::owner_of`].
    pub(super) fn shape_named(&self, path: &syn::Path, whole: Option<&Ty>) -> FieldsOf {
        self.struct_named(path, whole)
            .map(|name| FieldsOf::of_struct(&name))
            .unwrap_or_else(|| self.owner_of(path, whole))
    }

    /// The struct that a path in a pattern names (`None`: it names no struct, or a variant).
    pub(super) fn struct_named(&self, path: &syn::Path, whole: Option<&Ty>) -> Option<TypeRef> {
        let owner = self.owner_of(path, whole);
        if owner.variant.is_some() {
            return None;
        }
        if self.symbols.is_struct(&owner.of) {
            return Some(owner.of);
        }
        // Through an alias (`use m::Q as R`).
        let named = self.type_named(&self.expand(&names_of(path), Namespace::Type))?;
        Some(named.type_ref()).filter(|of| self.symbols.is_struct(of))
    }

    /// Whether the struct `name` is linear, in a value of `ty`.
    pub(super) fn is_linear_struct(&self, of: &TypeRef, ty: Option<&Ty>) -> bool {
        let named = Ty::from_ref(of);
        let whole = ty.filter(|ty| ty.name == of.name).unwrap_or(&named);
        self.symbols.is_moved_whole(whole)
    }

    /// Whether a struct, or the enum of a variant (`Enum::Variant`), has an `impl Drop`.
    pub(super) fn is_of_drop(&self, owner: &TypeRef) -> bool {
        self.symbols.has_drop(owner)
    }

    /// Whether a value of `ty` may match none of the cases of an or-pattern (`None`: rsfx does not
    /// know).
    pub(super) fn cases_can_fail(&self, cases: &syn::PatOr, ty: Option<&Ty>) -> Option<bool> {
        let cases = &cases.cases;
        if cases.iter().any(|case| self.cannot_fail(case)) {
            return Some(false);
        }
        let mut named = Vec::new();
        let mut variants = Vec::new();
        for case in cases {
            let path = match case {
                Pat::Struct(parts) => &parts.path,
                Pat::TupleStruct(parts) => &parts.path,
                _ => return None,
            };
            variants = self.sibling_variants(path, ty)?;
            named.push(self.variant_name(path, ty));
        }
        // A struct has no other variant.
        if variants.is_empty() {
            return None;
        }
        if has_unnamed_variant(&variants, &named)? {
            return Some(true);
        }
        let is_taken = |variant: &Word| cases.iter().any(|case| self.covers_variant(case, variant));
        named.iter().all(is_taken).then_some(false)
    }

    /// Whether a value of `ty` may be of another variant than the one a path of a pattern names
    /// (`None`: rsfx does not know). Of a struct, there is none.
    pub(super) fn may_be_another_variant(&self, path: &syn::Path, ty: Option<&Ty>) -> Option<bool> {
        has_unnamed_variant(
            &self.sibling_variants(path, ty)?,
            &[self.variant_name(path, ty)],
        )
    }

    /// The variant a path of a pattern names, by its own name alone.
    pub(super) fn variant_name(&self, path: &syn::Path, ty: Option<&Ty>) -> Word {
        let owner = self.owner_of(path, ty);
        owner.variant.unwrap_or(owner.of.name)
    }

    /// The variants of the enum a path of a pattern names one of, each with whether a value of `ty`
    /// can be it (`None`: rsfx does not know); none, if the path names a struct of the program.
    /// `None`: rsfx does not know what the path names.
    fn sibling_variants(
        &self,
        path: &syn::Path,
        ty: Option<&Ty>,
    ) -> Option<Vec<(Word, Option<bool>)>> {
        if self.struct_named(path, None).is_some() {
            return Some(Vec::new());
        }
        let owner = self.owner_of(path, ty);
        let whole = ty.cloned().map(Ty::owned);
        let argument = |at: usize| {
            let whole = whole.as_ref().filter(|ty| ty.is_wrapper())?;
            self.symbols.is_inhabited(whole.args.get(at)?)
        };
        let mut variants = match &owner.variant {
            Some(_) => {
                let of = &owner.of;
                let whole = whole.as_ref().filter(|ty| ty.name == of.name);
                let is_inhabited = |variant: &Word| {
                    let has = self.symbols.variant_is_inhabited(of, variant, whole);
                    (variant.clone(), has)
                };
                let all = self.symbols.variants_of(of)?;
                all.iter().map(is_inhabited).collect::<Vec<_>>()
            }
            None => match owner.of.name.key() {
                "Some" => vec![
                    (Word::from_source("Some"), argument(0)),
                    (Word::from_source("None"), Some(true)),
                ],
                "Ok" | "Err" => vec![
                    (Word::from_source("Ok"), argument(0)),
                    (Word::from_source("Err"), argument(1)),
                ],
                _ => return None,
            },
        };
        // Behind a reference, rustc may ask for a variant that no value can be.
        if ty.is_some_and(|ty| ty.by_ref) {
            for (_, has) in &mut variants {
                *has = has.filter(|has| *has);
            }
        }
        Some(variants)
    }

    pub(super) fn is_unit_struct(&self, name: &syn::PatIdent) -> bool {
        let names = [Word::of(&name.ident)];
        is_plain(name)
            && self
                .symbols
                .is_unit_struct(&self.expand(&names, Namespace::Value))
    }

    /// Whether a name in a pattern binds a value, or is that of one.
    pub(super) fn meaning(&self, name: &syn::PatIdent) -> Meaning {
        if !is_plain(name) {
            return Meaning::Binds;
        }
        let text = Word::of(&name.ident);
        let value = self.text.scopes.value(std::slice::from_ref(&text));
        // Of the items declared in a body, a pattern can shadow only a function.
        let is_local_value = matches!(
            value.local,
            Some(LocalItem::Const | LocalItem::Static { .. } | LocalItem::Type)
        );
        let is_value = text == "None"
            || is_local_value
            || self.is_unit_struct(name)
            || self.symbols.is_constant(&value.found)
            || self.variant_named(&value.found).is_some();
        if is_value {
            Meaning::Value
        } else if text.key().starts_with(char::is_uppercase) {
            Meaning::Unknown
        } else {
            Meaning::Binds
        }
    }

    /// Whether a name in a pattern binds a value, as far as rsfx knows.
    pub(super) fn is_binding(&self, name: &syn::PatIdent) -> bool {
        self.meaning(name) != Meaning::Value
    }

    /// The names `pat` binds; `field` is the one it is the shorthand of.
    pub(super) fn bindings<'p>(
        &self,
        pat: &'p Pat,
        field: Option<Word>,
        out: &mut Vec<BoundName<'p>>,
    ) {
        match pat {
            Pat::Ident(name) => {
                let meaning = self.meaning(name);
                if meaning != Meaning::Value {
                    out.push(BoundName {
                        name,
                        field,
                        is_sure: meaning == Meaning::Binds,
                    });
                }
                if let Some((_, inner)) = &name.subpat {
                    self.bindings(inner, None, out);
                }
            }
            Pat::Struct(parts) => {
                for part in &parts.fields {
                    let short = part.colon_token.is_none();
                    let field = short.then(|| member_name(&part.member));
                    self.bindings(&part.pat, field, out);
                }
            }
            Pat::TupleStruct(parts) => {
                for part in &parts.elems {
                    self.bindings(part, None, out);
                }
            }
            Pat::Tuple(tuple) => {
                for part in &tuple.elems {
                    self.bindings(part, None, out);
                }
            }
            Pat::Slice(slice) => {
                for part in &slice.elems {
                    self.bindings(part, None, out);
                }
            }
            Pat::Or(cases) => {
                for case in &cases.cases {
                    self.bindings(case, None, out);
                }
            }
            Pat::Paren(inner) => self.bindings(&inner.pat, field, out),
            Pat::Reference(inner) => self.bindings(&inner.pat, None, out),
            Pat::Type(inner) => self.bindings(&inner.pat, None, out),
            _ => {}
        }
    }

    /// The items of the modules, or of another crate, that a path may resolve to: none if it
    /// resolves to an item declared in the body.
    pub(super) fn expand(&self, names: &[Word], namespace: Namespace) -> Vec<Found> {
        self.text.scopes.resolve(names, namespace).parts().0
    }

    /// The type of the program that a path names.
    pub(super) fn type_named(&self, found: &[Found]) -> Option<Ty> {
        found.iter().find_map(|found| {
            let mut name = found.path.last()?;
            if name == "Self"
                && let Some(owner) = &self.owner_type
            {
                if self.symbols.is_program_type(owner) {
                    let mut owner = owner.clone();
                    owner.args.clear();
                    return Some(owner);
                }
                name = &owner.name;
            }
            if let [_] = found.path.as_slice() {
                let home = symbols::Home::Own {
                    module: found.module.clone(),
                    name: name.clone(),
                };
                if let Meant::One(key) = self.symbols.meant(name, &home) {
                    return Some(Ty::declared(key, Vec::new()));
                }
            }
            let is_type = self.symbols.declares_type(name);
            is_type.then(|| Ty::unplaced(name.written(), Vec::new()))
        })
    }

    /// The struct that a path names, or the variant (`Enum::Variant`), where a value of `whole` is
    /// destructured or constructed.
    pub(super) fn owner_of(&self, path: &syn::Path, whole: Option<&Ty>) -> FieldsOf {
        let names = names_of(path);
        let last = names.last().cloned().unwrap_or_default();
        let of_whole = whole.map(Ty::type_ref);
        if let Some(of) = of_whole.filter(|of| self.symbols.has_variant(of, &last)) {
            return FieldsOf::of_variant(&of, &last);
        }
        if let Some(variant) = self.variant_named(&self.expand(&names, Namespace::Value)) {
            return variant;
        }
        match &self.owner_type {
            Some(owner) if last == "Self" => FieldsOf::of_struct(&owner.type_ref()),
            _ => {
                let named = self.type_named(&self.expand(&names, Namespace::Type));
                let of = named.map_or_else(
                    || TypeRef {
                        name: last,
                        home: symbols::Home::Unknown,
                    },
                    |ty| ty.type_ref(),
                );
                FieldsOf::of_struct(&of)
            }
        }
    }

    pub(super) fn variant_named(&self, found: &[Found]) -> Option<FieldsOf> {
        let variant = self.symbols.variant_among(found, self.owner_type.as_ref());
        variant.map(|variant| FieldsOf::of_variant(&variant.of, &variant.name))
    }

    pub(super) fn cannot_fail(&self, pat: &Pat) -> bool {
        let is_struct = |path: &syn::Path| self.struct_named(path, None).is_some();
        match pat {
            Pat::Ident(name) if self.is_unit_struct(name) => true,
            Pat::Path(path) => is_struct(&path.path),
            Pat::TupleStruct(parts) => {
                is_struct(&parts.path) && parts.elems.iter().all(|part| self.cannot_fail(part))
            }
            Pat::Struct(parts) => {
                let mut fields = parts.fields.iter();
                is_struct(&parts.path) && fields.all(|part| self.cannot_fail(&part.pat))
            }
            Pat::Paren(inner) => self.cannot_fail(&inner.pat),
            Pat::Type(inner) => self.cannot_fail(&inner.pat),
            Pat::Reference(inner) => self.cannot_fail(&inner.pat),
            Pat::Tuple(tuple) => tuple.elems.iter().all(|part| self.cannot_fail(part)),
            Pat::Or(cases) => cases.cases.iter().any(|case| self.cannot_fail(case)),
            _ => is_irrefutable(pat),
        }
    }

    /// Whether the values that do not match `pat` have no payload: after `Ok(x)` only `Err`
    /// values remain.
    pub(super) fn matches_every_payload(&self, pat: &Pat) -> bool {
        match pat {
            Pat::TupleStruct(parts) => {
                parts
                    .path
                    .segments
                    .last()
                    .map(|last| Word::of(&last.ident))
                    .is_some_and(|last| last == "Ok" || last == "Some")
                    && parts.elems.iter().all(|part| self.cannot_fail(part))
            }
            Pat::Paren(inner) => self.matches_every_payload(&inner.pat),
            _ => self.cannot_fail(pat),
        }
    }

    /// Whether `pat` matches every value of this variant.
    pub(super) fn covers_variant(&self, pat: &Pat, variant: &Word) -> bool {
        let is_named = |path: &syn::Path| {
            path.segments
                .last()
                .is_some_and(|last| Word::of(&last.ident) == *variant)
        };
        match pat {
            Pat::TupleStruct(parts) => {
                is_named(&parts.path) && parts.elems.iter().all(|part| self.cannot_fail(part))
            }
            Pat::Struct(parts) => {
                is_named(&parts.path) && parts.fields.iter().all(|part| self.cannot_fail(&part.pat))
            }
            Pat::Paren(inner) => self.covers_variant(&inner.pat, variant),
            Pat::Or(cases) => cases
                .cases
                .iter()
                .any(|case| self.covers_variant(case, variant)),
            _ => false,
        }
    }
}

pub(super) fn member_name(member: &syn::Member) -> Word {
    match member {
        syn::Member::Named(name) => Word::of(name),
        syn::Member::Unnamed(idx) => Word::from_source(&idx.index.to_string()),
    }
}

/// A pattern printed from its tokens, on one line.
pub(super) fn written(pat: &Pat) -> String {
    pat.to_token_stream().to_string()
}

/// Whether a value may be a variant among these that is not one of the `named` ones (`None`:
/// unknown).
fn has_unnamed_variant(variants: &[(Word, Option<bool>)], named: &[Word]) -> Option<bool> {
    let others = variants
        .iter()
        .filter(|(variant, _)| !named.contains(variant));
    any_of(others.map(|(_, has)| *has))
}

/// The type argument at `at` of a type as written (`Option<T>`).
pub(super) fn type_argument(ty: Option<&syn::Type>, at: usize) -> Option<syn::Type> {
    let syn::Type::Path(path) = ty? else {
        return None;
    };
    let syn::PathArguments::AngleBracketed(args) = &path.path.segments.last()?.arguments else {
        return None;
    };
    let mut types = args.args.iter().filter_map(|arg| match arg {
        syn::GenericArgument::Type(ty) => Some(ty),
        _ => None,
    });
    types.nth(at).cloned()
}

/// Whether a pattern has a `ref mut` binding.
pub(super) fn binds_ref_mut(pat: &Pat) -> bool {
    match pat {
        Pat::Ident(name) => name.by_ref.is_some() && name.mutability.is_some(),
        Pat::Paren(inner) => binds_ref_mut(&inner.pat),
        Pat::Type(inner) => binds_ref_mut(&inner.pat),
        Pat::Or(cases) => cases.cases.iter().any(binds_ref_mut),
        Pat::Tuple(tuple) => tuple.elems.iter().any(binds_ref_mut),
        Pat::TupleStruct(parts) => parts.elems.iter().any(binds_ref_mut),
        Pat::Struct(parts) => parts.fields.iter().any(|part| binds_ref_mut(&part.pat)),
        _ => false,
    }
}

/// Whether a pattern is a binding of the whole value by value.
pub(super) fn binds_by_value(pat: &Pat) -> bool {
    match pat {
        Pat::Ident(name) => name.by_ref.is_none(),
        Pat::Paren(inner) => binds_by_value(&inner.pat),
        _ => false,
    }
}
