//! The instantiation of generic code that `rsfx test` tests: for each type parameter a type of
//! the standard library that satisfies its bounds, and `'static` for every lifetime.

use std::collections::{BTreeMap, BTreeSet};

use quote::ToTokens;
use syn::visit_mut::{self, VisitMut};

use crate::domain::lower::renamed;
use crate::domain::word::{Word, is_name};

#[derive(Clone, Default)]
pub struct Instantiation {
    types: BTreeMap<Word, syn::Type>,
    consts: BTreeMap<Word, syn::Expr>,
    /// The lifetimes that outlive the call: those of an `impl`.
    lifetimes: BTreeSet<Word>,
    /// `::<u64, _>`
    pub turbofish: String,
}

impl Instantiation {
    /// `Err` with why some parameter cannot be instantiated.
    pub fn of(generics: &syn::Generics) -> Result<Self, String> {
        let mut instantiation = Self::default();
        let mut turbofish_args = Vec::new();
        for param in &generics.params {
            match param {
                syn::GenericParam::Lifetime(param) => {
                    instantiation
                        .lifetimes
                        .insert(Word::of(&param.lifetime.ident));
                }
                syn::GenericParam::Const(param) => {
                    let is_bool =
                        matches!(&param.ty, syn::Type::Path(ty) if is_name(&ty.path, "bool"));
                    let value: syn::Expr = if is_bool {
                        syn::parse_quote!(true)
                    } else {
                        syn::parse_quote!(3)
                    };
                    turbofish_args.push(value.to_token_stream().to_string());
                    instantiation.consts.insert(Word::of(&param.ident), value);
                }
                syn::GenericParam::Type(param) => {
                    let name = Word::of(&param.ident);
                    let ty = type_for(&bounds_on(generics, param)).map_err(|bound| {
                        format!(
                            "it is generic, and `rsfx test` has no concrete type for `{}: {bound}`",
                            name.written()
                        )
                    })?;
                    turbofish_args.push(match &ty {
                        // The type cannot be named.
                        syn::Type::ImplTrait(_) => "_".to_string(),
                        ty => ty.to_token_stream().to_string(),
                    });
                    instantiation.types.insert(name, ty);
                }
            }
        }
        // A bound may refer to another parameter: `F: Fn(&T) -> bool`.
        let others = instantiation.clone();
        for (_, ty) in instantiation
            .types
            .iter_mut()
            .filter(|(_, ty)| matches!(ty, syn::Type::ImplTrait(_)))
        {
            let mut others = others.clone();
            others
                .types
                .retain(|_, ty| !matches!(ty, syn::Type::ImplTrait(_)));
            Instantiate(&others).visit_type_mut(ty);
        }
        if !turbofish_args.is_empty() {
            instantiation.turbofish = format!("::<{}>", turbofish_args.join(", "));
        }
        Ok(instantiation)
    }

    /// Like [`of`](Self::of), for an `impl`. Its type is written out, so a function type, which
    /// cannot be named, is an error.
    pub fn of_impl(generics: &syn::Generics) -> Result<Self, String> {
        let instantiation = Self::of(generics)?;
        let function = instantiation
            .types
            .iter()
            .find(|(_, ty)| matches!(ty, syn::Type::ImplTrait(_)));
        match function {
            Some((name, _)) => Err(format!(
                "it is generic, and `{}` is bound by a function trait, whose type cannot be named",
                name.written()
            )),
            None => Ok(instantiation),
        }
    }

    /// An instantiation that renames types.
    pub fn renaming(names: impl IntoIterator<Item = (Word, syn::Ident)>) -> Self {
        let types = names
            .into_iter()
            .map(|(from, to)| (from, syn::parse_quote!(#to)));
        Self {
            types: types.collect(),
            ..Self::default()
        }
    }

    /// Combined with the instantiation of an inner scope.
    pub fn and(&self, inner: &Self) -> Self {
        let mut all = self.clone();
        all.types.extend(inner.types.clone());
        all.consts.extend(inner.consts.clone());
        all.turbofish = inner.turbofish.clone();
        all
    }

    /// Instantiates a type whose value is stored: every lifetime in it becomes `'static`.
    pub fn instantiate(&self, ty: &syn::Type) -> syn::Type {
        let mut ty = ty.clone();
        Instantiate(self).visit_type_mut(&mut ty);
        ty
    }

    /// Instantiates a parameter type: a reference in it lives for the call only.
    pub fn instantiate_param(&self, ty: &syn::Type) -> syn::Type {
        match ty {
            syn::Type::Paren(inner) => self.instantiate_param(&inner.elem),
            syn::Type::Group(inner) => self.instantiate_param(&inner.elem),
            syn::Type::Reference(reference) if !self.outlives(reference) => {
                let mut reference = reference.clone();
                reference.lifetime = None;
                Instantiate(self).visit_type_mut(&mut reference.elem);
                syn::Type::Reference(reference)
            }
            _ => self.instantiate(ty),
        }
    }

    fn outlives(&self, reference: &syn::TypeReference) -> bool {
        let name = reference
            .lifetime
            .as_ref()
            .map(|lifetime| Word::of(&lifetime.ident));
        name.is_some_and(|name| name == "static" || self.lifetimes.contains(&name))
    }

    /// Substitutes the parameters in an expression.
    pub fn expr(&self, text: &str) -> String {
        let types = self
            .types
            .iter()
            .map(|(name, ty)| (name, format!("<{}>", ty.to_token_stream())));
        let consts = self
            .consts
            .iter()
            .map(|(name, value)| (name, value.to_token_stream().to_string()));
        types
            .chain(consts)
            .fold(text.to_string(), |text, (name, to)| {
                renamed(&text, name, &to)
            })
    }
}

/// The bounds on a parameter, both inline and in the `where` clause.
pub fn bounds_on(generics: &syn::Generics, param: &syn::TypeParam) -> Vec<syn::TypeParamBound> {
    let mut all: Vec<syn::TypeParamBound> = param.bounds.iter().cloned().collect();
    for predicate in generics
        .where_clause
        .iter()
        .flat_map(|clause| &clause.predicates)
    {
        if let syn::WherePredicate::Type(of) = predicate
            && matches!(&of.bounded_ty, syn::Type::Path(ty) if ty.path.get_ident().is_some_and(|name| Word::of(name) == Word::of(&param.ident)))
        {
            all.extend(of.bounds.iter().cloned());
        }
    }
    all
}

/// A type that satisfies all the bounds; `Err` with the first bound for which none is known.
pub fn type_for(bounds: &[syn::TypeParamBound]) -> Result<syn::Type, String> {
    let mut only: Option<syn::Type> = None;
    for bound in bounds {
        let syn::TypeParamBound::Trait(of) = bound else {
            continue;
        };
        let none = || Err(bound.to_token_stream().to_string());
        let Some(last) = of.path.segments.last() else {
            return none();
        };
        let first = match &last.arguments {
            syn::PathArguments::AngleBracketed(args) => args.args.first(),
            _ => None,
        };
        let ty: syn::Type = match (Word::of(&last.ident).key(), first) {
            (
                "Send" | "Sync" | "Sized" | "Unpin" | "Copy" | "Clone" | "Debug" | "Display"
                | "Default" | "PartialEq" | "Eq" | "PartialOrd" | "Ord" | "Hash" | "ToString",
                None,
            ) => continue,
            ("Fn" | "FnMut" | "FnOnce", _) => syn::parse_quote!(impl #of),
            ("Into", Some(syn::GenericArgument::Type(ty))) => ty.clone(),
            ("AsRef", Some(syn::GenericArgument::Type(syn::Type::Path(ty))))
                if is_name(&ty.path, "str") =>
            {
                syn::parse_quote!(::std::string::String)
            }
            ("IntoIterator", Some(syn::GenericArgument::AssocType(item)))
                if Word::of(&item.ident) == "Item" =>
            {
                let ty = &item.ty;
                syn::parse_quote!(::std::vec::Vec<#ty>)
            }
            _ => return none(),
        };
        if only.replace(ty).is_some() {
            return none();
        }
    }
    let asks = |name: &str| bounds.iter().any(|bound| is_trait(bound, name));
    let is_text = (asks("Display") || asks("ToString")) && !asks("Copy");
    Ok(only.unwrap_or_else(|| {
        if is_text {
            syn::parse_quote!(::std::string::String)
        } else {
            syn::parse_quote!(::core::primitive::u64)
        }
    }))
}

fn is_trait(bound: &syn::TypeParamBound, name: &str) -> bool {
    let syn::TypeParamBound::Trait(bound) = bound else {
        return false;
    };
    bound
        .path
        .segments
        .last()
        .is_some_and(|last| Word::of(&last.ident) == name)
}

struct Instantiate<'a>(&'a Instantiation);

impl Instantiate<'_> {
    fn constant(&self, path: &syn::Path) -> Option<syn::Expr> {
        path.get_ident()
            .and_then(|name| self.0.consts.get(&Word::of(name)))
            .cloned()
    }
}

impl VisitMut for Instantiate<'_> {
    fn visit_type_mut(&mut self, ty: &mut syn::Type) {
        if let syn::Type::Path(path) = ty
            && path.qself.is_none()
            && let Some(name) = path.path.get_ident()
            && let Some(to) = self.0.types.get(&Word::of(name))
        {
            *ty = to.clone();
            return;
        }
        if let syn::Type::Reference(reference) = ty {
            reference.lifetime = Some(syn::parse_quote!('static));
        }
        visit_mut::visit_type_mut(self, ty);
    }

    fn visit_generic_argument_mut(&mut self, arg: &mut syn::GenericArgument) {
        if let syn::GenericArgument::Type(syn::Type::Path(path)) = arg
            && let Some(value) = self.constant(&path.path)
        {
            *arg = syn::GenericArgument::Const(value);
            return;
        }
        visit_mut::visit_generic_argument_mut(self, arg);
    }

    fn visit_expr_mut(&mut self, expr: &mut syn::Expr) {
        if let syn::Expr::Path(path) = expr
            && let Some(value) = self.constant(&path.path)
        {
            *expr = value;
        }
    }

    fn visit_lifetime_mut(&mut self, of: &mut syn::Lifetime) {
        *of = syn::parse_quote!('static);
    }

    /// A reference parameter of a function type lives for the call only.
    fn visit_parenthesized_generic_arguments_mut(
        &mut self,
        args: &mut syn::ParenthesizedGenericArguments,
    ) {
        for input in &mut args.inputs {
            *input = self.0.instantiate_param(input);
        }
        if let syn::ReturnType::Type(_, ty) = &mut args.output {
            // A return type that borrows from the parameters cannot be generated.
            if !matches!(&**ty, syn::Type::Reference(_)) {
                self.visit_type_mut(ty);
            }
        }
    }
}
