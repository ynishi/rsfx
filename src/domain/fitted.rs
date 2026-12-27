//! What stands for the parameters of generic code where `rsfx test` tries it: a type of the
//! standard library that is all its bounds ask for, and `'static` for every lifetime.

use std::collections::{BTreeMap, BTreeSet};

use quote::ToTokens;
use syn::visit_mut::{self, VisitMut};

use crate::domain::lower::renamed;

#[derive(Clone, Default)]
pub struct Fitted {
    types: BTreeMap<String, syn::Type>,
    consts: BTreeMap<String, syn::Expr>,
    /// The lifetimes that a value outlives the call by: those of an `impl`.
    lifetimes: BTreeSet<String>,
    /// `::<u64, _>`
    pub given: String,
}

impl Fitted {
    /// `Err` with why there is none for some parameter.
    pub fn of(generics: &syn::Generics) -> Result<Self, String> {
        let mut fitted = Self::default();
        let mut given = Vec::new();
        for param in &generics.params {
            match param {
                syn::GenericParam::Lifetime(param) => {
                    fitted.lifetimes.insert(param.lifetime.ident.to_string());
                }
                syn::GenericParam::Const(param) => {
                    let is_bool =
                        matches!(&param.ty, syn::Type::Path(ty) if ty.path.is_ident("bool"));
                    let value: syn::Expr = if is_bool {
                        syn::parse_quote!(true)
                    } else {
                        syn::parse_quote!(3)
                    };
                    given.push(value.to_token_stream().to_string());
                    fitted.consts.insert(param.ident.to_string(), value);
                }
                syn::GenericParam::Type(param) => {
                    let name = param.ident.to_string();
                    let ty = type_for(&bounds_on(generics, param)).map_err(|bound| {
                        format!("it is generic, and there is no type to try as `{name}: {bound}`")
                    })?;
                    given.push(match &ty {
                        // Its type has no name.
                        syn::Type::ImplTrait(_) => "_".to_string(),
                        ty => ty.to_token_stream().to_string(),
                    });
                    fitted.types.insert(name, ty);
                }
            }
        }
        // One may ask for what another stands for: `F: Fn(&T) -> bool`.
        let others = fitted.clone();
        for (_, ty) in fitted
            .types
            .iter_mut()
            .filter(|(_, ty)| matches!(ty, syn::Type::ImplTrait(_)))
        {
            let mut others = others.clone();
            others
                .types
                .retain(|_, ty| !matches!(ty, syn::Type::ImplTrait(_)));
            Fit(&others).visit_type_mut(ty);
        }
        if !given.is_empty() {
            fitted.given = format!("::<{}>", given.join(", "));
        }
        Ok(fitted)
    }

    /// The same for an `impl`, whose type is written out: a function has none.
    pub fn of_impl(generics: &syn::Generics) -> Result<Self, String> {
        let fitted = Self::of(generics)?;
        let function = fitted
            .types
            .iter()
            .find(|(_, ty)| matches!(ty, syn::Type::ImplTrait(_)));
        match function {
            Some((name, _)) => Err(format!(
                "it is generic, and `{name}` is a function, whose type has no name"
            )),
            None => Ok(fitted),
        }
    }

    /// Other names for types.
    pub fn names(names: impl IntoIterator<Item = (String, syn::Ident)>) -> Self {
        let types = names
            .into_iter()
            .map(|(from, to)| (from, syn::parse_quote!(#to)));
        Self {
            types: types.collect(),
            ..Self::default()
        }
    }

    /// With those of an inner scope.
    pub fn and(&self, inner: &Self) -> Self {
        let mut all = self.clone();
        all.types.extend(inner.types.clone());
        all.consts.extend(inner.consts.clone());
        all.given = inner.given.clone();
        all
    }

    /// A type that is held: every lifetime in it is `'static`.
    pub fn held(&self, ty: &syn::Type) -> syn::Type {
        let mut ty = ty.clone();
        Fit(self).visit_type_mut(&mut ty);
        ty
    }

    /// The type of an argument: what is lent there is lent for the call.
    pub fn taken(&self, ty: &syn::Type) -> syn::Type {
        match ty {
            syn::Type::Paren(inner) => self.taken(&inner.elem),
            syn::Type::Group(inner) => self.taken(&inner.elem),
            syn::Type::Reference(lent) if !self.outlives(lent) => {
                let mut lent = lent.clone();
                lent.lifetime = None;
                Fit(self).visit_type_mut(&mut lent.elem);
                syn::Type::Reference(lent)
            }
            _ => self.held(ty),
        }
    }

    fn outlives(&self, lent: &syn::TypeReference) -> bool {
        let name = lent
            .lifetime
            .as_ref()
            .map(|lifetime| lifetime.ident.to_string());
        name.is_some_and(|name| name == "static" || self.lifetimes.contains(&name))
    }

    /// An expression that may speak of the parameters.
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

/// The bounds on a parameter, where it stands and in the `where`.
pub fn bounds_on(generics: &syn::Generics, param: &syn::TypeParam) -> Vec<syn::TypeParamBound> {
    let mut all: Vec<syn::TypeParamBound> = param.bounds.iter().cloned().collect();
    for predicate in generics
        .where_clause
        .iter()
        .flat_map(|clause| &clause.predicates)
    {
        if let syn::WherePredicate::Type(of) = predicate
            && matches!(&of.bounded_ty, syn::Type::Path(ty) if ty.path.is_ident(&param.ident))
        {
            all.extend(of.bounds.iter().cloned());
        }
    }
    all
}

/// A type that is all of this; `Err` with the first bound none is known for.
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
        let ty: syn::Type = match (last.ident.to_string().as_str(), first) {
            (
                "Send" | "Sync" | "Sized" | "Unpin" | "Copy" | "Clone" | "Debug" | "Display"
                | "Default" | "PartialEq" | "Eq" | "PartialOrd" | "Ord" | "Hash" | "ToString",
                None,
            ) => continue,
            ("Fn" | "FnMut" | "FnOnce", _) => syn::parse_quote!(impl #of),
            ("Into", Some(syn::GenericArgument::Type(ty))) => ty.clone(),
            ("AsRef", Some(syn::GenericArgument::Type(syn::Type::Path(ty))))
                if ty.path.is_ident("str") =>
            {
                syn::parse_quote!(String)
            }
            ("IntoIterator", Some(syn::GenericArgument::AssocType(item)))
                if item.ident == "Item" =>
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
            syn::parse_quote!(String)
        } else {
            syn::parse_quote!(u64)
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
        .is_some_and(|last| last.ident == name)
}

struct Fit<'a>(&'a Fitted);

impl Fit<'_> {
    fn constant(&self, path: &syn::Path) -> Option<syn::Expr> {
        path.get_ident()
            .and_then(|name| self.0.consts.get(&name.to_string()))
            .cloned()
    }
}

impl VisitMut for Fit<'_> {
    fn visit_type_mut(&mut self, ty: &mut syn::Type) {
        if let syn::Type::Path(path) = ty
            && path.qself.is_none()
            && let Some(name) = path.path.get_ident()
            && let Some(to) = self.0.types.get(&name.to_string())
        {
            *ty = to.clone();
            return;
        }
        if let syn::Type::Reference(lent) = ty {
            lent.lifetime = Some(syn::parse_quote!('static));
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

    /// What a function takes is lent to it for the call alone.
    fn visit_parenthesized_generic_arguments_mut(
        &mut self,
        args: &mut syn::ParenthesizedGenericArguments,
    ) {
        for input in &mut args.inputs {
            *input = self.0.taken(input);
        }
        if let syn::ReturnType::Type(_, ty) = &mut args.output {
            // One that lends from what it takes cannot be made.
            if !matches!(&**ty, syn::Type::Reference(_)) {
                self.visit_type_mut(ty);
            }
        }
    }
}
