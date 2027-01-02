//! What the types and the traits of a program have ([`TypeFacts`]): of each, the functions that
//! its `impl`s declare, the traits that it implements, what it dereferences to and what its derive
//! macros give it. That of a body and that of the modules are collected by one [`Collector`].
//!
//! ```text
//! the items of a body    --\
//!                           --> Collector --> TypeFacts
//! the items of the modules -/
//! ```
#![allow(dead_code)]

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use proc_macro2::Ident;
use quote::ToTokens;
use syn::visit::{self, Visit};

use crate::domain::ast::{Item, Program};
use crate::domain::cfg_doubt::is_builtin_attr_path;
use crate::domain::generated_items::{CallPosition, CodeText, GeneratedItem, generated_at};
use crate::domain::macros::BodyCalls;
use crate::domain::scopes::{Namespace, Scopes};
use crate::domain::symbols::{
    Fields, Found, Home, Symbols, Ty, idents_of, is_for_any_type, is_std, names_of, submodule,
    type_params,
};
use crate::domain::trait_impls::{derived_methods, derives_in, may_derive_clone};
use crate::domain::word::Word;

/// What the types and the traits of a body, or of the modules, have.
#[derive(Clone, Default)]
pub(crate) struct TypeFacts {
    /// The names of the functions of every `impl`, for a type of which it is not known which one of
    /// the body it is.
    pub(crate) names: BTreeSet<Word>,
    /// What each type and each trait of the body has, by its [`Home::Body`], and what is declared
    /// for a type or a trait of a module, by its [`Home::Own`].
    pub(crate) of: HashMap<Home, Declared>,
    /// What every type has: the `impl<T> Trait for T`.
    pub(crate) of_any: Declared,
    /// The `impl<T> Trait for T`, each with what `T` must be.
    pub(crate) blankets: Vec<Blanket>,
    /// Each `impl` of a trait. The same one may be here more than once if a macro call is read more
    /// than once.
    pub(crate) impls: Vec<TraitImpl>,
    /// Whether a macro call among the items of the modules, or for the facts of bodies in one of
    /// them, was not expanded: it may give a type an `impl` that is not known.
    pub(crate) has_unexpanded: bool,
}

/// An `impl Trait for Type`.
#[derive(Clone)]
pub(crate) struct TraitImpl {
    pub(crate) of_trait: Ty,
    /// The type, with each type parameter of the `impl` in it as [`Ty::param`].
    pub(crate) of: Ty,
    /// Whether the trait has arguments there, as in `impl Trait<u8> for Type`: a type may then have
    /// several `impl`s of the trait.
    pub(crate) has_args: bool,
}

/// An `impl<T> Trait for T`.
#[derive(Clone)]
pub(crate) struct Blanket {
    pub(crate) of_trait: Ty,
    /// The traits that bound `T`.
    pub(crate) bounds: Vec<Ty>,
    /// Whether these are all that it asks for: not if a bound has arguments, or is one of another
    /// type.
    pub(crate) is_whole: bool,
}

#[derive(Clone, Default)]
pub(crate) struct Declared {
    /// Each with whether it takes `self`: only then is it a method.
    pub(crate) functions: BTreeMap<Word, bool>,
    /// The traits that the type implements, or the supertraits of the trait.
    pub(crate) traits: Vec<Ty>,
    /// Those of them that it implements whatever its type arguments are.
    pub(crate) traits_of_each: Vec<Ty>,
    /// What it dereferences to: several, if it depends on the type arguments or on `#[cfg(..)]`.
    pub(crate) targets: Vec<Parametric>,
    pub(crate) is_trait: bool,
    /// Whether the attributes of the type may give it an `impl Clone`, which clones each field.
    pub(crate) derives_clone: bool,
    /// The methods that the derive macros of the standard library give to it.
    pub(crate) derived: BTreeSet<&'static str>,
    /// Whether the attributes of the type may give it an `impl Deref`.
    pub(crate) may_deref: bool,
    /// Whether they may give it methods that are not known ([`may_add_methods`]).
    pub(crate) may_be_extended: bool,
    /// Whether a macro call among the members of an `impl` for it was not expanded: the `impl` may
    /// have functions that are not known, also one in the place of a default method.
    pub(crate) has_unexpanded_members: bool,
    /// Its fields, of all variants for an `enum`.
    pub(crate) fields: Vec<LocalField>,
    /// The traits that its attributes derive, by the names of the derive macros.
    pub(crate) derived_traits: BTreeSet<Word>,
    /// For a trait: where `Self` is in the signature of each of its functions.
    pub(crate) signatures: BTreeMap<Word, SelfIn>,
}

/// A type that is written with the type parameters of another one: the `Target` of an
/// `impl Deref for ..`, or the type of a field.
#[derive(Clone)]
pub(crate) struct Parametric {
    /// Each type parameter in it is a [`Ty::param`].
    ty: Ty,
    /// The type arguments of the other type: the name of each that is a type parameter
    /// ([`Ty::param`]), and an empty text for another one.
    params: Vec<Word>,
}

/// A field of a type of the body.
#[derive(Clone)]
pub(crate) struct LocalField {
    /// With its owner, as in `Name.field` and `Enum::Variant.0`.
    shown: String,
    ty: Parametric,
}

/// Where `Self` is in the signature of a function of a trait.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct SelfIn {
    /// The parameters that are `Self`, each by its position among the arguments of a call by a
    /// path (the receiver is the first), with the number of references around `Self`.
    pub(crate) params: Vec<(usize, usize)>,
    /// Whether the return type is exactly `Self`.
    pub(crate) returns: bool,
    /// Whether `Self` is the return type or a part of it, as in `Option<Self>`. An associated type
    /// (`Self::Item`) does not tell what `Self` is.
    pub(crate) is_in_return: bool,
}

/// Finds `Self` in a type.
#[derive(Default)]
struct FindSelf(bool);

impl<'ast> Visit<'ast> for FindSelf {
    fn visit_type_path(&mut self, ty: &'ast syn::TypePath) {
        self.0 |= ty.qself.is_none() && ty.path.is_ident("Self");
        visit::visit_type_path(self, ty);
    }
}

impl SelfIn {
    fn of(sig: &syn::Signature) -> Self {
        fn references(ty: &syn::Type) -> Option<usize> {
            match ty {
                syn::Type::Reference(ty) => references(&ty.elem).map(|count| count + 1),
                syn::Type::Path(ty) if ty.qself.is_none() && ty.path.is_ident("Self") => Some(0),
                _ => None,
            }
        }
        let params = sig.inputs.iter().enumerate();
        let params = params.filter_map(|(at, input)| {
            let count = match input {
                syn::FnArg::Receiver(this) => {
                    let by_reference = usize::from(this.reference.is_some());
                    match this.colon_token {
                        Some(_) => references(&this.ty)?,
                        None => by_reference,
                    }
                }
                syn::FnArg::Typed(param) => references(&param.ty)?,
            };
            Some((at, count))
        });
        let returns = match &sig.output {
            syn::ReturnType::Type(_, ty) => references(ty) == Some(0),
            syn::ReturnType::Default => false,
        };
        let mut in_return = FindSelf::default();
        in_return.visit_return_type(&sig.output);
        Self {
            params: params.collect(),
            returns,
            is_in_return: in_return.0,
        }
    }
}

impl TypeFacts {
    /// What the types and the traits of the modules of an expanded program have.
    pub(crate) fn of_program(program: &Program, symbols: &Symbols) -> Self {
        let mut facts = Self::default();
        facts.add_module(program, "", symbols);
        facts
    }

    fn add_module(&mut self, program: &Program, module: &str, symbols: &Symbols) {
        for item in &program.items {
            // What cannot be parsed is reported elsewhere.
            let texts: Vec<String> = match item {
                Item::RawRust { text, .. } => vec![text.clone()],
                Item::EffectTrait(decl) => vec![decl.raw_trait.clone()],
                Item::LinearStruct(decl, _) | Item::EffectStruct(decl) => {
                    vec![decl.raw_struct.clone()]
                }
                Item::ImplBlock(block) => {
                    let members = block.raw_items.iter().map(|member| member.text.as_str());
                    let members: Vec<&str> = members.collect();
                    vec![format!("{} {{ {} }}", block.header, members.join("\n"))]
                }
                Item::ModInline { name, program, .. } => {
                    self.add_module(program, &submodule(module, name.key()), symbols);
                    continue;
                }
                _ => continue,
            };
            for text in texts {
                let Ok(file) = syn::parse_str::<syn::File>(&text) else {
                    continue;
                };
                let calls = CodeText::Body(Rc::new(BodyCalls::default()));
                let mut scopes = Scopes::new(symbols, module, calls);
                let mut collector = Collector {
                    facts: self,
                    scopes: &mut scopes,
                };
                for item in &file.items {
                    // The program is expanded: a call that is left here could not be.
                    if let syn::Item::Macro(call) = item
                        && call.ident.is_none()
                    {
                        collector.facts.has_unexpanded = true;
                    }
                    if !matches!(item, syn::Item::Mod(_) | syn::Item::Macro(_)) {
                        collector.declare(item);
                    }
                }
            }
        }
    }

    /// Adds what a body declares for the types of the modules: the functions of its `impl`s for them,
    /// and the traits of the modules, or of another crate, that they implement there.
    pub(crate) fn add_from_body(&mut self, body: &Self) {
        let is_outside = |of: &&Ty| !matches!(of.home, Home::Body { .. });
        for (home, added) in &body.of {
            if !matches!(home, Home::Own { .. }) {
                continue;
            }
            let declared = self.of.entry(home.clone()).or_default();
            declared.add_functions(added.functions.clone());
            declared.has_unexpanded_members |= added.has_unexpanded_members;
            let traits = added.traits.iter().filter(is_outside);
            declared.traits.extend(traits.cloned());
            let of_each = added.traits_of_each.iter().filter(is_outside);
            declared.traits_of_each.extend(of_each.cloned());
        }
        let blankets = body.blankets.iter();
        let blankets = blankets.filter(|one| is_outside(&&one.of_trait));
        self.blankets.extend(blankets.cloned());
        let impls = body.impls.iter();
        let impls = impls.filter(|one| is_outside(&&one.of_trait) && is_outside(&&one.of));
        self.impls.extend(impls.cloned());
    }

    /// What the type or the trait of the body that is declared at `of` has by a name. If
    /// `takes_self`, only methods count. `provided` returns what the modules provide by the name for
    /// a type that implements these traits of theirs, or for a trait with these supertraits (then
    /// its second argument is true).
    pub(crate) fn find<T>(
        &self,
        of: &Home,
        name: &Word,
        takes_self: bool,
        provided: impl FnOnce(&[Ty], bool) -> Option<T>,
    ) -> Member<T> {
        let is_trait = self.of.get(of).is_some_and(|own| own.is_trait);
        let Some(traits) = self.traits_outside(of, name, takes_self, is_trait) else {
            return Member::InBody;
        };
        provided(&traits, is_trait).map_or(Member::Unknown, Member::Provided)
    }

    /// Whether an `impl` of the body declares a method `name` of the type at `of`, one of the body
    /// or of a module.
    pub(crate) fn declares_method(&self, of: &Home, name: &Word) -> bool {
        let function = self.of.get(of).and_then(|own| own.functions.get(name));
        function.is_some_and(|is_method| *is_method)
    }

    /// What a derived clone of a value of this type of the body clones: each field, as shown in a
    /// message, with its type. Nothing if the type does not derive `Clone`.
    pub(crate) fn cloned_fields(&self, ty: &Ty) -> Vec<(String, Ty)> {
        let declared = self.of.get(&ty.home).filter(|own| own.derives_clone);
        let fields = declared.into_iter().flat_map(|own| &own.fields);
        fields
            .map(|field| (field.shown.clone(), field.ty.for_value(ty)))
            .collect()
    }

    /// The types of the fields of a tuple variant in a value of this type of the body (`None`: it
    /// is no `enum` that has such a variant with fields).
    pub(crate) fn fields_of_variant(&self, ty: &Ty, variant: &Word) -> Option<Vec<Option<Ty>>> {
        let Home::Body { name, .. } = &ty.home else {
            return None;
        };
        let fields = &self.of.get(&ty.home)?.fields;
        let owner = format!("{}::{}.", name.written(), variant.written());
        let fields = fields
            .iter()
            .filter(|field| field.shown.starts_with(&owner));
        let fields = fields.map(|field| {
            let of = field.ty.for_value(ty);
            Some(if ty.by_ref { of.referenced() } else { of })
        });
        let fields: Vec<Option<Ty>> = fields.collect();
        (!fields.is_empty()).then_some(fields)
    }

    /// Whether the attributes of this type of the body may give it an `impl Clone`.
    pub(crate) fn derives_clone(&self, ty: &Ty) -> bool {
        self.of.get(&ty.home).is_some_and(|own| own.derives_clone)
    }

    /// The type that a value of this type of the body dereferences to (`None`: it does not implement
    /// `Deref`).
    pub(crate) fn target_of(&self, ty: &Ty) -> Option<Ty> {
        match self.of.get(&ty.home)?.targets.as_slice() {
            [] => None,
            [target] => Some(target.for_value(ty)),
            _ => Some(Ty::unknown()),
        }
    }

    /// The traits of the modules that a type of the body implements, or that are supertraits of a
    /// trait of the body (`None`: the body declares a function `name` of the type or the trait).
    fn traits_outside(
        &self,
        of: &Home,
        name: &Word,
        takes_self: bool,
        is_trait: bool,
    ) -> Option<Vec<Ty>> {
        let mut outside = Vec::new();
        let mut followed = HashSet::new();
        let first = self.of.get(of).into_iter().chain([&self.of_any]);
        let mut left: Vec<(&Declared, bool)> = first.map(|one| (one, true)).collect();
        while let Some((declared, is_first)) = left.pop() {
            let function = declared.functions.get(name);
            if function.is_some_and(|is_method| *is_method || !takes_self) {
                return None;
            }
            for one in &declared.traits {
                let Home::Body { .. } = &one.home else {
                    // A type has an `impl` of its own for each supertrait of its traits.
                    if is_first || is_trait {
                        outside.push(one.clone());
                    }
                    continue;
                };
                if followed.insert(&one.home) {
                    left.extend(self.of.get(&one.home).map(|declared| (declared, false)));
                }
            }
        }
        Some(outside)
    }
}

impl Declared {
    fn add_functions(&mut self, functions: BTreeMap<Word, bool>) {
        for (name, is_method) in functions {
            *self.functions.entry(name).or_default() |= is_method;
        }
    }

    /// Adds a `Target`, unless it is there: the same `impl` may be read more than once.
    fn add_target(&mut self, target: Parametric) {
        if !self.targets.iter().any(|held| held.is_same(&target)) {
            self.targets.push(target);
        }
    }

    /// Adds a field, unless it is there: the same declaration may be read more than once.
    fn add_field(&mut self, field: LocalField) {
        let is_same = |held: &LocalField| held.shown == field.shown && held.ty.is_same(&field.ty);
        if !self.fields.iter().any(is_same) {
            self.fields.push(field);
        }
    }
}

impl Parametric {
    /// The `Target` of an `impl Deref for ..` with these members, as written. `of` is the type that
    /// it is for, as [`Scopes::owner_in_impl`] has it.
    fn target_of_impl(block: &syn::ItemImpl, members: &[&syn::ImplItem], of: &Ty) -> Self {
        let written = members.iter().find_map(|item| match item {
            syn::ImplItem::Type(item) if Word::of(&item.ident) == "Target" => {
                Some(Ty::full(&item.ty))
            }
            _ => None,
        });
        let written = written.unwrap_or_else(Ty::unknown);
        let args = of.args.iter();
        Self {
            ty: written.mark_params(&type_params(&block.generics)),
            params: args
                .map(|arg| match arg.param_name() {
                    Some(_) => arg.name.clone(),
                    None => Word::from_source(""),
                })
                .collect(),
        }
    }

    fn unknown() -> Self {
        Self {
            ty: Ty::unknown(),
            params: Vec::new(),
        }
    }

    /// The type that it is for a value of the type `of`. A type argument that is not known gives an
    /// unknown type.
    pub(crate) fn for_value(&self, of: &Ty) -> Ty {
        self.ty.clone().with_args(&self.params, &of.args, true)
    }

    fn is_same(&self, other: &Self) -> bool {
        self.params == other.params && is_same_type(&self.ty, &other.ty)
    }
}

/// Whether an `impl` for the type `of`, as [`Scopes::owner_in_impl`] has it, is for each value of the
/// type: no bound and no type argument narrows it.
fn is_for_each_value(item: &syn::ItemImpl, of: &Ty) -> bool {
    let asks_nothing = |bound: &syn::TypeParamBound| match bound {
        syn::TypeParamBound::Trait(bound) => {
            matches!(bound.modifier, syn::TraitBoundModifier::Maybe(_))
        }
        _ => true,
    };
    let mut params = item.generics.type_params();
    let given = of.args.iter().filter(|arg| arg.param_name().is_some());
    let given: BTreeSet<&Word> = given.map(|arg| &arg.name).collect();
    item.generics.where_clause.is_none()
        && params.all(|param| param.bounds.iter().all(asks_nothing))
        && given.len() == of.args.len()
}

/// Whether the last segment of a path has arguments other than lifetimes.
fn has_args(path: &syn::Path) -> bool {
    path.segments.last().is_some_and(|last| {
        let syn::PathArguments::AngleBracketed(all) = &last.arguments else {
            return false;
        };
        let mut all = all.args.iter();
        all.any(|arg| !matches!(arg, syn::GenericArgument::Lifetime(_)))
    })
}

/// Whether an attribute of a type may give it methods: one that is built into neither rustc nor
/// rsfx, or a derive macro that is none of the standard library.
fn may_add_methods(meta: &syn::Meta) -> bool {
    type Metas = syn::punctuated::Punctuated<syn::Meta, syn::Token![,]>;
    let is_of_other = |path: &Vec<Word>| {
        let is_of_std = path.split_last().is_some_and(|(name, of)| {
            of.first().is_none_or(|root| is_std(root.key()))
                && derived_methods(name.key()).is_some()
        });
        !is_of_std
    };
    if !is_builtin_attr_path(meta.path()) || derives_in(meta).iter().any(is_of_other) {
        return true;
    }
    // Those that a `cfg_attr` gives, which follow its predicate.
    let syn::Meta::List(list) = meta else {
        return false;
    };
    list.path.is_ident("cfg_attr")
        && list
            .parse_args_with(Metas::parse_terminated)
            .is_ok_and(|given| given.iter().skip(1).any(may_add_methods))
}

/// The name of a function, with whether it takes `self`.
fn named_function(sig: &syn::Signature) -> (Word, bool) {
    (Word::of(&sig.ident), sig.receiver().is_some())
}

/// A type as written, by the segments of its path.
pub(crate) fn written(path: Vec<Word>) -> Ty {
    let name = path.last().map_or("", Word::written).to_string();
    Ty::placed(&name, Vec::new(), Home::Written(path))
}

/// Which function a type of a body has by a name.
pub(crate) enum Member<T> {
    /// One that the body declares.
    InBody,
    /// What the modules provide.
    Provided(T),
    /// None that is known: the type may dereference to another one, for example.
    Unknown,
}

/// Adds what the items of a text declare.
pub(crate) struct Collector<'s, 'a> {
    pub(crate) facts: &'s mut TypeFacts,
    /// The scopes around the current place, in the text.
    pub(crate) scopes: &'s mut Scopes<'a>,
}

impl Collector<'_, '_> {
    /// Adds the members of the types that a macro call declares around it.
    pub(crate) fn declare_generated(&mut self, call: &syn::Macro, position: CallPosition) {
        for (item, text) in generated_at(call, position, self.scopes.text()).items {
            if let GeneratedItem::Item(item) = item {
                let outer = self.scopes.in_text(text);
                self.declare(&item);
                self.scopes.in_text(outer);
            }
        }
    }

    /// Adds the members that an item declares: its `{`s are those of another text.
    pub(crate) fn declare(&mut self, item: &syn::Item) {
        match item {
            syn::Item::Struct(item) => self.declare_struct(item),
            syn::Item::Enum(item) => self.declare_enum(item),
            syn::Item::Union(item) => self.declare_union(item),
            syn::Item::Impl(item) => self.declare_impl(item),
            syn::Item::Trait(item) => self.declare_trait(item),
            syn::Item::Mod(syn::ItemMod {
                content: Some((_, items)),
                ..
            }) => {
                let inside = self.scopes.items_of_module(items);
                self.scopes.enter(&inside, 0);
                items.iter().for_each(|item| self.declare(item));
                self.scopes.leave();
            }
            syn::Item::Macro(item) => self.declare_generated(&item.mac, CallPosition::Module),
            _ => {}
        }
    }

    /// The members that the macro calls among those of an `impl` or a trait generate.
    fn generated_members<'t>(
        &self,
        calls: impl Iterator<Item = &'t syn::Macro>,
        position: CallPosition,
    ) -> Vec<GeneratedItem> {
        let text = self.scopes.text();
        let all = calls.flat_map(|call| generated_at(call, position, text).items);
        all.map(|(item, _)| item).collect()
    }

    pub(crate) fn declare_struct(&mut self, item: &syn::ItemStruct) {
        let fields = [(Word::of(&item.ident).written().to_string(), &item.fields)];
        self.add_type(&item.ident, &item.attrs, &item.generics, fields);
    }

    pub(crate) fn declare_enum(&mut self, item: &syn::ItemEnum) {
        let variants = item.variants.iter();
        let fields = variants.map(|one| {
            let owner = format!(
                "{}::{}",
                Word::of(&item.ident).written(),
                Word::of(&one.ident).written()
            );
            (owner, &one.fields)
        });
        self.add_type(&item.ident, &item.attrs, &item.generics, fields);
    }

    pub(crate) fn declare_union(&mut self, item: &syn::ItemUnion) {
        let fields = syn::Fields::Named(item.fields.clone());
        let fields = [(Word::of(&item.ident).written().to_string(), &fields)];
        self.add_type(&item.ident, &item.attrs, &item.generics, fields);
    }

    pub(crate) fn declare_impl(&mut self, item: &syn::ItemImpl) {
        let calls = item.items.iter().filter_map(|item| match item {
            syn::ImplItem::Macro(item) => Some(&item.mac),
            _ => None,
        });
        // A call that gives nothing could not be expanded, as far as it is known.
        let text = self.scopes.text();
        let generated = calls.map(|call| generated_at(call, CallPosition::Impl, text));
        let (mut given, mut has_unexpanded_members) = (Vec::new(), false);
        for one in generated {
            has_unexpanded_members |= one.items.is_empty() || !one.unexpanded.is_empty();
            given.extend(one.items);
        }
        let generated: Vec<GeneratedItem> = given.into_iter().map(|(item, _)| item).collect();
        // What is still a call among them is one of a macro that is not known.
        has_unexpanded_members |= generated
            .iter()
            .any(|item| matches!(item, GeneratedItem::Impl(syn::ImplItem::Macro(_))));
        let generated = generated.iter().filter_map(|item| match item {
            GeneratedItem::Impl(item) => Some(item),
            _ => None,
        });
        let members: Vec<&syn::ImplItem> = item.items.iter().chain(generated).collect();
        let of_trait = item.trait_.as_ref().map(|(_, path, _)| self.resolved(path));
        let functions = members.iter().filter_map(|item| match item {
            syn::ImplItem::Fn(item) => Some(named_function(&item.sig)),
            _ => None,
        });
        let functions: BTreeMap<Word, bool> = functions.collect();
        self.facts.names.extend(functions.keys().cloned());
        let of = self.scopes.owner_in_impl(item, None);
        if is_for_any_type(item)
            && let Some(of_trait) = &of_trait
        {
            let (bounds, is_whole) = self.bounds_of_param(item, &of);
            let blanket = Blanket {
                of_trait: of_trait.clone(),
                bounds,
                is_whole,
            };
            self.facts.blankets.push(blanket);
        }
        if let Some(((_, path, _), of_trait)) = item.trait_.as_ref().zip(of_trait.as_ref()) {
            self.facts.impls.push(TraitImpl {
                of_trait: of_trait.clone(),
                of: of.clone(),
                has_args: has_args(path),
            });
        }
        let is_of_each = is_for_each_value(item, &of);
        let deref = item.trait_.as_ref();
        let deref = deref.filter(|(_, path, _)| self.is_std_deref(path));
        let target = deref.map(|_| {
            let written = Parametric::target_of_impl(item, &members, &of);
            Parametric {
                ty: self.scopes.resolve_type(written.ty, Some(&of)),
                ..written
            }
        });
        let declared = if is_for_any_type(item) {
            Some(&mut self.facts.of_any)
        } else if let Home::Body { .. } | Home::Own { .. } = of.home {
            Some(self.facts.of.entry(of.home).or_default())
        } else {
            None
        };
        if let Some(declared) = declared {
            declared.add_functions(functions);
            declared.has_unexpanded_members |= has_unexpanded_members;
            // An attribute macro may add methods to the `impl`.
            let mut attrs = item.attrs.iter();
            declared.may_be_extended |= attrs.any(|attr| may_add_methods(&attr.meta));
            if is_of_each {
                declared.traits_of_each.extend(of_trait.clone());
            }
            declared.traits.extend(of_trait);
            if let Some(target) = target {
                declared.add_target(target);
            }
        }
    }

    pub(crate) fn declare_trait(&mut self, item: &syn::ItemTrait) {
        let calls = item.items.iter().filter_map(|item| match item {
            syn::TraitItem::Macro(item) => Some(&item.mac),
            _ => None,
        });
        let generated = self.generated_members(calls, CallPosition::Trait);
        let generated = generated.iter().filter_map(|item| match item {
            GeneratedItem::Trait(item) => Some(item),
            _ => None,
        });
        let supertraits = item.supertraits.iter().filter_map(|bound| match bound {
            syn::TypeParamBound::Trait(bound) => Some(self.resolved(&bound.path)),
            _ => None,
        });
        let supertraits: Vec<Ty> = supertraits.collect();
        let is_deref = item.supertraits.iter().any(|bound| match bound {
            syn::TypeParamBound::Trait(bound) => self.is_std_deref(&bound.path),
            _ => false,
        });
        let members = item.items.iter().chain(generated);
        let functions = members.filter_map(|item| match item {
            syn::TraitItem::Fn(item) => Some(named_function(&item.sig)),
            _ => None,
        });
        let of = self.scopes.owner_in_trait(item);
        let declared = self.facts.of.entry(of.home).or_default();
        declared.is_trait = true;
        declared.add_functions(functions.collect());
        for item in &item.items {
            if let syn::TraitItem::Fn(item) = item {
                let name = Word::of(&item.sig.ident);
                declared.signatures.insert(name, SelfIn::of(&item.sig));
            }
        }
        declared.traits_of_each.extend(supertraits.iter().cloned());
        declared.traits.extend(supertraits);
        if is_deref {
            declared.add_target(Parametric::unknown());
        }
    }

    /// The traits that bound the type parameter that an `impl<T> Trait for T` is for, and
    /// [`Blanket::is_whole`].
    fn bounds_of_param(&self, item: &syn::ItemImpl, of: &Ty) -> (Vec<Ty>, bool) {
        let param = of.param_name().unwrap_or(of.name.key());
        // Each list of bounds, with whether it is one of the parameter.
        let inline = item.generics.type_params();
        let inline = inline.map(|one| (Word::of(&one.ident).key() == param, &one.bounds));
        let clauses = item.generics.where_clause.iter();
        let clauses = clauses.flat_map(|clause| &clause.predicates);
        let clauses = clauses.filter_map(|predicate| match predicate {
            syn::WherePredicate::Type(one) => {
                let of = Ty::of(&one.bounded_ty);
                Some((of.name.key() == param && !of.by_ref, &one.bounds))
            }
            _ => None,
        });
        let (mut bounds, mut is_whole) = (Vec::new(), true);
        for (is_of_param, all) in inline.chain(clauses) {
            if !is_of_param {
                is_whole &= all.is_empty();
                continue;
            }
            for bound in all {
                let syn::TypeParamBound::Trait(bound) = bound else {
                    continue;
                };
                // `?Sized` asks for nothing.
                if matches!(bound.modifier, syn::TraitBoundModifier::Maybe(_)) {
                    continue;
                }
                let last = bound.path.segments.last();
                is_whole &= last.is_none_or(|last| last.arguments.is_none());
                bounds.push(self.resolved(&bound.path));
            }
        }
        (bounds, is_whole)
    }

    /// The trait that a path names.
    fn resolved(&self, path: &syn::Path) -> Ty {
        let of_trait = self.scopes.resolve_type(written(names_of(path)), None);
        of_trait.or_of_prelude()
    }

    /// Whether a path of a trait names `Deref` of the standard library.
    fn is_std_deref(&self, path: &syn::Path) -> bool {
        let resolved = self.scopes.resolve(&names_of(path), Namespace::Type);
        let (found, _) = resolved.parts();
        let is_deref = |one: &Found| match one.path.as_slice() {
            [root, module, name] => is_std(root.key()) && module == "ops" && name == "Deref",
            _ => false,
        };
        // A trait of the module shadows what a `use ..::*` imports.
        found.iter().any(is_deref) && !matches!(self.resolved(path).home, Home::Own { .. })
    }

    /// Records the fields of a type that is declared here, each list with the text that names its
    /// owner in a message.
    fn add_type<'f>(
        &mut self,
        name: &Ident,
        attrs: &[syn::Attribute],
        generics: &syn::Generics,
        fields: impl IntoIterator<Item = (String, &'f syn::Fields)>,
    ) {
        let params = type_params(generics);
        let mut of = written(vec![Word::of(name)]);
        of.args = params.iter().map(|param| Ty::param(param.key())).collect();
        let names: Vec<Word> = of.args.iter().map(|param| param.name.clone()).collect();
        // What `Self` refers to in the fields.
        let of = self.scopes.resolve_type(of, None);
        let found = |names: &[Word]| self.scopes.resolve(names, Namespace::Type).parts().0;
        let derives_clone = may_derive_clone(attrs, &found);
        let derives = attrs.iter().flat_map(|attr| derives_in(&attr.meta));
        let derives: Vec<_> = derives.collect();
        let named = derives.iter().filter_map(|path| path.last().cloned());
        let derived_traits: BTreeSet<Word> = named.collect();
        let derives: Vec<_> = derives
            .into_iter()
            .map(|path| path.last().and_then(|name| derived_methods(name.key())))
            .collect();
        let names_deref = |attr: &syn::Attribute| {
            let mut names = Vec::new();
            idents_of(attr.meta.to_token_stream(), &mut names);
            names.iter().any(|name| name == "Deref")
        };
        let may_deref = derives.contains(&None) || attrs.iter().any(names_deref);
        let mut all = Vec::new();
        for (owner, fields) in fields {
            for (name, field) in Fields::of(fields).names.iter().zip(fields) {
                let ty = Ty::full(&field.ty).mark_params(&params);
                all.push(LocalField {
                    shown: format!("{owner}.{}", name.written()),
                    ty: Parametric {
                        ty: self.scopes.resolve_type(ty, Some(&of)),
                        params: names.clone(),
                    },
                });
            }
        }
        let declared = self.facts.of.entry(of.home).or_default();
        declared.derives_clone |= derives_clone;
        declared.derived_traits.extend(derived_traits);
        declared.may_deref |= may_deref;
        declared.may_be_extended |= attrs.iter().any(|attr| may_add_methods(&attr.meta));
        let derived = derives.into_iter().flatten().flatten();
        declared.derived.extend(derived.copied());
        for field in all {
            declared.add_field(field);
        }
    }
}

/// Whether the two are equal, also in where they are declared.
pub(crate) fn is_same_type(one: &Ty, other: &Ty) -> bool {
    let mut args = one.args.iter().zip(&other.args);
    one == other && one.home == other.home && args.all(|(one, other)| is_same_type(one, other))
}
