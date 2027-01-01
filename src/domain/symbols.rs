//! Name resolution: the effects, functions, methods, fields and types that the names of a program
//! refer to.

use std::borrow::Cow;
use std::cell::RefCell;
use std::collections::hash_map::Entry;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt;
use std::rc::Rc;

use proc_macro2::{TokenStream, TokenTree};
use quote::ToTokens;
use syn::parse::{ParseStream, Parser};
use syn::spanned::Spanned;
use syn::visit::Visit;

use crate::domain::ast::{
    Attr, Contract, ContractKind, Diagnostic, Effect, EffectMethod, EffectSet, EffectTraitDecl,
    FnDecl, ImplBlock, ImplicitEffect, Item, LinearMark, MemberExpansion, Program, Qualifiers,
    Span, StateTransition, UnresolvedEffect, Visibility, Why,
};
use crate::domain::body::parse_body;
use crate::domain::code::RsfxCode;
use crate::domain::effect_names::declared_as;
use crate::domain::expanded_body::{Code, ExpandedBody, macros_behind_calls};
use crate::domain::macros::{
    BodyCall, BodyCalls, Configured, Definition, MacroKind, Macros, visibility_of,
};
use crate::domain::opt_out::is_opt_out;
use crate::domain::parser::parses_function;
use crate::domain::scopes::{Namespace, Presence, TextId};
use crate::domain::std_effects::{
    is_cell, is_prelude, is_std_type, is_unimported_type, outside_effect, std_effect,
    std_method_effect, std_namespace,
};
use crate::domain::trait_impls::{StdTrait, may_derive_clone};
use crate::domain::types::{COLLECTED, ITERATOR, ReturnTypes, is_container, is_primitive};
use crate::domain::word::{Word, path_key};

/// The module a type was declared in, as far as it is known. Two types may have the same name.
#[derive(Debug, Clone, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Home {
    #[default]
    Unknown,
    /// Not resolved yet: the path the type is written with. [`Symbols::resolve_type`] resolves it.
    Written(Vec<Word>),
    /// The unresolved path of a trait, when the trait bound is all that is known of a value: a
    /// trait of another crate does not tell which crate the type of the value is from.
    Bound(Vec<Word>),
    /// In this module of the program, under this name.
    Own { module: String, name: Word },
    /// In a function body: the name of a type or a trait, and the position of its declaration in
    /// this text. A body may declare several of one name, each in a block of its own.
    Body { text: TextId, name: Word, at: usize },
    /// In another crate.
    Outside,
}

/// A type or a trait of a module: its place and its name.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TypeKey {
    pub module: String,
    pub name: Word,
}

impl TypeKey {
    pub fn home(&self) -> Home {
        Home::Own {
            module: self.module.clone(),
            name: self.name.clone(),
        }
    }
}

/// A type or a trait as a value, a path or a bound names it.
#[derive(Debug, Clone, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TypeRef {
    pub name: Word,
    pub home: Home,
}

impl TypeRef {
    /// Whether it may name the type or trait of this name that is declared at `home`. Where one of
    /// the two places is not known, the names decide.
    pub fn may_be(&self, name: &Word, home: &Home) -> bool {
        self.name == *name
            && match (&self.home, home) {
                (Home::Own { .. }, Home::Own { .. }) => self.home == *home,
                (Home::Own { .. }, Home::Outside) | (Home::Outside, Home::Own { .. }) => false,
                _ => true,
            }
    }
}

/// A trait as a bound names it.
pub type TraitRef = TypeRef;

/// Which structs and enums of the program a type may be.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Meant<'a> {
    Outside,
    One(&'a TypeKey),
    /// The place is not known: each declaration of the name, and with `or_outside` (a name of the
    /// standard library) that one as well.
    Any {
        of: &'a [TypeKey],
        or_outside: bool,
    },
}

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

/// A `type Name<..> = ..;` of a module.
#[derive(Debug)]
struct TypeAlias {
    /// As written, with each type parameter of the alias in it marked ([`Ty::param`]).
    target: Ty,
    /// The type parameters, marked alike.
    params: Vec<Word>,
    /// Whether a `const` parameter makes the position of an argument unsure: a path as argument
    /// may be a constant.
    has_const_params: bool,
}

impl TypeAlias {
    /// `ty`, a part of the target, with each parameter replaced by the argument that stands for it,
    /// and by the unknown type where that is not decided.
    fn applied(&self, mut ty: Ty, args: &[Ty]) -> Ty {
        if ty.param_name().is_some()
            && let Some(at) = self.params.iter().position(|param| *param == ty.name)
        {
            let is_decided = !self.has_const_params && args.len() <= self.params.len();
            let arg = args.get(at).filter(|_| is_decided);
            let mut arg = arg.cloned().unwrap_or_else(Ty::unknown);
            arg.by_ref |= ty.by_ref;
            return arg;
        }
        let inner = ty.args.into_iter();
        ty.args = inner.map(|one| self.applied(one, args)).collect();
        ty
    }
}

/// What one `impl` of a trait gives an associated type.
#[derive(Debug)]
struct AssocImpl {
    of_trait: TraitRef,
    /// The type arguments of the trait and of the type that the `impl` is for, with each type
    /// parameter of the `impl` in them marked, and whether it is for a reference.
    trait_args: Vec<Ty>,
    self_args: Vec<Ty>,
    by_ref: bool,
    params: Vec<Word>,
    ty: Ty,
}

impl AssocImpl {
    /// Whether `pattern`, as the `impl` writes it, covers `ty`; `bound` gets what each parameter
    /// stands for.
    fn covers(&self, pattern: &Ty, ty: &Ty, bound: &mut HashMap<Word, Ty>) -> bool {
        if pattern.param_name().is_some() && self.params.contains(&pattern.name) {
            let held = bound
                .entry(pattern.name.clone())
                .or_insert_with(|| ty.clone());
            return held == ty;
        }
        ty.is_known()
            && pattern.name == ty.name
            && pattern.by_ref == ty.by_ref
            && ty.type_ref().may_be(&pattern.name, &pattern.home)
            && self.covers_all(&pattern.args, &ty.args, bound)
    }

    fn covers_all(&self, patterns: &[Ty], types: &[Ty], bound: &mut HashMap<Word, Ty>) -> bool {
        patterns.len() == types.len()
            && patterns
                .iter()
                .zip(types)
                .all(|(pattern, ty)| self.covers(pattern, ty, bound))
    }

    /// The type, where this is the `impl` for `of` and the trait `named`.
    fn given_to(&self, of: &Ty, named: &Ty) -> Option<Ty> {
        let mut bound = HashMap::new();
        let applies = named
            .type_ref()
            .may_be(&self.of_trait.name, &self.of_trait.home)
            && self.by_ref == of.by_ref
            && self.covers_all(&self.trait_args, &named.args, &mut bound)
            && self.covers_all(&self.self_args, &of.args, &mut bound);
        applies.then(|| {
            let (params, args): (Vec<Word>, Vec<Ty>) = bound.into_iter().unzip();
            self.ty.clone().with_args(&params, &args, false)
        })
    }
}

/// What the tables hold of a struct or an `enum`.
#[derive(Debug, Default)]
struct TypeInfo {
    /// For a linear type (its values must be consumed), whether a value may be dropped when a
    /// function exits with an error (`#[linear(or_error)]`).
    linear: Option<bool>,
    /// Those of an `enum`, in declaration order.
    variants: Option<Vec<Word>>,
    /// The type parameters, and those of which it holds a value.
    params: Vec<Word>,
    holds_params: BTreeSet<usize>,
    /// Whether it has a `const` parameter, which a [`Ty`] does not record.
    has_const_params: bool,
    has_drop: bool,
    may_be_clone: bool,
}

/// The fields of one struct or variant in the tables.
type FieldsKey = (TypeKey, Option<Word>);

/// How the fields of a struct or of a variant are written.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Form {
    /// `{ name: T }`
    Named,
    /// `(T)`
    Tuple,
    Unit,
}

/// The fields of a struct or of a variant.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Fields {
    pub form: Form,
    /// In declaration order. Those of a tuple are named by their position.
    pub names: Vec<Word>,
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

/// What the program declares by the name of a type.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub enum Declaration {
    Struct(Fields),
    /// Its variants, in declaration order.
    Enum(Vec<(Word, Fields)>),
    /// A union or a trait.
    #[default]
    Other,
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

/// What a path names, as a pattern or a constructor.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Shape {
    Struct(Home),
    Variant {
        /// The enum.
        of: Home,
        /// As declared.
        name: Word,
    },
    /// Known to be neither: an item of another crate, a function, a constant.
    Other,
    Unknown,
}

/// A type, with as much detail as the checks need: its last path segment and its type arguments.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Ty {
    pub name: Word,
    pub args: Vec<Ty>,
    pub by_ref: bool,
    /// The other trait bounds, when trait bounds are all that is known (`impl Read + Write`).
    pub also: Vec<TraitRef>,
    /// An `#[effect] struct` constructed in the code at hand: its ports were checked at the
    /// construction.
    pub is_constructed: bool,
    pub home: Home,
}

/// A type as written, with the module it is written in.
struct Written {
    ty: Ty,
    /// The same type, including the element types of slices, arrays and iterators.
    full: Ty,
    module: String,
}

const TUPLE: &str = "(..)";
const UNKNOWN: &str = "_";
/// The name of every type declared in a function body ([`Ty::local`]).
const LOCAL: &str = "{local}";
/// The names that `Ty::full` gives to `[T]` and `[T; N]`.
pub const SLICE: &str = "[]";
pub const ARRAY: &str = "[;]";

impl Ty {
    /// A type of this name, declared at `home`.
    pub fn placed(name: &str, args: Vec<Ty>, home: Home) -> Self {
        Self {
            name: Word::from_source(name),
            args,
            by_ref: false,
            also: Vec::new(),
            is_constructed: false,
            home,
        }
    }

    /// A type of which only the name is known, and not where it is declared. It is told from other
    /// types by its name alone, so a caller that knows the place gives it with [`Self::placed`] or
    /// one of the constructors built on it.
    pub fn unplaced(name: &str, args: Vec<Ty>) -> Self {
        Self::placed(name, args, Home::Unknown)
    }

    /// A type that no declaration makes, as a tuple, a slice or the unknown type: it has no place.
    pub fn built_in(name: &str, args: Vec<Ty>) -> Self {
        Self::placed(name, args, Home::Unknown)
    }

    /// A type of the standard library.
    pub fn std(name: &str, args: Vec<Ty>) -> Self {
        Self::placed(name, args, Home::Outside)
    }

    /// The name, if it may be that of the type of the standard library: a type that a module or a
    /// body of the program declares is another one.
    pub fn std_name(&self) -> Option<&str> {
        match self.home {
            Home::Own { .. } | Home::Body { .. } => None,
            _ => Some(self.name.key()),
        }
    }

    /// The type that `of` names, without type arguments.
    pub fn from_ref(of: &TypeRef) -> Self {
        Self::placed(of.name.written(), Vec::new(), of.home.clone())
    }

    /// The type that the program declares as `key`.
    pub fn declared(key: &TypeKey, args: Vec<Ty>) -> Self {
        Self::placed(key.name.written(), args, key.home())
    }

    /// What it names, without its type arguments.
    pub fn type_ref(&self) -> TypeRef {
        TypeRef {
            name: self.name.clone(),
            home: self.home.clone(),
        }
    }

    /// Whether they are equal but for where each is declared.
    pub fn same_shape(&self, other: &Self) -> bool {
        self.name == other.name
            && self.by_ref == other.by_ref
            && self.also_names().eq(other.also_names())
            && self.is_constructed == other.is_constructed
            && self.args.len() == other.args.len()
            && self
                .args
                .iter()
                .zip(&other.args)
                .all(|(one, other)| one.same_shape(other))
    }

    fn also_names(&self) -> impl Iterator<Item = &Word> {
        self.also.iter().map(|one| &one.name)
    }

    /// What it names, and the other traits that bound it.
    pub fn refs(&self) -> impl Iterator<Item = TypeRef> {
        std::iter::once(self.type_ref()).chain(self.also.iter().cloned())
    }

    /// For two types of one shape: a place stays where both have it, and is not known otherwise.
    pub fn common(&self, other: &Self) -> Ty {
        let mut ty = self.clone();
        if ty.home != other.home {
            ty.home = Home::Unknown;
        }
        let args = ty.args.iter().zip(&other.args);
        ty.args = args.map(|(one, other)| one.common(other)).collect();
        ty
    }

    /// [`Self::std_name`], empty for a type of the program.
    pub fn std_key(&self) -> &str {
        self.std_name().unwrap_or("")
    }

    /// The type as a path writes it, to resolve where it is written.
    pub fn written(path: Vec<Word>) -> Self {
        let name = path.last().map_or(UNKNOWN, Word::written).to_string();
        Self::placed(&name, Vec::new(), Home::Written(path))
    }

    pub fn at(mut self, home: Home) -> Self {
        self.home = home;
        self
    }

    pub fn tuple(parts: Vec<Option<Ty>>) -> Self {
        let unknown = Self::unknown;
        Self::built_in(
            TUPLE,
            parts
                .into_iter()
                .map(|p| p.unwrap_or_else(unknown))
                .collect(),
        )
    }

    pub fn unknown() -> Self {
        Self::built_in(UNKNOWN, Vec::new())
    }

    /// A type parameter in scope, under a name that no type has: a type of the program may be named
    /// as the parameter is.
    pub fn param(name: &str) -> Self {
        Self::built_in(&format!("<{name}>"), Vec::new())
    }

    /// The name of the parameter, if it is one ([`Self::param`]).
    pub fn param_name(&self) -> Option<&str> {
        self.name.key().strip_prefix('<')?.strip_suffix('>')
    }

    /// The type as written, with each of these type parameters in it as [`Self::param`]. So is an
    /// associated type of one, as `T::Item`: it is no type of the name `Item`.
    pub fn mark_params(mut self, params: &[Word]) -> Self {
        if let Home::Written(path) = &self.home
            && path.first().is_some_and(|first| params.contains(first))
        {
            let param = Self::param(&path_key(path));
            return if self.by_ref {
                param.referenced()
            } else {
                param
            };
        }
        let args = self.args.into_iter();
        self.args = args.map(|arg| arg.mark_params(params)).collect();
        self
    }

    /// The number of types that it is written with.
    pub fn parts(&self) -> usize {
        1 + self.args.iter().map(Self::parts).sum::<usize>()
    }

    /// For the path of a trait: one that nothing in scope declares or imports is the trait of the
    /// prelude, and so of another crate.
    pub fn or_of_prelude(self) -> Self {
        match self.home {
            Home::Unknown if is_prelude(self.name.key()) => self.at(Home::Outside),
            _ => self,
        }
    }

    /// Whether this trait, which a body names, is the one that a module names `name` and that is
    /// declared at `home`. Where one of the two homes is not known, the names decide.
    pub fn is_trait(&self, name: &Word, home: &Home) -> bool {
        match (&self.home, home) {
            (Home::Own { .. }, Home::Own { .. }) => self.home == *home,
            (Home::Own { .. }, Home::Outside) | (Home::Outside, Home::Own { .. }) => false,
            _ => self.name == *name,
        }
    }

    /// A type declared in a function body, with its type arguments: no type of a module or of the
    /// standard library, whatever its name. Its `home` is [`Home::Body`] if it is known which one
    /// it is.
    pub fn local(args: Vec<Ty>) -> Self {
        Self::built_in(LOCAL, args)
    }

    /// Whether it is a type declared in a function body ([`Self::local`]).
    pub fn is_local(&self) -> bool {
        self.name == LOCAL
    }

    pub fn is_tuple(&self) -> bool {
        self.name == TUPLE
    }

    pub fn is_known(&self) -> bool {
        self.name != UNKNOWN
    }

    pub fn referenced(mut self) -> Self {
        self.by_ref = true;
        self
    }

    pub fn owned(mut self) -> Self {
        self.by_ref = false;
        self
    }

    /// Whether the type is, or has as a type argument, an `#[effect] struct` constructed here.
    pub fn holds_constructed(&self) -> bool {
        self.is_constructed || self.args.iter().any(Self::holds_constructed)
    }

    /// Returns the type without `is_constructed`, for when it is not known which value of the type it
    /// is.
    pub fn any(mut self) -> Self {
        self.is_constructed = false;
        self.args = self.args.into_iter().map(Self::any).collect();
        self
    }

    pub fn is_wrapper(&self) -> bool {
        matches!(self.std_key(), "Result" | "Option")
    }

    /// The `T` of `Result<T, E>` or `Option<T>` (a reference to it, when this is one).
    pub fn payload(&self) -> Option<Ty> {
        if !self.is_wrapper() {
            return None;
        }
        let mut inner = self.args.first()?.clone();
        inner.by_ref |= self.by_ref;
        Some(inner)
    }

    /// Substitutes the type arguments for the type parameters. A parameter whose argument is
    /// unknown becomes the unknown type if `forget`, and stays as it is otherwise.
    pub fn with_args(mut self, params: &[Word], args: &[Ty], forget: bool) -> Self {
        if let Some(idx) = params.iter().position(|param| *param == self.name) {
            let by_ref = self.by_ref;
            match args.get(idx).filter(|arg| arg.is_known()) {
                Some(arg) => self = arg.clone(),
                None if forget => self = Self::unknown(),
                None => {}
            }
            self.by_ref |= by_ref;
            return self;
        }
        let inner = self.args.into_iter();
        self.args = inner
            .map(|arg| arg.with_args(params, args, forget))
            .collect();
        self
    }

    /// Puts the type of the `impl` or trait in the place of `Self`, with the place of that type.
    pub fn replace_self(mut self, owner: &Ty) -> Self {
        if self.name == "Self" {
            self.name = owner.name.clone();
            self.home = match &owner.home {
                Home::Unknown => Home::Written(vec![owner.name.clone()]),
                home => home.clone(),
            };
        }
        self.args = self
            .args
            .into_iter()
            .map(|arg| arg.replace_self(owner))
            .collect();
        self
    }

    pub fn of(ty: &syn::Type) -> Self {
        Self::read(ty, false)
    }

    /// The same as `of`, including the element types of slices, arrays and iterators. The checks
    /// of effects and linear values ignore those.
    pub fn full(ty: &syn::Type) -> Self {
        Self::read(ty, true)
    }

    fn read(ty: &syn::Type, full: bool) -> Self {
        match ty {
            syn::Type::Path(path) => {
                let Some(last) = path.path.segments.last() else {
                    return Self::unknown();
                };
                // An associated type of a type that a path names: its arguments are the type,
                // and the trait, to be resolved where they are written.
                if let Some(qualified) = &path.qself {
                    let of = Self::read(&qualified.ty, full);
                    let mut names = match &of.home {
                        Home::Written(names) => names.clone(),
                        _ => vec![of.name.clone()],
                    };
                    names.push(Word::of(&last.ident));
                    let mut param = Self::param(&path_key(&names)).at(Home::Written(names));
                    let of_trait = path.path.segments.iter().take(qualified.position);
                    let of_trait: Vec<&syn::PathSegment> = of_trait.collect();
                    param.args.push(of);
                    if let Some(last) = of_trait.last() {
                        let names = of_trait.iter().map(|one| Word::of(&one.ident)).collect();
                        let mut named = Self::written(names);
                        named.args = type_args(&last.arguments)
                            .map(|ty| Self::read(ty, full))
                            .collect();
                        param.args.push(named);
                    }
                    return param;
                }
                let args = match &last.arguments {
                    syn::PathArguments::AngleBracketed(args) => args
                        .args
                        .iter()
                        .filter_map(|arg| match arg {
                            syn::GenericArgument::Type(ty) => Some(Self::read(ty, full)),
                            _ => None,
                        })
                        .collect(),
                    _ => Vec::new(),
                };
                let home = Home::Written(names_of(&path.path));
                Self::placed(Word::of(&last.ident).written(), args, home)
            }
            syn::Type::Reference(inner) => Self::read(&inner.elem, full).referenced(),
            syn::Type::Paren(inner) => Self::read(&inner.elem, full),
            syn::Type::Group(inner) => Self::read(&inner.elem, full),
            syn::Type::Tuple(tuple) => Self::built_in(
                TUPLE,
                tuple.elems.iter().map(|ty| Self::read(ty, full)).collect(),
            ),
            // The trait is all that is known of the value.
            syn::Type::TraitObject(ty) => Self::of_bounds(&ty.bounds).with_item(&ty.bounds, full),
            syn::Type::ImplTrait(ty) => Self::of_bounds(&ty.bounds).with_item(&ty.bounds, full),
            syn::Type::Slice(ty) if full => Self::built_in(SLICE, vec![Self::read(&ty.elem, full)]),
            syn::Type::Array(ty) if full => Self::built_in(ARRAY, vec![Self::read(&ty.elem, full)]),
            _ => Self::unknown(),
        }
    }

    /// Takes the `T` of `impl Iterator<Item = T>`.
    fn with_item<'a>(
        mut self,
        bounds: impl IntoIterator<Item = &'a syn::TypeParamBound>,
        full: bool,
    ) -> Self {
        for bound in bounds.into_iter().filter(|_| full) {
            if let syn::TypeParamBound::Trait(bound) = bound
                && let Some(last) = bound.path.segments.last()
                && Word::of(&last.ident).key().ends_with("Iterator")
                && let syn::PathArguments::AngleBracketed(args) = &last.arguments
            {
                self.name = Word::from_source("Iterator");
                self.args = args
                    .args
                    .iter()
                    .filter_map(|arg| match arg {
                        syn::GenericArgument::AssocType(item)
                            if Word::of(&item.ident) == "Item" =>
                        {
                            Some(Self::read(&item.ty, full))
                        }
                        _ => None,
                    })
                    .collect();
            }
        }
        self
    }

    fn of_bounds<'a>(bounds: impl IntoIterator<Item = &'a syn::TypeParamBound>) -> Self {
        let mut paths = bounds.into_iter().filter_map(|bound| match bound {
            syn::TypeParamBound::Trait(bound) => {
                let path = names_of(&bound.path);
                let marks = ["Send", "Sync", "Sized", "Unpin"];
                (!marks.contains(&path.last()?.key())).then_some(path)
            }
            _ => None,
        });
        let first = paths
            .next()
            .unwrap_or_else(|| vec![Word::from_source(UNKNOWN)]);
        let name = first.last().map_or(UNKNOWN, Word::written).to_string();
        Self {
            also: paths
                .filter_map(|path| {
                    let name = path.last()?.clone();
                    Some(TraitRef {
                        name,
                        home: Home::Bound(path),
                    })
                })
                .collect(),
            ..Self::placed(&name, Vec::new(), Home::Bound(first))
        }
    }

    /// The type a method call auto-derefs to through `Box`, `Rc` and `Arc`.
    pub fn pointee(&self) -> &Self {
        match self.args.first() {
            Some(inner) if matches!(self.std_key(), "Box" | "Rc" | "Arc") => inner.pointee(),
            _ => self,
        }
    }

    /// Parses the type at the start of a text (a `where` clause may follow it).
    fn parse(text: &str) -> Option<Self> {
        Self::parse_as(text, false)
    }

    pub fn parse_full(text: &str) -> Option<Self> {
        Self::parse_as(text, true)
    }

    fn parse_as(text: &str, full: bool) -> Option<Self> {
        let leading_type = |input: ParseStream<'_>| {
            let ty: syn::Type = input.parse()?;
            input.parse::<proc_macro2::TokenStream>()?;
            Ok(ty)
        };
        leading_type
            .parse_str(text)
            .ok()
            .map(|ty| Self::read(&ty, full))
    }
}

impl fmt::Display for Ty {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let args: Vec<String> = self.args.iter().map(Ty::to_string).collect();
        if self.name == SLICE || self.name == ARRAY {
            let more = if self.name == ARRAY { "; _" } else { "" };
            return write!(f, "[{}{more}]", args.join(", "));
        }
        if self.is_tuple() {
            return write!(f, "({})", args.join(", "));
        }
        f.write_str(match self.name.key() {
            ITERATOR => "Iterator",
            COLLECTED => "_",
            LOCAL => match &self.home {
                Home::Body { name, .. } => name.written(),
                _ => "_",
            },
            _ => self.param_name().unwrap_or(self.name.written()),
        })?;
        if !args.is_empty() {
            write!(f, "<{}>", args.join(", "))?;
        }
        Ok(())
    }
}

/// The receiver of a method.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Receiver {
    None,
    Ref,
    Value,
}

/// The effect type parameters of a function, named in its `with`
/// (`fn f<S: Store>() with { mut S }`), with the effects that bound them. The caller determines the
/// effect of each.
pub type Open = BTreeMap<Effect, Vec<Effect>>;

/// What shadows the name of an rsfx effect, with the name of that item.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Shadowing<'a> {
    /// A type parameter of the function.
    TypeParam(&'a str),
    /// An `#[effect]` of the program.
    Declared(&'a str),
}

/// A function of the list that a call may lead to, by its place in it. The list has, in this order,
/// the functions of the program that have code (as [`Symbols::code_of`] gives them), the
/// operations of the effects, and the functions of `extern` blocks.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FnId(usize);

/// What a function of the list is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Source {
    /// A function of the program that has code.
    Code,
    /// An operation of an effect.
    Operation,
    /// A function of an `extern` block.
    Foreign,
}

#[derive(Debug, Clone)]
pub struct FnSig {
    pub source: Source,
    /// Whether it implements a method of an effect ([`Placed::handles`]).
    pub handles: bool,
    pub module: String,
    /// The type whose `impl` contains the function.
    pub owner: Option<Word>,
    /// The type as the `impl` writes it, resolved, with each type parameter of the `impl` in its
    /// arguments marked ([`Ty::param`]).
    pub owner_ty: Option<Ty>,
    pub name: Word,
    pub receiver: Receiver,
    pub effects: EffectSet,
    pub ret: Option<Ty>,
    /// The same type, including the element types of slices, arrays and iterators.
    pub full_ret: Option<Ty>,
    /// The effects a call passes capabilities for: all of them for a function that rsfx lowers,
    /// those of the `with` for an operation of an `#[effect] trait`.
    pub given: EffectSet,
    pub open: Open,
    /// Whether it is a method of an `#[effect] trait` or of a handler. A call on a value, without
    /// a capability, still has the effect.
    pub handler: bool,
    /// The trait of the `impl`: [`Placed::trait_name`] and [`Placed::trait_home`].
    pub trait_ref: Option<TypeRef>,
    /// [`Placed::is_provided`]
    pub is_provided: bool,
}

impl FnSig {
    /// Whether the function may be one of the type or trait that `of` names.
    pub fn may_be_of(&self, of: &TypeRef) -> bool {
        self.owner.as_ref().is_some_and(|owner| {
            let home = self.owner_ty.as_ref().map_or(&Home::Unknown, |ty| &ty.home);
            of.may_be(owner, home)
        })
    }
}

#[derive(Debug, Clone)]
pub struct OpSig {
    /// The module of its trait.
    module: String,
    pub takes_mut: bool,
    pub ret: Option<Ty>,
    pub transition: Option<StateTransition>,
    /// Its `with`: the capabilities a call passes to the handler.
    pub given: EffectSet,
    /// Whether every name in its `with` is accepted.
    pub given_is_whole: bool,
}

/// What a call may resolve to.
pub enum Callee<'a> {
    /// An item of the standard library that has an effect.
    Std(Effect),
    /// Not a declaration that rsfx knows.
    Unknown,
    Known(Box<Cow<'a, FnSig>>),
    /// Several functions of that name whose effects differ.
    Ambiguous,
}

/// An `#[effect] struct`: a value that holds ports. Its methods are its operations.
#[derive(Debug, Default)]
pub struct PortStruct {
    /// The effects of its ports; `mut` where a port is held mutably.
    holds: EffectSet,
    lifetimes: usize,
    /// Whether it has type parameters, which a user of it as a capability does not know.
    pub is_generic: bool,
}

/// What fields are looked up by: a struct, or one variant of an `enum`.
#[derive(Debug, Clone, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FieldsOf {
    pub of: TypeRef,
    pub variant: Option<Word>,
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

/// What determines the macro calls in the body of a function or in a contract: the text, its module,
/// and [`Placed::unexpanded`].
type BodyText = (String, String, Option<usize>);

#[derive(Default)]
pub struct Symbols {
    pub effects: BTreeMap<Word, Effect>,
    /// How many modules declare a type or a trait of each name.
    declarations_of_name: HashMap<Word, usize>,
    /// What each `impl` of a trait gives an associated type, by the type it is for and the name.
    associated: HashMap<(TypeKey, Word), Vec<AssocImpl>>,
    /// The names of the associated types that an `impl` for any type declares.
    associated_of_any: BTreeSet<Word>,
    /// Where each effect of the program is declared.
    effect_homes: BTreeMap<Effect, TypeKey>,
    /// The effects each effect implies through its supertraits.
    supers: BTreeMap<Effect, BTreeSet<Effect>>,
    port_structs: BTreeMap<Effect, PortStruct>,
    pub ops: HashMap<(Effect, Word), OpSig>,
    pub fns: Vec<FnSig>,
    /// The structs and enums, and the names that each has.
    infos: BTreeMap<TypeKey, TypeInfo>,
    by_name: HashMap<Word, Vec<TypeKey>>,
    /// The structs marked `#[linear]`, by module and name, with their mark. A type that contains
    /// one is linear too, but is not listed here.
    marked: BTreeMap<(String, Word), LinearMark>,
    /// The field names of each struct and variant (`Enum::Variant`), in declaration order.
    shapes: BTreeMap<FieldsKey, Vec<Word>>,
    /// The unit structs (`struct Name;`), by module and name: their name is also a value and a
    /// pattern.
    units: BTreeSet<(String, Word)>,
    fields: HashMap<(FieldsKey, Word), Ty>,
    /// The same as `fields`, read by `Ty::full`.
    full_fields: HashMap<(FieldsKey, Word), Ty>,
    /// The type of each field as written.
    field_decls: HashMap<(FieldsKey, Word), syn::Type>,
    /// The names of the types with an `impl Drop` or an `impl Clone` that no path tells apart.
    drops: BTreeSet<Word>,
    clones: BTreeSet<Word>,
    /// [`Implemented::has_clone_in_macro`] of any code of the program.
    has_clone_in_macro: bool,
    /// The attributes of each struct and `enum`, after its name and its module, until every import
    /// is known.
    written_attrs: Vec<(Word, String, Vec<syn::Attribute>)>,
    /// The types and traits, by module and name.
    declared: BTreeMap<(String, Word), Declaration>,
    /// The module in which each of them, and each `type Name = ..;`, is visible, submodules
    /// included.
    seen_in: HashMap<(String, Word), String>,
    /// The field types as written, until every alias is known.
    written_fields: HashMap<(FieldsKey, Word), Written>,
    /// The `use` declarations of each module.
    imports: HashMap<String, ModuleImports>,
    /// The modules, each with its file.
    modules: BTreeMap<String, Option<String>>,
    /// `type Name = Target;`, by module and name.
    aliases: HashMap<(String, Word), TypeAlias>,
    /// The aliases whose target is one of their own type parameters (`type Same<T> = T;`).
    param_aliases: HashSet<(String, Word)>,
    /// The `macro_rules!` of the program.
    macros: Macros,
    /// The type of each `static`, by module and name, until every alias is known (`None`: a
    /// `static mut`, whatever its type). One name may have several, under `#[cfg(..)]`.
    written_statics: Vec<((String, Word), Option<Ty>)>,
    /// The `static`s and `const`s, by module and name, with whether each is mutable state.
    statics: HashMap<(String, Word), bool>,
    /// The cache of path resolution: keyed by module, path, and the number of trailing segments
    /// that a `use ..::*` provides (zero for a path as written).
    #[allow(clippy::type_complexity)]
    resolve_cache: RefCell<HashMap<(String, Vec<Word>, usize), Vec<Found>>>,
    /// The results of [`Symbols::alias_at`], by module and path.
    #[allow(clippy::type_complexity)]
    alias_cache: RefCell<HashMap<(String, Vec<Word>), Option<(String, Word)>>>,
    /// The cache of [`Symbols::reach`]: keyed as above, plus `home` and the kind of the last
    /// segment.
    #[allow(clippy::type_complexity)]
    reach_cache: RefCell<HashMap<(String, Vec<Word>, usize, String, Last), Reach>>,
    /// The cache of [`Symbols::calls_of_code`], which each check asks for the same code.
    calls_cache: RefCell<HashMap<BodyText, Rc<BodyCalls>>>,
    /// The cache of [`Symbols::expanded_body`], keyed alike.
    expanded_cache: RefCell<HashMap<BodyText, Option<Rc<ExpandedBody>>>>,
    /// The items that each module declares and a path can name, by module and name, with where each
    /// is visible.
    items: HashMap<(String, Word), SeenIn>,
    /// The functions of `extern "C" { .. }`, each with its module.
    foreign: Vec<(String, Word)>,
    /// [`Program::shadowed_effects`].
    shadowed_effects: BTreeMap<Effect, Word>,
}

/// The modules in which the items of one name are visible, submodules included: one for the item in
/// each namespace.
#[derive(Default)]
struct SeenIn {
    value: Option<String>,
    ty: Option<String>,
}

impl SeenIn {
    fn add(&mut self, namespace: Namespace, seen_in: &str) {
        let known = match namespace {
            Namespace::Value => &mut self.value,
            Namespace::Type => &mut self.ty,
        };
        // Two items of one name, under `#[cfg(..)]`: keep the widest visibility.
        if known.as_ref().is_none_or(|known| is_within(known, seen_in)) {
            *known = Some(seen_in.to_string());
        }
    }

    fn of(&self, namespace: Namespace) -> Option<&String> {
        match namespace {
            Namespace::Value => self.value.as_ref(),
            Namespace::Type => self.ty.as_ref(),
        }
    }

    /// The widest visibility, of an item in either namespace.
    fn widest(&self) -> Option<&String> {
        match (&self.value, &self.ty) {
            (Some(value), Some(ty)) if is_within(value, ty) => Some(ty),
            (value, ty) => value.as_ref().or(ty.as_ref()),
        }
    }
}

/// Where a path written in a module leads, as seen from a module `home`: the submodules and the
/// enclosing modules of `home` are free ([`Symbols::reach`]).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Reach {
    Free,
    /// The first module the path enters that is not free.
    Outside {
        module: String,
        /// Whether it gets there through a `use` outside `home`, and not by the path itself.
        by_use: bool,
    },
    /// No item that rsfx knows has the name.
    Unknown,
}

/// What the last segment of a path may name.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Last {
    Item,
    /// A module as well: the path of a `use` or of a glob.
    Module,
}

/// The target of a `use` in a module.
struct Use {
    path: Vec<Word>,
    /// The module in which it is visible, submodules included.
    seen_in: String,
}

/// The names a `use` imports into a module, visible to its submodules and to a `use ..::*` of it.
#[derive(Default)]
struct ModuleImports {
    /// By the name in that module.
    names: HashMap<Word, Use>,
    globs: Vec<Use>,
}

/// The names and globs a `use` imports into a module or a block.
#[derive(Debug, Default, Clone)]
pub struct Imports {
    /// By the local name.
    pub names: HashMap<Word, Vec<Word>>,
    pub globs: Vec<Vec<Word>>,
}

impl Imports {
    pub fn add(&mut self, tree: &syn::UseTree, prefix: &mut Vec<Word>) {
        let depth = prefix.len();
        match tree {
            syn::UseTree::Path(path) => {
                prefix.push(Word::of(&path.ident));
                self.add(&path.tree, prefix);
            }
            syn::UseTree::Name(name) => self.name(prefix, &name.ident, &name.ident),
            syn::UseTree::Rename(name) => self.name(prefix, &name.ident, &name.rename),
            syn::UseTree::Glob(_) => self.globs.push(prefix.clone()),
            syn::UseTree::Group(group) => {
                for tree in &group.items {
                    self.add(tree, prefix);
                }
            }
        }
        prefix.truncate(depth);
    }

    fn name(&mut self, prefix: &[Word], name: &syn::Ident, here: &syn::Ident) {
        let mut path = prefix.to_vec();
        if name != "self" {
            path.push(Word::of(name));
        }
        // `use a::b::{self}` imports the name `b`.
        let last = (here == "self").then(|| path.last().cloned()).flatten();
        let here = last.unwrap_or_else(|| Word::of(here));
        self.names.insert(here, path);
    }

    /// Looks up an imported name, and returns it as its `use` has it.
    pub fn named(&self, name: &Word) -> Option<(&Word, &Vec<Word>)> {
        self.names.get_key_value(name)
    }
}

/// A path resolved through the `use`s to its target: a path as seen from `module`.
#[derive(Debug, Clone)]
pub struct Found {
    pub module: String,
    pub path: Vec<Word>,
    /// The `use`s that name it on the way, each by its module and the name it has there. The globs
    /// after such a `use` give several candidates, and one of them is what the `use` names.
    pub named_by: Vec<(String, Word)>,
    /// The innermost module that contains every glob that imports the first name of the path
    /// (`None`: no glob does). An item is imported only if it is visible there.
    pub imported_in: Option<String>,
}

impl Found {
    /// Whether an explicit `use` names it on the way, and not only a glob that may import it.
    pub fn by_use(&self) -> bool {
        !self.named_by.is_empty()
    }
}

/// The classification of a type, as far as the check of `#[linear]` structs needs it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypeAt {
    /// `PhantomData` of the standard library.
    PhantomData,
    /// A `#[linear]` struct with this name and mark.
    Linear(Word, LinearMark),
    /// `()`.
    Unit,
    Other,
}

/// A variant of an enum of the program, written `Enum::Variant`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Variant {
    /// The enum.
    pub of: TypeRef,
    pub name: Word,
}

impl fmt::Display for Variant {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}::{}", self.of.name.written(), self.name.written())
    }
}

/// A piece of code of the program, with its location.
#[derive(Clone)]
pub struct Placed<'a> {
    pub func: Cow<'a, FnDecl>,
    pub module: String,
    pub owner: Option<Word>,
    /// The module the `owner` was declared in.
    pub owner_home: Home,
    /// The type arguments of the `owner`, and whether the `impl` is for a reference to it, as
    /// [`FnSig::owner_ty`] has them.
    pub owner_args: Vec<Ty>,
    pub owner_by_ref: bool,
    /// The type parameters of the `impl` or the trait around it.
    pub type_params: Vec<Word>,
    /// The trait each type parameter in scope is bound by.
    pub bounds: HashMap<Word, Ty>,
    /// The effect whose method it implements as a handler (`impl EffectTrait for T`): where the
    /// effect is performed.
    pub handles: Option<Effect>,
    /// Whether it is in an `impl Trait for T`.
    pub of_trait: bool,
    /// The name of that trait.
    pub trait_name: Option<Word>,
    /// Where it is declared.
    pub trait_home: Home,
    /// Whether a type may have it that no `impl` around it names: a default method of a trait, or
    /// a member of an `impl<T> Trait for T`.
    pub is_provided: bool,
    /// Whether rsfx lowers it.
    pub lowered: bool,
    /// An initializer or a contract: it has no name a call could use.
    pub nameless: bool,
    /// A contract of a function: its name is that of the function.
    pub is_contract: bool,
    /// For a contract that calls a macro: the same code as a function that takes the parameters
    /// ([`contracts_with_args`]), to tell which names in the call are variables.
    pub with_args: Option<Box<Placed<'a>>>,
    /// Whether rsfx parses it as a function, or would if it were written in place of the macro call
    /// that generates it ([`parses_function`]). The module rules apply to these functions only.
    pub is_parsed_function: bool,
    /// The position of its body in the raw Rust it was found in, which rsfx emits unchanged.
    pub raw_at: Option<usize>,
    /// The macro of the program that it was expanded from, as [`Item::RawRust`],
    /// [`RawMember`](crate::domain::ast::RawMember) and [`MemberExpansion`] have it.
    pub expanded_from: Option<Word>,
    /// For a macro call in the place of an item or a member, which the expansion of the program
    /// left as it is: the position of its `!` in the body.
    pub unexpanded: Option<usize>,
}

impl Placed<'_> {
    /// The type that `Self` refers to, under the name that the `impl` has for it.
    pub fn owner_type(&self) -> Option<Ty> {
        let name = self.owner.as_ref()?;
        // Under the name that declares it, where the `impl` has another one for it.
        let name = match &self.owner_home {
            Home::Own { name, .. } => name,
            _ => name,
        };
        let home = self.owner_home.clone();
        Some(Ty::placed(name.written(), Vec::new(), home))
    }

    /// Makes it the body of an operation: it gets the `with` that the operation declares.
    fn adopt_operation(&mut self, method: &EffectMethod) {
        let func = self.func.to_mut();
        func.effects = method.effects.clone();
        // Reported at the operation; here the `with` is only marked as incomplete.
        let elsewhere = method.unresolved.iter().map(|one| UnresolvedEffect {
            name: one.name.clone(),
            why: Why::ReportedElsewhere,
        });
        func.unresolved = elsewhere.collect();
        func.declares = true;
        self.lowered = true;
        self.handles = None;
    }
}

/// The line range of a function, in its file.
#[derive(Debug, Clone)]
pub struct Lines {
    file: Option<String>,
    lines: std::ops::RangeInclusive<usize>,
}

impl Lines {
    pub fn has(&self, diagnostic: &Diagnostic) -> bool {
        self.has_line(diagnostic.file.as_deref(), diagnostic.line)
    }

    /// Whether this line of this file is one of them.
    pub fn has_line(&self, file: Option<&str>, line: usize) -> bool {
        self.file.as_deref() == file && self.lines.contains(&line)
    }
}

/// Returns the line range of every function of a program.
pub fn lines_of_functions(program: &Program) -> Vec<Lines> {
    let symbols = Symbols::of(&Configured::of(program, None));
    let (code, _) = symbols.code_of(program);
    let of = |placed: &Placed<'_>| {
        let func = &placed.func;
        let end = func.body_span.line + func.body.matches('\n').count();
        Lines {
            file: symbols.file_of(&placed.module).map(str::to_string),
            lines: func.span.line..=end,
        }
    };
    code.iter()
        .filter(|placed| !placed.nameless)
        .map(of)
        .collect()
}

impl<'a> Placed<'a> {
    pub fn function(func: &'a FnDecl, module: &str) -> Self {
        Self {
            func: Cow::Borrowed(func),
            module: module.to_string(),
            owner: None,
            owner_home: Home::Unknown,
            owner_args: Vec::new(),
            owner_by_ref: false,
            type_params: Vec::new(),
            bounds: HashMap::new(),
            handles: None,
            of_trait: false,
            trait_name: None,
            trait_home: Home::Unknown,
            is_provided: false,
            lowered: true,
            nameless: false,
            is_contract: false,
            with_args: None,
            is_parsed_function: true,
            raw_at: None,
            expanded_from: None,
            unexpanded: None,
        }
    }
}

impl Symbols {
    /// The methods of an `impl` that rsfx lowers.
    pub fn methods_of<'a>(&self, block: &'a ImplBlock, module: &str) -> Vec<Placed<'a>> {
        let methods = block.methods.iter();
        let mut methods: Vec<Placed<'a>> =
            methods.map(|func| Placed::function(func, module)).collect();
        self.apply_impl_header(block, module, &mut methods);
        methods
    }

    /// Copies the information of an `impl` header to the items of the block.
    fn apply_impl_header(&self, block: &ImplBlock, module: &str, code: &mut [Placed<'_>]) {
        let header = syn::parse_str::<syn::ItemImpl>(&format!("{} {{}}", block.header)).ok();
        let owner = header.as_ref().map(|header| Ty::of(&header.self_ty));
        let generics = header.as_ref().map(|header| type_params(&header.generics));
        let generics = generics.unwrap_or_default();
        let resolved = owner.map(|owner| self.owner_of(owner, &generics, module));
        let (owner, resolved) = resolved.unzip();
        let owner_by_ref = resolved.as_ref().is_some_and(|resolved| resolved.by_ref);
        let (owner_home, owner_args) = resolved.map_or_else(
            || (Home::Unknown, Vec::new()),
            |resolved| (resolved.home, resolved.args),
        );
        let of_trait = header.as_ref().and_then(|header| header.trait_.as_ref());
        let handles = of_trait.and_then(|(_, path, _)| self.effect_named(&names_of(path), module));
        let trait_name = of_trait.and_then(|(_, path, _)| names_of(path).pop());
        let trait_home =
            of_trait.map_or(Home::Unknown, |(_, path, _)| self.trait_home(path, module));
        let of_trait = of_trait.is_some();
        let is_provided = header.as_ref().is_some_and(is_for_any_type);
        let bounds = header.map_or_else(HashMap::new, |header| bounds_of(&header.generics));
        for placed in code {
            placed.owner.clone_from(&owner);
            placed.owner_home.clone_from(&owner_home);
            placed.owner_args.clone_from(&owner_args);
            placed.owner_by_ref = owner_by_ref;
            placed.type_params.clone_from(&generics);
            placed.bounds.clone_from(&bounds);
            placed.handles = handles.cloned();
            placed.of_trait = of_trait;
            placed.trait_name.clone_from(&trait_name);
            placed.trait_home.clone_from(&trait_home);
            placed.is_provided = is_provided;
        }
    }

    /// The self type of an `impl` with these type parameters, resolved, and the name that the
    /// functions of the `impl` are looked up by: as written, or that of the type an alias leads to.
    fn owner_of(&self, mut owner: Ty, generics: &[Word], module: &str) -> (Word, Ty) {
        let args = owner.args.into_iter();
        owner.args = args.map(|arg| arg.mark_params(generics)).collect();
        let is_alias = match &owner.home {
            Home::Written(path) => self.alias_at(path, module).is_some(),
            _ => false,
        };
        let written = owner.name.clone();
        let resolved = self.resolve_type(owner, module);
        let name = if is_alias && resolved.is_known() {
            resolved.name.clone()
        } else {
            written
        };
        (name, resolved)
    }

    /// Where the trait of an `impl` in this module is declared.
    fn trait_home(&self, path: &syn::Path, module: &str) -> Home {
        let names = names_of(path);
        let name = names.last().map_or("", Word::written);
        let home = self.home_among(self.expand(&names, module));
        let of_trait = Ty::placed(name, Vec::new(), home);
        of_trait.or_of_prelude().home
    }

    /// Collects the names of the program, including those in macro expansions.
    pub fn of(configured: &Configured<'_>) -> Self {
        let program = &*configured.expanded;
        let mut symbols = Self {
            shadowed_effects: program.shadowed_effects.clone(),
            macros: configured.macros.clone(),
            ..Self::default()
        };
        symbols.collect_names(program, "", None);
        symbols.collect_impls(program, "");
        symbols.resolve_derives();
        symbols.resolve_member_types();
        symbols.propagate_linear();
        symbols.collect_supers(program, "");
        symbols.close_supers();
        symbols.collect_port_fields(program, "");
        let (all_code, _) = symbols.code_of(program);
        let mut fns = Vec::new();
        for placed in all_code.into_iter().filter(|placed| !placed.nameless) {
            let func = &*placed.func;
            let owner_type = placed.owner_type();
            let mut params = placed.type_params.clone();
            params.extend(func.type_params());
            let resolved = |ty: Ty| {
                let ty = symbols.place_associated(ty, owner_type.as_ref(), &placed.module);
                let ty = ty.mark_params(&params);
                let ty = match &owner_type {
                    Some(owner) => ty.replace_self(owner),
                    None => ty,
                };
                symbols.resolve_type(ty, &placed.module)
            };
            let returns = func.return_type.as_deref();
            let ret = returns.and_then(Ty::parse).map(resolved);
            let full_ret = returns.and_then(Ty::parse_full).map(resolved);
            let params = params_of(func);
            // A method of an `#[effect] struct` may use its ports.
            let on_ports = match params.receiver {
                Receiver::None => None,
                _ if placed.handles.is_some() => None,
                _ => placed
                    .owner
                    .as_ref()
                    .and_then(|_| symbols.port_struct(&placed.owner_type()?.type_ref())),
            };
            let mut effects = match &placed.handles {
                Some(effect) => symbols.handler_effects(effect, &func.name),
                None => func.effects.clone(),
            };
            if let Some(effect) = on_ports {
                effects.insert_mut(effect.clone(), params.changes_self);
            }
            fns.push(FnSig {
                source: Source::Code,
                handles: placed.handles.is_some(),
                receiver: params.receiver,
                effects,
                name: func.name.clone(),
                ret,
                full_ret,
                given: match &placed.handles {
                    Some(effect) => symbols.op(effect, &func.name).map(|op| op.given.clone()),
                    None => placed.lowered.then(|| func.effects.clone()),
                }
                .unwrap_or_default(),
                open: symbols.open_effects(func, &placed.module),
                handler: placed.handles.is_some() || on_ports.is_some(),
                module: placed.module,
                // Under the name that declares it, where the `impl` has another one for it.
                owner: owner_type.as_ref().map(|owner| owner.name.clone()),
                owner_ty: owner_type.map(|mut owner| {
                    owner.args = placed.owner_args;
                    owner.by_ref = placed.owner_by_ref;
                    owner
                }),
                trait_ref: placed.trait_name.map(|name| TypeRef {
                    name,
                    home: placed.trait_home,
                }),
                is_provided: placed.is_provided,
            });
        }
        for (name, effect) in &symbols.effects {
            let owner_home = symbols.effect_homes.get(effect);
            let owner_home = owner_home.map_or(Home::Unknown, TypeKey::home);
            for ((_, op), sig) in symbols.ops.iter().filter(|((of, _), _)| of == effect) {
                let mut effects = EffectSet::empty();
                effects.insert_mut(effect.clone(), sig.takes_mut);
                effects.extend_from(&sig.given);
                fns.push(FnSig {
                    source: Source::Operation,
                    handles: false,
                    module: String::new(),
                    owner: Some(name.clone()),
                    owner_ty: Some(Ty::placed(name.written(), Vec::new(), owner_home.clone())),
                    name: op.clone(),
                    receiver: Receiver::Ref,
                    effects,
                    ret: sig.ret.clone(),
                    full_ret: sig.ret.clone(),
                    given: sig.given.clone(),
                    open: Open::new(),
                    handler: true,
                    trait_ref: None,
                    is_provided: false,
                });
            }
        }
        for (module, name) in &symbols.foreign {
            fns.push(Self::foreign_sig(module, name));
        }
        symbols.fns = fns;
        symbols
    }

    /// The function at `id`.
    pub fn sig(&self, id: FnId) -> &FnSig {
        &self.fns[id.0]
    }

    /// The list of the functions that a call may lead to.
    pub fn sigs(&self) -> impl Iterator<Item = (FnId, &FnSig)> {
        self.fns.iter().enumerate().map(|(at, sig)| (FnId(at), sig))
    }

    /// The signature of a function of an `extern` block: its body is unknown, so a call of it has
    /// the `Ffi` effect.
    pub fn foreign_sig(module: &str, name: &Word) -> FnSig {
        let mut effects = EffectSet::empty();
        effects.insert_mut(ImplicitEffect::Ffi.into(), false);
        FnSig {
            source: Source::Foreign,
            handles: false,
            module: module.to_string(),
            owner: None,
            owner_ty: None,
            name: name.clone(),
            receiver: Receiver::None,
            effects,
            ret: None,
            full_ret: None,
            given: EffectSet::empty(),
            open: Open::new(),
            handler: false,
            trait_ref: None,
            is_provided: false,
        }
    }

    fn collect_names(&mut self, program: &Program, module: &str, within: Option<&str>) {
        let file = program.file.as_deref().or(within);
        self.modules
            .insert(module.to_string(), file.map(str::to_string));
        for item in &program.items {
            match item {
                Item::EffectTrait(decl) => {
                    self.effects.insert(decl.name.clone(), decl.effect.clone());
                    let key = TypeKey {
                        module: module.to_string(),
                        name: decl.name.clone(),
                    };
                    self.effect_homes.insert(decl.effect.clone(), key);
                    // rustc reports a trait that does not parse.
                    let read = syn::parse_str::<syn::ItemTrait>(&decl.raw_trait);
                    let params_of_op = |op: &Word| {
                        let Ok(read) = &read else {
                            return Vec::new();
                        };
                        let mut params = type_params(&read.generics);
                        for item in &read.items {
                            if let syn::TraitItem::Fn(item) = item
                                && Word::of(&item.sig.ident) == *op
                            {
                                params.extend(type_params(&item.sig.generics));
                            }
                        }
                        // An associated type of the trait is none of the program.
                        params.push(Word::from_source("Self"));
                        params
                    };
                    let returns: Vec<Option<Ty>> = decl
                        .methods
                        .iter()
                        .map(|method| {
                            let ty = method.return_type.as_deref().and_then(Ty::parse);
                            ty.map(|ty| {
                                let params = params_of_op(&method.name);
                                // `Self` alone stays: it is the type that is called on.
                                match ty.name == "Self" {
                                    true => ty,
                                    false => ty.mark_params(&params),
                                }
                            })
                        })
                        .collect();
                    let vis = read.map_or(syn::Visibility::Inherited, |read| read.vis);
                    self.declare(decl.name.clone(), module, &vis, Declaration::Other);
                    let seen_in = seen_in(&vis, module);
                    self.record_item(module, &decl.name, &[Namespace::Type], &seen_in);
                    for (method, ret) in decl.methods.iter().zip(returns) {
                        self.ops.insert(
                            (decl.effect.clone(), method.name.clone()),
                            OpSig {
                                takes_mut: method.takes_mut,
                                ret,
                                module: module.to_string(),
                                transition: method.transition.clone(),
                                given: method.effects.clone(),
                                given_is_whole: method.unresolved.is_empty(),
                            },
                        );
                    }
                }
                Item::LinearStruct(decl, mark) => {
                    // Two structs of one name under `#[cfg(..)]` are one.
                    let key = (module.to_string(), decl.name.clone());
                    let held = self.marked.entry(key).or_default();
                    held.ghost |= mark.ghost;
                    held.or_error = mark.or_error;
                    self.collect_raw_names(&decl.raw_struct, module);
                    let key = TypeKey {
                        module: module.to_string(),
                        name: decl.name.clone(),
                    };
                    if let Some(info) = self.infos.get_mut(&key) {
                        info.linear = Some(mark.or_error);
                    }
                }
                Item::EffectStruct(decl) => {
                    let effect = Effect::Custom(decl.name.clone());
                    self.effects.insert(decl.name.clone(), effect.clone());
                    let key = TypeKey {
                        module: module.to_string(),
                        name: decl.name.clone(),
                    };
                    self.effect_homes.insert(effect.clone(), key);
                    self.port_structs.insert(effect, PortStruct::default());
                    self.collect_raw_names(&decl.raw_struct, module);
                }
                Item::RawRust { text, .. } => self.collect_raw_names(text, module),
                Item::Function(func) => {
                    let seen_in = match &func.visibility {
                        Visibility::Private => module.to_string(),
                        Visibility::Public => String::new(),
                        Visibility::Restricted(limit) => {
                            syn::parse_str::<syn::Visibility>(&format!("pub{limit}"))
                                .ok()
                                .map_or_else(|| module.to_string(), |vis| seen_in(&vis, module))
                        }
                    };
                    self.record_item(module, &func.name, &[Namespace::Value], &seen_in);
                }
                Item::ModInline { name, program, .. } => {
                    self.collect_names(program, &submodule(module, name.key()), file);
                }
                _ => {}
            }
        }
    }

    /// Records an item that a module declares and a path can name.
    fn record_item(&mut self, module: &str, name: &Word, namespaces: &[Namespace], seen_in: &str) {
        let key = (module.to_string(), name.clone());
        let known = self.items.entry(key).or_default();
        for namespace in namespaces {
            known.add(*namespace, seen_in);
        }
    }

    /// Records the types that have an `impl Drop` or an `impl Clone`, including an `impl` inside a
    /// function or a constant.
    fn collect_impls(&mut self, program: &Program, module: &str) {
        for item in &program.items {
            let mut all = Implemented::default();
            match item {
                Item::RawRust { text, .. } => all.in_text(text),
                Item::Function(func) => all.in_body(&func.body),
                Item::EffectTrait(decl) => all.in_text(&decl.raw_trait),
                Item::ImplBlock(block) => {
                    all.in_text(&format!("{} {{}}", block.header));
                    for method in &block.methods {
                        all.in_body(&method.body);
                    }
                    for member in &block.raw_items {
                        all.in_text(&format!("impl T {{ {} }}", member.text));
                        all.in_text(&format!("{} {{ {} }}", block.header, member.text));
                    }
                }
                Item::ModInline { name, program, .. } => {
                    self.collect_impls(program, &submodule(module, name.key()));
                }
                _ => {}
            }
            self.has_clone_in_macro |= all.has_clone_in_macro;
            for block in &all.associated {
                self.collect_associated(block, module);
            }
            for (of, path, is_nested) in &all.impls {
                let Some(name) = path.last() else {
                    continue;
                };
                let found = self.expand(of, module);
                let is_of = |of: StdTrait| {
                    let mut last = found.iter().filter_map(|found| found.path.last());
                    last.any(|last| last == of.name())
                };
                let is_renamed_clone = || {
                    let behind = of.last().map(|last| all.names_behind(last));
                    behind
                        .is_some_and(|names| names.iter().any(|one| one == StdTrait::Clone.name()))
                };
                let is_clone = is_of(StdTrait::Clone) || is_renamed_clone();
                let is_drop = is_of(StdTrait::Drop);
                if !is_clone && !is_drop {
                    continue;
                }
                // In a nested module or a body, the path is not that of this module.
                let home =
                    (!is_nested).then(|| self.resolve_type(Ty::written(path.clone()), module).home);
                if let Some(Home::Own { module, name }) = home
                    && let Some(info) = self.infos.get_mut(&TypeKey { module, name })
                {
                    info.may_be_clone |= is_clone;
                    info.has_drop |= is_drop;
                    continue;
                }
                if is_clone {
                    for name in all.names_behind(name) {
                        // The name may be that of a `type Name = ..;` of the module.
                        let resolved = self
                            .resolve_type(Ty::unplaced(name.written(), Vec::new()), module)
                            .name;
                        self.clones.extend([name, resolved]);
                    }
                }
                if is_drop {
                    self.drops.insert(name.clone());
                }
            }
        }
    }

    /// Records the associated types that an `impl` of a trait in this module declares.
    fn collect_associated(&mut self, block: &syn::ItemImpl, module: &str) {
        let Some((_, of_trait, _)) = &block.trait_ else {
            return;
        };
        let generics = type_params(&block.generics);
        let read = |ty: &syn::Type| self.resolve_type(Ty::of(ty).mark_params(&generics), module);
        let of = read(&block.self_ty);
        let types = block.items.iter().filter_map(|item| match item {
            syn::ImplItem::Type(item) => Some((Word::of(&item.ident), read(&item.ty))),
            _ => None,
        });
        let types: Vec<(Word, Ty)> = types.collect();
        if of.param_name().is_some() {
            let names = types.into_iter().map(|(name, _)| name);
            self.associated_of_any.extend(names);
            return;
        }
        let Meant::One(key) = self.declarations(&of) else {
            return;
        };
        let key = key.clone();
        let trait_args: Vec<Ty> = trait_args(of_trait).into_iter().map(read).collect();
        let names = names_of(of_trait);
        let Some(name) = names.last() else {
            return;
        };
        let of_trait = TraitRef {
            name: name.clone(),
            home: self.trait_home(of_trait, module),
        };
        for (name, ty) in types {
            let one = AssocImpl {
                of_trait: of_trait.clone(),
                trait_args: trait_args.clone(),
                self_args: of.args.clone(),
                by_ref: of.by_ref,
                params: marked(&generics),
                ty,
            };
            let all = self.associated.entry((key.clone(), name)).or_default();
            all.push(one);
        }
    }

    /// What the associated type `name` of the type `of` is, as the trait `named` declares it
    /// (`None` for `Self::Name`: the trait is not named, and every `impl` for the type must agree).
    /// `None`: it is not decided, as where an `impl` for any type declares one of the name.
    pub fn associated(&self, of: &Ty, named: Option<&Ty>, name: &Word) -> Option<Ty> {
        if self.associated_of_any.contains(name) {
            return None;
        }
        let Meant::One(key) = self.declarations(of) else {
            return None;
        };
        let all = self.associated.get(&(key.clone(), name.clone()))?;
        let mut given = all.iter().filter_map(|one| match named {
            Some(named) => one.given_to(of, named),
            None => Some(one.ty.clone()),
        });
        let first = given.next()?;
        given.all(|other| other == first).then_some(first)
    }

    /// `ty` with each `Self::Name` and `<H as Trait>::Name` in it, written in `module`, replaced
    /// by what the associated type is. One of `Self` that is not known is no type of the name
    /// `Name`, as an associated type of a type parameter.
    pub fn place_associated(&self, mut ty: Ty, owner: Option<&Ty>, module: &str) -> Ty {
        if ty.param_name().is_some() && matches!(ty.home, Home::Written(_)) {
            if let Some(owner) = owner {
                let args = ty.args.into_iter();
                ty.args = args.map(|arg| arg.replace_self(owner)).collect();
            }
            return self.resolve_type(ty, module);
        }
        if let Home::Written(path) = &ty.home
            && let [first, name] = path.as_slice()
            && first == "Self"
        {
            let known = owner.and_then(|owner| self.associated(owner, None, name));
            let mut placed = known.unwrap_or_else(|| Ty::param(&path_key(path)));
            placed.by_ref |= ty.by_ref;
            return placed;
        }
        let args = ty.args.into_iter();
        ty.args = args
            .map(|arg| self.place_associated(arg, owner, module))
            .collect();
        ty
    }

    /// Records the types whose attributes may give them an `impl Clone`, once all imports are
    /// known.
    fn resolve_derives(&mut self) {
        for (name, module, attrs) in std::mem::take(&mut self.written_attrs) {
            if may_derive_clone(&attrs, &|names| self.expand(names, &module))
                && let Some(info) = self.infos.get_mut(&TypeKey { module, name })
            {
                info.may_be_clone = true;
            }
        }
    }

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

    fn meant_by(&self, of: &TypeRef) -> Meant<'_> {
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

    fn collect_raw_names(&mut self, raw: &str, module: &str) {
        for item in read_items(raw).unwrap_or_default() {
            if let Some((name, vis, namespaces)) = declared_by(&item) {
                let seen_in = seen_in(vis, module);
                self.record_item(module, &Word::of(name), namespaces, &seen_in);
            }
            match item {
                syn::Item::Struct(decl) => {
                    let name = Word::of(&decl.ident);
                    if matches!(decl.fields, syn::Fields::Unit) {
                        self.units.insert((module.to_string(), name.clone()));
                    }
                    let key = self.collect_type(&name, module, &decl.generics);
                    let params = type_params(&decl.generics);
                    self.collect_fields((key, None), &decl.fields, module, &params);
                    let declaration = Declaration::Struct(Fields::of(&decl.fields));
                    self.declare(name.clone(), module, &decl.vis, declaration);
                    let attrs = (name.clone(), module.to_string(), decl.attrs);
                    self.written_attrs.push(attrs);
                }
                syn::Item::Enum(decl) => {
                    let name = Word::of(&decl.ident);
                    let key = self.collect_type(&name, module, &decl.generics);
                    let mut variants = Vec::new();
                    for variant in &decl.variants {
                        let of = Word::of(&variant.ident);
                        let owner = (key.clone(), Some(of.clone()));
                        let params = type_params(&decl.generics);
                        self.collect_fields(owner, &variant.fields, module, &params);
                        variants.push(of);
                    }
                    if let Some(info) = self.infos.get_mut(&key) {
                        info.variants = Some(variants);
                    }
                    let declaration = Declaration::of_enum(&decl);
                    self.declare(name.clone(), module, &decl.vis, declaration);
                    let attrs = (name.clone(), module.to_string(), decl.attrs);
                    self.written_attrs.push(attrs);
                }
                syn::Item::Union(decl) => {
                    let name = Word::of(&decl.ident);
                    self.declare(name, module, &decl.vis, Declaration::Other);
                }
                syn::Item::Trait(decl) => {
                    let name = Word::of(&decl.ident);
                    self.declare(name, module, &decl.vis, Declaration::Other);
                }
                syn::Item::Use(item) => self.import_all(module, &item.tree, &item.vis),
                syn::Item::ForeignMod(item) => {
                    for item in &item.items {
                        match &*foreign_item(item) {
                            syn::ForeignItem::Fn(item) => {
                                let name = Word::of(&item.sig.ident);
                                let seen_in = seen_in(&item.vis, module);
                                self.record_item(module, &name, &[Namespace::Value], &seen_in);
                                self.foreign.push((module.to_string(), name));
                            }
                            syn::ForeignItem::Static(item) => {
                                let name = Word::of(&item.ident);
                                let seen_in = seen_in(&item.vis, module);
                                self.record_item(module, &name, &[Namespace::Value], &seen_in);
                                let key = (module.to_string(), name);
                                self.written_statics.push((key, None));
                            }
                            _ => {}
                        }
                    }
                }
                syn::Item::ExternCrate(item) => {
                    if let Some((_, name)) = &item.rename {
                        self.import(module, name, vec![Word::of(&item.ident)], &item.vis);
                    }
                }
                syn::Item::Type(item) => {
                    if let syn::Type::Path(target) = &*item.ty {
                        let path = target.path.segments.iter();
                        self.import(
                            module,
                            &item.ident,
                            path.map(|s| Word::of(&s.ident)).collect(),
                            &item.vis,
                        );
                    }
                    let key = (module.to_string(), Word::of(&item.ident));
                    if is_param_alias(&item) {
                        self.param_aliases.insert(key.clone());
                    }
                    self.seen_in.insert(key.clone(), seen_in(&item.vis, module));
                    let params = type_params(&item.generics);
                    let alias = TypeAlias {
                        target: Ty::of(&item.ty).mark_params(&params),
                        params: marked(&params),
                        has_const_params: item.generics.const_params().next().is_some(),
                    };
                    self.aliases.insert(key, alias);
                }
                syn::Item::Const(item) => {
                    let key = (module.to_string(), Word::of(&item.ident));
                    // A mutable `static` of the same name stays mutable state.
                    self.statics.entry(key).or_insert(false);
                }
                syn::Item::Static(item) => {
                    let key = (module.to_string(), Word::of(&item.ident));
                    self.written_statics.push((key, static_type(&item)));
                }
                syn::Item::Macro(item) => {
                    for item in thread_locals(&item.mac) {
                        let name = Word::of(&item.ident);
                        let seen_in = seen_in(&item.vis, module);
                        self.record_item(module, &name, &[Namespace::Value], &seen_in);
                        let key = (module.to_string(), name);
                        self.written_statics.push((key, static_type(&item)));
                    }
                }
                _ => {}
            }
        }
    }

    /// Records a type or a trait of a module.
    fn declare(
        &mut self,
        name: Word,
        module: &str,
        vis: &syn::Visibility,
        declaration: Declaration,
    ) {
        let key = (module.to_string(), name);
        self.seen_in.insert(key.clone(), seen_in(vis, module));
        let name = key.1.clone();
        if self.declared.insert(key, declaration).is_none() {
            *self.declarations_of_name.entry(name).or_default() += 1;
        }
    }

    /// Records a struct or an `enum`, and returns what the tables know it by.
    fn collect_type(&mut self, name: &Word, module: &str, generics: &syn::Generics) -> TypeKey {
        let key = TypeKey {
            module: module.to_string(),
            name: name.clone(),
        };
        let all = self.by_name.entry(name.clone()).or_default();
        // Sorted: what is found among them does not depend on the order of the declarations.
        if let Err(at) = all.binary_search(&key) {
            all.insert(at, key.clone());
        }
        let info = self.infos.entry(key.clone()).or_default();
        // Marked, so that a type of the program with the name of one is not taken for it.
        info.params = marked(&type_params(generics));
        info.has_const_params |= generics.const_params().next().is_some();
        key
    }

    fn collect_fields(
        &mut self,
        owner: FieldsKey,
        fields: &syn::Fields,
        module: &str,
        params: &[Word],
    ) {
        let mut names = Vec::new();
        for (idx, field) in fields.iter().enumerate() {
            let name = match &field.ident {
                Some(ident) => Word::of(ident),
                None => Word::from_source(&idx.to_string()),
            };
            let written = Written {
                ty: Ty::of(&field.ty).mark_params(params),
                full: Ty::full(&field.ty).mark_params(params),
                module: module.to_string(),
            };
            self.written_fields
                .insert((owner.clone(), name.clone()), written);
            self.field_decls
                .insert((owner.clone(), name.clone()), field.ty.clone());
            names.push(name);
        }
        self.shapes.insert(owner, names);
    }

    /// A type that contains a linear value is linear too. It may be dropped on an error exit
    /// only if all the linear values in it may.
    fn propagate_linear(&mut self) {
        loop {
            let mut changes = Vec::new();
            for (owner, fields) in &self.shapes {
                let Some(info) = self.infos.get(&owner.0) else {
                    continue;
                };
                for field in fields {
                    let Some(ty) = self.full_fields.get(&(owner.clone(), field.clone())) else {
                        continue;
                    };
                    let linear = self.linear_kind(ty);
                    let holds = info.params.iter().enumerate();
                    let holds = holds.filter(|(idx, param)| {
                        !info.holds_params.contains(idx) && self.holds_by_value(ty, param)
                    });
                    let holds: Vec<usize> = holds.map(|(idx, _)| idx).collect();
                    changes.push((owner.0.clone(), linear, holds));
                }
            }
            let mut has_changed = false;
            for (key, linear, holds) in changes {
                let Some(info) = self.infos.get_mut(&key) else {
                    continue;
                };
                if let Some(or_error) = linear {
                    let known = info.linear.map_or(or_error, |known| known && or_error);
                    has_changed |= info.linear != Some(known);
                    info.linear = Some(known);
                }
                for idx in holds {
                    has_changed |= info.holds_params.insert(idx);
                }
            }
            if !has_changed {
                return;
            }
        }
    }

    /// The type arguments whose values are moved with the value, as far as linear values are
    /// tracked.
    fn parts<'t>(&self, ty: &'t Ty) -> Vec<&'t Ty> {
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

    fn holds_by_value(&self, ty: &Ty, param: &Word) -> bool {
        !ty.by_ref
            && (ty.name == *param
                || self
                    .parts(ty)
                    .into_iter()
                    .any(|part| self.holds_by_value(part, param)))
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
            ty.by_ref |= whole.is_some_and(|whole| whole.by_ref);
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

    /// Whether it is a struct of the program (not an enum or a variant).
    pub fn is_struct(&self, of: &TypeRef) -> bool {
        self.meant_by(of)
            .every(|key| self.shapes.contains_key(&(key.clone(), None)))
    }

    /// What the path of a type resolves to, through `use` and `type`: of the candidates, the first
    /// that the program declares, and if there is none, `PhantomData` of the standard library if
    /// one of them is its path and no `use` gives the name to something else. The name alone does
    /// not make a type `PhantomData`. An alias for one of its own type parameters
    /// (`type Same<T> = T;`) is [`TypeAt::Other`]: the argument is not put in. `glob`: the path of
    /// the `use ..::*`, written in `module`, that imports the path.
    pub fn type_at(&self, path: &[Word], module: &str, mut glob: Option<&[Word]>) -> TypeAt {
        let mut path = path.to_vec();
        let mut module = module.to_string();
        for _ in 0..MAX_STEPS {
            // The target of a `type` is written at the `type`, so our glob does not import it.
            let glob = glob.take();
            // Stop at a `type`: its target may be private where the `type` is not.
            let found = self.resolve(glob, &path, &module, true);
            let Some(own) = self.own_among(&found) else {
                if is_phantom_data_among(&found) {
                    return TypeAt::PhantomData;
                }
                break;
            };
            if self.param_aliases.contains(&own) {
                break;
            }
            let Some(TypeAlias { target, .. }) = self.aliases.get(&own) else {
                return match self.marked.get(&own) {
                    Some(mark) => TypeAt::Linear(own.1, *mark),
                    None => TypeAt::Other,
                };
            };
            if target.by_ref {
                break;
            }
            if target.is_tuple() && target.args.is_empty() {
                return TypeAt::Unit;
            }
            path = match &target.home {
                Home::Written(path) => path.clone(),
                _ => vec![target.name.clone()],
            };
            module = own.0;
        }
        TypeAt::Other
    }

    /// Whether a path resolves to a type or a trait that the program declares, as seen from
    /// `module`. `glob`: the path of the `use ..::*`, written in `module`, that imports the path.
    pub fn is_own(&self, path: &[Word], module: &str, glob: Option<&[Word]>) -> bool {
        let found = self.resolve(glob, path, module, true);
        self.own_among(&found).is_some()
    }

    /// The first of these candidates where the program declares a type or a trait, by module and
    /// name. A `use ..::*` imports only what is visible where it is written
    /// ([`Found::imported_in`]). Without one, the path or a `use` names the declaration: if it is
    /// not visible, rustc reports it.
    fn own_among(&self, found: &[Found]) -> Option<(String, Word)> {
        found.iter().find_map(|found| {
            let [name] = found.path.as_slice() else {
                return None;
            };
            let key = (found.module.clone(), name.clone());
            let outer = self.seen_in.get(&key)?;
            let imported_in = found.imported_in.as_deref();
            imported_in
                .is_none_or(|module| is_within(module, outer))
                .then_some(key)
        })
    }

    /// The module of the type a path resolves to, through `use` and `type`. A path that rsfx
    /// cannot resolve (a type parameter, `T::Item`, a name of no `use`) is not reported as of
    /// another crate.
    pub fn home_of(&self, path: &[Word], module: &str, uses: &Imports) -> Home {
        self.home_among(self.expand_with(path, module, uses))
    }

    /// The same, for the candidates that the path resolves to.
    pub fn home_among(&self, mut found: Vec<Found>) -> Home {
        for _ in 0..MAX_STEPS {
            let own = found.iter().find_map(|found| match found.path.as_slice() {
                [name] => Some((found.module.clone(), name.clone())),
                _ => None,
            });
            let of_program = found.iter().find_map(|found| match found.path.as_slice() {
                [name] => {
                    let key = (found.module.clone(), name.clone());
                    self.declared.contains_key(&key).then_some(key)
                }
                _ => None,
            });
            if let Some((module, name)) = of_program {
                return Home::Own { module, name };
            }
            let alias = own.as_ref().and_then(|own| self.aliases.get(own));
            if let Some(TypeAlias { target, .. }) = alias {
                let (Home::Written(path), Some((module, _))) = (&target.home, own) else {
                    return Home::Unknown;
                };
                found = self.expand(path, &module);
                continue;
            }
            // By convention, a crate name starts in lower case and a type parameter in upper case.
            let is_crate = |found: &Found| {
                let first = found
                    .path
                    .first()
                    .and_then(|first| first.key().chars().next());
                found.path.len() > 1 && first.is_some_and(|ch| ch.is_lowercase() || ch == '_')
            };
            return match found.first() {
                Some(first) if is_crate(first) => Home::Outside,
                _ => Home::Unknown,
            };
        }
        Home::Unknown
    }

    /// Resolves the path of `home`, if it still holds one.
    pub fn resolve_home(&self, home: Home, module: &str, uses: &Imports) -> Home {
        match home {
            Home::Written(path) => self.home_of(&path, module, uses),
            Home::Bound(path) => match self.home_of(&path, module, uses) {
                Home::Outside => Home::Unknown,
                own => own,
            },
            known => known,
        }
    }

    /// What a module declares by the name of a type.
    pub fn declaration_at(&self, module: &str, name: &Word) -> Option<&Declaration> {
        let key = (module.to_string(), name.clone());
        self.declared.get(&key)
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

    /// What a path written in `module`, with these candidates outside a body, names in `namespace`.
    /// A variant is recognized by the module that declares its enum, not by the names alone.
    pub fn shape_among(&self, mut found: Vec<Found>, namespace: Namespace, module: &str) -> Shape {
        // What the module declares shadows what a `use ..::*` in it may import by the same name.
        let is_declared =
            |one: &Found| self.presence_of(one, namespace, module) == Presence::Declared;
        if let Some(at) = found.iter().position(is_declared) {
            found = vec![found.swap_remove(at)];
        }
        let variant = found.iter().find_map(|found| {
            let [of, name] = found.path.as_slice() else {
                return None;
            };
            let (name, _) = self.declaration_at(&found.module, of)?.variant(name)?;
            let of = Home::Own {
                module: found.module.clone(),
                name: of.clone(),
            };
            Some(Shape::Variant {
                of,
                name: name.clone(),
            })
        });
        if let Some(variant) = variant {
            return variant;
        }
        // Functions, constants and `static`s: no type of that name is in the module.
        let is_value = found.iter().any(|found| match found.path.as_slice() {
            [name] => {
                let item = self.items.get(&(found.module.clone(), name.clone()));
                item.is_some_and(|item| item.value.is_some() && item.ty.is_none())
            }
            _ => false,
        });
        match self.home_among(found) {
            Home::Own { module, name } => match self.declaration_at(&module, &name) {
                Some(Declaration::Struct(_)) => Shape::Struct(Home::Own { module, name }),
                _ => Shape::Other,
            },
            Home::Outside => Shape::Other,
            _ if is_value => Shape::Other,
            _ => Shape::Unknown,
        }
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
    fn qualifier_of(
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

    /// Records the names that a `use` of a module imports.
    fn import_all(&mut self, module: &str, tree: &syn::UseTree, vis: &syn::Visibility) {
        let mut written = Imports::default();
        written.add(tree, &mut Vec::new());
        let seen_in = seen_in(vis, module);
        let of = |path| Use {
            path,
            seen_in: seen_in.clone(),
        };
        let imports = self.imports.entry(module.to_string()).or_default();
        let names = written.names.into_iter();
        imports
            .names
            .extend(names.map(|(here, path)| (here, of(path))));
        imports.globs.extend(written.globs.into_iter().map(of));
    }

    /// Records one name by which an item of a module refers to another (`type`, `extern crate`).
    fn import(&mut self, module: &str, here: &syn::Ident, path: Vec<Word>, vis: &syn::Visibility) {
        let seen_in = seen_in(vis, module);
        let imports = self.imports.entry(module.to_string()).or_default();
        imports.names.insert(Word::of(here), Use { path, seen_in });
    }

    /// Resolves the aliases in the types of fields and operations, once all aliases are known.
    fn resolve_member_types(&mut self) {
        let written = std::mem::take(&mut self.written_fields);
        self.full_fields = written
            .iter()
            .map(|(field, written)| {
                (
                    field.clone(),
                    self.resolve_type(written.full.clone(), &written.module),
                )
            })
            .collect();
        self.fields = written
            .into_iter()
            .map(|(field, written)| (field, self.resolve_type(written.ty, &written.module)))
            .collect();
        let mut ops = std::mem::take(&mut self.ops);
        for op in ops.values_mut() {
            op.ret = op.ret.take().map(|ty| self.resolve_type(ty, &op.module));
        }
        self.ops = ops;
        for ((module, name), ty) in std::mem::take(&mut self.written_statics) {
            let changes = self.is_state(ty, &module);
            // With two statics of one name, either one being mutable state makes the name so.
            *self.statics.entry((module, name)).or_default() |= changes;
        }
    }

    /// Whether a `static` of this type, written in `module`, is mutable state.
    fn is_state(&self, ty: Option<Ty>, module: &str) -> bool {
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

    /// Whether a path resolves to a `static` that is mutable state.
    pub fn names_state(&self, found: &[Found]) -> bool {
        let known = |found: &Found| match found.path.as_slice() {
            [name] => self
                .statics
                .get(&(found.module.clone(), name.clone()))
                .copied(),
            _ => None,
        };
        found.iter().find_map(known).unwrap_or(false)
    }

    /// Whether a path resolves to a `const` or a `static` of a module: in a pattern, its name
    /// binds nothing.
    pub fn is_constant(&self, found: &[Found]) -> bool {
        found.iter().any(|found| match found.path.as_slice() {
            [name] => self
                .statics
                .contains_key(&(found.module.clone(), name.clone())),
            _ => false,
        })
    }

    /// The type with every name resolved through `use` and `type` to its declaration.
    pub fn resolve_type(&self, ty: Ty, module: &str) -> Ty {
        self.resolve_type_within(ty, module, 0)
    }

    fn resolve_type_within(&self, mut ty: Ty, module: &str, depth: usize) -> Ty {
        // The arguments are resolved where they are written, before an alias moves to its module.
        ty.args = ty
            .args
            .into_iter()
            .map(|arg| self.resolve_type_within(arg, module, depth))
            .collect();
        self.resolve_applied_within(ty, module, depth)
    }

    /// [`Self::resolve_type`] for a type whose arguments are resolved already.
    pub fn resolve_applied(&self, ty: Ty, module: &str) -> Ty {
        self.resolve_applied_within(ty, module, 0)
    }

    fn resolve_applied_within(&self, mut ty: Ty, module: &str, depth: usize) -> Ty {
        // `<H as Trait>::Name` ([`Ty::read`]).
        if ty.param_name().is_some()
            && let Home::Written(path) = &ty.home
        {
            let known = path.last().zip(ty.args.first()).and_then(|(name, of)| {
                let named = ty.args.get(1);
                self.associated(of, named, name)
            });
            let by_ref = ty.by_ref;
            let mut known = known.unwrap_or_else(|| {
                ty.args.clear();
                ty.home = Home::Unknown;
                ty
            });
            known.by_ref |= by_ref;
            return known;
        }
        // A `type`: its target, with the arguments in the place of its parameters.
        let named = match &ty.home {
            Home::Written(path) => self.alias_at(path, module),
            Home::Unknown => self.alias_at(std::slice::from_ref(&ty.name), module),
            _ => None,
        };
        if let Some((of, name)) = named
            && depth <= MAX_STEPS
            && ty.is_known()
            && !ty.is_tuple()
            && let Some(alias) = self.aliases.get(&(of.clone(), name))
        {
            let target = self.resolve_type_within(alias.target.clone(), &of, depth + 1);
            let mut target = alias.applied(target, &ty.args);
            target.by_ref |= ty.by_ref;
            return target;
        }
        ty.home = self.resolve_home(ty.home, module, &Imports::default());
        for one in &mut ty.also {
            let home = std::mem::take(&mut one.home);
            one.home = self.resolve_home(home, module, &Imports::default());
            let found = self.expand(std::slice::from_ref(&one.name), module);
            if let Home::Own { name, .. } = &one.home {
                one.name = name.clone();
            } else if let Some(last) = found
                .into_iter()
                .next()
                .and_then(|found| found.path.last().cloned())
            {
                one.name = last;
            }
        }
        if let Home::Own { module: of, name } = &ty.home
            && self.declaration_at(of, name).is_some()
        {
            ty.name = name.clone();
            return ty;
        }
        if !ty.is_known() || ty.is_tuple() {
            return ty;
        }
        let found = self.expand(&[ty.name.clone()], module).into_iter().next();
        // A name of the prelude that nothing here declares or imports.
        let is_unimported = ty.home == Home::Unknown
            && is_unimported_type(ty.name.key())
            && found.as_ref().is_none_or(|found| {
                found.path.len() == 1
                    && !self
                        .aliases
                        .contains_key(&(found.module.clone(), found.path[0].clone()))
                    && self.declaration_at(&found.module, &found.path[0]).is_none()
                    && !found.by_use()
            });
        if is_unimported {
            ty.home = Home::Outside;
        }
        let Some(found) = found else {
            return ty;
        };
        let name = found
            .path
            .last()
            .cloned()
            .unwrap_or_else(|| ty.name.clone());
        ty.name = name;
        ty
    }

    /// The `type Name = ..;` that a path names, by module and name.
    fn alias_at(&self, path: &[Word], module: &str) -> Option<(String, Word)> {
        if self.aliases.is_empty() {
            return None;
        }
        let asked = (module.to_string(), path.to_vec());
        if let Some(known) = self.alias_cache.borrow().get(&asked) {
            return known.clone();
        }
        // Not followed to its target, which has no arguments there.
        let found = self.resolve(None, path, module, true);
        let alias = found.into_iter().find_map(|found| {
            let [name] = found.path.as_slice() else {
                return None;
            };
            let key = (found.module.clone(), name.clone());
            self.aliases.contains_key(&key).then_some(key)
        });
        self.alias_cache.borrow_mut().insert(asked, alias.clone());
        alias
    }

    /// Whether a name of a module is a `type Name = ..;`.
    pub fn is_alias(&self, name: &(String, Word)) -> bool {
        self.aliases.contains_key(name)
    }

    /// The file a module is in.
    pub fn file_of(&self, module: &str) -> Option<&str> {
        self.modules.get(module)?.as_deref()
    }

    /// The candidates a path may resolve to, the likeliest first (the others come through
    /// `use ..::*`).
    pub fn expand(&self, path: &[Word], module: &str) -> Vec<Found> {
        self.resolve_cached(None, path, module)
    }

    /// The candidates for `path` when `use glob::*;`, written in `module`, imports its first name.
    /// A `use` along the path, of a name or of a glob, is resolved only if it is visible to all the
    /// globs that import the name. A `use` of a name that is not visible to them still shadows
    /// what the globs of its module import by that name.
    ///
    /// Namespaces are not distinguished here: when an invisible `use` has the name of an item in
    /// another namespace that a `pub use ..::*` of the same module imports, rustc takes the
    /// latter, and it is not resolved here.
    pub fn expand_glob(&self, glob: &[Word], path: &[Word], module: &str) -> Vec<Found> {
        self.resolve_cached(Some(glob), path, module)
    }

    /// Whether the name with these candidates ([`Self::expand`], [`Self::expand_glob`]) exists in
    /// `namespace`, visibly from `module`: the most certain of the candidates counts.
    pub fn presence(&self, found: &[Found], namespace: Namespace, module: &str) -> Presence {
        let all = found
            .iter()
            .map(|one| self.presence_of(one, namespace, module));
        all.max().unwrap_or(Presence::Absent)
    }

    fn presence_of(&self, one: &Found, namespace: Namespace, module: &str) -> Presence {
        match one.path.as_slice() {
            [name] => {
                let item = self.items.get(&(one.module.clone(), name.clone()));
                let is_module = self
                    .modules
                    .contains_key(&submodule(&one.module, name.key()));
                let is_in = |namespace: Namespace| {
                    let seen_in = item.and_then(|item| item.of(namespace));
                    seen_in.is_some_and(|seen_in| is_within(module, seen_in))
                        || (is_module && namespace == Namespace::Type)
                };
                if is_in(namespace) {
                    Presence::Declared
                } else if one.by_use() && !is_in(namespace.other()) {
                    Presence::Named
                } else {
                    Presence::Absent
                }
            }
            [of, variant] if self.items.contains_key(&(one.module.clone(), of.clone())) => {
                let of = TypeRef {
                    name: of.clone(),
                    home: Home::Own {
                        module: one.module.clone(),
                        name: of.clone(),
                    },
                };
                if self.has_variant(&of, variant) {
                    Presence::Declared
                } else {
                    Presence::Absent
                }
            }
            path => match std_namespace(path) {
                Some(known) if known == namespace => Presence::Declared,
                Some(_) => Presence::Absent,
                // `std` itself declares only modules and macros.
                None if namespace == Namespace::Value
                    && matches!(path, [root, _] if is_std(root.key())) =>
                {
                    Presence::Absent
                }
                None if one.by_use() => Presence::Named,
                None => Presence::Possible,
            },
        }
    }

    /// The same as [`Self::expand`], but stops at the first `type Name = ..;` along the path.
    pub fn expand_to_alias(&self, path: &[Word], module: &str) -> Vec<Found> {
        self.resolve(None, path, module, true)
    }

    /// Whether a path from `module`, or with `glob` one that `use glob::*;` there imports, leads to
    /// its item through a `type Name = ..;` of a module.
    pub fn leads_through_alias(&self, glob: Option<&[Word]>, path: &[Word], module: &str) -> bool {
        let found = self.resolve(glob, path, module, true);
        let mut names = found.into_iter().map(|one| (one.module, one.path));
        names.any(|(module, path)| match path.as_slice() {
            [name] => self.is_alias(&(module, name.clone())),
            _ => false,
        })
    }

    /// Resolves a path and caches the result.
    fn resolve_cached(&self, glob: Option<&[Word]>, path: &[Word], module: &str) -> Vec<Found> {
        let whole = [glob.unwrap_or_default(), path].concat();
        let from_glob = glob.map_or(0, |_| path.len());
        let key = (module.to_string(), whole, from_glob);
        if let Some(found) = self.resolve_cache.borrow().get(&key) {
            return found.clone();
        }
        let found = self.resolve(glob, path, module, false);
        self.resolve_cache.borrow_mut().insert(key, found.clone());
        found
    }

    /// Resolves a path from `module`; with `glob`, a path that `use glob::*;` there imports.
    fn resolve(
        &self,
        glob: Option<&[Word]>,
        path: &[Word],
        module: &str,
        to_alias: bool,
    ) -> Vec<Found> {
        let globs = glob.map(|_| (path.len(), module.to_string()));
        let path = [glob.unwrap_or_default(), path].concat();
        let state = Resolution {
            len: path.len(),
            to_alias,
            globs: globs.into_iter().collect(),
            ..Resolution::default()
        };
        let mut found = Vec::new();
        // It stays `Unknown`: no `home` is given.
        let mut reach = Reach::Unknown;
        self.resolve_step(
            path,
            module,
            state,
            &mut BTreeSet::new(),
            &mut found,
            &mut reach,
        );
        found
    }

    /// The same as [`Self::expand`], in a body that has its own `use`s.
    pub fn expand_with(&self, path: &[Word], module: &str, uses: &Imports) -> Vec<Found> {
        let mut path = path.to_vec();
        if let Some(target) = path.first().and_then(|first| uses.names.get(first)) {
            path.splice(..1, target.iter().cloned());
        }
        let mut found = self.expand(&path, module);
        for glob in &uses.globs {
            found.extend(self.expand_glob(glob, &path, module));
        }
        found
    }

    /// The return type of a function; for a method, on a value of type `whole`.
    pub fn full_return(&self, placed: &Placed<'_>, whole: Option<&Ty>) -> Option<Ty> {
        let ty = Ty::parse_full(placed.func.return_type.as_deref()?)?;
        let mut params = placed.type_params.clone();
        params.extend(placed.func.type_params());
        let ty = self.place_associated(ty, placed.owner_type().as_ref(), &placed.module);
        let ty = match &placed.owner_type() {
            Some(owner) => ty.replace_self(owner),
            None => ty,
        };
        let ty = self.resolve_type(ty.mark_params(&params), &placed.module);
        let owner = placed.owner_type();
        let params = owner.map(|of| self.params_of_type(&of.type_ref()).to_vec());
        let args = whole.map_or(&[][..], |whole| &whole.args);
        Some(ty.with_args(&params.unwrap_or_default(), args, true))
    }

    /// Where a path written in `module` leads, for the `#[deps(..)]` of `home`: the first module
    /// it enters that is not free. The free modules are the submodules and the enclosing
    /// modules of `home`.
    ///
    /// The `use`s along the path are resolved, except a `use` that is inside `home` and imports
    /// from outside it: that is reported at the `use`, and what it imports is `Free`. `uses`: the
    /// `use`s of the body that contains the path.
    pub fn reach(
        &self,
        path: &[Word],
        module: &str,
        uses: &Imports,
        home: &str,
        last: Last,
    ) -> Reach {
        match self.expand_first_use(path, module, uses, home, last) {
            Some(path) => self.reach_with_globs(&path, module, uses, home, last),
            None => Reach::Free,
        }
    }

    /// Replaces the first name of the path with its full path, where a `use` of the body imports it
    /// by name; `None` where that `use` imports from outside.
    fn expand_first_use(
        &self,
        path: &[Word],
        module: &str,
        uses: &Imports,
        home: &str,
        last: Last,
    ) -> Option<Vec<Word>> {
        let Some((first, rest)) = path.split_first() else {
            return Some(Vec::new());
        };
        // `use low;` adds nothing to the path. The `low` of `use low::low;` is the module, and so
        // is the `low` in `low::f` after it.
        let is_longer = !rest.is_empty() || last == Last::Module;
        let named = uses.named(first).filter(|(_, target)| {
            let is_itself = target.as_slice() == std::slice::from_ref(first);
            !(is_itself || is_longer && target.first() == Some(first))
        });
        let Some((name, target)) = named else {
            return Some(path.to_vec());
        };
        // The target may start with a name of another `use`, but not with the name it imports.
        let mut others = uses.clone();
        others.names.remove(name);
        let target = self.expand_first_use(target, module, &others, home, Last::Module)?;
        let own = self.reach_with_globs(&target, module, &others, home, Last::Module);
        let is_reported = matches!(own, Reach::Outside { .. });
        (!is_reported).then(|| [target.as_slice(), rest].concat())
    }

    /// [`Self::reach`] of a path whose first name no `use` of the body imports by name; its globs
    /// may import it.
    fn reach_with_globs(
        &self,
        path: &[Word],
        module: &str,
        uses: &Imports,
        home: &str,
        last: Last,
    ) -> Reach {
        let mut reach = self.reach_cached(None, path, module, home, last);
        for glob in &uses.globs {
            if reach != Reach::Unknown {
                break;
            }
            // A glob that imports from outside is reported at the `use`, and not at each use of
            // its names.
            let Some(glob) = self.expand_first_use(glob, module, uses, home, Last::Module) else {
                continue;
            };
            let own = self.reach_cached(None, &glob, module, home, Last::Module);
            if !matches!(own, Reach::Outside { .. }) {
                reach = self.reach_cached(Some(&glob), path, module, home, last);
            }
        }
        reach
    }

    /// Resolves a path for [`Self::reach`] and caches the result.
    fn reach_cached(
        &self,
        glob: Option<&[Word]>,
        path: &[Word],
        module: &str,
        home: &str,
        last: Last,
    ) -> Reach {
        let whole = [glob.unwrap_or_default(), path].concat();
        let from_glob = glob.map_or(0, |_| path.len());
        let key = (
            module.to_string(),
            whole.clone(),
            from_glob,
            home.to_string(),
            last,
        );
        if let Some(known) = self.reach_cache.borrow().get(&key) {
            return known.clone();
        }
        // A glob may lead back to itself: a recursive query for the same key gets `Unknown`.
        self.reach_cache
            .borrow_mut()
            .insert(key.clone(), Reach::Unknown);
        let state = Resolution {
            len: whole.len(),
            to_alias: true,
            globs: glob
                .map(|_| (path.len(), module.to_string()))
                .into_iter()
                .collect(),
            query: Some(ReachQuery {
                home,
                last,
                outside: None,
                used: false,
            }),
            ..Resolution::default()
        };
        let mut reach = Reach::Unknown;
        self.resolve_step(
            whole,
            module,
            state,
            &mut BTreeSet::new(),
            &mut Vec::new(),
            &mut reach,
        );
        self.reach_cache.borrow_mut().insert(key, reach.clone());
        reach
    }

    /// The result of [`Self::reach`] for a candidate that a path resolved to (`Unknown`: not
    /// declared there, or not a `reach` query).
    fn reach_at(&self, module: &str, path: &[Word], state: &Resolution<'_>) -> Reach {
        match &state.query {
            Some(query) if self.is_declared(module, path, state) => query.reach(),
            _ => Reach::Unknown,
        }
    }

    /// Whether `module` declares, visibly to the globs, the first name of `path` that a
    /// `use ..::*` along the path imports (the first name of the path, if there is no glob). The
    /// segments after that name are not checked.
    fn is_declared(&self, module: &str, path: &[Word], state: &Resolution<'_>) -> bool {
        let longest = state.globs.keys().next_back();
        let at = longest.map_or(0, |length| path.len().saturating_sub(*length));
        let declared = |name: &Word| {
            let item = self.items.get(&(module.to_string(), name.clone()));
            item.and_then(SeenIn::widest)
        };
        let seen_in = match (path.get(..at), path.get(at)) {
            (Some([]), Some(name)) => declared(name),
            // `use low::Kind::*;` imports the variants of `Kind`.
            (Some([of]), Some(name)) => {
                let held = TypeRef {
                    name: of.clone(),
                    home: Home::Own {
                        module: module.to_string(),
                        name: of.clone(),
                    },
                };
                self.has_variant(&held, name)
                    .then(|| declared(of))
                    .flatten()
            }
            _ => None,
        };
        seen_in.is_some_and(|seen_in| state.can_see(seen_in, path.len() - at))
    }

    fn resolve_step(
        &self,
        path: Vec<Word>,
        module: &str,
        state: Resolution<'_>,
        visited: &mut BTreeSet<Visited>,
        found: &mut Vec<Found>,
        reached: &mut Reach,
    ) {
        // `reach` already has its result.
        if *reached != Reach::Unknown {
            return;
        }
        // The lookup of a type or a trait. `reach` also stops at a `type`, but for any name.
        let is_type = state.to_alias && state.query.is_none();
        // For a type, each `use` that names it needs all of its candidates.
        let named_by = if is_type {
            state.named_by.clone()
        } else {
            Vec::new()
        };
        // A visit through other globs may see more here.
        let key = (
            module.to_string(),
            path.clone(),
            state.globs.clone(),
            state.query.as_ref().and_then(|query| query.outside.clone()),
            named_by,
        );
        if !visited.insert(key) {
            return;
        }
        let mut next = Resolution {
            steps: state.steps + 1,
            ..state
        };
        // `next` changes below, and `here` describes the path as it arrived.
        let globs = next.globs.clone();
        let named_by = next.named_by.clone();
        let here = |path: Vec<Word>| Found {
            module: module.to_string(),
            imported_in: globs.get(&path.len()).cloned(),
            path,
            named_by: named_by.clone(),
        };
        let Some((first, rest)) = path.split_first() else {
            return;
        };
        if state.steps > MAX_STEPS {
            *reached = self.reach_at(module, &path, &next);
            found.push(here(path));
            return;
        }
        let last = next.query.as_ref().map(|query| query.last);
        if !rest.is_empty() || last == Some(Last::Module) {
            let from = match first.key() {
                "crate" => Some(String::new()),
                "self" => Some(module.to_string()),
                "super" => Some(parent(module).to_string()),
                _ => Some(submodule(module, first.key()))
                    .filter(|sub| self.modules.contains_key(sub)),
            };
            if let Some(from) = from {
                // The path gets shorter here, so this recursion terminates by itself.
                next.steps = state.steps;
                // Globs recorded for removed names do not apply to the names that take their place.
                next.globs.retain(|behind, _| *behind <= rest.len());
                if !matches!(first.key(), "crate" | "self" | "super") {
                    next = Resolution {
                        len: rest.len(),
                        glob_guesses: 0,
                        ..next
                    };
                }
                next.enter(&from);
                if let Some(certain) = next.certain_reach() {
                    *reached = certain;
                    return;
                }
                // The path names a module, and a free one.
                if rest.is_empty() {
                    *reached = Reach::Free;
                    return;
                }
                self.resolve_step(rest.to_vec(), &from, next, visited, found, reached);
                return;
            }
        }
        if state.to_alias
            && self
                .aliases
                .contains_key(&(module.to_string(), first.clone()))
        {
            *reached = self.reach_at(module, &path, &next);
            found.push(here(path));
            return;
        }
        let imports = self.imports.get(module);
        // `use anyhow::anyhow;`: `anyhow::Result` still refers to the crate. With `mod f;` and
        // `use f::f;`, `reach` checks the module.
        let starts_with_itself = |one: &&Use| {
            let of_own_module =
                next.query.is_some() && self.modules.contains_key(&submodule(module, first.key()));
            one.path.first() == Some(first) && !of_own_module
        };
        // The `low` of `use low::low;` may be a module that a glob imports: `reach` checks that.
        let is_longer = !rest.is_empty() || last == Some(Last::Module);
        let named = imports
            .and_then(|imports| imports.names.get(first))
            .filter(|one| next.query.is_none() || !is_longer || !starts_with_itself(one));
        // A local declaration of this name may still be meant: it may be in another namespace.
        let is_hidden = named.is_some_and(|one| !next.can_see(&one.seen_in, path.len()));
        if let Some(one) = named
            && !is_hidden
            && one.path.as_slice() != std::slice::from_ref(first)
        {
            if let Some(query) = &mut next.query {
                if !is_within(module, query.home) {
                    query.used = true;
                } else if matches!(
                    self.reach_cached(None, &one.path, module, query.home, Last::Module),
                    Reach::Outside { .. }
                ) {
                    // It is reported at the `use`, and not again for what it imports.
                    *reached = Reach::Free;
                    return;
                }
            }
            let whole: Vec<Word> = one.path.iter().chain(rest).cloned().collect();
            // For a longer path, the `use` names the scope in which the last name is looked up.
            if rest.is_empty() {
                next.named_by.push((module.to_string(), first.clone()));
            }
            if next.query.is_none() && one.path.first() == Some(first) {
                found.push(match rest {
                    [] => Found {
                        named_by: next.named_by,
                        ..here(whole)
                    },
                    _ => here(path),
                });
                return;
            }
            // The `use` states where the name is, and rustc checks its visibility.
            let length = path.len();
            next.globs.retain(|behind, _| *behind < length);
            next = Resolution {
                len: whole.len(),
                glob_guesses: 0,
                ..next
            };
            // Beyond an outside module, a `use` that names what a glob imported proves that it is
            // there.
            if let Some(certain) = next.certain_reach() {
                *reached = certain;
                return;
            }
            self.resolve_step(whole, module, next, visited, found, reached);
            return;
        }
        // The name that a glob imports may itself come through a glob, but only one level: nesting
        // every glob inside every other would not terminate.
        if path.len() > state.len {
            next = Resolution {
                len: path.len(),
                glob_guesses: state.glob_guesses + 1,
                ..next
            };
        }
        let is_std = is_std(first.key());
        if next.glob_guesses > 1 && !is_std {
            return;
        }
        // A type or a trait of the module shadows what its globs import by that name, also where it
        // is not visible itself. An item in the value namespace does not.
        let own = (module.to_string(), first.clone());
        let is_own_hidden = is_type
            && self
                .seen_in
                .get(&own)
                .is_some_and(|seen_in| !next.can_see(seen_in, path.len()));
        let whole = path.clone();
        *reached = self.reach_at(module, &path, &next);
        found.push(here(path));
        if is_std || is_hidden || is_own_hidden || *reached != Reach::Unknown {
            return;
        }
        for glob in imports.into_iter().flat_map(|imports| &imports.globs) {
            if !next.can_see(&glob.seen_in, whole.len()) {
                continue;
            }
            let mut next = next.clone();
            if let Some(query) = &mut next.query {
                if !is_within(module, query.home) {
                    query.used = true;
                } else if matches!(
                    self.reach_cached(None, &glob.path, module, query.home, Last::Module),
                    Reach::Outside { .. }
                ) {
                    // It is reported at the `use`, and not again for what it imports.
                    continue;
                }
            }
            next.add_glob(module, whole.len());
            let through = glob.path.iter().chain(&whole).cloned().collect();
            self.resolve_step(through, module, next, visited, found, reached);
        }
    }

    /// All the code of a program: what rsfx parses itself, and the bodies and initializers in the
    /// Rust it passes through. Also returns diagnostics for the Rust it cannot parse and the files
    /// it did not find.
    pub fn code_of<'a>(&self, program: &'a Program) -> (Vec<Placed<'a>>, Vec<Diagnostic>) {
        let mut code = Vec::new();
        let mut unreadable = Vec::new();
        self.collect_code(program, "", &mut code, &mut unreadable);
        (code, unreadable)
    }

    fn collect_code<'a>(
        &self,
        program: &'a Program,
        module: &str,
        code: &mut Vec<Placed<'a>>,
        unreadable: &mut Vec<Diagnostic>,
    ) {
        for item in &program.items {
            let from = code.len();
            match item {
                Item::Function(func) => code.push(Placed::function(func, module)),
                Item::ImplBlock(block) => {
                    code.extend(self.methods_of(block, module));
                    for member in &block.raw_items {
                        let start = code.len();
                        let text = format!("impl T {{ {} }}", member.text);
                        let raw = RawCode {
                            text: &text,
                            line: member.span.line,
                            module,
                            members_from: &[],
                        };
                        self.collect_raw_code(&raw, code, unreadable);
                        // A member is in the same place as the methods: `Self` is the type of
                        // the `impl`, and in a handler it is one of the handler's.
                        self.apply_impl_header(block, module, &mut code[start..]);
                        for placed in &mut code[start..] {
                            placed.expanded_from.clone_from(&member.expanded_from);
                        }
                    }
                }
                Item::RawRust {
                    text,
                    span,
                    expanded_from,
                    members_from,
                    ..
                } => {
                    let raw = RawCode {
                        text,
                        line: span.line,
                        module,
                        members_from,
                    };
                    self.collect_raw_code(&raw, code, unreadable);
                    if expanded_from.is_some() {
                        for placed in &mut code[from..] {
                            placed.expanded_from.clone_from(expanded_from);
                        }
                    }
                }
                Item::EffectTrait(decl) => {
                    let start = code.len();
                    self.collect_raw_code(&RawCode::of_trait(decl, module), code, unreadable);
                    // An item without a name, such as a macro call, is not an operation.
                    for placed in code[start..].iter_mut().filter(|placed| !placed.nameless) {
                        if let Some(method) = decl.methods.iter().find(|m| {
                            m.declares && m.body_range.is_some() && m.name == placed.func.name
                        }) {
                            placed.adopt_operation(method);
                        }
                    }
                }
                Item::ModDecl {
                    name,
                    missing: Some(missing),
                    span,
                    ..
                } => {
                    let message = format!(
                        "rsfx cannot check the module `{}`: {missing}",
                        name.written()
                    );
                    // rsfx emits the `rustc` code for this error in place of `rustc`.
                    let diagnostic = Diagnostic::other("E0583", message, span.line);
                    unreadable.push(diagnostic.in_file(self.file_of(module)));
                }
                Item::ModInline { name, program, .. } => {
                    self.collect_code(program, &submodule(module, name.key()), code, unreadable);
                }
                _ => {}
            }
            // What a macro generates has no opt-out: `rustc` would reject the attribute in the
            // `macro_rules!`.
            for placed in &mut code[from..] {
                if placed.expanded_from.is_some() && !placed.func.attrs.is_empty() {
                    placed.func.to_mut().attrs.clear();
                }
            }
            // The contracts of a module's items were added by the recursion.
            if !matches!(item, Item::ModInline { .. }) {
                let contracts: Vec<Placed<'a>> =
                    code[from..].iter().flat_map(contracts_of).collect();
                code.extend(contracts);
            }
        }
    }

    fn collect_raw_code(
        &self,
        raw: &RawCode<'_>,
        code: &mut Vec<Placed<'_>>,
        unreadable: &mut Vec<Diagnostic>,
    ) {
        let RawCode {
            text, line, module, ..
        } = *raw;
        let items = match read_items(text) {
            Ok(items) => items,
            Err(error) => {
                let diagnostic = Diagnostic::new(
                    RsfxCode::E0001,
                    format!("rsfx cannot parse this item, so it cannot check it: {error}"),
                    line + error.span().start().line - 1,
                );
                unreadable.push(diagnostic.in_file(self.file_of(module)));
                return;
            }
        };
        for item in &items {
            match item {
                syn::Item::Fn(item) => {
                    let mut placed = raw.method(&item.attrs, &item.vis, &item.sig, &item.block);
                    placed.is_parsed_function = parses_function(&item.sig, None);
                    code.push(placed);
                }
                syn::Item::Const(item) => code.push(raw.value(&item.ident, &item.expr)),
                syn::Item::Static(item) => code.push(raw.value(&item.ident, &item.expr)),
                syn::Item::Macro(item) if item.ident.is_none() => {
                    code.push(raw.call(&item.mac, item));
                }
                syn::Item::Impl(block) => {
                    let owner = Ty::of(&block.self_ty);
                    let generics = type_params(&block.generics);
                    let (owner, resolved) = self.owner_of(owner, &generics, module);
                    let owner_by_ref = resolved.by_ref;
                    let (owner_home, owner_args) = (resolved.home, resolved.args);
                    let handles = block
                        .trait_
                        .as_ref()
                        .and_then(|(_, path, _)| self.effect_named(&names_of(path), module));
                    for item in &block.items {
                        let mut placed = match item {
                            syn::ImplItem::Fn(item) => {
                                let mut placed =
                                    raw.method(&item.attrs, &item.vis, &item.sig, &item.block);
                                placed.is_parsed_function = parses_function(&item.sig, Some(block));
                                placed
                            }
                            syn::ImplItem::Const(item) => raw.value(&item.ident, &item.expr),
                            syn::ImplItem::Macro(item) if self.is_own_macro(&item.mac, module) => {
                                raw.call(&item.mac, item)
                            }
                            _ => continue,
                        };
                        placed.owner = Some(owner.clone());
                        placed.owner_home = owner_home.clone();
                        placed.owner_args = owner_args.clone();
                        placed.owner_by_ref = owner_by_ref;
                        placed.type_params = type_params(&block.generics);
                        placed.bounds = bounds_of(&block.generics);
                        placed.handles = handles.cloned();
                        placed.of_trait = block.trait_.is_some();
                        let of_trait = block.trait_.as_ref();
                        placed.trait_name = of_trait.and_then(|(_, path, _)| names_of(path).pop());
                        if let Some((_, path, _)) = of_trait {
                            placed.trait_home = self.trait_home(path, module);
                        }
                        placed.is_provided = is_for_any_type(block);
                        code.push(placed);
                    }
                }
                syn::Item::Trait(decl) => {
                    let name = Word::of(&decl.ident);
                    let handles = self.effect_at(module, &name);
                    for item in &decl.items {
                        let mut placed = match item {
                            syn::TraitItem::Fn(item) => match &item.default {
                                Some(block) => {
                                    let inherited = &syn::Visibility::Inherited;
                                    raw.method(&item.attrs, inherited, &item.sig, block)
                                }
                                None => continue,
                            },
                            syn::TraitItem::Const(item) => match &item.default {
                                Some((_, value)) => raw.value(&item.ident, value),
                                None => continue,
                            },
                            syn::TraitItem::Macro(item) if self.is_own_macro(&item.mac, module) => {
                                raw.call(&item.mac, item)
                            }
                            _ => continue,
                        };
                        placed.owner = Some(name.clone());
                        placed.owner_home = Home::Own {
                            module: module.to_string(),
                            name: name.clone(),
                        };
                        placed.type_params = type_params(&decl.generics);
                        placed.handles = handles.cloned();
                        placed.is_provided = true;
                        code.push(placed);
                    }
                }
                _ => {}
            }
        }
    }

    /// The same as [`Self::parameter_effects`], with whether the port is received mutably (`&mut dyn Store`,
    /// or `&mut S` where `S: Store`).
    pub fn parameter_ports(&self, placed: &Placed<'_>) -> EffectSet {
        let (func, module) = (&*placed.func, &*placed.module);
        let mut ports = EffectSet::empty();
        for effect in self.parameter_effects(placed) {
            ports.insert_mut(effect, false);
        }
        if ports.is_empty() {
            return ports;
        }
        let text = head_of(func);
        let Ok(head) = syn::parse_str::<syn::ItemFn>(&text) else {
            return ports;
        };
        let bounds = bounds_of(&head.sig.generics);
        for input in &head.sig.inputs {
            let syn::FnArg::Typed(param) = input else {
                continue;
            };
            let mut names = Vec::new();
            if let Ok(tokens) = text[param.ty.span().byte_range()].parse() {
                idents_of(tokens, &mut names);
            }
            if !may_change(&param.ty, &names) {
                continue;
            }
            for effect in self.ports_named(&names, &bounds, module) {
                if self.can_change(&effect) {
                    ports.insert_mut(effect, true);
                }
            }
        }
        ports
    }

    /// The type parameters among the effects of a function.
    pub fn open_effects(&self, func: &FnDecl, module: &str) -> Open {
        if func.generics.is_empty() || func.effects.is_empty() {
            return Open::new();
        }
        let Ok(head) = syn::parse_str::<syn::ItemFn>(&head_of(func)) else {
            return Open::new();
        };
        let bounds = bounds_of(&head.sig.generics);
        let params = func.type_params().into_iter();
        params
            .map(|name| (Effect::Custom(name.clone()), name))
            .filter(|(effect, _)| func.effects.contains(effect))
            .map(|(effect, name)| {
                let bound = bounds.get(&name).into_iter();
                let bound = bound.flat_map(|ty| std::iter::once(&ty.name).chain(ty.also_names()));
                let bound =
                    bound.filter_map(|name| self.effect_named(std::slice::from_ref(name), module));
                (effect, bound.cloned().collect())
            })
            .collect()
    }

    fn collect_supers(&mut self, program: &Program, module: &str) {
        for item in &program.items {
            match item {
                Item::EffectTrait(decl) => {
                    let Ok(read) = syn::parse_str::<syn::ItemTrait>(&decl.raw_trait) else {
                        continue;
                    };
                    let supers = read.supertraits.iter().filter_map(|bound| match bound {
                        syn::TypeParamBound::Trait(bound) => {
                            self.effect_named(&names_of(&bound.path), module).cloned()
                        }
                        _ => None,
                    });
                    let supers = supers.collect();
                    self.supers.insert(decl.effect.clone(), supers);
                }
                Item::ModInline { name, program, .. } => {
                    self.collect_supers(program, &submodule(module, name.key()));
                }
                _ => {}
            }
        }
    }

    /// Collects the ports of every `#[effect] struct`.
    fn collect_port_fields(&mut self, program: &Program, module: &str) {
        for item in &program.items {
            match item {
                Item::EffectStruct(decl) => {
                    let Ok(read) = syn::parse_str::<syn::ItemStruct>(&decl.raw_struct) else {
                        continue;
                    };
                    let bounds = bounds_of(&read.generics);
                    let mut holds = EffectSet::empty();
                    for field in &read.fields {
                        let mut names = Vec::new();
                        let text = &decl.raw_struct[field.ty.span().byte_range()];
                        if let Ok(tokens) = text.parse() {
                            idents_of(tokens, &mut names);
                        }
                        for effect in self.ports_named(&names, &bounds, module) {
                            let is_mut = may_change(&field.ty, &names) && self.can_change(&effect);
                            holds.insert_mut(effect, is_mut);
                        }
                    }
                    let known = PortStruct {
                        holds,
                        lifetimes: read.generics.lifetimes().count(),
                        is_generic: read.generics.type_params().next().is_some()
                            || read.generics.const_params().next().is_some(),
                    };
                    self.port_structs
                        .insert(Effect::Custom(decl.name.clone()), known);
                }
                Item::ModInline { name, program, .. } => {
                    self.collect_port_fields(program, &submodule(module, name.key()));
                }
                _ => {}
            }
        }
    }

    /// The effects that the names in a type refer to, including those of the bounds of its type
    /// parameters.
    fn ports_named(
        &self,
        names: &[Word],
        bounds: &HashMap<Word, Ty>,
        module: &str,
    ) -> BTreeSet<Effect> {
        let bound = names.iter().filter_map(|name| bounds.get(name));
        let bound = bound.flat_map(|ty| std::iter::once(&ty.name).chain(ty.also_names()));
        names
            .iter()
            .chain(bound)
            .filter_map(|name| {
                self.effect_named(std::slice::from_ref(name), module)
                    .cloned()
            })
            .collect()
    }

    /// The effect that a type or a trait is: one with the name of an effect that is declared
    /// elsewhere is not. Where the place is not known, it is the effect only if no other module
    /// declares that name.
    pub fn effect_of(&self, of: &TypeRef) -> Option<&Effect> {
        let effect = self.effects.get(&of.name)?;
        let Some(key) = self.effect_homes.get(effect) else {
            return Some(effect);
        };
        let is_it = match &of.home {
            Home::Own { module, name } => *module == key.module && *name == key.name,
            Home::Body { .. } | Home::Outside => false,
            Home::Unknown | Home::Written(_) | Home::Bound(_) => self
                .declarations_of_name
                .get(&of.name)
                .is_none_or(|count| *count == 1),
        };
        is_it.then_some(effect)
    }

    /// The effect that `name` is in `module`: what the module declares by the name decides, and
    /// where it declares nothing by it, the name does.
    pub fn effect_at(&self, module: &str, name: &Word) -> Option<&Effect> {
        let effect = self.effects.get(name)?;
        if !self.declares_at(module, name) {
            return Some(effect);
        }
        let key = self.effect_homes.get(effect)?;
        (key.module == module && key.name == *name).then_some(effect)
    }

    /// Whether the module declares a type or a trait of this name.
    pub fn declares_at(&self, module: &str, name: &Word) -> bool {
        self.declared
            .contains_key(&(module.to_string(), name.clone()))
    }

    /// The type or trait that is the effect, under the name that declares it.
    pub fn type_of_effect(&self, effect: &Effect, name: &Word) -> Ty {
        let home = self.effect_homes.get(effect);
        let home = home.map_or(Home::Unknown, TypeKey::home);
        Ty::placed(name.written(), Vec::new(), home)
    }

    /// The effect of the `#[effect] struct` that the type is.
    fn port_struct(&self, of: &TypeRef) -> Option<&Effect> {
        let effect = self.effect_of(of)?;
        self.is_port_struct(effect).then_some(effect)
    }

    pub fn is_port_struct(&self, effect: &Effect) -> bool {
        self.port_structs.contains_key(effect)
    }

    pub fn port_structs(&self) -> &BTreeMap<Effect, PortStruct> {
        &self.port_structs
    }

    /// The effects of the ports of an `#[effect] struct`, including those of nested ones.
    pub fn held_in(&self, effect: &Effect) -> EffectSet {
        let mut all = EffectSet::empty();
        let mut seen = BTreeSet::new();
        let mut open = vec![effect.clone()];
        while let Some(one) = open.pop() {
            if !seen.insert(one.clone()) {
                continue;
            }
            for spec in self
                .port_structs
                .get(&one)
                .iter()
                .flat_map(|it| it.holds.specs())
            {
                if self.is_port_struct(&spec.effect) {
                    open.push(spec.effect.clone());
                } else {
                    all.insert_mut(spec.effect.clone(), spec.is_mut);
                }
            }
        }
        all
    }

    /// Whether an `#[effect] struct` holds a port for `effect`, and if so, whether mutably. The
    /// holder of the struct may use the port through it, but has no capability for the effect.
    pub fn port_within(&self, held: &Effect, effect: &Effect) -> Option<bool> {
        let within = self.held_in(held);
        let ports = within
            .specs()
            .filter(|spec| self.covers(&spec.effect, effect));
        let ports: Vec<bool> = ports.map(|spec| spec.is_mut).collect();
        // A nested `#[effect] struct` is not itself a port.
        let nested =
            self.is_port_struct(effect) && held != effect && self.contains_nested(held, effect);
        (!ports.is_empty() || nested).then(|| nested || ports.contains(&true))
    }

    fn contains_nested(&self, held: &Effect, effect: &Effect) -> bool {
        let mut seen = BTreeSet::new();
        let mut open = vec![held];
        while let Some(one) = open.pop() {
            if one == effect && one != held {
                return true;
            }
            if seen.insert(one)
                && let Some(known) = self.port_structs.get(one)
            {
                open.extend(known.holds.iter().filter(|one| self.is_port_struct(one)));
            }
        }
        false
    }

    /// The type of the parameter that holds a capability, without its `&`.
    pub fn capability_type(&self, effect: &Effect) -> String {
        let declared = self
            .effects
            .iter()
            .find(|(_, declared)| *declared == effect);
        match (declared, self.port_structs.get(effect)) {
            // What is not an effect of the program is a type parameter.
            (None, _) => effect.to_string(),
            (Some((name, _)), None) => format!("dyn {}", name.written()),
            (Some((name, _)), Some(known)) if known.lifetimes == 0 => name.written().to_string(),
            (Some((name, _)), Some(known)) => {
                format!(
                    "{}<{}>",
                    name.written(),
                    vec!["'_"; known.lifetimes].join(", ")
                )
            }
        }
    }

    /// Adds the transitive supertraits.
    fn close_supers(&mut self) {
        loop {
            let mut more = Vec::new();
            for (effect, supers) in &self.supers {
                for beyond in supers
                    .iter()
                    .filter_map(|one| self.supers.get(one))
                    .flatten()
                {
                    if !supers.contains(beyond) {
                        more.push((effect.clone(), beyond.clone()));
                    }
                }
            }
            if more.is_empty() {
                return;
            }
            for (effect, beyond) in more {
                self.supers.entry(effect).or_default().insert(beyond);
            }
        }
    }

    /// Whether holding `held` gives `effect`: it is the same effect, or a supertrait of `held`.
    pub fn covers(&self, held: &Effect, effect: &Effect) -> bool {
        held == effect
            || self
                .supers
                .get(held)
                .is_some_and(|supers| supers.contains(effect))
    }

    /// An operation of an effect, or of a supertrait of it.
    pub fn op(&self, effect: &Effect, name: &Word) -> Option<&OpSig> {
        std::iter::once(effect)
            .chain(self.supers.get(effect).into_iter().flatten())
            .find_map(|effect| self.ops.get(&(effect.clone(), name.clone())))
    }

    /// A method of an `#[effect] struct`, called on the capability for it.
    pub fn struct_op(&self, effect: &Effect, name: &Word) -> Option<OpSig> {
        let sig = self.fns.iter().find(|sig| {
            let owner = sig.owner_ty.as_ref();
            let owner = owner.and_then(|owner| self.port_struct(&owner.type_ref()));
            sig.name == *name && sig.receiver != Receiver::None && owner == Some(effect)
        })?;
        Some(OpSig {
            module: sig.module.clone(),
            takes_mut: sig.effects.get(effect).is_some_and(|spec| spec.is_mut),
            ret: sig.ret.clone(),
            transition: None,
            given: sig.given.clone(),
            // A method of a struct is checked where it is declared.
            given_is_whole: true,
        })
    }

    /// Whether an effect, or a supertrait of it, has an operation that takes `&mut self`.
    fn can_change(&self, effect: &Effect) -> bool {
        self.ops
            .iter()
            .any(|((of, _), op)| op.takes_mut && self.covers(effect, of))
    }

    /// The effects a value of this type carries, when all that is known of it is its traits.
    pub fn ports(&self, ty: &Ty) -> Vec<Effect> {
        let ty = ty.pointee();
        if ty.is_constructed {
            return Vec::new();
        }
        ty.refs()
            .filter_map(|of| self.effect_of(&of).cloned())
            .chain(ty.args.iter().flat_map(|arg| self.ports(arg)))
            .collect()
    }

    /// The functions in the Rust that rsfx passes through.
    pub fn functions_in_raw(&self, text: &str, line: usize, module: &str) -> Vec<Placed<'_>> {
        let mut code = Vec::new();
        let raw = RawCode {
            text,
            line,
            module,
            members_from: &[],
        };
        // The check reports what cannot be parsed.
        self.collect_raw_code(&raw, &mut code, &mut Vec::new());
        code
    }

    /// Builds a `Placed` for a default method with `with { .. }` inside an `#[effect] trait`.
    pub fn default_method_placed<'a>(
        &self,
        decl: &EffectTraitDecl,
        method: &EffectMethod,
        module: &str,
    ) -> Option<Placed<'a>> {
        let mut code = Vec::new();
        let mut unreadable = Vec::new();
        self.collect_raw_code(&RawCode::of_trait(decl, module), &mut code, &mut unreadable);
        for mut placed in code {
            if !placed.nameless && placed.func.name == method.name {
                placed.adopt_operation(method);
                return Some(placed);
            }
        }
        None
    }

    /// The effects a function receives through its parameters when it has no `with` and takes
    /// ports as ordinary arguments.
    pub fn parameter_effects(&self, placed: &Placed<'_>) -> BTreeSet<Effect> {
        let (func, module) = (&*placed.func, &*placed.module);
        if func.declares {
            if let Some(owner) = placed.owner_type()
                && let Some(effect) = self.effect_of(&owner.type_ref())
                && params_of(func).receiver != Receiver::None
            {
                return BTreeSet::from([effect.clone()]);
            }
            return BTreeSet::new();
        }
        // A `where` clause follows the return type.
        let bounds = func
            .return_type
            .as_deref()
            .and_then(|text| text.split_once("where"))
            .map_or("", |(_, bounds)| bounds);
        let mut names = Vec::new();
        for text in [&*func.generics, &*func.params, bounds] {
            if let Ok(tokens) = text.parse() {
                idents_of(tokens, &mut names);
            }
        }
        if params_of(func).receiver != Receiver::None {
            let owner = placed.owner_type();
            let owner = owner.filter(|owner| self.port_struct(&owner.type_ref()).is_some());
            names.extend(owner.map(|owner| owner.name));
        }
        names
            .into_iter()
            .filter_map(|name| self.effect_named(&[name], module).cloned())
            .collect()
    }

    /// The effect a path to a trait names.
    fn effect_named(&self, path: &[Word], module: &str) -> Option<&Effect> {
        self.expand(path, module)
            .iter()
            .find_map(|found| self.effect_at(&found.module, found.path.last()?))
    }

    /// The effect a handler's method has when it is called on the handler itself.
    fn handler_effects(&self, effect: &Effect, method: &Word) -> EffectSet {
        let mut effects = EffectSet::empty();
        let op = self.ops.get(&(effect.clone(), method.clone()));
        effects.insert_mut(effect.clone(), op.is_some_and(|op| op.takes_mut));
        if let Some(op) = op {
            effects.extend_from(&op.given);
        }
        effects
    }

    /// Whether it is a call of a `macro_rules!` of the program.
    fn is_own_macro(&self, call: &syn::Macro, module: &str) -> bool {
        self.macros.rules(&names_of(&call.path), module).is_some()
    }

    /// Calls [`Macros::expanded_in_bodies`].
    #[cfg(test)]
    pub fn expanded_in_bodies(&self) -> usize {
        self.macros.expanded_in_bodies()
    }

    /// Calls [`Macros::definition_of`].
    pub fn definition_of(&self, call: &BodyCall<'_>) -> Option<Rc<Definition>> {
        self.macros.definition_of(call)
    }

    /// Calls [`Macros::kind_of`], for a call of which `call.local` are all the macros around it.
    pub fn kind_of_macro(&self, call: &BodyCall<'_>) -> MacroKind {
        self.macros.kind_of(call, &BTreeSet::new())
    }

    /// Calls [`Macros::is_of_std`].
    pub fn is_macro_of_std(&self, path: &[Word], module: &str) -> bool {
        self.macros.is_of_std(path, module)
    }

    /// Whether what a `use` names is a macro that does not have the name of one that writes to the
    /// console: one of the program, or something of which `rsfx` finds no other item.
    pub fn is_other_than_console(&self, found: &Found) -> bool {
        let one = std::slice::from_ref(found);
        let is_item = [Namespace::Value, Namespace::Type]
            .map(|namespace| self.presence(one, namespace, &found.module))
            .contains(&Presence::Declared);
        found.path.last().is_some_and(|name| {
            !is_console_macro(name.key()) && (self.macros.defines(name) || !is_item)
        })
    }

    /// The macro calls in the body of a function, in the value of a `const` or a `static`, or in a
    /// contract.
    pub fn calls_of_code(&self, placed: &Placed<'_>) -> Rc<BodyCalls> {
        let body = &placed.func.body;
        let key = (body.clone(), placed.module.clone(), placed.unexpanded);
        if let Some(known) = self.calls_cache.borrow().get(&key) {
            return Rc::clone(known);
        }
        // A body that cannot be parsed is reported elsewhere.
        let tokens = body.parse().unwrap_or_default();
        let calls = Rc::new(self.calls_of_body(tokens, &placed.module, placed.unexpanded));
        self.calls_cache.borrow_mut().insert(key, Rc::clone(&calls));
        calls
    }

    /// The same code with that of its macro calls in their place (`None`: it cannot be parsed, which
    /// is reported elsewhere). Functions of one text share it: it has no line of the file.
    pub fn expanded_body(&self, placed: &Placed<'_>) -> Option<Rc<ExpandedBody>> {
        let body = &placed.func.body;
        let key = (body.clone(), placed.module.clone(), placed.unexpanded);
        if let Some(known) = self.expanded_cache.borrow().get(&key) {
            return known.clone();
        }
        let calls = self.calls_of_code(placed);
        let expanded = ExpandedBody::of(&Code::of(placed), &self.macros, &calls);
        let expanded = expanded.map(Rc::new);
        let mut cache = self.expanded_cache.borrow_mut();
        cache.insert(key, expanded.clone());
        expanded
    }

    /// The same for code that is no body and no contract, such as the length of an array in a
    /// signature.
    pub fn expanded_code(&self, code: &Code<'_>) -> Option<Rc<ExpandedBody>> {
        // `None` as below.
        let tokens = code.text.parse().ok()?;
        let calls = Rc::new(self.calls_of_body(tokens, code.module, code.unexpanded));
        ExpandedBody::of(code, &self.macros, &calls).map(Rc::new)
    }

    /// Calls [`ExpandedBody::of_call`].
    pub fn text_of_call(
        &self,
        code: &Rc<ExpandedBody>,
        bang: usize,
        most: usize,
        module: &str,
    ) -> Option<Rc<ExpandedBody>> {
        let text = code.of_call(bang, most, &self.macros, module);
        text.map(Rc::new)
    }

    /// Calls [`ExpandedBody::macros_of_calls`].
    pub fn macros_of_calls(&self, code: &ExpandedBody, module: &str) -> Vec<Rc<Definition>> {
        code.macros_of_calls(&self.macros, module)
    }

    /// Calls [`ExpandedBody::macros_of_call`].
    pub fn macros_of_call(
        &self,
        code: &ExpandedBody,
        call: &syn::Macro,
        module: &str,
    ) -> Vec<Rc<Definition>> {
        code.macros_of_call(call, &self.macros, module)
    }

    /// The same for tokens that are no body and no contract, such as an expression in a type
    /// ([`macros_behind_calls`]).
    pub fn macros_of_tokens(&self, tokens: TokenStream, module: &str) -> Vec<Rc<Definition>> {
        let calls = self.calls_of_body(tokens.clone(), module, None);
        macros_behind_calls(tokens, &calls, &self.macros, module)
    }

    /// Calls [`Macros::definitions_at`].
    pub fn definitions_at(
        &self,
        module: &str,
        name: &Word,
        rules: &TokenStream,
    ) -> Vec<Rc<Definition>> {
        self.macros.definitions_at(module, name, rules)
    }

    /// Calls [`Macros::calls_of_body`].
    pub fn calls_of_body(
        &self,
        tokens: TokenStream,
        module: &str,
        unexpanded: Option<usize>,
    ) -> BodyCalls {
        self.macros.calls_of_body(tokens, module, unexpanded)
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

    pub fn is_capability(&self, effect: &Effect, open: &Open) -> bool {
        open.contains_key(effect) || self.effects.values().any(|known| known == effect)
    }

    /// The effect for which `using <name> = ..` supplies a handler: an effect of the program,
    /// resolved from the name as in a `with`, and never an rsfx effect.
    pub fn used_as(&self, name: &Word) -> Effect {
        let name = name.written();
        let here = declared_as(name, self.effects.keys().map(Word::written));
        // A `with` is resolved against the whole program. Where a `#[cfg(..)]` removes the
        // declaration in this configuration, the name still refers to the same effect.
        let anywhere = || declared_as(name, self.shadowed_effects.values().map(Word::written));
        let declared = here.or_else(anywhere).unwrap_or(name);
        Effect::Custom(Word::from_source(declared))
    }

    /// What shadows the name of this rsfx effect in a function with these type parameters in its
    /// `with`, so that the plain name does not refer to it.
    pub fn shadowing<'a>(&'a self, effect: &Effect, open: &'a Open) -> Option<Shadowing<'a>> {
        if matches!(effect, Effect::Custom(_)) {
            return None;
        }
        let mut params = open.keys();
        let param = params.find(|param| Effect::of_rsfx(param.key()).as_ref() == Some(effect));
        match param {
            Some(param) => Some(Shadowing::TypeParam(param.name())),
            None => self
                .shadowed_effects
                .get(effect)
                .map(|name| Shadowing::Declared(name.written())),
        }
    }

    /// The display name of an effect: `std::Clock` for an rsfx effect whose name is shadowed.
    pub fn shown(&self, effect: &Effect, open: &Open) -> String {
        match self.shadowing(effect, open) {
            Some(_) => format!("std::{effect}"),
            None => effect.to_string(),
        }
    }

    /// The effects of a set that are passed as capabilities, with whether they are `mut`.
    pub fn capabilities(&self, effects: &EffectSet, open: &Open) -> Vec<(Effect, bool)> {
        effects
            .specs()
            .filter(|spec| self.is_capability(&spec.effect, open))
            .map(|spec| (spec.effect.clone(), spec.is_mut))
            .collect()
    }

    /// The function that a path names, from the candidates the path may resolve to. `owner` is
    /// the type that `Self` refers to there.
    pub fn function(&self, found: &[Found], owner: Option<&Ty>) -> Callee<'_> {
        for place in found {
            if let Some(effect) = std_effect(&place.path) {
                return Callee::Std(effect);
            }
            match self.function_at(place, owner) {
                Callee::Unknown => {}
                callee => return callee,
            }
        }
        Callee::Unknown
    }

    fn function_at(&self, place: &Found, owner: Option<&Ty>) -> Callee<'_> {
        choose(self.sigs_of(&self.path_candidates(place, owner)))
    }

    fn sigs_of(&self, all: &[FnId]) -> Vec<&FnSig> {
        all.iter().map(|id| self.sig(*id)).collect()
    }

    /// The functions that one resolution of a path names by its last segment and what is before
    /// it.
    pub fn path_candidates(&self, place: &Found, owner: Option<&Ty>) -> Vec<FnId> {
        let Some((name, qualifiers)) = place.path.split_last() else {
            return Vec::new();
        };
        let of = self.qualifier_of(qualifiers, &place.module, owner);
        self.sigs()
            .filter(|(_, sig)| sig.name == *name)
            .filter(|(_, sig)| match &of {
                Some(of) => sig.may_be_of(of),
                None => sig.owner.is_none() && sig.module == place.module,
            })
            .map(|(id, _)| id)
            .collect()
    }

    /// Whether `name(..)` in `module` calls an item of the program with that name: a function, a
    /// `struct Name(..);`, a variant of an enum, a `const` or a `static` that holds one, or what a
    /// `use` names. A name that only a `use krate::*;` may import from another crate is unknown,
    /// and not counted.
    pub fn is_called(&self, name: &Word, module: &str) -> bool {
        let found = self.expand(std::slice::from_ref(name), module);
        found.iter().any(|found| match found.path.as_slice() {
            _ if found.by_use() => true,
            [name] => {
                let is_function = |sig: &FnSig| {
                    sig.owner.is_none() && sig.module == found.module && sig.name == *name
                };
                let key = (found.module.clone(), name.clone());
                let is_tuple = matches!(
                    self.declared.get(&key),
                    Some(Declaration::Struct(fields)) if fields.form == Form::Tuple
                );
                is_tuple
                    || self.fns.iter().any(is_function)
                    || self.is_constant(std::slice::from_ref(found))
                    || self.foreign.contains(&key)
            }
            _ => self
                .variant_among(std::slice::from_ref(found), None)
                .is_some(),
        })
    }

    /// The type whose method `name` a value of type `ty` calls: what a `Box`, an `Rc` or an `Arc`
    /// points to, unless an `impl` for the pointer itself has the method.
    pub fn method_receiver<'t>(&self, ty: &'t Ty, name: &Word) -> &'t Ty {
        match ty.args.first() {
            Some(inner)
                if matches!(ty.std_key(), "Box" | "Rc" | "Arc")
                    && !self.is_implemented_for_pointer(ty, name) =>
            {
                self.method_receiver(inner, name)
            }
            _ => ty,
        }
    }

    /// Whether an `impl` for this `Box`, `Rc` or `Arc` itself has the method `name`.
    pub fn is_implemented_for_pointer(&self, ty: &Ty, name: &Word) -> bool {
        matches!(ty.std_key(), "Box" | "Rc" | "Arc")
            && self.fns.iter().any(|sig| {
                let of = sig.owner_ty.as_ref();
                sig.name == *name
                    && sig.receiver != Receiver::None
                    && sig.may_be_of(&ty.type_ref())
                    && of.is_some_and(|of| fits_args(&of.args, &ty.args))
            })
    }

    /// The method `name` of a value of type `ty` (`None`: the type is not known here).
    pub fn method(&self, ty: Option<&Ty>, name: &Word) -> Callee<'_> {
        let ty = ty.map(|ty| self.method_receiver(ty, name));
        let ty = ty.filter(|ty| ty.is_known());
        let callee = choose(self.sigs_of(&self.method_candidates(ty, name)));
        let outside = || {
            let ty = ty.filter(|ty| !self.is_program_type(ty))?;
            outside_effect(ty, name.key())
        };
        match (callee, std_method_effect(ty, name.key()).or_else(outside)) {
            (Callee::Unknown, Some(effect)) => Callee::Std(effect),
            (callee, _) => callee,
        }
    }

    /// The methods `name` that the declarations of `ty` have, and those of the supertraits of an
    /// effect (`None`: each method of the name that is not of a handler).
    pub fn method_candidates(&self, ty: Option<&Ty>, name: &Word) -> Vec<FnId> {
        // A method of a trait may be one of its supertraits.
        let through: Vec<&Effect> = ty
            .into_iter()
            .flat_map(Ty::refs)
            .filter_map(|of| self.effect_of(&of))
            .filter_map(|effect| self.supers.get(effect))
            .flatten()
            .collect();
        let owned_by = |sig: &FnSig, ty: &Ty| {
            ty.refs().any(|of| sig.may_be_of(&of))
                || (sig.handler
                    && sig.owner_ty.as_ref().is_some_and(|owner| {
                        let effect = self.effect_of(&owner.type_ref());
                        effect.is_some_and(|effect| through.contains(&effect))
                    }))
        };
        self.sigs()
            .filter(|(_, sig)| sig.receiver != Receiver::None && sig.name == *name)
            .filter(|(_, sig)| match ty {
                Some(ty) => owned_by(sig, ty),
                // Names like `len` and `get` are operations of many effects.
                None => !sig.handler,
            })
            .map(|(id, _)| id)
            .collect()
    }

    /// The operation `name` of an effect or of a supertrait of it, in the list.
    pub fn op_id(&self, effect: &Effect, name: &Word) -> Option<FnId> {
        let mut all = std::iter::once(effect).chain(self.supers.get(effect).into_iter().flatten());
        all.find_map(|effect| {
            let is_it = |sig: &FnSig| {
                let of = sig.owner_ty.as_ref().map(Ty::type_ref);
                sig.source == Source::Operation
                    && sig.name == *name
                    && of.and_then(|of| self.effect_of(&of)) == Some(effect)
            };
            self.sigs().find(|(_, sig)| is_it(sig)).map(|(id, _)| id)
        })
    }

    /// The method `name` that the modules provide for a type declared in a body (`None`: they
    /// provide none): a default method of one of the traits of the modules that it implements, or a
    /// member of an `impl<T> Trait for T`. If `is_trait`, the type is a trait with these
    /// supertraits, and its value may be of any type that implements them. The methods of the
    /// handlers of an effect are not included.
    pub fn method_of_traits(
        &self,
        traits: &[Ty],
        is_trait: bool,
        name: &Word,
    ) -> Option<Callee<'_>> {
        let methods = self.fns.iter().filter(|sig| sig.name == *name);
        let methods = methods.filter(|sig| sig.receiver != Receiver::None && !sig.handler);
        let methods: Vec<&FnSig> = methods.collect();
        let is_default_of = |sig: &FnSig, of: &Ty| {
            let owner = sig.owner.as_ref().filter(|_| sig.trait_ref.is_none());
            owner.is_some_and(|owner| {
                let home = Home::Own {
                    module: sig.module.clone(),
                    name: owner.clone(),
                };
                of.is_trait(owner, &home)
            })
        };
        let is_in_impl_of = |sig: &FnSig, of: &Ty| {
            let implemented = sig.trait_ref.as_ref();
            implemented.is_some_and(|one| of.is_trait(&one.name, &one.home))
        };
        let of_supertraits = methods.iter().copied().filter(|sig| {
            let is_of = |of: &Ty| is_default_of(sig, of) || is_in_impl_of(sig, of);
            is_trait && traits.iter().any(is_of)
        });
        let of_supertraits: Vec<&FnSig> = of_supertraits.collect();
        if !of_supertraits.is_empty() {
            return Some(choose(of_supertraits));
        }
        let provided = methods.iter().copied().filter(|sig| {
            let is_for_any = sig.trait_ref.is_some();
            sig.is_provided && (is_for_any || traits.iter().any(|of| is_default_of(sig, of)))
        });
        let provided: Vec<&FnSig> = provided.collect();
        (!provided.is_empty()).then(|| choose(provided))
    }
}

/// The names that exist in a program.
#[derive(Debug, Default)]
pub struct ProgramNames {
    /// Those of each module: what it declares, and what a `use` names.
    pub of_modules: BTreeSet<(String, Word)>,
    /// The functions of each type or trait, and the variants of each enum.
    pub of_types: BTreeSet<(Word, Word)>,
    pub effects: BTreeSet<Word>,
}

impl Symbols {
    pub fn program_names(&self) -> ProgramNames {
        let mut of_modules: BTreeSet<(String, Word)> = self.declared.keys().cloned().collect();
        of_modules.extend(self.aliases.keys().cloned());
        of_modules.extend(self.statics.keys().cloned());
        of_modules.extend(self.foreign.iter().cloned());
        let imported = self.imports.iter().flat_map(|(module, all)| {
            let names = all.names.keys();
            names.map(move |name| (module.clone(), name.clone()))
        });
        of_modules.extend(imported);
        let modules = self.modules.keys().filter(|module| !module.is_empty());
        of_modules.extend(modules.map(|module| {
            let name = module.rsplit("::").next().unwrap_or_default();
            (parent(module).to_string(), Word::from_source(name))
        }));
        let mut of_types = BTreeSet::new();
        for sig in &self.fns {
            match &sig.owner {
                Some(owner) => of_types.insert((owner.clone(), sig.name.clone())),
                None => of_modules.insert((sig.module.clone(), sig.name.clone())),
            };
        }
        for (of, info) in &self.infos {
            let variants = info.variants.iter().flatten();
            of_types.extend(variants.map(|one| (of.name.clone(), one.clone())));
        }
        ProgramNames {
            of_modules,
            of_types,
            effects: self.effects.keys().cloned().collect(),
        }
    }
}

impl ReturnTypes for Symbols {
    fn of_path(&self, found: &[Found], owner: Option<&Ty>, _: &HashMap<Word, Ty>) -> Option<Ty> {
        match self.function(found, owner) {
            Callee::Known(sig) => sig.full_ret.clone(),
            _ => None,
        }
    }

    fn of_method(&self, on: &Ty, name: &Word) -> Option<Ty> {
        let Callee::Known(sig) = self.method(Some(on), name) else {
            return None;
        };
        let params = sig
            .owner_ty
            .as_ref()
            .map(|of| self.params_of_type(&of.type_ref()));
        let ty = sig.full_ret.clone()?;
        Some(ty.with_args(params.unwrap_or_default(), &on.args, false))
    }
}

fn choose(candidates: Vec<&FnSig>) -> Callee<'_> {
    match candidates.split_first() {
        None => Callee::Unknown,
        Some((first, rest)) => {
            let same = |sig: &&FnSig| {
                sig.effects == first.effects
                    && same_shape(&sig.ret, &first.ret)
                    && sig.receiver == first.receiver
            };
            if rest.iter().all(same) {
                Callee::Known(Box::new(common_of(first, rest)))
            } else if candidates.iter().all(|sig| sig.effects.is_empty()) {
                // Every candidate has no effect.
                Callee::Unknown
            } else {
                Callee::Ambiguous
            }
        }
    }
}

/// Whether the type arguments that an `impl` writes, where a type parameter of it is marked, may
/// be these.
fn fits_args(patterns: &[Ty], args: &[Ty]) -> bool {
    patterns.len() == args.len()
        && patterns.iter().zip(args).all(|(pattern, arg)| {
            pattern.param_name().is_some()
                || (pattern.name == arg.name && fits_args(&pattern.args, &arg.args))
        })
}

/// Whether the two are the same but for where each type in them is declared.
pub fn same_shape(one: &Option<Ty>, other: &Option<Ty>) -> bool {
    match (one, other) {
        (Some(one), Some(other)) => one.same_shape(other),
        (one, other) => one.is_none() && other.is_none(),
    }
}

/// The signature that stands for candidates that are called alike: where their return types are
/// declared in different places, the place is not known.
fn common_of<'a>(first: &'a FnSig, rest: &[&FnSig]) -> Cow<'a, FnSig> {
    let mut sig = Cow::Borrowed(first);
    for other in rest {
        let ret = common_ty(&sig.ret, &other.ret);
        let full_ret = common_ty(&sig.full_ret, &other.full_ret);
        if ret != sig.ret || full_ret != sig.full_ret {
            let sig = sig.to_mut();
            sig.ret = ret;
            sig.full_ret = full_ret;
        }
    }
    sig
}

fn common_ty(one: &Option<Ty>, other: &Option<Ty>) -> Option<Ty> {
    match (one, other) {
        (Some(one), Some(other)) if one.same_shape(other) => Some(one.common(other)),
        _ => one.clone(),
    }
}

/// What some code implements.
#[derive(Default)]
struct Implemented {
    /// The traits, each with the path of the type it is implemented for, and whether the `impl` is
    /// in a nested module or a body.
    impls: Vec<(Vec<Word>, Vec<Word>, bool)>,
    /// The `impl`s of traits outside nested modules and bodies that declare associated types.
    associated: Vec<syn::ItemImpl>,
    nesting: usize,
    /// The other names that a `use .. as` or a `type` gives to a trait or a type, each with the name
    /// it stands for.
    renamed: Vec<(Word, Word)>,
    /// Whether a macro definition or the arguments of a macro call name `Clone`: it is not known
    /// for which type they may implement it.
    has_clone_in_macro: bool,
}

impl Implemented {
    // The check of the code reports what cannot be parsed.
    fn in_text(&mut self, text: &str) {
        if let Ok(file) = syn::parse_str::<syn::File>(text) {
            self.visit_file(&file);
        }
    }

    fn in_body(&mut self, body: &str) {
        if let Ok(body) = parse_body(body, 1) {
            self.nesting += 1;
            self.visit_block(&body.block);
            self.nesting -= 1;
        }
    }

    /// The name, and all those that it stands for. A name may be renamed in several blocks.
    fn names_behind(&self, name: &Word) -> Vec<Word> {
        let mut all = vec![name.clone()];
        let mut at = 0;
        while at < all.len() {
            for (name, of) in &self.renamed {
                if *name == all[at] && !all.contains(of) {
                    all.push(of.clone());
                }
            }
            at += 1;
        }
        all
    }
}

impl<'ast> Visit<'ast> for Implemented {
    fn visit_item_mod(&mut self, item: &'ast syn::ItemMod) {
        self.nesting += 1;
        syn::visit::visit_item_mod(self, item);
        self.nesting -= 1;
    }

    fn visit_block(&mut self, block: &'ast syn::Block) {
        self.nesting += 1;
        syn::visit::visit_block(self, block);
        self.nesting -= 1;
    }

    fn visit_use_rename(&mut self, item: &'ast syn::UseRename) {
        let names = (Word::of(&item.rename), Word::of(&item.ident));
        self.renamed.push(names);
    }

    fn visit_item_type(&mut self, item: &'ast syn::ItemType) {
        if let syn::Type::Path(of) = &*item.ty
            && let Some(of) = of.path.segments.last()
        {
            let names = (Word::of(&item.ident), Word::of(&of.ident));
            self.renamed.push(names);
        }
        syn::visit::visit_item_type(self, item);
    }

    fn visit_macro(&mut self, one: &'ast syn::Macro) {
        let mut names = Vec::new();
        idents_of(one.tokens.clone(), &mut names);
        let is_clone = |name: &Word| name == StdTrait::Clone.name();
        self.has_clone_in_macro |= names.iter().any(is_clone);
    }

    fn visit_item_impl(&mut self, block: &'ast syn::ItemImpl) {
        if let Some((_, of, _)) = &block.trait_
            && let syn::Type::Path(ty) = &*block.self_ty
        {
            let path = names_of(&ty.path);
            self.impls.push((names_of(of), path, self.nesting > 0));
        }
        let is_type = |item: &syn::ImplItem| matches!(item, syn::ImplItem::Type(_));
        if block.trait_.is_some() && self.nesting == 0 && block.items.iter().any(is_type) {
            self.associated.push(block.clone());
        }
        syn::visit::visit_item_impl(self, block);
    }
}

/// The code of an item that rsfx passes through unchanged.
struct RawCode<'t> {
    text: &'t str,
    /// The line the text starts on.
    line: usize,
    module: &'t str,
    /// The parts of the text that macro calls among the members of a block expanded to.
    members_from: &'t [MemberExpansion],
}

impl<'t> RawCode<'t> {
    fn of_trait(decl: &'t EffectTraitDecl, module: &'t str) -> Self {
        Self {
            text: &decl.raw_trait,
            line: decl.span.line,
            module,
            members_from: &decl.members_from,
        }
    }

    fn slice(&self, span: proc_macro2::Span) -> String {
        self.text[span.byte_range()].to_string()
    }

    fn code(&self, name: Word, body: String, body_at: proc_macro2::Span) -> Placed<'static> {
        let span = Span::new(self.line + body_at.start().line - 1);
        let expanded_from = macro_at(self.members_from, body_at);
        Placed {
            func: Cow::Owned(FnDecl {
                docs: Vec::new(),
                inner_docs: Vec::new(),
                attrs: Vec::new(),
                visibility: Visibility::default(),
                qualifiers: Qualifiers::default(),
                name,
                generics: String::new(),
                params: "()".to_string(),
                return_type: None,
                effects: EffectSet::empty(),
                declares: false,
                effect_aliases: Vec::new(),
                unresolved: Vec::new(),
                alias_uses: Vec::new(),
                contracts: Vec::new(),
                body,
                body_at: 0,
                params_span: span,
                return_span: span,
                where_span: None,
                body_span: span,
                head_span: span,
                span,
            }),
            module: self.module.to_string(),
            owner: None,
            owner_home: Home::Unknown,
            owner_args: Vec::new(),
            owner_by_ref: false,
            type_params: Vec::new(),
            bounds: HashMap::new(),
            handles: None,
            of_trait: false,
            trait_name: None,
            trait_home: Home::Unknown,
            is_provided: false,
            lowered: false,
            nameless: true,
            is_contract: false,
            with_args: None,
            is_parsed_function: false,
            raw_at: None,
            expanded_from: expanded_from.cloned(),
            unexpanded: None,
        }
    }

    fn value(&self, name: &impl Spanned, value: &impl Spanned) -> Placed<'static> {
        let body = format!("{{ {} }}", self.slice(value.span()));
        let name = Word::from_source(&self.slice(name.span()));
        let mut placed = self.code(name, body, value.span());
        // The `{ ` added above is not in the source text.
        placed.raw_at = value.span().byte_range().start.checked_sub(2);
        placed
    }

    /// A macro call that is the whole `item`.
    fn call(&self, call: &syn::Macro, item: &impl Spanned) -> Placed<'static> {
        let mut placed = self.value(&call.path, item);
        let bang = call.bang_token.span.byte_range().start;
        // After the `{ ` added above.
        placed.unexpanded = Some(bang + 2 - item.span().byte_range().start);
        placed
    }

    /// A function. Of its attributes it keeps the [opt-outs](crate::domain::opt_out): the other
    /// rules of attributes do not apply to Rust that rsfx passes through.
    fn method(
        &self,
        attrs: &[syn::Attribute],
        vis: &syn::Visibility,
        sig: &syn::Signature,
        block: &syn::Block,
    ) -> Placed<'static> {
        let body = block.brace_token.span.join();
        let mut placed = self.code(Word::of(&sig.ident), self.slice(body), body);
        placed.nameless = false;
        placed.raw_at = Some(body.byte_range().start);
        let func = placed.func.to_mut();
        let opt_outs = attrs.iter().filter(|attr| is_opt_out(attr));
        func.attrs = opt_outs
            .map(|attr| Attr {
                text: self.slice(attr.span()),
                span: Span::new(self.line + attr.span().start().line - 1),
                is_inner: false,
            })
            .collect();
        func.visibility = visibility_of(vis);
        func.span = Span::new(self.line + sig.ident.span().start().line - 1);
        func.head_span = func.span;
        func.params = self.slice(sig.paren_token.span.join());
        if let (Some(lt), Some(gt)) = (&sig.generics.lt_token, &sig.generics.gt_token) {
            let (start, end) = (lt.span().byte_range().start, gt.span().byte_range().end);
            func.generics = self.text[start..end].to_string();
        }
        if let syn::ReturnType::Type(_, ty) = &sig.output {
            let bounds = sig.generics.where_clause.as_ref();
            let bounds = bounds.map_or_else(String::new, |bounds| self.slice(bounds.span()));
            func.return_type = Some(format!("{} {bounds}", self.slice(ty.span())));
        }
        placed
    }
}

/// The macro whose expansion contains the code at `span` in the text of a block.
pub fn macro_at(members_from: &[MemberExpansion], span: proc_macro2::Span) -> Option<&Word> {
    let mut all = members_from.iter();
    let found = all.find(|one| one.range.contains(&span.byte_range().start));
    found.map(|one| &one.name)
}

/// The contracts of a function, as code. They run when it is called and when it returns, and have
/// no effect.
fn contracts_of<'a>(placed: &Placed<'a>) -> Vec<Placed<'a>> {
    let contracts = placed.func.contracts.iter();
    contracts
        .zip(contracts_with_args(placed))
        .map(|(contract, with_args)| {
            let raw = RawCode {
                text: "",
                line: contract.span.line,
                module: &placed.module,
                members_from: &[],
            };
            let body = format!("{{ {} }}", contract.expr_without_old());
            let mut code = raw.code(
                placed.func.name.clone(),
                body,
                proc_macro2::Span::call_site(),
            );
            code.func.to_mut().span = contract.span;
            code.func.to_mut().body_span = contract.span;
            code.is_contract = true;
            let calls_macro = code.func.body.contains('!');
            code.with_args = calls_macro.then(|| Box::new(with_args));
            code
        })
        .collect()
}

/// The contracts of a function as code that takes the function's parameters, and `result`.
pub fn contracts_with_args<'a>(placed: &Placed<'a>) -> Vec<Placed<'a>> {
    let func = &*placed.func;
    // A `where` clause may follow the type.
    let given = func.return_type.as_deref().and_then(|text| {
        let first = |input: ParseStream<'_>| {
            let ty: syn::Type = input.parse()?;
            input.parse::<TokenStream>()?;
            Ok(ty)
        };
        first.parse_str(text).ok()
    });
    let given = given.map_or_else(|| "()".to_string(), |ty| ty.to_token_stream().to_string());
    let params = func.params.trim();
    let params = params.strip_suffix(')').unwrap_or(params).trim_end();
    let comma = if params.ends_with(['(', ',']) {
        ""
    } else {
        ","
    };
    let of = |contract: &Contract| {
        let mut code = placed.clone();
        code.is_contract = true;
        let func = code.func.to_mut();
        // `requires` cannot refer to `result`, which does not exist yet.
        if contract.kind != ContractKind::Requires {
            func.params = format!("{params}{comma} result: {given})");
        }
        func.body = format!("{{ {} }}", contract.expr_without_old());
        (func.span, func.body_span) = (contract.span, contract.span);
        func.contracts.clear();
        code
    };
    func.contracts.iter().map(of).collect()
}

/// Collects every identifier among some tokens.
pub fn idents_of(tokens: TokenStream, names: &mut Vec<Word>) {
    for token in tokens {
        match token {
            TokenTree::Group(group) => idents_of(group.stream(), names),
            TokenTree::Ident(ident) => names.push(Word::of(&ident)),
            _ => {}
        }
    }
}

/// The type of a `static` (`None`: it is `static mut`).
pub fn static_type(item: &syn::ItemStatic) -> Option<Ty> {
    let is_mut = matches!(item.mutability, syn::StaticMutability::Mut(_));
    (!is_mut).then(|| Ty::full(&item.ty))
}

/// The `static`s of `thread_local! { .. }`.
pub fn thread_locals(mac: &syn::Macro) -> Vec<syn::ItemStatic> {
    if mac
        .path
        .segments
        .last()
        .is_none_or(|last| Word::of(&last.ident) != "thread_local")
    {
        return Vec::new();
    }
    // The `;` after the last one may be omitted.
    let mut tokens = mac.tokens.clone();
    tokens.extend([TokenTree::Punct(proc_macro2::Punct::new(
        ';',
        proc_macro2::Spacing::Alone,
    ))]);
    let parser = |input: ParseStream<'_>| {
        let mut items = Vec::new();
        while !input.is_empty() {
            if input.parse::<Option<syn::Token![;]>>()?.is_none() {
                items.push(input.parse()?);
            }
        }
        Ok(items)
    };
    parser.parse2(tokens).unwrap_or_default()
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

/// The names of these type parameters as a type has them where it is one ([`Ty::param`]).
fn marked(params: &[Word]) -> Vec<Word> {
    let marked = params.iter().map(|param| Ty::param(param.key()).name);
    marked.collect()
}

/// The types among the arguments of a segment of a path.
fn type_args(arguments: &syn::PathArguments) -> impl Iterator<Item = &syn::Type> {
    let all = match arguments {
        syn::PathArguments::AngleBracketed(all) => Some(&all.args),
        _ => None,
    };
    all.into_iter().flatten().filter_map(|arg| match arg {
        syn::GenericArgument::Type(ty) => Some(ty),
        _ => None,
    })
}

/// The types among the arguments of the last segment of a path.
fn trait_args(path: &syn::Path) -> Vec<&syn::Type> {
    let last = path.segments.last();
    let args = last.map(|last| type_args(&last.arguments).collect());
    args.unwrap_or_default()
}

pub fn type_params(generics: &syn::Generics) -> Vec<Word> {
    generics
        .type_params()
        .map(|param| Word::of(&param.ident))
        .collect()
}

/// Whether a port of this type may be mutated: it is owned, or behind `&mut`.
fn may_change(ty: &syn::Type, names: &[Word]) -> bool {
    let shared = matches!(ty, syn::Type::Reference(ty) if ty.mutability.is_none());
    !shared || names.iter().any(|name| name == "mut")
}

/// The name and the visibility of an item that a path can name, and the namespaces it is in.
fn declared_by(item: &syn::Item) -> Option<(&syn::Ident, &syn::Visibility, &'static [Namespace])> {
    use Namespace::{Type, Value};
    let declared: (&syn::Ident, &syn::Visibility, &'static [Namespace]) = match item {
        syn::Item::Const(item) => (&item.ident, &item.vis, &[Value]),
        syn::Item::Enum(item) => (&item.ident, &item.vis, &[Type]),
        syn::Item::Fn(item) => (&item.sig.ident, &item.vis, &[Value]),
        syn::Item::Static(item) => (&item.ident, &item.vis, &[Value]),
        // `struct Name;` and `struct Name(..);` are values as well.
        syn::Item::Struct(item) if !matches!(item.fields, syn::Fields::Named(_)) => {
            (&item.ident, &item.vis, &[Value, Type])
        }
        syn::Item::Struct(item) => (&item.ident, &item.vis, &[Type]),
        syn::Item::Trait(item) => (&item.ident, &item.vis, &[Type]),
        syn::Item::TraitAlias(item) => (&item.ident, &item.vis, &[Type]),
        syn::Item::Type(item) => (&item.ident, &item.vis, &[Type]),
        syn::Item::Union(item) => (&item.ident, &item.vis, &[Type]),
        _ => return None,
    };
    Some(declared)
}

/// The items of a piece of Rust.
fn read_items(text: &str) -> syn::Result<Vec<syn::Item>> {
    if text.trim() == ";" {
        return Ok(Vec::new());
    }
    syn::parse_str::<syn::File>(text).map(|file| file.items)
}

/// The globs along a path, keyed by the number of trailing segments from the name each glob
/// imports: the value is the innermost module that contains all the modules the globs are written
/// in. All of those modules are inside a module exactly when this one is, and one module per
/// length keeps the number of search states small.
type GlobsOnPath = BTreeMap<usize, String>;

/// A state that [`Symbols::resolve_step`] has visited: module, path, the globs along the path, the
/// value of [`ReachQuery::outside`], and for a type [`Found::named_by`].
type Visited = (
    String,
    Vec<Word>,
    GlobsOnPath,
    Option<(String, bool)>,
    Vec<(String, Word)>,
);

/// The query of [`Symbols::reach`] during resolution, with what is known so far.
#[derive(Clone)]
struct ReachQuery<'h> {
    /// The module that asks: its submodules and enclosing modules are free.
    home: &'h str,
    last: Last,
    /// The first module entered that is not free, with whether a `use` outside of `home` led to it.
    outside: Option<(String, bool)>,
    /// Whether a `use` outside of `home` was resolved.
    used: bool,
}

impl ReachQuery<'_> {
    /// The result, if resolution ends here.
    fn reach(&self) -> Reach {
        match &self.outside {
            Some((module, by_use)) => Reach::Outside {
                module: module.clone(),
                by_use: *by_use,
            },
            None => Reach::Free,
        }
    }
}

/// The state of a path resolution.
#[derive(Default, Clone)]
struct Resolution<'h> {
    /// `None` when the caller is not [`Symbols::reach`].
    query: Option<ReachQuery<'h>>,
    steps: usize,
    /// The length of the path when its first name was last known or guessed.
    len: usize,
    /// How many times the path of a glob was prefixed, as a guess, to a first name that is not
    /// known.
    glob_guesses: usize,
    /// Whether resolution stops at a type alias.
    to_alias: bool,
    /// [`Found::named_by`].
    named_by: Vec<(String, Word)>,
    /// The globs along the path.
    globs: GlobsOnPath,
}

impl Resolution<'_> {
    /// Records that the path has entered `module`.
    fn enter(&mut self, module: &str) {
        let Some(query) = &mut self.query else {
            return;
        };
        let is_free = is_within(module, query.home) || is_within(query.home, module);
        if !is_free && query.outside.is_none() {
            query.outside = Some((module.to_string(), query.used));
        }
    }

    /// The result, once an outside module was entered and no name remains that a glob imported:
    /// the path itself leads there. With such a name, it is not certain that the glob imports it
    /// from there.
    fn certain_reach(&self) -> Option<Reach> {
        let query = self.query.as_ref()?;
        let is_certain = query.outside.is_some() && self.globs.is_empty();
        is_certain.then(|| query.reach())
    }

    /// Records a glob, written in `module`, that imports the first name of a path of this length.
    fn add_glob(&mut self, module: &str, length: usize) {
        let common = self.globs.entry(length);
        let common = common.or_insert_with(|| module.to_string());
        while !is_within(module, common) {
            *common = parent(common).to_string();
        }
    }

    /// Whether a `use` visible in `seen_in` may be resolved for the first name of a path of this
    /// length: all the globs that import the name must be able to see it.
    fn can_see(&self, seen_in: &str, length: usize) -> bool {
        let common = self.globs.get(&length);
        common.is_none_or(|common| is_within(common, seen_in))
    }
}

/// The maximum number of resolution steps through `use`s: enough for any program, and a bound for
/// cycles.
pub const MAX_STEPS: usize = 8;

pub fn submodule(module: &str, name: &str) -> String {
    if module.is_empty() {
        name.to_string()
    } else {
        format!("{module}::{name}")
    }
}

/// The name of a function with its module and its type, as used in output: `page::Page::half`.
pub fn function_name(module: &str, owner: Option<&Word>, name: &Word) -> String {
    let within = owner.map_or_else(
        || module.to_string(),
        |owner| submodule(module, owner.written()),
    );
    submodule(&within, name.written())
}

/// Whether a module is `outer`, or is nested in it.
pub fn is_within(module: &str, outer: &str) -> bool {
    outer.is_empty()
        || module
            .strip_prefix(outer)
            .is_some_and(|rest| rest.is_empty() || rest.starts_with("::"))
}

/// The module in which an item declared in `module` is visible, submodules included.
pub fn seen_in(vis: &syn::Visibility, module: &str) -> String {
    match vis {
        syn::Visibility::Public(_) => String::new(),
        syn::Visibility::Inherited => module.to_string(),
        syn::Visibility::Restricted(within) => module_at(&names_of(&within.path), module),
    }
}

/// The module that a path of module names refers to from `module`, without resolving any `use`.
pub fn module_at(names: &[Word], module: &str) -> String {
    names
        .iter()
        .fold(module.to_string(), |at, name| match name.key() {
            "crate" => String::new(),
            "self" => at,
            "super" => parent(&at).to_string(),
            name => submodule(&at, name),
        })
}

pub fn parent(module: &str) -> &str {
    module.rsplit_once("::").map_or("", |(parent, _)| parent)
}

pub fn is_std(name: &str) -> bool {
    matches!(name, "std" | "core" | "alloc")
}

/// Whether the target of a `type` is one of its own type parameters: `type Same<T> = T;`.
pub fn is_param_alias(item: &syn::ItemType) -> bool {
    let mut target = &*item.ty;
    while let syn::Type::Paren(syn::TypeParen { elem, .. })
    | syn::Type::Group(syn::TypeGroup { elem, .. }) = target
    {
        target = elem;
    }
    let syn::Type::Path(target) = target else {
        return false;
    };
    let mut params = item.generics.type_params();
    let name = target.path.get_ident().map(Word::of);
    target.qself.is_none() && params.any(|param| name == Some(Word::of(&param.ident)))
}

/// Whether one of these candidates is `PhantomData` of the standard library, and every `use` that
/// names one of them may name it. If a `use` names something else, such as
/// `use std::vec::Vec as PhantomData;`, two globs import the name, and some versions of rustc accept
/// that and take the other type.
fn is_phantom_data_among(found: &[Found]) -> bool {
    let is_std = |one: &Found| is_phantom_data(&one.path);
    let may_name_it = |by: &(String, Word)| {
        found
            .iter()
            .any(|one| is_std(one) && one.named_by.contains(by))
    };
    found.iter().any(is_std) && found.iter().flat_map(|one| &one.named_by).all(may_name_it)
}

/// Whether a path is that of `PhantomData` in the standard library.
fn is_phantom_data(path: &[Word]) -> bool {
    matches!(
        path,
        [root, module, name]
            if matches!(root.key(), "std" | "core")
                && module == "marker"
                && name == "PhantomData"
    )
}

pub fn is_console_macro(name: &str) -> bool {
    matches!(name, "println" | "print" | "eprintln" | "eprint" | "dbg")
}

pub fn names_of(path: &syn::Path) -> Vec<Word> {
    path.segments.iter().map(|s| Word::of(&s.ident)).collect()
}

/// The segments of a path in an expression: `<Type>::name` is `Type::name`.
pub fn names_of_expr(path: &syn::ExprPath) -> Vec<Word> {
    let mut names = names_of(&path.path);
    if let Some(on) = &path.qself
        && on.position == 0
        && let syn::Type::Path(ty) = &*on.ty
    {
        names.splice(..0, names_of(&ty.path));
    }
    names
}

/// Whether it is an `impl<T> Trait for T`, or for a reference to `T`.
pub fn is_for_any_type(block: &syn::ItemImpl) -> bool {
    let owner = Ty::of(&block.self_ty).name;
    let mut params = block.generics.type_params();
    block.trait_.is_some() && params.any(|param| Word::of(&param.ident) == owner)
}

/// The trait bounding each type parameter, inline or in the `where` clause.
pub fn bounds_of(generics: &syn::Generics) -> HashMap<Word, Ty> {
    let mut bounds = HashMap::new();
    // A parameter may have bounds inline and in the `where` clause.
    let mut add = |name: Word, ty: Ty| {
        if ty.is_known() {
            match bounds.entry(name) {
                Entry::Vacant(place) => {
                    place.insert(ty);
                }
                Entry::Occupied(mut place) => {
                    let known: &mut Ty = place.get_mut();
                    known.also.push(ty.type_ref());
                    known.also.extend(ty.also);
                }
            }
        }
    };
    for param in generics.type_params() {
        add(Word::of(&param.ident), Ty::of_bounds(&param.bounds));
    }
    for predicate in generics.where_clause.iter().flat_map(|w| &w.predicates) {
        if let syn::WherePredicate::Type(predicate) = predicate {
            let name = Ty::of(&predicate.bounded_ty).name;
            add(name, Ty::of_bounds(&predicate.bounds));
        }
    }
    bounds
}

/// The parsed head of a function.
pub struct Params {
    pub receiver: Receiver,
    /// `&mut self`.
    pub changes_self: bool,
    pub typed: Vec<syn::PatType>,
    pub type_params: Vec<Word>,
    pub bounds: HashMap<Word, Ty>,
    /// Generic type parameters bounded by `Fn`, `FnMut`, or `FnOnce`.
    pub closure_type_params: BTreeSet<Word>,
}

/// The head of a function as Rust (a `where` clause follows the return type).
pub fn head_of(func: &FnDecl) -> String {
    let ret = func.return_type.as_deref().unwrap_or("()");
    format!("fn f{}{} -> {ret} {{}}", func.generics, func.params)
}

fn has_fn_trait_bound<'a>(bounds: impl IntoIterator<Item = &'a syn::TypeParamBound>) -> bool {
    bounds.into_iter().any(|bound| match bound {
        syn::TypeParamBound::Trait(bound) => {
            bound.path.segments.last().is_some_and(|last| {
                matches!(Word::of(&last.ident).key(), "Fn" | "FnMut" | "FnOnce")
            })
        }
        _ => false,
    })
}

fn closure_type_params_of(generics: &syn::Generics) -> BTreeSet<Word> {
    let mut set = BTreeSet::new();
    for param in generics.type_params() {
        if has_fn_trait_bound(&param.bounds) {
            set.insert(Word::of(&param.ident));
        }
    }
    for predicate in generics.where_clause.iter().flat_map(|w| &w.predicates) {
        if let syn::WherePredicate::Type(predicate) = predicate
            && let syn::Type::Path(path) = &predicate.bounded_ty
            && let Some(ident) = path.path.get_ident()
            && has_fn_trait_bound(&predicate.bounds)
        {
            set.insert(Word::of(ident));
        }
    }
    set
}

/// An item of an `extern "C" { .. }` as if it had no `safe` or `unsafe`: `syn` does not parse an
/// item with `safe`, nor a `static` with `unsafe`.
pub fn foreign_item(item: &syn::ForeignItem) -> Cow<'_, syn::ForeignItem> {
    let syn::ForeignItem::Verbatim(tokens) = item else {
        return Cow::Borrowed(item);
    };
    let mut tokens: Vec<TokenTree> = tokens.clone().into_iter().collect();
    // The first of these words: it precedes any name, and the ones in an attribute or in a
    // `pub(in ..)` are inside a group.
    let qualifier = |token: &TokenTree| matches!(token, TokenTree::Ident(word) if word == "safe" || word == "unsafe");
    let Some(at) = tokens.iter().position(qualifier) else {
        return Cow::Borrowed(item);
    };
    tokens.remove(at);
    // What still does not parse is rejected by `rustc`, such as a function with a body.
    match syn::parse2::<syn::ForeignItem>(tokens.into_iter().collect()) {
        Ok(syn::ForeignItem::Verbatim(_)) | Err(_) => Cow::Borrowed(item),
        Ok(read) => Cow::Owned(read),
    }
}

pub fn params_of(func: &FnDecl) -> Params {
    let text = head_of(func);
    let mut params = Params {
        receiver: Receiver::None,
        changes_self: false,
        typed: Vec::new(),
        type_params: Vec::new(),
        bounds: HashMap::new(),
        closure_type_params: BTreeSet::new(),
    };
    if let Ok(parsed) = syn::parse_str::<syn::ItemFn>(&text) {
        params.type_params = type_params(&parsed.sig.generics);
        params.bounds = bounds_of(&parsed.sig.generics);
        params.closure_type_params = closure_type_params_of(&parsed.sig.generics);
        for input in parsed.sig.inputs {
            match input {
                syn::FnArg::Receiver(this) => {
                    params.changes_self = match &*this.ty {
                        syn::Type::Reference(ty) => ty.mutability.is_some(),
                        _ => false,
                    };
                    let by_ref = this.reference.is_some() || Ty::of(&this.ty).by_ref;
                    params.receiver = if by_ref {
                        Receiver::Ref
                    } else {
                        Receiver::Value
                    };
                }
                syn::FnArg::Typed(param) => params.typed.push(param),
            }
        }
    }
    params
}

#[cfg(test)]
mod tests {
    use crate::domain::word::Word;
    use quote::ToTokens;

    use super::{Configured, Imports, Last, Reach, Symbols, foreign_item};
    use crate::domain::parser::parse_program;

    fn symbols_of(program: &str) -> Symbols {
        Symbols::of(&Configured::of(&parse_program(program).unwrap(), None))
    }

    #[test]
    fn a_foreign_item_is_parsed_as_without_its_safe_or_unsafe() {
        // Its kind, name, visibility and number of attributes; `None` where it does not parse.
        let read = |text: &str| {
            let item: syn::ForeignItem = syn::parse_str(text).unwrap();
            match &*foreign_item(&item) {
                syn::ForeignItem::Fn(item) => Some((
                    "fn",
                    item.sig.ident.to_string(),
                    item.vis.to_token_stream().to_string(),
                    item.attrs.len(),
                )),
                syn::ForeignItem::Static(item) => Some((
                    "static",
                    item.ident.to_string(),
                    item.vis.to_token_stream().to_string(),
                    item.attrs.len(),
                )),
                _ => None,
            }
        };
        for (written, without) in [
            ("fn f(n: i32) -> i32;", "fn f(n: i32) -> i32;"),
            ("static S: i32;", "static S: i32;"),
            ("safe fn f();", "fn f();"),
            ("safe static S: i32;", "static S: i32;"),
            ("safe static mut S: i32;", "static mut S: i32;"),
            ("unsafe static S: i32;", "static S: i32;"),
            ("pub(crate) safe fn f();", "pub(crate) fn f();"),
            ("pub(super) safe fn f();", "pub(super) fn f();"),
            (
                "/// Doc.\n#[link_name = \"g\"]\nsafe fn f();",
                "/// Doc.\n#[link_name = \"g\"]\nfn f();",
            ),
            ("safe fn safe();", "fn safe();"),
            ("safe fn r#move();", "fn r#move();"),
            ("safe fn many(n: i32, ...);", "fn many(n: i32, ...);"),
        ] {
            let expected = read(without);
            assert!(expected.is_some(), "{without}");
            assert_eq!(read(written), expected, "{written}");
        }
        assert_eq!(read("safe fn f() {}"), None);
    }

    #[test]
    fn a_member_macro_call_is_code_only_if_the_macro_is_local() {
        // The code of a program before macro expansion: each call is one value.
        let values = |src: &str| -> Vec<(String, Option<String>)> {
            let program = parse_program(src).unwrap();
            let symbols = Symbols::of(&Configured::of(&program, None));
            let (code, _) = symbols.code_of(&program);
            let values = code.into_iter().filter(|placed| placed.nameless);
            values
                .map(|placed| {
                    let owner = placed.owner.map(|owner| owner.written().to_string());
                    (placed.func.name.written().to_string(), owner)
                })
                .collect()
        };
        let m = "macro_rules! m { () => { fn f() {} }; }\nstruct S;\ntrait T {}\n";
        for (block, owner) in [
            ("impl S { NAME!(); }", "S"),
            ("impl T for S { NAME!(); }", "S"),
            ("trait U { NAME!(); }", "U"),
        ] {
            let of = |name: &str| values(&format!("{m}{}", block.replace("NAME", name)));
            assert_eq!(of("m"), [("m".to_string(), Some(owner.to_string()))]);
            // Nothing is known about the expansion of a macro of another crate.
            assert!(of("other::made").is_empty(), "{block}");
        }
    }

    const PROGRAM: &str = r#"
mod low {
    pub struct T;
    pub fn f() {}
    pub enum Way { Few }
    pub mod kinds { pub struct Kind; }
    use std::io::Result;
    fn private() {}
}
mod face { pub use crate::low::f; }
mod act { pub fn act() {} }
mod out {
    pub fn g() {}
    pub mod low { pub fn h() {} }
    pub mod app {}
}
pub use act::act;
pub use low::f;
pub type Id = low::T;
use low::*;
use low::kinds::*;
use low::Way::*;
mod app {
    use super::*;
    pub fn own() {}
}
"#;

    fn outside(module: &str, by_use: bool) -> Reach {
        Reach::Outside {
            module: module.to_string(),
            by_use,
        }
    }

    fn names(path: &str) -> Vec<Word> {
        path.split("::").map(Word::from_source).collect()
    }

    #[test]
    fn a_path_is_resolved_to_the_first_module_that_is_not_free() {
        let symbols = symbols_of(PROGRAM);
        for (path, home, want) in [
            ("crate::low::f", "app", outside("low", false)),
            ("super::low::T", "app", outside("low", false)),
            // By `use super::*;`, which imports the module.
            ("low::T", "app", outside("low", false)),
            // By a `use` of the root.
            ("crate::f", "app", outside("low", true)),
            ("f", "app", outside("low", true)),
            // Of the module with the same name.
            ("crate::act", "app", outside("act", true)),
            // By a glob of the root.
            ("T", "app", outside("low", true)),
            ("Way::Few", "app", outside("low", true)),
            ("Few", "app", outside("low", true)),
            ("Kind", "app", outside("low", true)),
            // A module that re-exports it has it.
            ("crate::face::f", "app", outside("face", false)),
            // What the root declares is its own, including an alias.
            ("crate::Id", "app", Reach::Free),
            ("crate::app::own", "app", Reach::Free),
            ("self::own", "app", Reach::Free),
            // No glob of the root can see these.
            ("private", "app", Reach::Unknown),
            ("Result", "app", Reach::Unknown),
            // Not an item of the program.
            ("u8", "app", Reach::Unknown),
            ("Some", "app", Reach::Unknown),
            ("std::io::Read", "app", Reach::Unknown),
            ("serde::Serialize", "app", Reach::Unknown),
            ("crate::out::g", "out::app", Reach::Free),
            ("crate::out::low::h", "out::app", outside("out::low", false)),
            ("super::low::h", "out::app", outside("out::low", false)),
        ] {
            let reach = symbols.reach(&names(path), home, &Imports::default(), home, Last::Item);
            assert_eq!(reach, want, "`{path}` as seen from `{home}`");
        }
    }

    #[test]
    fn a_use_that_starts_with_the_name_it_imports() {
        let program = "mod low { pub fn low() {} pub fn f() {} }\n\
            mod app { use super::*; use low::low; use anyhow::anyhow; }";
        let symbols = symbols_of(program);
        for (path, last, want) in [
            // The `use` itself: its `low` is the module that the glob imports.
            ("low::low", Last::Module, outside("low", false)),
            ("low::f", Last::Item, outside("low", false)),
            // It is reported at the `use`.
            ("low", Last::Item, Reach::Free),
            ("anyhow::anyhow", Last::Module, Reach::Unknown),
            ("anyhow::Result", Last::Item, Reach::Unknown),
            ("anyhow", Last::Item, Reach::Unknown),
        ] {
            let none = Imports::default();
            let reach = symbols.reach(&names(path), "app", &none, "app", last);
            assert_eq!(reach, want, "`{path}`");
        }
    }

    #[test]
    fn the_last_name_of_a_use_may_be_a_module() {
        let symbols = symbols_of(PROGRAM);
        for (path, want) in [
            ("crate::low", outside("low", false)),
            ("super", Reach::Free),
            ("crate::app", Reach::Free),
        ] {
            let none = Imports::default();
            let reach = symbols.reach(&names(path), "app", &none, "app", Last::Module);
            assert_eq!(reach, want, "`{path}`");
        }
    }

    #[test]
    fn an_inner_use_is_resolved_unless_it_imports_from_outside() {
        let program = r#"
mod low { pub fn f() {} }
mod r#deep { pub fn f() {} }
mod app {
    use super as s;
    use s::low::f;
    use crate::low;
}
"#;
        let symbols = symbols_of(program);
        let none = Imports::default();
        for (path, want) in [
            ("s::low::f", outside("low", false)),
            ("f", Reach::Free),
            ("low::f", Reach::Free),
            ("crate::r#low::f", outside("low", false)),
            ("crate::deep::f", outside("deep", false)),
        ] {
            let reach = symbols.reach(&names(path), "app", &none, "app", Last::Item);
            assert_eq!(reach, want, "`{path}`");
        }
    }

    #[test]
    fn an_import_by_a_use_in_a_body_is_reported_at_the_use() {
        let symbols = symbols_of(PROGRAM);
        let mut uses = Imports::default();
        uses.names
            .insert(Word::from_source("f"), names("crate::low::f"));
        uses.globs.push(names("super"));
        uses.globs.push(names("crate::low::kinds"));
        // `out::app` has no `use` of its own.
        for (path, want) in [
            ("f", Reach::Free),
            // `use super::*;` is resolved to the enclosing module.
            ("g", Reach::Free),
            ("low::h", outside("out::low", false)),
            // The other glob imports from outside, and is not resolved.
            ("Kind", Reach::Unknown),
        ] {
            let reach = symbols.reach(&names(path), "out::app", &uses, "out::app", Last::Item);
            assert_eq!(reach, want, "`{path}`");
        }
    }
}
