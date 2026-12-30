//! What the names of a program stand for: its effects, functions, methods and fields.

use std::borrow::Cow;
use std::cell::RefCell;
use std::collections::hash_map::Entry;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt;

use proc_macro2::{TokenStream, TokenTree};
use quote::ToTokens;
use syn::parse::{ParseStream, Parser};
use syn::spanned::Spanned;
use syn::visit::Visit;

use crate::domain::ast::{
    Contract, ContractKind, Diagnostic, Effect, EffectMethod, EffectSet, EffectTraitDecl, FnDecl,
    Given, ImplBlock, Item, LinearMark, Program, Qualifiers, Span, StateTransition,
    UnresolvedEffect, Visibility, Why,
};
use crate::domain::body::parse_body;
use crate::domain::code::RsfxCode;
use crate::domain::effect_names::declared_as;
use crate::domain::macros::{Expanded, Macros, expanded};
use crate::domain::std_effects::{
    is_cell, outside_effect, static_effect, std_effect, std_method_effect,
};
use crate::domain::types::{COLLECTED, ITERATOR, Returns, is_container, is_primitive};

/// Where a type was declared, as far as that is known. Two types may have one name.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub enum Home {
    #[default]
    Unknown,
    /// Not followed yet: the path it is written with. [`Symbols::settle`] follows it.
    Written(Vec<String>),
    /// The same of a trait, where that is all that is known of a value: one of another crate does
    /// not say where the type of the value is from.
    Bound(Vec<String>),
    /// In this module of the program, under this name.
    Own { module: String, name: String },
    /// In another crate.
    Outside,
}

/// A type as far as the checks need it: its last name and its arguments.
#[derive(Debug, Clone)]
pub struct Ty {
    pub name: String,
    pub args: Vec<Ty>,
    pub by_ref: bool,
    /// The other traits, where a trait is all that is known (`impl Read + Write`).
    pub also: Vec<String>,
    /// An `#[effect] struct` put together here: for the ports in it was asked then.
    pub is_made: bool,
    pub home: Home,
}

/// Where it was declared is left out: most checks know a type by its name alone.
impl PartialEq for Ty {
    fn eq(&self, other: &Self) -> bool {
        self.name == other.name
            && self.args == other.args
            && self.by_ref == other.by_ref
            && self.also == other.also
            && self.is_made == other.is_made
    }
}

impl Eq for Ty {}

/// A type as it is written, with the module it is written in.
struct Written {
    ty: Ty,
    /// The same with what stands in slices, arrays and iterators.
    full: Ty,
    module: String,
}

const TUPLE: &str = "(..)";
const UNKNOWN: &str = "_";
/// The names of `[T]` and `[T; N]`, where they are read (`Ty::full`).
pub const SLICE: &str = "[]";
pub const ARRAY: &str = "[;]";

impl Ty {
    pub fn named(name: &str) -> Self {
        Self::with(name, Vec::new())
    }

    pub fn with(name: &str, args: Vec<Ty>) -> Self {
        Self {
            name: name.to_string(),
            args,
            by_ref: false,
            also: Vec::new(),
            is_made: false,
            home: Home::Unknown,
        }
    }

    pub fn at(mut self, home: Home) -> Self {
        self.home = home;
        self
    }

    /// The same, when it is not sure which of the types of its name it is.
    pub fn of_any_home(mut self) -> Self {
        self.home = Home::Unknown;
        self.args = self.args.into_iter().map(Self::of_any_home).collect();
        self
    }

    pub fn tuple(parts: Vec<Option<Ty>>) -> Self {
        let unknown = || Self::named(UNKNOWN);
        Self::with(
            TUPLE,
            parts
                .into_iter()
                .map(|p| p.unwrap_or_else(unknown))
                .collect(),
        )
    }

    pub fn unknown() -> Self {
        Self::named(UNKNOWN)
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

    /// Whether an `#[effect] struct` that was put together here is in it.
    pub fn holds_made(&self) -> bool {
        self.is_made || self.args.iter().any(Self::holds_made)
    }

    /// The same, when it is not known which value of the type it is.
    pub fn any(mut self) -> Self {
        self.is_made = false;
        self.args = self.args.into_iter().map(Self::any).collect();
        self
    }

    pub fn is_wrapper(&self) -> bool {
        matches!(self.name.as_str(), "Result" | "Option")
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

    /// With its type parameters replaced by what they are; where that is not known, by nothing
    /// known if `forget`.
    fn with_args(mut self, params: &[String], args: &[Ty], forget: bool) -> Self {
        if let Some(idx) = params.iter().position(|param| *param == self.name) {
            let by_ref = self.by_ref;
            match args.get(idx).filter(|arg| arg.is_known()) {
                Some(arg) => self = arg.clone(),
                None if forget => self = Self::named(UNKNOWN),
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

    pub fn replace_self(mut self, owner: &str) -> Self {
        if self.name == "Self" {
            self.name = owner.to_string();
            self.home = Home::Written(vec![owner.to_string()]);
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

    /// The same, with what stands in slices, arrays and iterators. The checks of effects and
    /// linear values do not look into those.
    pub fn full(ty: &syn::Type) -> Self {
        Self::read(ty, true)
    }

    fn read(ty: &syn::Type, full: bool) -> Self {
        match ty {
            syn::Type::Path(path) => {
                let Some(last) = path.path.segments.last() else {
                    return Self::named(UNKNOWN);
                };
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
                Self::with(&last.ident.to_string(), args).at(Home::Written(names_of(&path.path)))
            }
            syn::Type::Reference(inner) => Self::read(&inner.elem, full).referenced(),
            syn::Type::Paren(inner) => Self::read(&inner.elem, full),
            syn::Type::Group(inner) => Self::read(&inner.elem, full),
            syn::Type::Tuple(tuple) => Self::with(
                TUPLE,
                tuple.elems.iter().map(|ty| Self::read(ty, full)).collect(),
            ),
            // What is known of the value is what its trait says.
            syn::Type::TraitObject(ty) => Self::of_bounds(&ty.bounds).with_item(&ty.bounds, full),
            syn::Type::ImplTrait(ty) => Self::of_bounds(&ty.bounds).with_item(&ty.bounds, full),
            syn::Type::Slice(ty) if full => Self::with(SLICE, vec![Self::read(&ty.elem, full)]),
            syn::Type::Array(ty) if full => Self::with(ARRAY, vec![Self::read(&ty.elem, full)]),
            _ => Self::named(UNKNOWN),
        }
    }

    /// Of `impl Iterator<Item = T>`, the `T`.
    fn with_item<'a>(
        mut self,
        bounds: impl IntoIterator<Item = &'a syn::TypeParamBound>,
        full: bool,
    ) -> Self {
        for bound in bounds.into_iter().filter(|_| full) {
            if let syn::TypeParamBound::Trait(bound) = bound
                && let Some(last) = bound.path.segments.last()
                && last.ident.to_string().ends_with("Iterator")
                && let syn::PathArguments::AngleBracketed(args) = &last.arguments
            {
                self.name = "Iterator".to_string();
                self.args = args
                    .args
                    .iter()
                    .filter_map(|arg| match arg {
                        syn::GenericArgument::AssocType(item) if item.ident == "Item" => {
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
                (!marks.contains(&path.last()?.as_str())).then_some(path)
            }
            _ => None,
        });
        let first = paths.next().unwrap_or_else(|| vec![UNKNOWN.to_string()]);
        Self {
            also: paths.filter_map(|mut path| path.pop()).collect(),
            ..Self::named(first.last().map_or(UNKNOWN, String::as_str))
        }
        .at(Home::Bound(first))
    }

    /// What a method call on the value reaches through `Box`, `Rc` and `Arc`.
    pub fn pointee(&self) -> &Self {
        match self.args.first() {
            Some(inner) if matches!(self.name.as_str(), "Box" | "Rc" | "Arc") => inner.pointee(),
            _ => self,
        }
    }

    /// The type a text starts with (a `where` clause may follow it).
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
        f.write_str(match self.name.as_str() {
            ITERATOR => "Iterator",
            COLLECTED => "_",
            name => name,
        })?;
        if !args.is_empty() {
            write!(f, "<{}>", args.join(", "))?;
        }
        Ok(())
    }
}

/// How a method takes the value it is called on.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Receiver {
    None,
    Ref,
    Value,
}

/// The type parameters a function names in its `with` (`fn f<S: Store>() with { mut S }`), with
/// the effects they are bound by. Its caller says which effect each is.
pub type Open = BTreeMap<Effect, Vec<Effect>>;

/// What has the name of an effect of rsfx, by its name.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Taker<'a> {
    /// A type parameter of the function.
    TypeParam(&'a str),
    /// An `#[effect]` of the program.
    Declared(&'a str),
}

#[derive(Debug, Clone)]
pub struct FnSig {
    pub module: String,
    /// The type whose `impl` holds it.
    pub owner: Option<String>,
    pub name: String,
    pub receiver: Receiver,
    pub effects: EffectSet,
    pub ret: Option<Ty>,
    /// The same, with what stands in slices, arrays and iterators.
    pub full_ret: Option<Ty>,
    /// The effects a call hands it capabilities for: all of a function that rsfx lowers, those of
    /// the `with` of an operation of an `#[effect] trait`.
    pub given: EffectSet,
    pub open: Open,
    /// Whether it is a method of an `#[effect] trait` or of a handler: called on a value, and
    /// not through a capability, it has the effect all the same.
    pub handler: bool,
}

#[derive(Debug, Clone)]
pub struct OpSig {
    /// The module its trait is in.
    module: String,
    pub takes_mut: bool,
    pub ret: Option<Ty>,
    pub transition: Option<StateTransition>,
    /// Its `with`: what a call hands to the handler.
    pub given: EffectSet,
    /// Whether no name of its `with` is refused.
    pub given_is_whole: bool,
}

/// What a call may mean.
pub enum Callee<'a> {
    /// Something of the standard library that has an effect.
    Std(Effect),
    /// Nothing the program declares with rsfx.
    Unknown,
    Known(&'a FnSig),
    /// Several functions of that name, which do not have the same effects.
    Ambiguous,
}

/// An `#[effect] struct`: a value that holds ports. Its methods are what it can do.
#[derive(Debug, Default)]
pub struct PortStruct {
    /// The effects of the ports in it; `mut` where it holds a port to change it.
    holds: EffectSet,
    lifetimes: usize,
    /// Its type parameters are not known to who takes it as a capability.
    pub is_generic: bool,
}

#[derive(Default)]
pub struct Symbols {
    pub effects: BTreeMap<String, Effect>,
    /// The effects each effect holds through its supertraits.
    supers: BTreeMap<Effect, BTreeSet<Effect>>,
    port_structs: BTreeMap<Effect, PortStruct>,
    pub ops: HashMap<(Effect, String), OpSig>,
    pub fns: Vec<FnSig>,
    /// The types a value of which must be consumed, with whether it may be dropped where a
    /// function leaves by an error (`#[linear(or_error)]`).
    linear: BTreeMap<String, bool>,
    /// The structs marked `#[linear]`, by module and name, with their mark. What holds one is
    /// linear, and not marked by that.
    marked: BTreeMap<(String, String), LinearMark>,
    /// The fields of each struct, and of each variant (`Enum::Variant`), in order.
    shapes: BTreeMap<String, Vec<String>>,
    variants: HashMap<String, Vec<String>>,
    /// The structs without fields that are written without braces (`struct Name;`), by module and
    /// name: their name is a value, too, and a pattern.
    units: BTreeSet<(String, String)>,
    /// The type parameters of each type, with those it holds a value of.
    params: HashMap<String, Vec<String>>,
    holds_params: BTreeSet<(String, usize)>,
    /// The types with a `const` parameter, which a [`Ty`] does not tell.
    const_params: BTreeSet<String>,
    pub fields: HashMap<(String, String), Ty>,
    /// The same, read by `Ty::full`.
    full_fields: HashMap<(String, String), Ty>,
    /// The type of each field as it is written.
    field_decls: HashMap<(String, String), syn::Type>,
    /// The types with an `impl Drop`, by name alone.
    drops: BTreeSet<String>,
    pub types: BTreeSet<String>,
    /// The types and the traits by module and name, with the fields of those that are structs.
    declared: BTreeMap<(String, String), Option<Vec<String>>>,
    /// The module each of them, and each `type Name = ..;`, can be seen in, with all inside of it.
    seen_in: HashMap<(String, String), String>,
    /// The names more than one module has a type of: `shapes` and the fields know the last alone.
    shared_names: BTreeSet<String>,
    /// The fields as their structs write them, until every alias is known.
    written_fields: HashMap<(String, String), Written>,
    /// The `use`s of each module.
    imports: HashMap<String, ModuleImports>,
    /// The modules, with the file each is in.
    modules: BTreeMap<String, Option<String>>,
    /// `type Name = Target;`, by module and name.
    aliases: HashMap<(String, String), Ty>,
    /// The `macro_rules!` of the program.
    macros: Macros,
    /// The type of each `static`, by module and name, until every alias is known (`None`: it may
    /// be changed, whatever it is). One name may have more than one, under a `#[cfg(..)]`.
    written_statics: Vec<((String, String), Option<Ty>)>,
    /// The `static`s and `const`s, by module and name, with whether they are state that changes.
    statics: HashMap<(String, String), bool>,
    /// Where the paths asked for so far lead, by module and path, and by how many of its last
    /// names a `use ..::*` brings (none for a path that is written as it is).
    #[allow(clippy::type_complexity)]
    led: RefCell<HashMap<(String, Vec<String>, usize), Vec<Found>>>,
    /// The same of [`Symbols::reach`]: by those, by who asked and by what the last name may be.
    #[allow(clippy::type_complexity)]
    reached: RefCell<HashMap<(String, Vec<String>, usize, String, Last), Reach>>,
    /// What each module declares that a path can name, by module and name, with the module it can
    /// be seen in.
    items: HashMap<(String, String), String>,
    /// The functions of `extern "C" { .. }`, with the module they are in.
    foreign: Vec<(String, String)>,
    /// [`Program::taken`].
    taken: BTreeMap<Effect, String>,
}

/// Where a path written in a module leads to, as seen by who asks of `home`: the modules inside of
/// it and around it are free ([`Symbols::reach`]).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Reach {
    Free,
    /// The first module it leads into that is not free.
    Outside {
        module: String,
        /// Whether a `use` that stands outside of `home` leads there, and not the path itself.
        by_use: bool,
    },
    /// Nothing that rsfx knows has the name.
    Unknown,
}

/// What the last name of a path may be.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Last {
    Item,
    /// A module, too: the path of a `use` or of a glob.
    Module,
}

/// What a `use` of a module leads to.
struct Use {
    path: Vec<String>,
    /// The module it can be seen in, with all inside of it.
    seen_in: String,
}

/// What `use` brings into a module, for who is inside of it and who takes it by a `use ..::*`.
#[derive(Default)]
struct ModuleImports {
    /// By the name it has there.
    names: HashMap<String, Use>,
    globs: Vec<Use>,
}

/// What `use` brings into a module or a block.
#[derive(Debug, Default, Clone)]
pub struct Imports {
    /// By the name it has here.
    pub names: HashMap<String, Vec<String>>,
    pub globs: Vec<Vec<String>>,
}

impl Imports {
    pub fn add(&mut self, tree: &syn::UseTree, prefix: &mut Vec<String>) {
        let depth = prefix.len();
        match tree {
            syn::UseTree::Path(path) => {
                prefix.push(path.ident.to_string());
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

    fn name(&mut self, prefix: &[String], name: &syn::Ident, here: &syn::Ident) {
        let mut path = prefix.to_vec();
        if name != "self" {
            path.push(name.to_string());
        }
        // `use a::b::{self}` is called `b` here.
        let here = if here == "self" {
            path.last().cloned().unwrap_or_default()
        } else {
            here.to_string()
        };
        self.names.insert(here, path);
    }

    /// What a name stands for here, with the name as its `use` writes it: with an `r#` or without.
    fn named(&self, name: &str) -> Option<(&String, &Vec<String>)> {
        let as_written = self.names.get_key_value(name);
        as_written.or_else(|| self.names.get_key_value(&respelled(name)?))
    }
}

/// A path followed through the `use`s to where it leads: names as seen from `module`.
#[derive(Debug, Clone)]
pub struct Found {
    pub module: String,
    pub path: Vec<String>,
    /// Whether a `use` names it on the way, and not only a `use ..::*` may bring it.
    pub by_use: bool,
}

/// What a type is, as far as who asks for a `#[linear]` struct needs it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypeAt {
    /// Of the standard library, by its path there (`marker::PhantomData`).
    Std(String),
    /// A `#[linear]` struct of this name, with its mark.
    Linear(String, LinearMark),
    /// `()`.
    Unit,
    Other,
}

/// A variant of an enum of the program, written `Enum::Variant`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Variant {
    /// The enum.
    pub of: String,
    pub name: String,
}

impl fmt::Display for Variant {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}::{}", self.of, self.name)
    }
}

/// What a macro's text may do.
#[derive(Default)]
pub struct Hidden {
    /// Effects of the standard library and of its macros.
    pub effects: BTreeSet<Effect>,
    /// The first name that needs a capability, which cannot be passed inside a macro.
    pub needs_capability: Option<String>,
}

/// A piece of code of the program, with where it stands.
#[derive(Clone)]
pub struct Placed<'a> {
    pub func: Cow<'a, FnDecl>,
    pub module: String,
    pub owner: Option<String>,
    /// Where the `owner` was declared.
    pub owner_home: Home,
    /// The trait each type parameter in scope is bound by.
    pub bounds: HashMap<String, Ty>,
    /// The effect it is a handler's method of (`impl EffectTrait for T`): the place where
    /// effects happen.
    pub handles: Option<Effect>,
    /// Whether it stands in an `impl Trait for T`.
    pub of_trait: bool,
    /// The name of that trait.
    pub trait_name: Option<String>,
    /// Whether rsfx lowers it.
    pub lowered: bool,
    /// An initializer or a contract: it has no name a call could use.
    pub nameless: bool,
    /// A contract of a function: its name is that of the function.
    pub is_contract: bool,
    /// Where its body starts in the Rust it was found in, which rsfx passes on.
    pub raw_at: Option<usize>,
    /// The macro of the program that makes it, as [`Item::RawRust`] and
    /// [`RawMember`](crate::domain::ast::RawMember) have it.
    pub made_by: Option<String>,
}

impl Placed<'_> {
    /// Make it the body of an operation, which has the `with` the operation declares.
    fn take_with_of(&mut self, method: &EffectMethod) {
        let func = self.func.to_mut();
        func.effects = method.effects.clone();
        // Said at the operation; here the `with` is only not all known.
        let elsewhere = method.unresolved.iter().map(|one| UnresolvedEffect {
            name: one.name.clone(),
            why: Why::SaidElsewhere,
        });
        func.unresolved = elsewhere.collect();
        func.declares = true;
        self.lowered = true;
        self.handles = None;
    }
}

/// The lines a function stands on, in its file.
#[derive(Debug, Clone)]
pub struct Lines {
    file: Option<String>,
    lines: std::ops::RangeInclusive<usize>,
}

impl Lines {
    pub fn has(&self, said: &Diagnostic) -> bool {
        self.file == said.file && self.lines.contains(&said.line)
    }
}

/// Where every function of a program stands.
pub fn lines_of_functions(program: &Program) -> Vec<Lines> {
    let symbols = Symbols::of(program);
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
            bounds: HashMap::new(),
            handles: None,
            of_trait: false,
            trait_name: None,
            lowered: true,
            nameless: false,
            is_contract: false,
            raw_at: None,
            made_by: None,
        }
    }
}

impl Symbols {
    /// The methods of an `impl` that rsfx lowers.
    pub fn methods_of<'a>(&self, block: &'a ImplBlock, module: &str) -> Vec<Placed<'a>> {
        let methods = block.methods.iter();
        let mut methods: Vec<Placed<'a>> =
            methods.map(|func| Placed::function(func, module)).collect();
        self.stand_in(block, module, &mut methods);
        methods
    }

    /// Say of what stands in an `impl` what the head of the block says of it.
    fn stand_in(&self, block: &ImplBlock, module: &str, code: &mut [Placed<'_>]) {
        let header = syn::parse_str::<syn::ItemImpl>(&format!("{} {{}}", block.header)).ok();
        let owner = header.as_ref().map(|header| Ty::of(&header.self_ty));
        let owner_home = owner
            .clone()
            .map_or(Home::Unknown, |owner| self.settle(owner, module).home);
        let owner = owner.map(|owner| owner.name);
        let of_trait = header.as_ref().and_then(|header| header.trait_.as_ref());
        let handles = of_trait.and_then(|(_, path, _)| self.effect_named(&names_of(path), module));
        let trait_name = of_trait.and_then(|(_, path, _)| names_of(path).pop());
        let of_trait = of_trait.is_some();
        let bounds = header.map_or_else(HashMap::new, |header| bounds_of(&header.generics));
        for placed in code {
            placed.owner.clone_from(&owner);
            placed.owner_home.clone_from(&owner_home);
            placed.bounds.clone_from(&bounds);
            placed.handles = handles.cloned();
            placed.of_trait = of_trait;
            placed.trait_name.clone_from(&trait_name);
        }
    }

    /// The names of the program, with those of what its macros make ([`expanded`]).
    pub fn of(program: &Program) -> Self {
        let Expanded { program, macros } = expanded(program);
        let program = &*program;
        let mut symbols = Self {
            taken: program.taken.clone(),
            macros,
            ..Self::default()
        };
        symbols.collect_names(program, "", None);
        symbols.collect_drops(program, "");
        symbols.settle_types();
        symbols.spread_linear();
        symbols.collect_supers(program, "");
        symbols.close_supers();
        symbols.collect_held(program, "");
        let (all_code, _) = symbols.code_of(program);
        let mut fns = Vec::new();
        for placed in all_code.into_iter().filter(|placed| !placed.nameless) {
            let func = &*placed.func;
            let settled = |ty: Ty| {
                let ty = match &placed.owner {
                    Some(owner) => ty.replace_self(owner),
                    None => ty,
                };
                symbols.settle(ty, &placed.module)
            };
            let returns = func.return_type.as_deref();
            let ret = returns.and_then(Ty::parse).map(settled);
            let full_ret = returns.and_then(Ty::parse_full).map(settled);
            let params = params_of(func);
            // A method of an `#[effect] struct` may use the ports in it.
            let on_ports = match params.receiver {
                Receiver::None => None,
                _ if placed.handles.is_some() => None,
                _ => placed
                    .owner
                    .as_ref()
                    .and_then(|owner| symbols.port_struct(owner)),
            };
            let mut effects = match &placed.handles {
                Some(effect) => symbols.handler_effects(effect, &func.name),
                None => func.effects.clone(),
            };
            if let Some(effect) = on_ports {
                effects.insert_mut(effect.clone(), params.changes_self);
            }
            fns.push(FnSig {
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
                owner: placed.owner,
            });
        }
        for (name, effect) in &symbols.effects {
            for ((_, op), sig) in symbols.ops.iter().filter(|((of, _), _)| of == effect) {
                let mut effects = EffectSet::empty();
                effects.insert_mut(effect.clone(), sig.takes_mut);
                effects.extend_from(&sig.given);
                fns.push(FnSig {
                    module: String::new(),
                    owner: Some(name.clone()),
                    name: op.clone(),
                    receiver: Receiver::Ref,
                    effects,
                    ret: sig.ret.clone(),
                    full_ret: sig.ret.clone(),
                    given: sig.given.clone(),
                    open: Open::new(),
                    handler: true,
                });
            }
        }
        // What is behind a foreign function is not known; its call says so.
        for (module, name) in &symbols.foreign {
            let mut effects = EffectSet::empty();
            effects.insert_mut(Given::Ffi.into(), false);
            fns.push(FnSig {
                module: module.clone(),
                owner: None,
                name: name.clone(),
                receiver: Receiver::None,
                effects,
                ret: None,
                full_ret: None,
                given: EffectSet::empty(),
                open: Open::new(),
                handler: false,
            });
        }
        symbols.fns = fns;
        symbols
    }

    fn collect_names(&mut self, program: &Program, module: &str, within: Option<&str>) {
        let file = program.file.as_deref().or(within);
        self.modules
            .insert(module.to_string(), file.map(str::to_string));
        for item in &program.items {
            match item {
                Item::EffectTrait(decl) => {
                    self.effects.insert(decl.name.clone(), decl.effect.clone());
                    // One that cannot be read is said by rustc.
                    let read = syn::parse_str::<syn::ItemTrait>(&decl.raw_trait);
                    let vis = read.map_or(syn::Visibility::Inherited, |read| read.vis);
                    self.declare(decl.name.clone(), module, &vis, None);
                    self.note_item(module, decl.name.clone(), seen_in(&vis, module));
                    for method in &decl.methods {
                        self.ops.insert(
                            (decl.effect.clone(), method.name.clone()),
                            OpSig {
                                takes_mut: method.takes_mut,
                                ret: method.return_type.as_deref().and_then(Ty::parse),
                                module: module.to_string(),
                                transition: method.transition.clone(),
                                given: method.effects.clone(),
                                given_is_whole: method.unresolved.is_empty(),
                            },
                        );
                    }
                }
                Item::LinearStruct(decl, mark) => {
                    self.linear.insert(decl.name.clone(), mark.or_error);
                    // Two of one name under a `#[cfg(..)]` are one.
                    let key = (module.to_string(), decl.name.clone());
                    let held = self.marked.entry(key).or_default();
                    held.ghost |= mark.ghost;
                    held.or_error = mark.or_error;
                    self.collect_raw_names(&decl.raw_struct, module);
                }
                Item::EffectStruct(decl) => {
                    let effect = Effect::Custom(decl.name.clone());
                    self.effects.insert(decl.name.clone(), effect.clone());
                    self.port_structs.insert(effect, PortStruct::default());
                    self.collect_raw_names(&decl.raw_struct, module);
                }
                Item::RawRust { text, .. } => self.collect_raw_names(text, module),
                Item::Function(func) => {
                    let seen_in = match &func.visibility {
                        Visibility::Private => module.to_string(),
                        Visibility::Public => String::new(),
                        Visibility::Limited(limit) => {
                            syn::parse_str::<syn::Visibility>(&format!("pub{limit}"))
                                .ok()
                                .map_or_else(|| module.to_string(), |vis| seen_in(&vis, module))
                        }
                    };
                    self.note_item(module, func.name.clone(), seen_in);
                }
                Item::ModInline { name, program, .. } => {
                    self.collect_names(program, &submodule(module, name), file);
                }
                _ => {}
            }
        }
    }

    /// Note something a module declares that a path can name.
    fn note_item(&mut self, module: &str, name: String, seen_in: String) {
        let key = (module.to_string(), name);
        let known = self.items.entry(key).or_insert_with(|| seen_in.clone());
        // Two of one name, as of a type and a value: the one that is seen the furthest.
        if is_within(known, &seen_in) {
            *known = seen_in;
        }
    }

    /// Note the types that have an `impl Drop`, also one inside of a function or a constant.
    fn collect_drops(&mut self, program: &Program, module: &str) {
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
                    }
                }
                Item::ModInline { name, program, .. } => {
                    self.collect_drops(program, &submodule(module, name));
                }
                _ => {}
            }
            for (of, name) in all.0 {
                let found = self.expand(&of, module);
                let is_drop = found
                    .iter()
                    .any(|found| found.path.last().is_some_and(|last| last == "Drop"));
                if is_drop {
                    self.drops.insert(name);
                }
            }
        }
    }

    /// Whether a type of this name has an `impl Drop`: Rust moves nothing out of its value. Only
    /// the name is compared, which may say so of one too many.
    pub fn has_drop(&self, name: &str) -> bool {
        self.drops.contains(name)
    }

    /// The type of a field of a struct or of a variant (`Enum::Variant`), as it is written.
    pub fn field_decl(&self, owner: &str, field: &str) -> Option<&syn::Type> {
        self.field_decls
            .get(&(owner.to_string(), field.to_string()))
    }

    fn collect_raw_names(&mut self, raw: &str, module: &str) {
        for item in read_items(raw).unwrap_or_default() {
            if let Some((name, vis)) = declared_by(&item) {
                self.note_item(module, name.to_string(), seen_in(vis, module));
            }
            match item {
                syn::Item::Struct(decl) => {
                    let name = decl.ident.to_string();
                    if matches!(decl.fields, syn::Fields::Unit) {
                        self.units.insert((module.to_string(), name.clone()));
                    }
                    self.collect_fields(name.clone(), &decl.fields, module);
                    self.collect_params(&name, &decl.generics);
                    let fields = self.shapes.get(&name).cloned();
                    self.declare(name.clone(), module, &decl.vis, fields);
                    self.types.insert(name);
                }
                syn::Item::Enum(decl) => {
                    let name = decl.ident.to_string();
                    let mut variants = Vec::new();
                    for variant in &decl.variants {
                        let of = variant.ident.to_string();
                        self.collect_fields(format!("{name}::{of}"), &variant.fields, module);
                        variants.push(of);
                    }
                    self.variants.insert(name.clone(), variants);
                    self.collect_params(&name, &decl.generics);
                    self.declare(name.clone(), module, &decl.vis, None);
                    self.types.insert(name);
                }
                syn::Item::Union(decl) => {
                    self.declare(decl.ident.to_string(), module, &decl.vis, None);
                }
                syn::Item::Trait(decl) => {
                    self.declare(decl.ident.to_string(), module, &decl.vis, None);
                }
                syn::Item::Use(item) => self.import_all(module, &item.tree, &item.vis),
                syn::Item::ForeignMod(item) => {
                    for item in &item.items {
                        match &*foreign_item(item) {
                            syn::ForeignItem::Fn(item) => {
                                let name = item.sig.ident.to_string();
                                let seen_in = seen_in(&item.vis, module);
                                self.note_item(module, name.clone(), seen_in);
                                self.foreign.push((module.to_string(), name));
                            }
                            syn::ForeignItem::Static(item) => {
                                let name = item.ident.to_string();
                                let seen_in = seen_in(&item.vis, module);
                                self.note_item(module, name.clone(), seen_in);
                                let key = (module.to_string(), name);
                                self.written_statics.push((key, None));
                            }
                            _ => {}
                        }
                    }
                }
                syn::Item::ExternCrate(item) => {
                    if let Some((_, name)) = &item.rename {
                        self.import(module, name, vec![item.ident.to_string()], &item.vis);
                    }
                }
                syn::Item::Type(item) => {
                    if let syn::Type::Path(target) = &*item.ty {
                        let path = target.path.segments.iter();
                        self.import(
                            module,
                            &item.ident,
                            path.map(|s| s.ident.to_string()).collect(),
                            &item.vis,
                        );
                    }
                    let key = (module.to_string(), item.ident.to_string());
                    self.seen_in.insert(key.clone(), seen_in(&item.vis, module));
                    self.aliases.insert(key, Ty::of(&item.ty));
                }
                syn::Item::Const(item) => {
                    let key = (module.to_string(), item.ident.to_string());
                    // A `static` of the name that is state stays so.
                    self.statics.entry(key).or_insert(false);
                }
                syn::Item::Static(item) => {
                    let key = (module.to_string(), item.ident.to_string());
                    self.written_statics.push((key, static_type(&item)));
                }
                syn::Item::Macro(item) => {
                    for item in thread_locals(&item.mac) {
                        let name = item.ident.to_string();
                        self.note_item(module, name.clone(), seen_in(&item.vis, module));
                        let key = (module.to_string(), name);
                        self.written_statics.push((key, static_type(&item)));
                    }
                }
                _ => {}
            }
        }
    }

    /// Note a type or a trait of a module, with its fields if it is a struct.
    fn declare(
        &mut self,
        name: String,
        module: &str,
        vis: &syn::Visibility,
        fields: Option<Vec<String>>,
    ) {
        let is_elsewhere = |(of, one): &(String, String)| *one == name && of != module;
        if self.declared.keys().any(is_elsewhere) {
            self.shared_names.insert(name.clone());
        }
        let key = (module.to_string(), name);
        self.seen_in.insert(key.clone(), seen_in(vis, module));
        self.declared.insert(key, fields);
    }

    fn collect_params(&mut self, name: &str, generics: &syn::Generics) {
        self.params.insert(name.to_string(), type_params(generics));
        if generics.const_params().next().is_some() {
            self.const_params.insert(name.to_string());
        }
    }

    fn collect_fields(&mut self, owner: String, fields: &syn::Fields, module: &str) {
        let mut names = Vec::new();
        for (idx, field) in fields.iter().enumerate() {
            let name = match &field.ident {
                Some(ident) => ident.to_string(),
                None => idx.to_string(),
            };
            let written = Written {
                ty: Ty::of(&field.ty),
                full: Ty::full(&field.ty),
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

    /// What holds a linear value is linear itself, and may be dropped on an error only if all
    /// in it may.
    fn spread_linear(&mut self) {
        loop {
            let mut linear = self.linear.clone();
            let mut holds = self.holds_params.clone();
            for (owner, fields) in &self.shapes {
                let name = owner.split("::").next().unwrap_or(owner);
                let params = self.params.get(name).map_or(&[][..], Vec::as_slice);
                for field in fields {
                    let Some(ty) = self.full_fields.get(&(owner.clone(), field.clone())) else {
                        continue;
                    };
                    if let Some(or_error) = self.linear_kind(ty) {
                        let known = linear.entry(name.to_string()).or_insert(or_error);
                        *known &= or_error;
                    }
                    for (idx, param) in params.iter().enumerate() {
                        if self.holds_by_value(ty, param) {
                            holds.insert((name.to_string(), idx));
                        }
                    }
                }
            }
            if linear == self.linear && holds == self.holds_params {
                return;
            }
            (self.linear, self.holds_params) = (linear, holds);
        }
    }

    /// The parts of a value that are moved with it, as far as linear values are followed.
    fn parts<'t>(&self, ty: &'t Ty) -> Vec<&'t Ty> {
        if ty.by_ref {
            return Vec::new();
        }
        if ty.name == "Box" || ty.is_tuple() || is_container(&ty.name) {
            return ty.args.iter().collect();
        }
        if ty.is_wrapper() {
            return ty.args.iter().take(1).collect();
        }
        let held = |idx: &usize| self.holds_params.contains(&(ty.name.clone(), *idx));
        ty.args
            .iter()
            .enumerate()
            .filter(|(idx, _)| held(idx))
            .map(|(_, arg)| arg)
            .collect()
    }

    fn holds_by_value(&self, ty: &Ty, param: &str) -> bool {
        !ty.by_ref
            && (ty.name == param
                || self
                    .parts(ty)
                    .into_iter()
                    .any(|part| self.holds_by_value(part, param)))
    }

    /// The type of a field of a struct or of a variant (`Enum::Variant`), of a value of `whole`.
    pub fn field(&self, owner: &str, field: &str, whole: Option<&Ty>) -> Option<Ty> {
        self.field_among(&self.fields, owner, field, whole)
    }

    /// The same, with what stands in slices, arrays and iterators.
    pub fn full_field(&self, owner: &str, field: &str, whole: Option<&Ty>) -> Option<Ty> {
        self.field_among(&self.full_fields, owner, field, whole)
    }

    fn field_among(
        &self,
        fields: &HashMap<(String, String), Ty>,
        owner: &str,
        field: &str,
        whole: Option<&Ty>,
    ) -> Option<Ty> {
        let ty = fields.get(&(owner.to_string(), field.to_string()))?.clone();
        let (name, is_variant) = match owner.split_once("::") {
            Some((name, _)) => (name, true),
            None => (owner, false),
        };
        let params = self.params.get(name)?;
        let args = whole.map_or(&[][..], |whole| &whole.args);
        let mut ty = ty.with_args(params, args, is_variant);
        ty.by_ref |= whole.is_some_and(|whole| whole.by_ref);
        Some(ty)
    }

    /// The fields of a struct, or of a variant (`Enum::Variant`).
    pub fn fields_of(&self, owner: &str) -> &[String] {
        self.shapes.get(owner).map_or(&[], Vec::as_slice)
    }

    pub fn has_variant(&self, name: &str, variant: &str) -> bool {
        self.variants
            .get(name)
            .is_some_and(|all| all.iter().any(|one| one == variant))
    }

    /// The variants of an enum of the program, in the order they are written (`None`: the name
    /// is that of no enum of it).
    pub fn variants_of(&self, name: &str) -> Option<&[String]> {
        self.variants.get(name).map(Vec::as_slice)
    }

    /// Whether there is a value of `ty`, as rustc asks where it says that a pattern cannot fail
    /// (`None`: rsfx does not know).
    pub fn has_values(&self, ty: &Ty) -> Option<bool> {
        self.has_values_within(ty, 0)
    }

    fn has_values_within(&self, ty: &Ty, depth: usize) -> Option<bool> {
        // For rustc, there may be one behind a reference, whatever it is.
        if ty.by_ref {
            return Some(true);
        }
        if depth > MOST_STEPS || self.shared_names.contains(&ty.name) {
            return None;
        }
        let of = |ty: &Ty| self.has_values_within(ty, depth + 1);
        if let Some(variants) = self.variants.get(&ty.name) {
            let ways = variants.iter();
            return any_of(ways.map(|way| self.way_within(&ty.name, way, Some(ty), depth + 1)));
        }
        if self.is_struct(&ty.name) {
            let fields = self.fields_of(&ty.name).iter();
            let all = all_of(fields.map(|field| of(&self.full_field(&ty.name, field, Some(ty))?)));
            // Where a field is private, rustc does not look at what is in it.
            return all.filter(|has| *has);
        }
        match ty.name.as_str() {
            "Infallible" => Some(false),
            TUPLE => all_of(ty.args.iter().map(of)),
            "Result" if ty.args.len() == 2 => any_of(ty.args.iter().map(of)),
            // One without items has a value, whatever they are.
            ARRAY => ty.args.first().and_then(of).filter(|has| *has),
            "Option" | "String" | "Box" | "Rc" | "Arc" | "PhantomData" => Some(true),
            name => (is_primitive(name) || is_container(name)).then_some(true),
        }
    }

    /// Whether a value of `whole` may be this variant of the enum `of` (`None`: rsfx does not
    /// know).
    pub fn way_has_values(&self, of: &str, way: &str, whole: Option<&Ty>) -> Option<bool> {
        self.way_within(of, way, whole, 0)
    }

    fn way_within(&self, of: &str, way: &str, whole: Option<&Ty>, depth: usize) -> Option<bool> {
        if self.shared_names.contains(of) {
            return None;
        }
        let owner = format!("{of}::{way}");
        let fields = self.fields_of(&owner).iter();
        all_of(fields.map(|field| {
            self.has_values_within(&self.full_field(&owner, field, whole)?, depth + 1)
        }))
    }

    /// Whether two types are known to be one. A [`Ty`] does not tell all: whether a reference is
    /// `mut`, how long an array is, or what a `const` parameter is.
    pub fn is_one_type(&self, one: &Ty, other: &Ty) -> bool {
        let is_told = |ty: &Ty| {
            let has_all = |params: &Vec<String>| params.len() == ty.args.len();
            ty.is_known()
                && !ty.by_ref
                && !matches!(ty.name.as_str(), SLICE | ARRAY | COLLECTED | ITERATOR)
                && !matches!(ty.home, Home::Bound(_))
                && !self.const_params.contains(&ty.name)
                && self.params.get(&ty.name).is_none_or(has_all)
        };
        let mut args = one.args.iter().zip(&other.args);
        is_told(one)
            && is_told(other)
            && one.name == other.name
            && one.home == other.home
            && one.args.len() == other.args.len()
            && args.all(|(one, other)| self.is_one_type(one, other))
    }

    /// Whether it is a struct of the program (and no enum or variant).
    pub fn is_struct(&self, name: &str) -> bool {
        self.shapes.contains_key(name) && !name.contains("::")
    }

    /// What a path to a type leads to, through `use` and `type`: of the places it may lead to,
    /// the first that the program declares. `glob`: the path of the `use ..::*`, written in
    /// `module`, that brings the path in.
    pub fn type_at(&self, path: &[String], module: &str, mut glob: Option<&[String]>) -> TypeAt {
        let mut path = path.to_vec();
        let mut module = module.to_string();
        for _ in 0..MOST_STEPS {
            // What a `type` leads on to is written at the `type`, and comes by no glob of ours.
            let glob = glob.take();
            // Up to a `type`: what it stands for may be private where the `type` is not.
            let found = self.lead(glob, &path, &module, true);
            let Some(first) = found.first() else { break };
            let is_std = first.path.first().is_some_and(|first| is_std(first));
            if let [_, inside @ ..] = first.path.as_slice()
                && is_std
            {
                return TypeAt::Std(inside.join("::"));
            }
            let own = self.own_among(&found, &module, glob.is_some());
            let Some(own) = own else { break };
            let Some(target) = self.aliases.get(&own) else {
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

    /// Whether a path leads to a type or a trait that the program declares, as seen from `module`.
    /// `glob`: the path of the `use ..::*`, written in `module`, that brings the path in.
    pub fn is_own(&self, path: &[String], module: &str, glob: Option<&[String]>) -> bool {
        let found = self.lead(glob, path, module, true);
        self.own_among(&found, module, glob.is_some()).is_some()
    }

    /// The first of these places where the program declares a type or a trait, by module and name.
    /// A `use ..::*` brings only what can be seen from `module`. The first place of all comes by
    /// none, unless `by_glob`: if it cannot be seen, rustc says so.
    fn own_among(&self, found: &[Found], module: &str, by_glob: bool) -> Option<(String, String)> {
        found.iter().enumerate().find_map(|(at, found)| {
            let [name] = found.path.as_slice() else {
                return None;
            };
            let key = (found.module.clone(), name.clone());
            let outer = self.seen_in.get(&key)?;
            let is_named = at == 0 && !by_glob;
            (is_named || is_within(module, outer)).then_some(key)
        })
    }

    /// Where the type a path leads to was declared, through `use` and `type`. What cannot be told
    /// (a type parameter, `T::Item`, a name of no `use`) is not said to be of another crate.
    pub fn home_of(&self, path: &[String], module: &str, uses: &Imports) -> Home {
        let mut found = self.expand_with(path, module, uses);
        for _ in 0..MOST_STEPS {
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
            if let Some(target) = own.as_ref().and_then(|own| self.aliases.get(own)) {
                let (Home::Written(path), Some((module, _))) = (&target.home, own) else {
                    return Home::Unknown;
                };
                found = self.expand(path, &module);
                continue;
            }
            // A crate has a small first letter, a type parameter a capital one.
            let is_crate = |found: &Found| {
                let first = found.path.first().and_then(|first| first.chars().next());
                found.path.len() > 1 && first.is_some_and(|ch| ch.is_lowercase() || ch == '_')
            };
            return match found.first() {
                Some(first) if is_crate(first) => Home::Outside,
                _ => Home::Unknown,
            };
        }
        Home::Unknown
    }

    /// With the path followed, if it is one.
    pub fn followed(&self, home: Home, module: &str, uses: &Imports) -> Home {
        match home {
            Home::Written(path) => self.home_of(&path, module, uses),
            Home::Bound(path) => match self.home_of(&path, module, uses) {
                Home::Outside => Home::Unknown,
                own => own,
            },
            known => known,
        }
    }

    /// The fields of a struct of the program (`None`: it is no struct of it).
    pub fn fields_at(&self, module: &str, name: &str) -> Option<&[String]> {
        let key = (module.to_string(), name.to_string());
        self.declared.get(&key)?.as_deref()
    }

    /// Whether what is looked up by the name of a type of this home alone, as the type of a field
    /// or what a method gives, is of that type: no other of the program has its name.
    pub fn is_only_one(&self, home: &Home) -> bool {
        matches!(home, Home::Own { name, .. } if !self.shared_names.contains(name))
    }

    pub fn has_ghosts(&self) -> bool {
        self.marked.values().any(|mark| mark.ghost)
    }

    /// Whether a struct of the program is marked `#[linear]`.
    pub fn has_marked(&self) -> bool {
        !self.marked.is_empty()
    }

    /// Whether the struct `name` is marked `#[linear]` itself, and does not only hold what is.
    pub fn is_marked(&self, name: &str) -> bool {
        self.marked.keys().any(|(_, marked)| marked == name)
    }

    /// Whether a name leads to a `struct Name;` of the program: as a pattern it binds nothing, and
    /// is what that struct is taken apart with. (`struct Name {}` is no value, and the pattern
    /// `Name` a new variable.)
    pub fn is_unit_struct(&self, found: &[Found]) -> bool {
        found.iter().any(|found| match found.path.as_slice() {
            [name] => self.units.contains(&(found.module.clone(), name.clone())),
            _ => false,
        })
    }

    /// The variant the first of these paths that names one does. `owner` is the type `Self`
    /// stands for there.
    pub fn variant_among(&self, found: &[Found], owner: Option<&str>) -> Option<Variant> {
        found.iter().find_map(|found| {
            let [.., name, variant] = found.path.as_slice() else {
                return None;
            };
            let name = owner.filter(|_| name == "Self").unwrap_or(name);
            self.has_variant(name, variant).then(|| Variant {
                of: name.to_string(),
                name: variant.clone(),
            })
        })
    }

    /// The type of a value put together from these fields: its type parameters are what they are.
    pub fn built(&self, owner: &str, given: &[(String, Option<Ty>)]) -> Ty {
        let name = owner.split("::").next().unwrap_or(owner);
        let of = |param: &String| {
            given.iter().find_map(|(field, ty)| {
                let written = self.fields.get(&(owner.to_string(), field.clone()))?;
                ty.clone()
                    .filter(|_| written.name == *param && !written.by_ref)
            })
        };
        let args = self.params.get(name).into_iter().flatten().map(of);
        let args: Vec<Option<Ty>> = args.collect();
        if args.iter().all(Option::is_none) {
            return Ty::named(name);
        }
        let args = args
            .into_iter()
            .map(|arg| arg.unwrap_or_else(|| Ty::named(UNKNOWN)));
        Ty::with(name, args.collect())
    }

    /// The ways a value of `ty` may be, each with whether it holds something linear then (`None`:
    /// it is no enum).
    pub fn ways(&self, ty: &Ty) -> Option<Vec<(String, bool)>> {
        let holds = |ty: Option<&Ty>| ty.is_some_and(|ty| self.is_linear(ty));
        let named = |name: &str, holds: bool| (name.to_string(), holds);
        match ty.name.as_str() {
            "Result" => Some(vec![
                named("Ok", holds(ty.args.first())),
                named("Err", holds(ty.args.get(1))),
            ]),
            "Option" => Some(vec![
                named("Some", holds(ty.args.first())),
                named("None", false),
            ]),
            name => {
                let all = self.variants.get(name)?.iter().map(|variant| {
                    let owner = format!("{name}::{variant}");
                    let mut fields = self.fields_of(&owner).iter();
                    let is_linear =
                        fields.any(|field| holds(self.field(&owner, field, Some(ty)).as_ref()));
                    (variant.clone(), is_linear)
                });
                Some(all.collect())
            }
        }
    }

    /// Note what a `use` of a module brings in.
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

    /// Note one name that an item of a module stands for another by.
    fn import(
        &mut self,
        module: &str,
        here: &syn::Ident,
        path: Vec<String>,
        vis: &syn::Visibility,
    ) {
        let seen_in = seen_in(vis, module);
        let imports = self.imports.entry(module.to_string()).or_default();
        imports
            .names
            .insert(here.to_string(), Use { path, seen_in });
    }

    /// Follow the aliases in the types of fields and operations, now that all are known.
    fn settle_types(&mut self) {
        let written = std::mem::take(&mut self.written_fields);
        self.full_fields = written
            .iter()
            .map(|(field, written)| {
                (
                    field.clone(),
                    self.settle(written.full.clone(), &written.module),
                )
            })
            .collect();
        self.fields = written
            .into_iter()
            .map(|(field, written)| (field, self.settle(written.ty, &written.module)))
            .collect();
        let mut ops = std::mem::take(&mut self.ops);
        for op in ops.values_mut() {
            op.ret = op.ret.take().map(|ty| self.settle(ty, &op.module));
        }
        self.ops = ops;
        for ((module, name), ty) in std::mem::take(&mut self.written_statics) {
            let changes = self.is_state(ty, &module);
            // Of two with one name, either one that is state makes the name so.
            *self.statics.entry((module, name)).or_default() |= changes;
        }
    }

    /// Whether a `static` of this type, written in `module`, is state that changes.
    pub fn is_state(&self, ty: Option<Ty>, module: &str) -> bool {
        ty.is_none_or(|ty| self.holds_cell(&self.settle(ty, module), &mut BTreeSet::new()))
    }

    /// Whether something in a value may change behind a shared reference to it.
    fn holds_cell(&self, ty: &Ty, seen: &mut BTreeSet<String>) -> bool {
        if ty.args.iter().any(|arg| self.holds_cell(arg, seen)) {
            return true;
        }
        if !self.types.contains(&ty.name) {
            return is_cell(&ty.name);
        }
        if !seen.insert(ty.name.clone()) {
            return false;
        }
        let variants = self.variants.get(&ty.name).into_iter().flatten();
        let owners = variants.map(|variant| format!("{}::{variant}", ty.name));
        owners.chain([ty.name.clone()]).any(|owner| {
            let fields = self.fields_of(&owner).iter();
            let mut types =
                fields.filter_map(|field| self.full_fields.get(&(owner.clone(), field.clone())));
            types.any(|ty| self.holds_cell(ty, seen))
        })
    }

    /// Whether a path leads to a `static` that is state that changes.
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

    /// Whether a path leads to a `const` or a `static` of a module: in a pattern, its name binds
    /// nothing.
    pub fn is_constant(&self, found: &[Found]) -> bool {
        found.iter().any(|found| match found.path.as_slice() {
            [name] => self
                .statics
                .contains_key(&(found.module.clone(), name.clone())),
            _ => false,
        })
    }

    /// The type with every name followed through `use` and `type` to the one it was declared by.
    pub fn settle(&self, ty: Ty, module: &str) -> Ty {
        self.settle_within(ty, module, 0)
    }

    fn settle_within(&self, mut ty: Ty, module: &str, depth: usize) -> Ty {
        ty.home = self.followed(ty.home, module, &Imports::default());
        ty.args = ty
            .args
            .into_iter()
            .map(|arg| self.settle_within(arg, module, depth))
            .collect();
        for name in &mut ty.also {
            let found = self.expand(std::slice::from_ref(name), module);
            if let Some(last) = found
                .into_iter()
                .next()
                .and_then(|found| found.path.last().cloned())
            {
                *name = last;
            }
        }
        if depth > MOST_STEPS || !ty.is_known() || ty.is_tuple() {
            return ty;
        }
        if let Some(target) = self.aliases.get(&(module.to_string(), ty.name.clone())) {
            let mut target = self.settle_within(target.clone(), module, depth + 1);
            target.by_ref |= ty.by_ref;
            if ty.home != Home::Unknown {
                target.home = ty.home;
            }
            if target.args.is_empty() || target.args.len() == ty.args.len() {
                target.args = ty.args;
            }
            return target;
        }
        let Some(found) = self.expand(&[ty.name.clone()], module).into_iter().next() else {
            return ty;
        };
        let name = found.path.last().cloned().unwrap_or_default();
        if found.module != module
            && self
                .aliases
                .contains_key(&(found.module.clone(), name.clone()))
        {
            ty.name = name;
            return self.settle_within(ty, &found.module, depth + 1);
        }
        ty.name = name;
        ty
    }

    /// Whether a name of a module is a `type Name = ..;`.
    pub fn is_alias(&self, name: &(String, String)) -> bool {
        self.aliases.contains_key(name)
    }

    /// The file a module is in.
    pub fn file_of(&self, module: &str) -> Option<&str> {
        self.modules.get(module)?.as_deref()
    }

    /// Where a path may lead, the likeliest first (the others come through `use ..::*`).
    pub fn expand(&self, path: &[String], module: &str) -> Vec<Found> {
        self.lead_once(None, path, module)
    }

    /// Where `path` may lead when `use glob::*;`, written in `module`, brings in its first name.
    /// A `use` of a module on the way, of a name or of a glob, is followed only where all the
    /// globs that bring the name can see it. A `use` of a name that they cannot see still hides
    /// what the globs of its module have by that name.
    ///
    /// A name is one here, whatever its namespace: where a `use` that cannot be seen has the name
    /// of something of another namespace that a `pub use ..::*` of the same module brings, rustc
    /// takes the latter, and it is not followed here.
    pub fn expand_glob(&self, glob: &[String], path: &[String], module: &str) -> Vec<Found> {
        self.lead_once(Some(glob), path, module)
    }

    /// As [`Self::expand`], up to the first `type Name = ..;` on the way, if one is there.
    pub fn expand_to_alias(&self, path: &[String], module: &str) -> Vec<Found> {
        self.lead(None, path, module, true)
    }

    /// Follow a path, and keep where it leads for who asks again.
    fn lead_once(&self, glob: Option<&[String]>, path: &[String], module: &str) -> Vec<Found> {
        let whole = [glob.unwrap_or_default(), path].concat();
        let brought = glob.map_or(0, |_| path.len());
        let asked = (module.to_string(), whole, brought);
        if let Some(found) = self.led.borrow().get(&asked) {
            return found.clone();
        }
        let found = self.lead(glob, path, module, false);
        self.led.borrow_mut().insert(asked, found.clone());
        found
    }

    /// Follow a path from `module`; with `glob`, one that `use glob::*;` there brings in.
    fn lead(
        &self,
        glob: Option<&[String]>,
        path: &[String],
        module: &str,
        to_alias: bool,
    ) -> Vec<Found> {
        let brought = glob.map(|_| (path.len(), module.to_string()));
        let path = [glob.unwrap_or_default(), path].concat();
        let way = Way {
            len: path.len(),
            to_alias,
            brought: brought.into_iter().collect(),
            ..Way::default()
        };
        let mut found = Vec::new();
        // It stays `Unknown`: no `home` is asked for.
        let mut reach = Reach::Unknown;
        self.follow(
            path,
            module,
            way,
            &mut BTreeSet::new(),
            &mut found,
            &mut reach,
        );
        found
    }

    /// As [`Self::expand`], in a body that has `use`s of its own.
    pub fn expand_with(&self, path: &[String], module: &str, uses: &Imports) -> Vec<Found> {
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

    /// The type a function gives back, of a value of `whole` when it is a method.
    pub fn full_return(&self, placed: &Placed<'_>, whole: Option<&Ty>) -> Option<Ty> {
        let ty = Ty::parse_full(placed.func.return_type.as_deref()?)?;
        let ty = match &placed.owner {
            Some(owner) => ty.replace_self(owner),
            None => ty,
        };
        let ty = self.settle(ty, &placed.module);
        let params = placed
            .owner
            .as_ref()
            .and_then(|owner| self.params.get(owner));
        let args = whole.map_or(&[][..], |whole| &whole.args);
        Some(ty.with_args(params.map_or(&[][..], Vec::as_slice), args, true))
    }

    /// Where a path written in `module` leads to, as far as `#[deps(..)]` of `home` asks: the
    /// first module it leads into that is not free. Free are the modules inside of `home` and those
    /// around it.
    ///
    /// The `use`s on the way are followed, but not one that stands inside of `home` and leads
    /// outside itself: that is said at the `use`, and what it brings is `Free`. `uses`: those of
    /// the body the path stands in.
    pub fn reach(
        &self,
        path: &[String],
        module: &str,
        uses: &Imports,
        home: &str,
        last: Last,
    ) -> Reach {
        match self.opened(path, module, uses, home, last) {
            Some(path) => self.reach_opened(&path, module, uses, home, last),
            None => Reach::Free,
        }
    }

    /// The path with what it starts with written out, where a `use` of the body brings that by its
    /// name; `None` where that `use` leads outside.
    fn opened(
        &self,
        path: &[String],
        module: &str,
        uses: &Imports,
        home: &str,
        last: Last,
    ) -> Option<Vec<String>> {
        let Some((first, rest)) = path.split_first() else {
            return Some(Vec::new());
        };
        // `use low;` brings nothing that the path did not say without it. The `low` of
        // `use low::low;` is the module, and so is that of `low::f` behind it.
        let is_longer = !rest.is_empty() || last == Last::Module;
        let named = uses.named(first).filter(|(_, target)| {
            let is_itself = target.as_slice() == std::slice::from_ref(first);
            !(is_itself || is_longer && target.first() == Some(first))
        });
        let Some((name, target)) = named else {
            return Some(path.to_vec());
        };
        // It may start with what another `use` brings, but not with what it brings itself.
        let mut others = uses.clone();
        others.names.remove(name);
        let target = self.opened(target, module, &others, home, Last::Module)?;
        let own = self.reach_opened(&target, module, &others, home, Last::Module);
        let is_said = matches!(own, Reach::Outside { .. });
        (!is_said).then(|| [target.as_slice(), rest].concat())
    }

    /// [`Self::reach`] of a path that starts with no name a `use` of the body brings, but for those
    /// that its globs do.
    fn reach_opened(
        &self,
        path: &[String],
        module: &str,
        uses: &Imports,
        home: &str,
        last: Last,
    ) -> Reach {
        let mut reach = self.reach_once(None, path, module, home, last);
        for glob in &uses.globs {
            if reach != Reach::Unknown {
                break;
            }
            // One that leads outside is said at the `use`, and not again by what it brings.
            let Some(glob) = self.opened(glob, module, uses, home, Last::Module) else {
                continue;
            };
            let own = self.reach_once(None, &glob, module, home, Last::Module);
            if !matches!(own, Reach::Outside { .. }) {
                reach = self.reach_once(Some(&glob), path, module, home, last);
            }
        }
        reach
    }

    /// Follow a path for [`Self::reach`], and keep the answer for who asks again.
    fn reach_once(
        &self,
        glob: Option<&[String]>,
        path: &[String],
        module: &str,
        home: &str,
        last: Last,
    ) -> Reach {
        let whole = [glob.unwrap_or_default(), path].concat();
        let brought = glob.map_or(0, |_| path.len());
        let asked = (
            module.to_string(),
            whole.clone(),
            brought,
            home.to_string(),
            last,
        );
        if let Some(known) = self.reached.borrow().get(&asked) {
            return known.clone();
        }
        // A glob may lead to itself: who asks again on the way is told nothing.
        self.reached
            .borrow_mut()
            .insert(asked.clone(), Reach::Unknown);
        let way = Way {
            len: whole.len(),
            to_alias: true,
            brought: glob
                .map(|_| (path.len(), module.to_string()))
                .into_iter()
                .collect(),
            asked: Some(Asked {
                home,
                last,
                outside: None,
                used: false,
            }),
            ..Way::default()
        };
        let mut reach = Reach::Unknown;
        self.follow(
            whole,
            module,
            way,
            &mut BTreeSet::new(),
            &mut Vec::new(),
            &mut reach,
        );
        self.reached.borrow_mut().insert(asked, reach.clone());
        reach
    }

    /// What [`Self::reach`] says of a place a path was followed to (`Unknown`: nothing yet, or it
    /// is not asked).
    fn judged(&self, module: &str, path: &[String], way: &Way<'_>) -> Reach {
        match &way.asked {
            Some(asked) if self.is_there(module, path, way) => asked.answer(),
            _ => Reach::Unknown,
        }
    }

    /// The name of a path as `module` knows it, where that is the other way to write it: `low` for
    /// `r#low`, or the other way round.
    fn known_as(&self, module: &str, name: &str) -> Option<String> {
        let imports = self.imports.get(module);
        let knows = |name: &str| {
            self.modules.contains_key(&submodule(module, name))
                || imports.is_some_and(|imports| imports.names.contains_key(name))
                || self
                    .items
                    .contains_key(&(module.to_string(), name.to_string()))
        };
        respelled(name).filter(|other| knows(other) && !knows(name))
    }

    /// Whether `module` declares the first name of `path` that a `use ..::*` on the way brings (the
    /// first name of all, where none does), and whether the globs can see it. What stands behind
    /// that name is not asked about.
    fn is_there(&self, module: &str, path: &[String], way: &Way<'_>) -> bool {
        let longest = way.brought.keys().next_back();
        let at = longest.map_or(0, |length| path.len().saturating_sub(*length));
        let declared = |name: &String| self.items.get(&(module.to_string(), name.clone()));
        let seen_in = match (path.get(..at), path.get(at)) {
            (Some([]), Some(name)) => declared(name),
            // `use low::Kind::*;` brings the variants of `Kind`.
            (Some([of]), Some(name)) if self.has_variant(of, name) => declared(of),
            _ => None,
        };
        seen_in.is_some_and(|seen_in| way.sees(seen_in, path.len() - at))
    }

    fn follow(
        &self,
        mut path: Vec<String>,
        module: &str,
        way: Way<'_>,
        seen: &mut BTreeSet<Seen>,
        found: &mut Vec<Found>,
        reached: &mut Reach,
    ) {
        // `reach` has its answer.
        if *reached != Reach::Unknown {
            return;
        }
        if way.asked.is_some()
            && let Some(first) = path.first_mut()
            && let Some(known) = self.known_as(module, first)
        {
            *first = known;
        }
        // Who comes by other globs may see more here.
        let been = (
            module.to_string(),
            path.clone(),
            way.brought.clone(),
            way.asked.as_ref().and_then(|asked| asked.outside.clone()),
        );
        if !seen.insert(been) {
            return;
        }
        let mut next = Way {
            steps: way.steps + 1,
            ..way
        };
        let by_use = way.by_use;
        let here = |path: Vec<String>| Found {
            module: module.to_string(),
            path,
            by_use,
        };
        let Some((first, rest)) = path.split_first() else {
            return;
        };
        if way.steps > MOST_STEPS {
            *reached = self.judged(module, &path, &next);
            found.push(here(path));
            return;
        }
        let last = next.asked.as_ref().map(|asked| asked.last);
        if !rest.is_empty() || last == Some(Last::Module) {
            let from = match first.as_str() {
                "crate" => Some(String::new()),
                "self" => Some(module.to_string()),
                "super" => Some(parent(module).to_string()),
                _ => Some(submodule(module, first)).filter(|sub| self.modules.contains_key(sub)),
            };
            if let Some(from) = from {
                // The path is shorter then: that comes to an end by itself.
                next.steps = way.steps;
                // The names that are gone from the path hold no more for what stands at their place.
                next.brought.retain(|behind, _| *behind <= rest.len());
                if !matches!(first.as_str(), "crate" | "self" | "super") {
                    next = Way {
                        len: rest.len(),
                        guesses: 0,
                        ..next
                    };
                }
                next.enter(&from);
                if let Some(certain) = next.certain() {
                    *reached = certain;
                    return;
                }
                // The path is that of a module, and of a free one.
                if rest.is_empty() {
                    *reached = Reach::Free;
                    return;
                }
                self.follow(rest.to_vec(), &from, next, seen, found, reached);
                return;
            }
        }
        if way.to_alias
            && self
                .aliases
                .contains_key(&(module.to_string(), first.clone()))
        {
            *reached = self.judged(module, &path, &next);
            found.push(here(path));
            return;
        }
        let imports = self.imports.get(module);
        // `use anyhow::anyhow;`: `anyhow::Result` is of the crate still. Of `mod f;` with
        // `use f::f;`, `reach` asks about the module.
        let starts_with_itself = |one: &&Use| {
            let of_own_module =
                next.asked.is_some() && self.modules.contains_key(&submodule(module, first));
            one.path.first() == Some(first) && !of_own_module
        };
        // The `low` of `use low::low;` may be the module that a glob brings: `reach` looks there.
        let is_longer = !rest.is_empty() || last == Some(Last::Module);
        let named = imports
            .and_then(|imports| imports.names.get(first))
            .filter(|one| next.asked.is_none() || !is_longer || !starts_with_itself(one));
        // What is declared here by the name may still be meant: it may be of another namespace.
        let is_hidden = named.is_some_and(|one| !next.sees(&one.seen_in, path.len()));
        if let Some(one) = named
            && !is_hidden
            && one.path.as_slice() != std::slice::from_ref(first)
        {
            if let Some(asked) = &mut next.asked {
                if !is_within(module, asked.home) {
                    asked.used = true;
                } else if matches!(
                    self.reach_once(None, &one.path, module, asked.home, Last::Module),
                    Reach::Outside { .. }
                ) {
                    // It is said at the `use`, and not again by what it brings.
                    *reached = Reach::Free;
                    return;
                }
            }
            let whole: Vec<String> = one.path.iter().chain(rest).cloned().collect();
            if next.asked.is_none() && one.path.first() == Some(first) {
                found.push(match rest {
                    [] => Found {
                        by_use: true,
                        ..here(whole)
                    },
                    _ => here(path),
                });
                return;
            }
            // The `use` writes where the name is, and rustc says whether that can be seen.
            let length = path.len();
            next.brought.retain(|behind, _| *behind < length);
            next = Way {
                len: whole.len(),
                guesses: 0,
                // Of a longer path, the `use` names what the last name is looked for in.
                by_use: by_use || rest.is_empty(),
                ..next
            };
            // Past an outside module, a `use` that names what a glob brought shows that it is there.
            if let Some(certain) = next.certain() {
                *reached = certain;
                return;
            }
            self.follow(whole, module, next, seen, found, reached);
            return;
        }
        // What a glob names may itself come through a glob, and that is all: every glob behind
        // every other would have no end.
        if path.len() > way.len {
            next = Way {
                len: path.len(),
                guesses: way.guesses + 1,
                ..next
            };
        }
        let is_std = is_std(first);
        if next.guesses > 1 && !is_std {
            return;
        }
        let whole = path.clone();
        *reached = self.judged(module, &path, &next);
        found.push(here(path));
        if is_std || is_hidden || *reached != Reach::Unknown {
            return;
        }
        for glob in imports.into_iter().flat_map(|imports| &imports.globs) {
            if !next.sees(&glob.seen_in, whole.len()) {
                continue;
            }
            let mut next = next.clone();
            if let Some(asked) = &mut next.asked {
                if !is_within(module, asked.home) {
                    asked.used = true;
                } else if matches!(
                    self.reach_once(None, &glob.path, module, asked.home, Last::Module),
                    Reach::Outside { .. }
                ) {
                    // It is said at the `use`, and not again by what it brings.
                    continue;
                }
            }
            next.bring(module, whole.len());
            let through = glob.path.iter().chain(&whole).cloned().collect();
            self.follow(through, module, next, seen, found, reached);
        }
    }

    /// All the code of a program: what rsfx reads itself, and the bodies and initializers in the
    /// Rust it passes on. Also said: the Rust it cannot read, and the files it did not find.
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
                        self.collect_raw_code(&text, member.span.line, module, code, unreadable);
                        // What a macro makes stands where the methods do, and in a handler as one
                        // of its. So does a call that is not followed: it may make methods.
                        if member.made_by.is_some()
                            || syn::parse_str::<syn::ImplItemMacro>(&member.text).is_ok()
                        {
                            self.stand_in(block, module, &mut code[start..]);
                        }
                        for placed in &mut code[start..] {
                            placed.made_by.clone_from(&member.made_by);
                        }
                    }
                }
                Item::RawRust {
                    text,
                    span,
                    made_by,
                    ..
                } => {
                    self.collect_raw_code(text, span.line, module, code, unreadable);
                    for placed in &mut code[from..] {
                        placed.made_by.clone_from(made_by);
                    }
                }
                Item::EffectTrait(decl) => {
                    let line = decl.span.line;
                    let start = code.len();
                    self.collect_raw_code(&decl.raw_trait, line, module, code, unreadable);
                    // What has no name, such as a call of a macro, is no operation.
                    for placed in code[start..].iter_mut().filter(|placed| !placed.nameless) {
                        if let Some(method) = decl.methods.iter().find(|m| {
                            m.declares && m.body_range.is_some() && m.name == placed.func.name
                        }) {
                            placed.take_with_of(method);
                        }
                    }
                }
                Item::ModDecl {
                    name,
                    missing: Some(missing),
                    span,
                    ..
                } => {
                    let message = format!("rsfx cannot check the module `{name}`: {missing}");
                    // The number of `rustc` for this, which rsfx says in its place.
                    let said = Diagnostic::other("E0583", message, span.line);
                    unreadable.push(said.in_file(self.file_of(module)));
                }
                Item::ModInline { name, program, .. } => {
                    self.collect_code(program, &submodule(module, name), code, unreadable);
                }
                _ => {}
            }
            // Those of a module are there already.
            if !matches!(item, Item::ModInline { .. }) {
                let contracts: Vec<Placed<'a>> =
                    code[from..].iter().flat_map(contracts_of).collect();
                code.extend(contracts);
            }
        }
    }

    fn collect_raw_code(
        &self,
        text: &str,
        line: usize,
        module: &str,
        code: &mut Vec<Placed<'_>>,
        unreadable: &mut Vec<Diagnostic>,
    ) {
        let items = match read_items(text) {
            Ok(items) => items,
            Err(error) => {
                let said = Diagnostic::new(
                    RsfxCode::E0001,
                    format!("rsfx cannot read this item, so it cannot check it: {error}"),
                    line + error.span().start().line - 1,
                );
                unreadable.push(said.in_file(self.file_of(module)));
                return;
            }
        };
        let raw = RawCode { text, line, module };
        for item in &items {
            match item {
                syn::Item::Fn(item) => code.push(raw.method(&item.sig, &item.block)),
                syn::Item::Const(item) => code.push(raw.value(&item.ident, &item.expr)),
                syn::Item::Static(item) => code.push(raw.value(&item.ident, &item.expr)),
                syn::Item::Macro(item) if item.ident.is_none() => {
                    code.push(raw.value(&item.mac.path, item));
                }
                syn::Item::Impl(block) => {
                    let owner = Ty::of(&block.self_ty);
                    let owner_home = self.settle(owner.clone(), module).home;
                    let owner = owner.name;
                    let handles = block
                        .trait_
                        .as_ref()
                        .and_then(|(_, path, _)| self.effect_named(&names_of(path), module));
                    for item in &block.items {
                        let mut placed = match item {
                            syn::ImplItem::Fn(item) => raw.method(&item.sig, &item.block),
                            syn::ImplItem::Const(item) => raw.value(&item.ident, &item.expr),
                            syn::ImplItem::Macro(item) if self.is_own_macro(&item.mac, module) => {
                                raw.value(&item.mac.path, item)
                            }
                            _ => continue,
                        };
                        placed.owner = Some(owner.clone());
                        placed.owner_home = owner_home.clone();
                        placed.bounds = bounds_of(&block.generics);
                        placed.handles = handles.cloned();
                        placed.of_trait = block.trait_.is_some();
                        let of_trait = block.trait_.as_ref();
                        placed.trait_name = of_trait.and_then(|(_, path, _)| names_of(path).pop());
                        code.push(placed);
                    }
                }
                syn::Item::Trait(decl) => {
                    let name = decl.ident.to_string();
                    let handles = self.effects.get(&name);
                    for item in &decl.items {
                        let mut placed = match item {
                            syn::TraitItem::Fn(item) => match &item.default {
                                Some(block) => raw.method(&item.sig, block),
                                None => continue,
                            },
                            syn::TraitItem::Const(item) => match &item.default {
                                Some((_, value)) => raw.value(&item.ident, value),
                                None => continue,
                            },
                            syn::TraitItem::Macro(item) if self.is_own_macro(&item.mac, module) => {
                                raw.value(&item.mac.path, item)
                            }
                            _ => continue,
                        };
                        placed.owner = Some(name.clone());
                        placed.owner_home = Home::Own {
                            module: module.to_string(),
                            name: name.clone(),
                        };
                        placed.handles = handles.cloned();
                        code.push(placed);
                    }
                }
                _ => {}
            }
        }
    }

    /// The same, with whether it is handed the port to change it (`&mut dyn Store`, or `&mut S`
    /// where `S: Store`).
    pub fn handed_ports(&self, placed: &Placed<'_>) -> EffectSet {
        let (func, module) = (&*placed.func, &*placed.module);
        let mut ports = EffectSet::empty();
        for effect in self.handed(placed) {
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
                let bound = bound.flat_map(|ty| std::iter::once(&ty.name).chain(&ty.also));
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
                    self.collect_supers(program, &submodule(module, name));
                }
                _ => {}
            }
        }
    }

    /// The ports in every `#[effect] struct`.
    fn collect_held(&mut self, program: &Program, module: &str) {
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
                    self.collect_held(program, &submodule(module, name));
                }
                _ => {}
            }
        }
    }

    /// The effects the names in a type stand for, those of its type parameters' bounds included.
    fn ports_named(
        &self,
        names: &[String],
        bounds: &HashMap<String, Ty>,
        module: &str,
    ) -> BTreeSet<Effect> {
        let bound = names.iter().filter_map(|name| bounds.get(name));
        let bound = bound.flat_map(|ty| std::iter::once(&ty.name).chain(&ty.also));
        names
            .iter()
            .chain(bound)
            .filter_map(|name| {
                self.effect_named(std::slice::from_ref(name), module)
                    .cloned()
            })
            .collect()
    }

    /// The effect an `#[effect] struct` of this name is.
    fn port_struct(&self, name: &str) -> Option<&Effect> {
        let effect = self.effects.get(name)?;
        self.is_port_struct(effect).then_some(effect)
    }

    pub fn is_port_struct(&self, effect: &Effect) -> bool {
        self.port_structs.contains_key(effect)
    }

    pub fn port_structs(&self) -> &BTreeMap<Effect, PortStruct> {
        &self.port_structs
    }

    /// The effects of the ports in an `#[effect] struct`, and in those within it.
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

    /// Whether an `#[effect] struct` holds a port for `effect`, and if so, whether to change it.
    /// Who has the struct may use the port in it, but has no capability for its effect.
    pub fn port_within(&self, held: &Effect, effect: &Effect) -> Option<bool> {
        let within = self.held_in(held);
        let ports = within
            .specs()
            .filter(|spec| self.covers(&spec.effect, effect));
        let ports: Vec<bool> = ports.map(|spec| spec.is_mut).collect();
        // One within one is not a port itself.
        let nested = self.is_port_struct(effect) && held != effect && self.nests(held, effect);
        (!ports.is_empty() || nested).then(|| nested || ports.contains(&true))
    }

    fn nests(&self, held: &Effect, effect: &Effect) -> bool {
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
            // What is no effect of the program is a type parameter.
            (None, _) => effect.to_string(),
            (Some((name, _)), None) => format!("dyn {name}"),
            (Some((name, _)), Some(known)) if known.lifetimes == 0 => name.clone(),
            (Some((name, _)), Some(known)) => {
                format!("{name}<{}>", vec!["'_"; known.lifetimes].join(", "))
            }
        }
    }

    /// The supertraits of the supertraits, too.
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

    /// Whether who holds `held` holds `effect`: the same one, or a supertrait of it.
    pub fn covers(&self, held: &Effect, effect: &Effect) -> bool {
        held == effect
            || self
                .supers
                .get(held)
                .is_some_and(|supers| supers.contains(effect))
    }

    /// An operation of an effect, or of a supertrait of it.
    pub fn op(&self, effect: &Effect, name: &str) -> Option<&OpSig> {
        std::iter::once(effect)
            .chain(self.supers.get(effect).into_iter().flatten())
            .find_map(|effect| self.ops.get(&(effect.clone(), name.to_string())))
    }

    /// A method of an `#[effect] struct`, called on the capability for it.
    pub fn struct_op(&self, effect: &Effect, name: &str) -> Option<OpSig> {
        let sig = self.fns.iter().find(|sig| {
            let owner = sig.owner.as_ref().and_then(|owner| self.port_struct(owner));
            sig.name == name && sig.receiver != Receiver::None && owner == Some(effect)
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
        if ty.is_made {
            return Vec::new();
        }
        let own = std::iter::once(&ty.name).chain(&ty.also);
        own.filter_map(|name| self.effects.get(name).cloned())
            .chain(ty.args.iter().flat_map(|arg| self.ports(arg)))
            .collect()
    }

    /// The functions in the Rust that rsfx passes on.
    pub fn functions_in_raw(&self, text: &str, line: usize, module: &str) -> Vec<Placed<'_>> {
        let mut code = Vec::new();
        // What cannot be read is said by the check.
        self.collect_raw_code(text, line, module, &mut code, &mut Vec::new());
        code
    }

    /// The effects the head of a function hands it by its parameters: it has no `with`, and
    /// takes ports as ordinary arguments.
    /// Build a `Placed` for a default method with `with { .. }` inside an `#[effect] trait`.
    pub fn default_method_placed<'a>(
        &self,
        decl: &EffectTraitDecl,
        method: &EffectMethod,
        module: &str,
    ) -> Option<Placed<'a>> {
        let mut code = Vec::new();
        let mut unreadable = Vec::new();
        self.collect_raw_code(
            &decl.raw_trait,
            decl.span.line,
            module,
            &mut code,
            &mut unreadable,
        );
        for mut placed in code {
            if !placed.nameless && placed.func.name == method.name {
                placed.take_with_of(method);
                return Some(placed);
            }
        }
        None
    }

    pub fn handed(&self, placed: &Placed<'_>) -> BTreeSet<Effect> {
        let (func, module) = (&*placed.func, &*placed.module);
        if func.declares {
            if let Some(owner) = placed.owner.as_deref()
                && let Some(effect) = self.effects.get(owner)
                && params_of(func).receiver != Receiver::None
            {
                return BTreeSet::from([effect.clone()]);
            }
            return BTreeSet::new();
        }
        // A `where` clause stands behind the type that is returned.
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
            names.extend(
                placed
                    .owner
                    .iter()
                    .filter(|owner| self.port_struct(owner).is_some())
                    .cloned(),
            );
        }
        names
            .into_iter()
            .filter_map(|name| self.effect_named(&[name], module).cloned())
            .collect()
    }

    /// The effect a path to a trait names.
    fn effect_named(&self, path: &[String], module: &str) -> Option<&Effect> {
        self.expand(path, module)
            .iter()
            .find_map(|found| self.effects.get(found.path.last()?))
    }

    /// The effect a handler's method has when it is called on the handler itself.
    fn handler_effects(&self, effect: &Effect, method: &str) -> EffectSet {
        let mut effects = EffectSet::empty();
        let op = self.ops.get(&(effect.clone(), method.to_string()));
        effects.insert_mut(effect.clone(), op.is_some_and(|op| op.takes_mut));
        if let Some(op) = op {
            effects.extend_from(&op.given);
        }
        effects
    }

    /// What the text of a macro may do, as far as its names tell.
    pub fn hidden_in(&self, tokens: TokenStream, module: &str) -> Hidden {
        let mut hidden = Hidden::default();
        self.scan(tokens, module, &mut BTreeSet::new(), &mut hidden);
        hidden
    }

    /// The same of a `macro_rules!` of the program that `path` names in `module` (`None`: it has
    /// none of that name). Its names are read from there, as rustc reads them.
    pub fn hidden_in_macro(&self, path: &[String], module: &str) -> Option<Hidden> {
        let tokens = self.macro_rules(path, module)?;
        let mut hidden = Hidden::default();
        let mut seen = BTreeSet::from([path.to_vec()]);
        self.scan(tokens.clone(), module, &mut seen, &mut hidden);
        Some(hidden)
    }

    /// The rules of the macro that `path` names in `module` ([`Macros::rules`]).
    pub fn macro_rules(&self, path: &[String], module: &str) -> Option<&TokenStream> {
        self.macros.rules(path, module)
    }

    /// Whether it is a call of a `macro_rules!` of the program.
    fn is_own_macro(&self, call: &syn::Macro, module: &str) -> bool {
        self.macro_rules(&names_of(&call.path), module).is_some()
    }

    /// `seen` holds the paths of the macros that were read already.
    fn scan(
        &self,
        tokens: TokenStream,
        module: &str,
        seen: &mut BTreeSet<Vec<String>>,
        hidden: &mut Hidden,
    ) {
        let tokens: Vec<TokenTree> = tokens.into_iter().collect();
        let punct = |at: usize, ch: char| matches!(tokens.get(at), Some(TokenTree::Punct(p)) if p.as_char() == ch);
        let mut at = 0;
        while at < tokens.len() {
            let first = match &tokens[at] {
                TokenTree::Group(group) => {
                    self.scan(group.stream(), module, seen, hidden);
                    at += 1;
                    continue;
                }
                // `static NAME: ..`: declared here, and not used.
                TokenTree::Ident(ident)
                    if ident == "static" && !(at > 0 && punct(at - 1, '\'')) =>
                {
                    let is_mut =
                        matches!(tokens.get(at + 1), Some(TokenTree::Ident(it)) if it == "mut");
                    at += 2 + usize::from(is_mut);
                    continue;
                }
                TokenTree::Ident(ident) => ident.to_string(),
                _ => {
                    at += 1;
                    continue;
                }
            };
            let after_dot = at > 0 && punct(at - 1, '.');
            let mut path = vec![first];
            at += 1;
            while punct(at, ':') && punct(at + 1, ':') {
                let Some(TokenTree::Ident(next)) = tokens.get(at + 2) else {
                    break;
                };
                path.push(next.to_string());
                at += 3;
            }
            let last = path.last().cloned().unwrap_or_default();
            if after_dot {
                hidden.effects.extend(std_method_effect(None, &last));
            } else if punct(at, '!') && !punct(at + 1, '=') {
                if is_console_macro(&last) {
                    hidden.effects.insert(Effect::Console);
                } else if let Some(tokens) = self.macro_rules(&path, module)
                    && seen.insert(path)
                {
                    self.scan(tokens.clone(), module, seen, hidden);
                }
            } else {
                self.scan_path(&path, module, hidden);
            }
        }
    }

    fn scan_path(&self, path: &[String], module: &str, hidden: &mut Hidden) {
        let found = self.expand(path, module);
        let names_effect = found.iter().any(|found| {
            found
                .path
                .iter()
                .any(|name| self.effects.contains_key(name))
        });
        if self.names_state(&found) {
            hidden.effects.insert(static_effect());
        }
        let mut needs = names_effect;
        match self.function(&found, None) {
            Callee::Std(effect) => {
                hidden.effects.insert(effect);
            }
            Callee::Known(sig) => {
                needs |= !self.capabilities(&sig.effects, &sig.open).is_empty();
                hidden.effects.extend(
                    sig.effects
                        .iter()
                        .filter(|effect| !self.effects.values().any(|e| e == *effect))
                        .cloned(),
                );
            }
            Callee::Ambiguous => needs = true,
            Callee::Unknown => {}
        }
        if needs && hidden.needs_capability.is_none() {
            hidden.needs_capability = Some(path.join("::"));
        }
    }

    /// Whether a value of `ty` must be consumed: a linear type, or what may hold one.
    pub fn is_linear(&self, ty: &Ty) -> bool {
        self.linear_kind(ty).is_some()
    }

    /// Whether it is linear, and if so, whether it may be dropped where a function leaves by an
    /// error.
    pub fn linear_kind(&self, ty: &Ty) -> Option<bool> {
        if ty.by_ref {
            return None;
        }
        let own = self.linear.get(&ty.name).copied();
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

    /// The effect `using <name> = ..` hands a handler for: one of the program, which the name
    /// stands for as in a `with`, and never one of rsfx.
    pub fn used_as(&self, name: &str) -> Effect {
        let here = declared_as(name, self.effects.keys().map(String::as_str));
        // A `with` is settled on the whole program. Where a `#[cfg(..)]` leaves the declaration
        // out of this way of it, the name still stands for the same one.
        let anywhere = || declared_as(name, self.taken.values().map(String::as_str));
        let declared = here.or_else(anywhere).unwrap_or(name);
        Effect::Custom(declared.to_string())
    }

    /// Who has the name of this effect of rsfx where a function has these type parameters in its
    /// `with`, so that the name alone does not stand for it.
    pub fn taker<'a>(&'a self, effect: &Effect, open: &'a Open) -> Option<Taker<'a>> {
        if matches!(effect, Effect::Custom(_)) {
            return None;
        }
        let mut params = open.keys();
        let param = params.find(|param| Effect::of_rsfx(param.name()).as_ref() == Some(effect));
        match param {
            Some(param) => Some(Taker::TypeParam(param.name())),
            None => self.taken.get(effect).map(|name| Taker::Declared(name)),
        }
    }

    /// The name of an effect as it is said: `std::Clock` for one of rsfx whose name is taken.
    pub fn shown(&self, effect: &Effect, open: &Open) -> String {
        match self.taker(effect, open) {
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

    /// The function a path names, by the places the path may lead to.
    pub fn function(&self, found: &[Found], owner: Option<&str>) -> Callee<'_> {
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

    fn function_at(&self, place: &Found, owner: Option<&str>) -> Callee<'_> {
        let Some((name, qualifiers)) = place.path.split_last() else {
            return Callee::Unknown;
        };
        let owner = match qualifiers.last().map(String::as_str) {
            Some("Self") => owner,
            other => other,
        };
        choose(
            self.fns
                .iter()
                .filter(|sig| sig.name == *name && sig.owner.as_deref() == owner)
                .filter(|sig| sig.owner.is_some() || sig.module == place.module)
                .collect(),
        )
    }

    /// Whether `name(..)` in `module` is a call of what the program has by that name: a function, a
    /// `struct Name(..);`, a variant of an enum, a `const` or a `static` that holds one, or what a
    /// `use` names. What only a `use krate::*;` may bring from another crate is not known, and not
    /// counted.
    pub fn is_called(&self, name: &str, module: &str) -> bool {
        let found = self.expand(&[name.to_string()], module);
        found.iter().any(|found| match found.path.as_slice() {
            _ if found.by_use => true,
            [name] => {
                let is_function = |sig: &FnSig| {
                    sig.owner.is_none() && sig.module == found.module && sig.name == *name
                };
                let key = (found.module.clone(), name.clone());
                let fields = self.declared.get(&key);
                let is_tuple = fields
                    .and_then(|fields| fields.as_ref()?.first())
                    .is_some_and(|first| first == "0");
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

    /// The method `name` of a value of type `ty` (`None`: the type is not known here).
    pub fn method(&self, ty: Option<&Ty>, name: &str) -> Callee<'_> {
        let ty = ty.map(Ty::pointee).filter(|ty| ty.is_known());
        // A method of a trait may be one of its supertraits.
        let through: Vec<&Effect> = ty
            .into_iter()
            .flat_map(|ty| std::iter::once(&ty.name).chain(&ty.also))
            .filter_map(|name| self.effects.get(name))
            .filter_map(|effect| self.supers.get(effect))
            .flatten()
            .collect();
        let owned_by = |sig: &FnSig, ty: &Ty| {
            sig.owner.as_ref().is_some_and(|owner| {
                *owner == ty.name
                    || ty.also.contains(owner)
                    || (sig.handler
                        && self
                            .effects
                            .get(owner)
                            .is_some_and(|effect| through.contains(&effect)))
            })
        };
        let callee = choose(
            self.fns
                .iter()
                .filter(|sig| sig.receiver != Receiver::None && sig.name == name)
                .filter(|sig| match ty {
                    Some(ty) => owned_by(sig, ty),
                    // Names like `len` and `get` are operations of many effects.
                    None => !sig.handler,
                })
                .collect(),
        );
        let outside = || {
            let ty = ty.filter(|ty| !self.types.contains(&ty.name))?;
            outside_effect(ty, name)
        };
        match (callee, std_method_effect(ty, name).or_else(outside)) {
            (Callee::Unknown, Some(effect)) => Callee::Std(effect),
            (callee, _) => callee,
        }
    }
}

/// The names a program has.
#[derive(Debug, Default)]
pub struct NamesThere {
    /// Those of each module: what it declares, and what a `use` names.
    pub of_modules: BTreeSet<(String, String)>,
    /// The functions of each type or trait, and the variants of each enum.
    pub of_types: BTreeSet<(String, String)>,
    pub effects: BTreeSet<String>,
}

impl Symbols {
    pub fn names_there(&self) -> NamesThere {
        let mut of_modules: BTreeSet<(String, String)> = self.declared.keys().cloned().collect();
        of_modules.extend(self.aliases.keys().cloned());
        of_modules.extend(self.statics.keys().cloned());
        of_modules.extend(self.foreign.iter().cloned());
        let brought = self.imports.iter().flat_map(|(module, all)| {
            let names = all.names.keys();
            names.map(move |name| (module.clone(), name.clone()))
        });
        of_modules.extend(brought);
        let modules = self.modules.keys().filter(|module| !module.is_empty());
        of_modules.extend(modules.map(|module| {
            let name = module.rsplit("::").next().unwrap_or_default();
            (parent(module).to_string(), name.to_string())
        }));
        let mut of_types = BTreeSet::new();
        for sig in &self.fns {
            match &sig.owner {
                Some(owner) => of_types.insert((owner.clone(), sig.name.clone())),
                None => of_modules.insert((sig.module.clone(), sig.name.clone())),
            };
        }
        for (of, variants) in &self.variants {
            of_types.extend(variants.iter().map(|one| (of.clone(), one.clone())));
        }
        NamesThere {
            of_modules,
            of_types,
            effects: self.effects.keys().cloned().collect(),
        }
    }
}

impl Returns for Symbols {
    fn of_path(&self, found: &[Found], owner: Option<&str>, _: &HashMap<String, Ty>) -> Option<Ty> {
        match self.function(found, owner) {
            Callee::Known(sig) => sig.full_ret.clone(),
            _ => None,
        }
    }

    fn of_method(&self, on: &Ty, name: &str) -> Option<Ty> {
        let Callee::Known(sig) = self.method(Some(on), name) else {
            return None;
        };
        let params = sig.owner.as_ref().and_then(|owner| self.params.get(owner));
        let ty = sig.full_ret.clone()?;
        Some(ty.with_args(params.map_or(&[][..], Vec::as_slice), &on.args, false))
    }
}

fn choose(candidates: Vec<&FnSig>) -> Callee<'_> {
    match candidates.split_first() {
        None => Callee::Unknown,
        Some((first, rest)) => {
            let same = |sig: &&FnSig| {
                sig.effects == first.effects
                    && sig.ret == first.ret
                    && sig.receiver == first.receiver
            };
            if rest.iter().all(same) {
                Callee::Known(first)
            } else if candidates.iter().all(|sig| sig.effects.is_empty()) {
                // Whichever it is, it has no effect.
                Callee::Unknown
            } else {
                Callee::Ambiguous
            }
        }
    }
}

/// The traits implemented in some code, each with the name of the type it is implemented for.
#[derive(Default)]
struct Implemented(Vec<(Vec<String>, String)>);

impl Implemented {
    // What cannot be read is said by the check of its code.
    fn in_text(&mut self, text: &str) {
        if let Ok(file) = syn::parse_str::<syn::File>(text) {
            self.visit_file(&file);
        }
    }

    fn in_body(&mut self, body: &str) {
        if let Ok(body) = parse_body(body, 1) {
            self.visit_block(&body.block);
        }
    }
}

impl<'ast> Visit<'ast> for Implemented {
    fn visit_item_impl(&mut self, block: &'ast syn::ItemImpl) {
        if let Some((_, of, _)) = &block.trait_
            && let syn::Type::Path(ty) = &*block.self_ty
            && let Some(name) = ty.path.segments.last()
        {
            self.0.push((names_of(of), name.ident.to_string()));
        }
        syn::visit::visit_item_impl(self, block);
    }
}

/// The code of an item that rsfx passes on as it is.
struct RawCode<'t> {
    text: &'t str,
    /// The line the text starts on.
    line: usize,
    module: &'t str,
}

impl RawCode<'_> {
    fn slice(&self, span: proc_macro2::Span) -> String {
        self.text[span.byte_range()].to_string()
    }

    fn code(&self, name: String, body: String, body_at: proc_macro2::Span) -> Placed<'static> {
        let span = Span::new(self.line + body_at.start().line - 1);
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
            bounds: HashMap::new(),
            handles: None,
            of_trait: false,
            trait_name: None,
            lowered: false,
            nameless: true,
            is_contract: false,
            raw_at: None,
            made_by: None,
        }
    }

    fn value(&self, name: &impl Spanned, value: &impl Spanned) -> Placed<'static> {
        let body = format!("{{ {} }}", self.slice(value.span()));
        let mut placed = self.code(self.slice(name.span()), body, value.span());
        // It has a `{ ` that the text has not.
        placed.raw_at = value.span().byte_range().start.checked_sub(2);
        placed
    }

    fn method(&self, sig: &syn::Signature, block: &syn::Block) -> Placed<'static> {
        let body = block.brace_token.span.join();
        let mut placed = self.code(sig.ident.to_string(), self.slice(body), body);
        placed.nameless = false;
        placed.raw_at = Some(body.byte_range().start);
        let func = placed.func.to_mut();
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

/// What a function checks when it is called and when it gives back; it runs, and has no effect.
fn contracts_of<'a>(placed: &Placed<'a>) -> Vec<Placed<'a>> {
    placed
        .func
        .contracts
        .iter()
        .map(|contract| {
            let raw = RawCode {
                text: "",
                line: contract.span.line,
                module: &placed.module,
            };
            let body = format!("{{ {} }}", contract.read_through());
            let mut code = raw.code(
                placed.func.name.clone(),
                body,
                proc_macro2::Span::call_site(),
            );
            code.func.to_mut().span = contract.span;
            code.func.to_mut().body_span = contract.span;
            code.is_contract = true;
            code
        })
        .collect()
}

/// The contracts of a function as code that is handed what the function is, and `result`.
pub fn contracts_with_args<'a>(placed: &Placed<'a>) -> Vec<Placed<'a>> {
    let func = &*placed.func;
    // A `where` clause may stand behind the type.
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
        // `requires` speaks of what is there before there is a `result`.
        if contract.kind != ContractKind::Requires {
            func.params = format!("{params}{comma} result: {given})");
        }
        func.body = format!("{{ {} }}", contract.read_through());
        (func.span, func.body_span) = (contract.span, contract.span);
        func.contracts.clear();
        code
    };
    func.contracts.iter().map(of).collect()
}

fn idents_of(tokens: TokenStream, names: &mut Vec<String>) {
    for token in tokens {
        match token {
            TokenTree::Group(group) => idents_of(group.stream(), names),
            TokenTree::Ident(ident) => names.push(ident.to_string()),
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
        .is_none_or(|last| last.ident != "thread_local")
    {
        return Vec::new();
    }
    // The `;` behind the last one may be left out.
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

/// Whether one of these holds (`None`: not known, unless another one says it).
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

/// Whether all of these hold (`None`: not known, unless one says that it does not).
fn all_of(all: impl IntoIterator<Item = Option<bool>>) -> Option<bool> {
    any_of(all.into_iter().map(|one| one.map(|holds| !holds))).map(|any| !any)
}

fn type_params(generics: &syn::Generics) -> Vec<String> {
    generics
        .type_params()
        .map(|param| param.ident.to_string())
        .collect()
}

/// Whether a port of this type may be changed: it is owned, or behind `&mut`.
fn may_change(ty: &syn::Type, names: &[String]) -> bool {
    let shared = matches!(ty, syn::Type::Reference(ty) if ty.mutability.is_none());
    !shared || names.iter().any(|name| name == "mut")
}

/// The name and the visibility of an item that a path can name.
fn declared_by(item: &syn::Item) -> Option<(&syn::Ident, &syn::Visibility)> {
    match item {
        syn::Item::Const(item) => Some((&item.ident, &item.vis)),
        syn::Item::Enum(item) => Some((&item.ident, &item.vis)),
        syn::Item::Fn(item) => Some((&item.sig.ident, &item.vis)),
        syn::Item::Static(item) => Some((&item.ident, &item.vis)),
        syn::Item::Struct(item) => Some((&item.ident, &item.vis)),
        syn::Item::Trait(item) => Some((&item.ident, &item.vis)),
        syn::Item::TraitAlias(item) => Some((&item.ident, &item.vis)),
        syn::Item::Type(item) => Some((&item.ident, &item.vis)),
        syn::Item::Union(item) => Some((&item.ident, &item.vis)),
        _ => None,
    }
}

/// The items of a piece of Rust.
fn read_items(text: &str) -> syn::Result<Vec<syn::Item>> {
    if text.trim() == ";" {
        return Ok(Vec::new());
    }
    syn::parse_str::<syn::File>(text).map(|file| file.items)
}

/// The globs a name is followed through, by how many of the last names of the path there were from
/// the name each brings on: the innermost module that has all the modules they are written in.
/// All of them are inside of a module just when that one is, and one module for each length keeps
/// the ways through a program few.
type Brought = BTreeMap<usize, String>;

/// What [`Symbols::follow`] has been to: module, path, the globs on the way, and what
/// [`Asked::outside`] says.
type Seen = (String, Vec<String>, Brought, Option<(String, bool)>);

/// What [`Symbols::reach`] asks of the way, with what is known of it so far.
#[derive(Clone)]
struct Asked<'h> {
    /// Who asks: the modules inside of it and around it are free.
    home: &'h str,
    last: Last,
    /// The first module on the way that is not free, with whether a `use` outside of `home` led
    /// there.
    outside: Option<(String, bool)>,
    /// Whether a `use` outside of `home` was followed.
    used: bool,
}

impl Asked<'_> {
    /// Where the way leads to, if it ends here.
    fn answer(&self) -> Reach {
        match &self.outside {
            Some((module, by_use)) => Reach::Outside {
                module: module.clone(),
                by_use: *by_use,
            },
            None => Reach::Free,
        }
    }
}

/// How far a name was followed.
#[derive(Default, Clone)]
struct Way<'h> {
    /// `None` where it is not [`Symbols::reach`] that asks.
    asked: Option<Asked<'h>>,
    steps: usize,
    /// How long the path was when its beginning was last known, or guessed.
    len: usize,
    /// How often a glob was put before a beginning that is not known.
    guesses: usize,
    /// Whether an alias ends it.
    to_alias: bool,
    /// [`Found::by_use`].
    by_use: bool,
    /// Those on the way.
    brought: Brought,
}

impl Way<'_> {
    /// Note that the path has led into `module`.
    fn enter(&mut self, module: &str) {
        let Some(asked) = &mut self.asked else {
            return;
        };
        let is_free = is_within(module, asked.home) || is_within(asked.home, module);
        if !is_free && asked.outside.is_none() {
            asked.outside = Some((module.to_string(), asked.used));
        }
    }

    /// The answer, where an outside module was entered and no name is left that a glob brought:
    /// the path itself leads there. With such a name, it is not sure that the glob brings it from
    /// there.
    fn certain(&self) -> Option<Reach> {
        let asked = self.asked.as_ref()?;
        let is_certain = asked.outside.is_some() && self.brought.is_empty();
        is_certain.then(|| asked.answer())
    }

    /// Note a glob, written in `module`, that brings the first name of a path of this length.
    fn bring(&mut self, module: &str, length: usize) {
        let common = self.brought.entry(length);
        let common = common.or_insert_with(|| module.to_string());
        while !is_within(module, common) {
            *common = parent(common).to_string();
        }
    }

    /// Whether a `use` that can be seen in `seen_in` may be followed for the first name of a path
    /// of this length: all the globs that bring that name must be able to see it.
    fn sees(&self, seen_in: &str, length: usize) -> bool {
        let common = self.brought.get(&length);
        common.is_none_or(|common| is_within(common, seen_in))
    }
}

/// How far a name is followed through `use`s: enough for any program, and an end for a circle.
pub const MOST_STEPS: usize = 8;

pub fn submodule(module: &str, name: &str) -> String {
    if module.is_empty() {
        name.to_string()
    } else {
        format!("{module}::{name}")
    }
}

/// Whether a module is `outer`, or stands inside of it.
pub fn is_within(module: &str, outer: &str) -> bool {
    outer.is_empty()
        || module
            .strip_prefix(outer)
            .is_some_and(|rest| rest.is_empty() || rest.starts_with("::"))
}

/// The module that what is declared in `module` can be seen in, with all inside of it.
pub fn seen_in(vis: &syn::Visibility, module: &str) -> String {
    match vis {
        syn::Visibility::Public(_) => String::new(),
        syn::Visibility::Inherited => module.to_string(),
        syn::Visibility::Restricted(within) => module_at(&names_of(&within.path), module),
    }
}

/// The module that names of modules lead to from `module`, by themselves: no `use` is followed.
pub fn module_at(names: &[String], module: &str) -> String {
    names
        .iter()
        .fold(module.to_string(), |at, name| match name.as_str() {
            "crate" => String::new(),
            "self" => at,
            "super" => parent(&at).to_string(),
            name => submodule(&at, name),
        })
}

/// A name without an `r#` that it does not need: `r#low` is `low`, and `r#match` is no `match`.
pub fn bare(name: &str) -> &str {
    match name.strip_prefix("r#") {
        Some(rest) if syn::parse_str::<syn::Ident>(rest).is_ok() => rest,
        _ => name,
    }
}

/// The other way to write a name, with an `r#` or without; a keyword has none.
fn respelled(name: &str) -> Option<String> {
    let bare = bare(name);
    match name.starts_with("r#") {
        true => (bare != name).then(|| bare.to_string()),
        false => Some(format!("r#{name}")),
    }
}

pub fn parent(module: &str) -> &str {
    module.rsplit_once("::").map_or("", |(parent, _)| parent)
}

pub fn is_std(name: &str) -> bool {
    matches!(name, "std" | "core" | "alloc")
}

pub fn is_console_macro(name: &str) -> bool {
    matches!(name, "println" | "print" | "eprintln" | "eprint" | "dbg")
}

pub fn names_of(path: &syn::Path) -> Vec<String> {
    path.segments.iter().map(|s| s.ident.to_string()).collect()
}

/// The names of a path in an expression: `<Type>::name` is `Type::name`.
pub fn names_of_expr(path: &syn::ExprPath) -> Vec<String> {
    let mut names = names_of(&path.path);
    if let Some(on) = &path.qself
        && on.position == 0
        && let syn::Type::Path(ty) = &*on.ty
    {
        names.splice(..0, names_of(&ty.path));
    }
    names
}

/// The trait each type parameter is bound by, where it stands and in the `where` clause.
fn bounds_of(generics: &syn::Generics) -> HashMap<String, Ty> {
    let mut bounds = HashMap::new();
    // A parameter may be bound where it stands and in the `where` clause.
    let mut add = |name: String, ty: Ty| {
        if ty.is_known() {
            match bounds.entry(name) {
                Entry::Vacant(place) => {
                    place.insert(ty);
                }
                Entry::Occupied(mut place) => {
                    let known: &mut Ty = place.get_mut();
                    known.also.push(ty.name);
                    known.also.extend(ty.also);
                }
            }
        }
    };
    for param in generics.type_params() {
        add(param.ident.to_string(), Ty::of_bounds(&param.bounds));
    }
    for predicate in generics.where_clause.iter().flat_map(|w| &w.predicates) {
        if let syn::WherePredicate::Type(predicate) = predicate {
            let name = Ty::of(&predicate.bounded_ty).name;
            add(name, Ty::of_bounds(&predicate.bounds));
        }
    }
    bounds
}

/// The head of a function, read.
pub struct Params {
    pub receiver: Receiver,
    /// `&mut self`.
    pub changes_self: bool,
    pub typed: Vec<syn::PatType>,
    pub bounds: HashMap<String, Ty>,
    /// Generic type parameters bounded by `Fn`, `FnMut`, or `FnOnce`.
    pub closure_type_params: BTreeSet<String>,
}

/// The head of a function as Rust (a `where` clause stands behind the type it returns).
pub fn head_of(func: &FnDecl) -> String {
    let ret = func.return_type.as_deref().unwrap_or("()");
    format!("fn f{}{} -> {ret} {{}}", func.generics, func.params)
}

fn has_fn_trait_bound<'a>(bounds: impl IntoIterator<Item = &'a syn::TypeParamBound>) -> bool {
    bounds.into_iter().any(|bound| match bound {
        syn::TypeParamBound::Trait(bound) => bound.path.segments.last().is_some_and(|last| {
            matches!(last.ident.to_string().as_str(), "Fn" | "FnMut" | "FnOnce")
        }),
        _ => false,
    })
}

fn closure_type_params_of(generics: &syn::Generics) -> BTreeSet<String> {
    let mut set = BTreeSet::new();
    for param in generics.type_params() {
        if has_fn_trait_bound(&param.bounds) {
            set.insert(param.ident.to_string());
        }
    }
    for predicate in generics.where_clause.iter().flat_map(|w| &w.predicates) {
        if let syn::WherePredicate::Type(predicate) = predicate
            && let syn::Type::Path(path) = &predicate.bounded_ty
            && let Some(ident) = path.path.get_ident()
            && has_fn_trait_bound(&predicate.bounds)
        {
            set.insert(ident.to_string());
        }
    }
    set
}

/// An item of an `extern "C" { .. }` as if no `safe` or `unsafe` stood before it: `syn` leaves
/// those with a `safe`, and a `static` with an `unsafe`, unread.
pub fn foreign_item(item: &syn::ForeignItem) -> Cow<'_, syn::ForeignItem> {
    let syn::ForeignItem::Verbatim(tokens) = item else {
        return Cow::Borrowed(item);
    };
    let mut tokens: Vec<TokenTree> = tokens.clone().into_iter().collect();
    // The first of these words: it stands before any name, and those of an attribute or of a
    // `pub(in ..)` are in a group.
    let qualifier = |token: &TokenTree| matches!(token, TokenTree::Ident(word) if word == "safe" || word == "unsafe");
    let Some(at) = tokens.iter().position(qualifier) else {
        return Cow::Borrowed(item);
    };
    tokens.remove(at);
    // What is still not read is what `rustc` refuses, such as a function with a body.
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
        bounds: HashMap::new(),
        closure_type_params: BTreeSet::new(),
    };
    if let Ok(parsed) = syn::parse_str::<syn::ItemFn>(&text) {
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
    use quote::ToTokens;

    use super::{Imports, Last, Reach, Symbols, foreign_item};
    use crate::domain::parser::parse_program;

    #[test]
    fn a_foreign_item_is_read_as_without_its_safe_or_unsafe() {
        // Its kind, name, visibility and number of attributes; `None` where it is not read.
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
    fn a_call_among_members_is_looked_at_where_its_macro_is_of_the_program() {
        // What a program is made of before a macro is followed: each call is one value.
        let values = |src: &str| -> Vec<(String, Option<String>)> {
            let program = parse_program(src).unwrap();
            let symbols = Symbols::of(&program);
            let (code, _) = symbols.code_of(&program);
            let values = code.into_iter().filter(|placed| placed.nameless);
            values
                .map(|placed| (placed.func.name.clone(), placed.owner))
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
            // Nothing is known of what one of another crate makes.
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

    fn names(path: &str) -> Vec<String> {
        path.split("::").map(str::to_string).collect()
    }

    #[test]
    fn a_path_is_followed_to_the_first_module_that_is_not_free() {
        let symbols = Symbols::of(&parse_program(PROGRAM).unwrap());
        for (path, home, want) in [
            ("crate::low::f", "app", outside("low", false)),
            ("super::low::T", "app", outside("low", false)),
            // By `use super::*;`, which brings the module.
            ("low::T", "app", outside("low", false)),
            // By a `use` of the root.
            ("crate::f", "app", outside("low", true)),
            ("f", "app", outside("low", true)),
            // Of the module it has the name of.
            ("crate::act", "app", outside("act", true)),
            // By a glob of the root.
            ("T", "app", outside("low", true)),
            ("Way::Few", "app", outside("low", true)),
            ("Few", "app", outside("low", true)),
            ("Kind", "app", outside("low", true)),
            // A module that says it again has it.
            ("crate::face::f", "app", outside("face", false)),
            // What the root declares is its own, an alias, too.
            ("crate::Id", "app", Reach::Free),
            ("crate::app::own", "app", Reach::Free),
            ("self::own", "app", Reach::Free),
            // No glob of the root can see these.
            ("private", "app", Reach::Unknown),
            ("Result", "app", Reach::Unknown),
            // Nothing of the program.
            ("u8", "app", Reach::Unknown),
            ("Some", "app", Reach::Unknown),
            ("std::io::Read", "app", Reach::Unknown),
            ("serde::Serialize", "app", Reach::Unknown),
            ("crate::out::g", "out::app", Reach::Free),
            ("crate::out::low::h", "out::app", outside("out::low", false)),
            ("super::low::h", "out::app", outside("out::low", false)),
        ] {
            let said = symbols.reach(&names(path), home, &Imports::default(), home, Last::Item);
            assert_eq!(said, want, "`{path}` as seen from `{home}`");
        }
    }

    #[test]
    fn a_use_that_starts_with_the_name_it_brings() {
        let program = "mod low { pub fn low() {} pub fn f() {} }\n\
            mod app { use super::*; use low::low; use anyhow::anyhow; }";
        let symbols = Symbols::of(&parse_program(program).unwrap());
        for (path, last, want) in [
            // The `use` itself: its `low` is the module that the glob brings.
            ("low::low", Last::Module, outside("low", false)),
            ("low::f", Last::Item, outside("low", false)),
            // It is said at the `use`.
            ("low", Last::Item, Reach::Free),
            ("anyhow::anyhow", Last::Module, Reach::Unknown),
            ("anyhow::Result", Last::Item, Reach::Unknown),
            ("anyhow", Last::Item, Reach::Unknown),
        ] {
            let none = Imports::default();
            let said = symbols.reach(&names(path), "app", &none, "app", last);
            assert_eq!(said, want, "`{path}`");
        }
    }

    #[test]
    fn the_last_name_of_a_use_may_be_a_module() {
        let symbols = Symbols::of(&parse_program(PROGRAM).unwrap());
        for (path, want) in [
            ("crate::low", outside("low", false)),
            ("super", Reach::Free),
            ("crate::app", Reach::Free),
        ] {
            let none = Imports::default();
            let said = symbols.reach(&names(path), "app", &none, "app", Last::Module);
            assert_eq!(said, want, "`{path}`");
        }
    }

    #[test]
    fn a_use_inside_is_followed_unless_it_leads_outside_itself() {
        let program = r#"
mod low { pub fn f() {} }
mod r#deep { pub fn f() {} }
mod app {
    use super as s;
    use s::low::f;
    use crate::low;
}
"#;
        let symbols = Symbols::of(&parse_program(program).unwrap());
        let none = Imports::default();
        for (path, want) in [
            ("s::low::f", outside("low", false)),
            ("f", Reach::Free),
            ("low::f", Reach::Free),
            ("crate::r#low::f", outside("low", false)),
            ("crate::deep::f", outside("r#deep", false)),
        ] {
            let said = symbols.reach(&names(path), "app", &none, "app", Last::Item);
            assert_eq!(said, want, "`{path}`");
        }
    }

    #[test]
    fn what_a_use_of_a_body_brings_is_said_at_the_use() {
        let symbols = Symbols::of(&parse_program(PROGRAM).unwrap());
        let mut uses = Imports::default();
        uses.names.insert("f".to_string(), names("crate::low::f"));
        uses.globs.push(names("super"));
        uses.globs.push(names("crate::low::kinds"));
        // `out::app` has no `use` of its own.
        for (path, want) in [
            ("f", Reach::Free),
            // `use super::*;` is followed to what is around.
            ("g", Reach::Free),
            ("low::h", outside("out::low", false)),
            // The other glob leads outside, and is not followed.
            ("Kind", Reach::Unknown),
        ] {
            let said = symbols.reach(&names(path), "out::app", &uses, "out::app", Last::Item);
            assert_eq!(said, want, "`{path}`");
        }
    }
}
