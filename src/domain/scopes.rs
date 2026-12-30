//! Name resolution inside a function body, by block scope as in rustc. The items and `use`s of a
//! block are in scope in the whole block, shadow those of the enclosing blocks and of the module,
//! and are not in scope outside the block. A `mod` in a body is a scope as well, in which nothing
//! of the enclosing blocks is in scope.
//!
//! ```text
//! path --> Scopes::resolve(path, namespace)
//!            from the innermost scope outwards, up to a `mod` declared in the body
//!              1. an item                         --> Resolved::Local
//!              2. a `use`, or a `type` alias      --> resolve its target from that scope
//!              3. a `use ..::*` that imports it   --> resolve it in the module of the glob
//!          no scope of the body has the name      --> Resolved::Outside
//! ```
//!
//! Values (`fn`, `static`, `const`, the constructor of a unit or tuple struct) and types (types,
//! traits, `mod`s) are two [namespaces](Namespace), and an item, a `use` or a glob shadows a name
//! only in the namespaces in which it provides it: after `use std::env;`, a variable `env` is still
//! the variable. [`Presence`] is that decision, also for a crate that rsfx does not read.
//!
//! Of two items of one name in one namespace, of which `#[cfg(..)]` removes one, the one that
//! requires an effect is kept. Each name of each scope is resolved once per lookup, so every lookup
//! terminates, in a time that does not multiply with the number of nested globs.

use std::collections::hash_map::Entry;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;

use syn::{Item, Stmt};

use crate::domain::symbols::{
    Callee, FnSig, Found, Home, Imports, Symbols, Ty, bare, foreign_item, names_of, static_type,
    thread_locals,
};

/// The namespace in which the last segment of a path is resolved. The segments before it name
/// types and modules.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Namespace {
    Value,
    Type,
}

impl Namespace {
    pub fn other(self) -> Self {
        match self {
            Self::Value => Self::Type,
            Self::Type => Self::Value,
        }
    }
}

/// Whether a `use` or a glob provides a name in a namespace, the least certain first.
///
/// For an item of the program, and for the modules, functions and types of the standard library
/// that rsfx has listed, the namespace is known. For any other item of another crate it is not:
/// a `use` of its name then shadows an item, because rustc accepts the `use` only if the item
/// exists, but not a variable, because a module and a variable of one name are common and a
/// function and a variable of one name are not.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Presence {
    Absent,
    /// Only a `use ..::*` of a crate that rsfx does not read may provide it.
    Possible,
    /// A `use` names it, but its namespace is not known.
    Named,
    Declared,
}

/// What a path resolves to among the items declared in a body.
#[derive(Debug, Clone)]
pub enum LocalItem {
    /// A function, with its return type, resolved where the function is declared. Its code is
    /// checked as part of the enclosing function, so a call of it requires nothing.
    Function(Option<Ty>),
    /// A function of an `extern` block.
    Foreign,
    /// A `static`, of an `extern` block or not.
    Static {
        is_state: bool,
    },
    Const,
    Module,
    /// A type, a trait or a variant, or the constructor of a struct. Also any path through a type,
    /// as in `Type::name`.
    Type,
}

/// What a path resolves to at a place in a body.
pub enum Resolved {
    Local(LocalItem),
    /// Not an item declared in the body: the candidates outside of it.
    Outside(Vec<Found>),
}

impl Resolved {
    /// The candidates outside the body, and the item declared in the body: one of the two is empty.
    pub fn parts(self) -> (Vec<Found>, Option<LocalItem>) {
        match self {
            Self::Local(item) => (Vec::new(), Some(item)),
            Self::Outside(found) => (found, None),
        }
    }
}

/// What a path in value position resolves to, with what a use of it requires.
pub struct Value<'a> {
    symbols: &'a Symbols,
    /// The candidates outside the body: none if [`Self::local`] is known.
    pub found: Vec<Found>,
    pub local: Option<LocalItem>,
    /// The signature, for a function of an `extern` block in the body.
    foreign: Option<FnSig>,
}

impl Value<'_> {
    /// Whether it is a `static` that is mutable state.
    pub fn is_state(&self) -> bool {
        match &self.local {
            Some(local) => matches!(local, LocalItem::Static { is_state: true }),
            None => self.symbols.names_state(&self.found),
        }
    }

    /// The function it is. `owner` is the type that `Self` refers to there.
    pub fn callee(&self, owner: Option<&str>) -> Callee<'_> {
        match &self.foreign {
            Some(sig) => Callee::Known(sig),
            None => self.symbols.function(&self.found, owner),
        }
    }
}

/// An item as a scope declares it: the types in it are not resolved yet.
#[derive(Debug, Clone)]
enum Decl {
    /// With the return type.
    Function(Option<Ty>),
    Foreign,
    /// With the type of each `static` of the name: there are several under `#[cfg(..)]`. `None` is
    /// a `static` that is mutable state whatever its type.
    Static(Vec<Option<Ty>>),
    Const,
    Module(Rc<BlockScope>),
    Type(Rc<TypeDecl>),
}

/// A type or a trait that a scope declares.
#[derive(Debug, Clone, Default)]
struct TypeDecl {
    /// [`Home::Body`] (`Unknown`: it is an alias of a type that has no path).
    home: Home,
    /// The types of its fields, of those of all variants for an `enum`.
    fields: Vec<Ty>,
    /// The variants of an `enum`, each with whether its name is a value as well.
    variants: BTreeMap<String, bool>,
}

impl TypeDecl {
    /// A type or a trait of this name, without what is in it.
    fn named(name: &syn::Ident) -> Self {
        Self {
            home: Home::Body {
                name: name.to_string(),
                at: name.span().byte_range().start,
            },
            ..Self::default()
        }
    }

    fn of<'f>(
        name: &syn::Ident,
        generics: &syn::Generics,
        fields: impl IntoIterator<Item = &'f syn::Field>,
    ) -> Self {
        let params: Vec<String> = generics
            .type_params()
            .map(|param| param.ident.to_string())
            .collect();
        let fields = fields.into_iter();
        Self {
            fields: fields
                .map(|field| without_params(Ty::full(&field.ty), &params))
                .collect(),
            ..Self::named(name)
        }
    }

    fn has_variant(&self, name: &str, namespace: Namespace) -> bool {
        let is_value = self.variants.get(bare(name));
        is_value.is_some_and(|is_value| *is_value || namespace == Namespace::Type)
    }
}

/// The type with its type parameters unknown: their names mean nothing outside the declaration.
fn without_params(mut ty: Ty, params: &[String]) -> Ty {
    if let Home::Written(path) = &ty.home
        && let [name] = path.as_slice()
        && params.contains(name)
    {
        return Ty::unknown();
    }
    let args = ty.args.into_iter();
    ty.args = args.map(|arg| without_params(arg, params)).collect();
    ty
}

impl Decl {
    /// Of two declarations of one name, the one with the higher rank is kept.
    fn rank(&self) -> u8 {
        match self {
            Self::Foreign => 3,
            Self::Static(_) => 2,
            // An item in it may require an effect.
            Self::Module(_) => 1,
            _ => 0,
        }
    }

    /// Adds another declaration of the same name, of which `#[cfg(..)]` removes one of the two.
    fn join(&mut self, other: Self) {
        match (self, other) {
            (Self::Module(one), Self::Module(two)) => {
                Rc::make_mut(one).merge(Rc::unwrap_or_clone(two));
            }
            (Self::Static(one), Self::Static(two)) => one.extend(two),
            (Self::Type(one), Self::Type(two)) => {
                let two = Rc::unwrap_or_clone(two);
                let one = Rc::make_mut(one);
                one.fields.extend(two.fields);
                one.variants.extend(two.variants);
            }
            (held, other) if other.rank() > held.rank() => *held = other,
            _ => {}
        }
    }
}

#[derive(Debug, Clone)]
struct Declared {
    decl: Decl,
    /// Whether it is not private to its `mod`: a `use ..::*` outside the `mod` imports it.
    is_public: bool,
}

/// The items and `use`s of one block, or of one `mod` in a body.
#[derive(Debug, Clone, Default)]
struct BlockScope {
    values: HashMap<String, Declared>,
    types: HashMap<String, Declared>,
    uses: Imports,
    /// Those of [`Self::uses`] that are not private to the `mod`.
    public_uses: Imports,
    /// `type Name = path;`, which resolves to that path, each with whether it is not private.
    aliases: HashMap<String, (Vec<String>, bool)>,
    is_module: bool,
}

impl BlockScope {
    fn of_block(block: &syn::Block) -> Self {
        let mut scope = Self::default();
        for stmt in &block.stmts {
            match stmt {
                Stmt::Item(item) => scope.add(item),
                Stmt::Macro(stmt) => scope.add_thread_locals(&stmt.mac),
                _ => {}
            }
        }
        scope
    }

    fn of_module(items: &[Item]) -> Self {
        let mut scope = Self {
            is_module: true,
            ..Self::default()
        };
        for item in items {
            scope.add(item);
        }
        scope
    }

    /// Whether it has no effect on any path.
    fn is_empty(&self) -> bool {
        !self.is_module
            && self.values.is_empty()
            && self.types.is_empty()
            && self.uses.names.is_empty()
            && self.uses.globs.is_empty()
            && self.aliases.is_empty()
    }

    /// Records what an item declares.
    fn add(&mut self, item: &Item) {
        let opaque = || Decl::Type(Rc::default());
        match item {
            Item::Fn(item) => {
                // The type parameters of the function mean nothing at a call of it.
                let is_generic = item.sig.generics.type_params().next().is_some();
                let ret = match &item.sig.output {
                    syn::ReturnType::Type(_, ty) if !is_generic => Some(Ty::full(ty)),
                    _ => None,
                };
                let function = Decl::Function(ret);
                declare(&mut self.values, &item.sig.ident, function, &item.vis);
            }
            Item::Static(item) => self.add_static(item),
            Item::Const(item) => {
                declare(&mut self.values, &item.ident, Decl::Const, &item.vis);
            }
            Item::Struct(item) => {
                let decl = Decl::Type(Rc::new(TypeDecl::of(
                    &item.ident,
                    &item.generics,
                    &item.fields,
                )));
                // `struct Name;` and `struct Name(..);` are values as well.
                if !matches!(item.fields, syn::Fields::Named(_)) {
                    declare(&mut self.values, &item.ident, decl.clone(), &item.vis);
                }
                declare(&mut self.types, &item.ident, decl, &item.vis);
            }
            Item::Enum(item) => {
                let fields = item.variants.iter().flat_map(|variant| &variant.fields);
                let mut decl = TypeDecl::of(&item.ident, &item.generics, fields);
                decl.variants = item.variants.iter().map(variant_of).collect();
                let decl = Decl::Type(Rc::new(decl));
                declare(&mut self.types, &item.ident, decl, &item.vis);
            }
            Item::Union(item) => {
                let decl = TypeDecl::of(&item.ident, &item.generics, &item.fields.named);
                let decl = Decl::Type(Rc::new(decl));
                declare(&mut self.types, &item.ident, decl, &item.vis);
            }
            Item::Trait(item) => {
                let decl = Decl::Type(Rc::new(TypeDecl::named(&item.ident)));
                declare(&mut self.types, &item.ident, decl, &item.vis);
            }
            Item::TraitAlias(item) => declare(&mut self.types, &item.ident, opaque(), &item.vis),
            Item::Type(item) => self.add_alias(item),
            Item::Mod(item) => {
                let inside = item.content.as_ref();
                let inside = inside.map_or_else(opaque, |(_, items)| {
                    Decl::Module(Rc::new(Self::of_module(items)))
                });
                declare(&mut self.types, &item.ident, inside, &item.vis);
            }
            Item::ForeignMod(block) => {
                for item in &block.items {
                    match &*foreign_item(item) {
                        syn::ForeignItem::Fn(item) => {
                            let name = &item.sig.ident;
                            declare(&mut self.values, name, Decl::Foreign, &item.vis);
                        }
                        syn::ForeignItem::Static(item) => {
                            let state = Decl::Static(vec![None]);
                            declare(&mut self.values, &item.ident, state, &item.vis);
                        }
                        syn::ForeignItem::Type(item) => {
                            declare(&mut self.types, &item.ident, opaque(), &item.vis);
                        }
                        _ => {}
                    }
                }
            }
            Item::Use(item) => {
                self.uses.add(&item.tree, &mut Vec::new());
                if is_public(&item.vis) {
                    self.public_uses.add(&item.tree, &mut Vec::new());
                }
            }
            Item::Macro(item) => self.add_thread_locals(&item.mac),
            _ => {}
        }
    }

    fn add_static(&mut self, item: &syn::ItemStatic) {
        let decl = Decl::Static(vec![static_type(item)]);
        declare(&mut self.values, &item.ident, decl, &item.vis);
    }

    fn add_thread_locals(&mut self, mac: &syn::Macro) {
        for item in thread_locals(mac) {
            self.add_static(&item);
        }
    }

    fn add_alias(&mut self, item: &syn::ItemType) {
        let target = match &*item.ty {
            syn::Type::Path(ty) if ty.qself.is_none() => Some(names_of(&ty.path)),
            _ => None,
        };
        // In `type Name<T> = T;`, the path names no item.
        let target = target.filter(|target| {
            let mut params = item.generics.type_params();
            !params.any(|param| target.first().is_some_and(|first| param.ident == *first))
        });
        match target {
            Some(path) => {
                let name = bare(&item.ident.to_string()).to_string();
                self.aliases.insert(name, (path, is_public(&item.vis)));
            }
            None => {
                let decl = Decl::Type(Rc::default());
                declare(&mut self.types, &item.ident, decl, &item.vis);
            }
        }
    }

    /// Adds what another declaration of the same `mod` declares.
    fn merge(&mut self, other: Self) {
        for (name, declared) in other.values {
            put(&mut self.values, name, declared);
        }
        for (name, declared) in other.types {
            put(&mut self.types, name, declared);
        }
        self.uses.names.extend(other.uses.names);
        self.uses.globs.extend(other.uses.globs);
        self.public_uses.names.extend(other.public_uses.names);
        self.public_uses.globs.extend(other.public_uses.globs);
        self.aliases.extend(other.aliases);
    }
}

fn variant_of(variant: &syn::Variant) -> (String, bool) {
    let name = bare(&variant.ident.to_string()).to_string();
    (name, !matches!(variant.fields, syn::Fields::Named(_)))
}

fn is_public(vis: &syn::Visibility) -> bool {
    match vis {
        syn::Visibility::Public(_) => true,
        syn::Visibility::Restricted(within) => !within.path.is_ident("self"),
        syn::Visibility::Inherited => false,
    }
}

fn declare(
    table: &mut HashMap<String, Declared>,
    name: &syn::Ident,
    decl: Decl,
    vis: &syn::Visibility,
) {
    let declared = Declared {
        decl,
        is_public: is_public(vis),
    };
    put(table, bare(&name.to_string()).to_string(), declared);
}

fn put(table: &mut HashMap<String, Declared>, name: String, declared: Declared) {
    match table.entry(name) {
        Entry::Vacant(entry) => {
            entry.insert(declared);
        }
        Entry::Occupied(mut entry) => {
            let held = entry.get_mut();
            held.is_public |= declared.is_public;
            held.decl.join(declared.decl);
        }
    }
}

#[derive(Clone)]
struct Frame {
    scope: Rc<BlockScope>,
    /// The number of variables bound around it.
    bound: usize,
}

/// A scope of a body, the last one, with the scopes that enclose it.
type Chain = Vec<Rc<BlockScope>>;

/// A path that a `use ..::*` in the body imports from outside the body.
#[derive(Debug, Clone)]
struct Import {
    /// The path of the glob, as seen from the module of the function.
    glob: Vec<String>,
    path: Vec<String>,
}

/// Where the resolution of a path inside the body ends.
#[derive(Debug, Clone)]
enum End {
    /// At an item declared in the last scope of the chain.
    Local(Decl, Chain),
    /// Not in the body: the path to resolve from the module of the function.
    Written(Vec<String>),
    Imported(Import),
    /// A `mod` declared in the body has nothing of the name.
    Nothing,
}

#[derive(Debug)]
struct Walked {
    end: End,
    /// What a `use ..::*` may import by the name from a crate that rsfx does not read.
    possible: Vec<Import>,
}

/// What one scope provides by a name.
#[derive(Debug, Clone, Default)]
struct Named {
    /// `None`: nothing that rsfx knows.
    end: Option<End>,
    /// Whether the scope provides it in the namespace for certain ([`Presence::Declared`]).
    is_declared: bool,
    /// [`Walked::possible`].
    possible: Vec<Import>,
}

/// One lookup: what each scope provides by each name so far, by the address of the scope, the name,
/// the namespace, and whether only what is not private counts. A name that is still being resolved
/// provides nothing to itself.
#[derive(Default)]
struct Lookup(HashMap<(usize, String, Namespace, bool), Named>);

/// A type as written in a scope, without its type arguments.
enum TypeHead {
    /// Declared in the last scope of the chain.
    Local(Decl, Chain),
    /// Resolved from the module.
    Outside(Ty),
}

/// The items and `use`s of a block, or of a `mod` in a body, for a caller that enters it with
/// [`Scopes::enter`] when it no longer has the syntax tree at hand.
#[derive(Debug, Clone)]
pub struct BlockItems(Rc<BlockScope>);

impl BlockItems {
    pub fn of_block(block: &syn::Block) -> Self {
        Self(Rc::new(BlockScope::of_block(block)))
    }

    pub fn of_module(items: &[Item]) -> Self {
        Self(Rc::new(BlockScope::of_module(items)))
    }
}

/// The scopes that enclose the current place in the body of a function of `module`, the innermost
/// last.
#[derive(Clone)]
pub struct Scopes<'a> {
    symbols: &'a Symbols,
    module: &'a str,
    frames: Vec<Frame>,
}

impl<'a> Scopes<'a> {
    pub fn new(symbols: &'a Symbols, module: &'a str) -> Self {
        Self {
            symbols,
            module,
            frames: Vec::new(),
        }
    }

    /// Enters a block, around which `bound` variables are bound.
    pub fn enter_block(&mut self, block: &syn::Block, bound: usize) {
        self.enter(&BlockItems::of_block(block), bound);
    }

    /// Enters a `mod` in a body, around which `bound` variables are bound: none of them is in scope
    /// in it.
    pub fn enter_module(&mut self, items: &[Item], bound: usize) {
        self.enter(&BlockItems::of_module(items), bound);
    }

    /// Enters the block or the `mod` that has these items, around which `bound` variables are
    /// bound.
    pub fn enter(&mut self, items: &BlockItems, bound: usize) {
        self.frames.push(Frame {
            scope: Rc::clone(&items.0),
            bound,
        });
    }

    /// What resolves the names here: the scopes that declare or import anything, by their address,
    /// each once, where it is the innermost. Equal lists resolve every path alike.
    pub fn marks(&self) -> Vec<usize> {
        self.marks_among(|_| true)
    }

    /// The same, as if there were only the scopes that `counts` accepts. It is given the number of
    /// scopes around each.
    pub fn marks_among(&self, counts: impl Fn(usize) -> bool) -> Vec<usize> {
        let mut marks = Vec::new();
        for (at, frame) in self.frames.iter().enumerate().rev() {
            let mark = Rc::as_ptr(&frame.scope).addr();
            if counts(at) && !frame.scope.is_empty() && !marks.contains(&mark) {
                marks.push(mark);
            }
        }
        marks
    }

    /// The scopes around the current place, the innermost last.
    pub fn items(&self) -> Vec<BlockItems> {
        let frames = self.frames.iter();
        frames
            .map(|frame| BlockItems(Rc::clone(&frame.scope)))
            .collect()
    }

    /// Leaves the innermost scope.
    pub fn leave(&mut self) {
        self.frames.pop();
    }

    /// The number of scopes around the current place.
    pub fn depth(&self) -> usize {
        self.frames.len()
    }

    /// For a caller that numbers the variables of a function in a body from zero: until
    /// [`Self::restore`], each of them is bound inside every scope there is now.
    pub fn detach(&mut self) -> Vec<usize> {
        let frames = self.frames.iter_mut();
        frames
            .map(|frame| std::mem::take(&mut frame.bound))
            .collect()
    }

    /// Undoes [`Self::detach`].
    pub fn restore(&mut self, bounds: Vec<usize>) {
        for (frame, bound) in self.frames.iter_mut().zip(bounds) {
            frame.bound = bound;
        }
    }

    /// What a path resolves to here. Variables are not considered: see [`Self::hides_variable`].
    pub fn resolve(&self, path: &[String], namespace: Namespace) -> Resolved {
        let walked = self.walk(&self.chain(), path, namespace, &mut Lookup::default());
        match walked.end {
            End::Local(decl, within) => Resolved::Local(self.local(decl, &within)),
            _ => Resolved::Outside(self.candidates(&walked)),
        }
    }

    /// Whether a path resolves to the same here as if there were only the scopes that `counts`
    /// accepts, as for [`Self::marks_among`].
    pub fn resolves_alike(
        &self,
        path: &[String],
        namespace: Namespace,
        counts: impl Fn(usize) -> bool,
    ) -> bool {
        let all = self.chain();
        let some = all.iter().enumerate().filter(|(at, _)| counts(*at));
        let some: Chain = some.map(|(_, scope)| Rc::clone(scope)).collect();
        if some.len() == all.len() {
            return true;
        }
        let end_in = |chain: &Chain| {
            self.walk(chain, path, namespace, &mut Lookup::default())
                .end
        };
        let is_same_scope = |one: &Chain, other: &Chain| match (one.last(), other.last()) {
            (Some(one), Some(other)) => Rc::ptr_eq(one, other),
            _ => false,
        };
        match (end_in(&all), end_in(&some)) {
            (End::Local(_, one), End::Local(_, other)) => is_same_scope(&one, &other),
            (End::Local(..), _) | (_, End::Local(..)) => false,
            (one, other) => {
                let places = |end: &End| -> Vec<(String, Vec<String>)> {
                    let found = self.expand(end).into_iter();
                    found.map(|one| (one.module, one.path)).collect()
                };
                places(&one) == places(&other)
            }
        }
    }

    /// The same as [`Self::resolve`] for a path in value position, with what a use of it requires.
    pub fn value(&self, path: &[String]) -> Value<'a> {
        self.value_of(path, self.resolve(path, Namespace::Value))
    }

    /// What a path in value position is that was resolved here.
    pub fn value_of(&self, path: &[String], resolved: Resolved) -> Value<'a> {
        let (found, local) = resolved.parts();
        let foreign = matches!(local, Some(LocalItem::Foreign))
            .then(|| Symbols::foreign_sig(self.module, &path.join("::")));
        Value {
            symbols: self.symbols,
            found,
            local,
            foreign,
        }
    }

    /// A type written here, with every name resolved to its declaration. A type declared in the
    /// body becomes [`Ty::local`]. `owner` is the type that `Self` refers to; without it, `Self`
    /// stays.
    pub fn resolve_type(&self, ty: Ty, owner: Option<&str>) -> Ty {
        self.type_within(&self.chain(), ty, owner)
    }

    /// Whether `name` as a value is not the variable number `var`: a block entered since it was
    /// bound shadows it, or a `mod` was entered.
    pub fn hides_variable(&self, name: &str, var: usize) -> bool {
        let from = self.frames.partition_point(|frame| frame.bound <= var);
        self.hides_since(name, from)
    }

    /// The same for a parameter of a function in a body, which is bound where there were `depth`
    /// scopes.
    pub fn hides_since(&self, name: &str, depth: usize) -> bool {
        if depth >= self.frames.len() {
            return false;
        }
        let chain = self.chain();
        let mut lookup = Lookup::default();
        (depth..chain.len()).any(|at| {
            let within = &chain[..=at];
            chain[at].is_module
                || self
                    .named(within, name, Namespace::Value, false, &mut lookup)
                    .is_declared
        })
    }

    fn chain(&self) -> Chain {
        let frames = self.frames.iter();
        frames.map(|frame| Rc::clone(&frame.scope)).collect()
    }

    // ---- paths ----

    /// The candidates outside the body.
    fn candidates(&self, walked: &Walked) -> Vec<Found> {
        let mut found = self.expand(&walked.end);
        for one in &walked.possible {
            let imported = self.symbols.expand_glob(&one.glob, &one.path, self.module);
            found.extend(imported);
        }
        found
    }

    fn expand(&self, end: &End) -> Vec<Found> {
        match end {
            End::Local(..) | End::Nothing => Vec::new(),
            End::Written(path) => self.symbols.expand(path, self.module),
            End::Imported(one) => self.symbols.expand_glob(&one.glob, &one.path, self.module),
        }
    }

    /// Resolves a path written in the last scope of `chain`.
    fn walk(
        &self,
        chain: &[Rc<BlockScope>],
        path: &[String],
        namespace: Namespace,
        lookup: &mut Lookup,
    ) -> Walked {
        let written = |path: &[String]| Walked {
            end: End::Written(path.to_vec()),
            possible: Vec::new(),
        };
        let Some((first, rest)) = path.split_first() else {
            return Walked {
                end: End::Nothing,
                possible: Vec::new(),
            };
        };
        match first.as_str() {
            "self" | "super" => return self.relative(chain, path, namespace, lookup),
            "crate" | "Self" => return written(path),
            _ => {}
        }
        let own = namespace_of_first(rest, namespace);
        let mut walked = written(std::slice::from_ref(first));
        for at in (0..chain.len()).rev() {
            let named = self.named(&chain[..=at], first, own, false, lookup);
            walked.possible.extend(named.possible);
            if let Some(end) = named.end {
                walked.end = end;
                break;
            }
            if chain[at].is_module {
                break;
            }
        }
        self.onward(walked, rest, namespace, lookup)
    }

    /// `self::` and `super::` refer to `mod`s: the blocks in a `mod` do not count.
    fn relative(
        &self,
        chain: &[Rc<BlockScope>],
        path: &[String],
        namespace: Namespace,
        lookup: &mut Lookup,
    ) -> Walked {
        let mods: Vec<usize> = (0..chain.len()).filter(|at| chain[*at].is_module).collect();
        // The number of `mod`s of the body that enclose the place the path refers to.
        let mut level = mods.len();
        let mut rest = path;
        while level > 0
            && let Some((first, behind)) = rest.split_first()
            && matches!(first.as_str(), "self" | "super")
        {
            level -= usize::from(first == "super");
            rest = behind;
        }
        let end = match level.checked_sub(1).and_then(|below| mods.get(below)) {
            Some(&at) => {
                let inside = Decl::Module(Rc::clone(&chain[at]));
                let end = End::Local(inside, chain[..at].to_vec());
                let possible = Vec::new();
                return self.onward(Walked { end, possible }, rest, namespace, lookup);
            }
            // From the module of the function on, `Symbols` resolves the path.
            None => {
                let mut written = rest.to_vec();
                if !matches!(written.first().map(String::as_str), Some("self" | "super")) {
                    written.insert(0, "self".to_string());
                }
                End::Written(written)
            }
        };
        Walked {
            end,
            possible: Vec::new(),
        }
    }

    /// Resolves the segments `rest` after what was reached.
    fn onward(
        &self,
        walked: Walked,
        rest: &[String],
        namespace: Namespace,
        lookup: &mut Lookup,
    ) -> Walked {
        let Some((name, behind)) = rest.split_first() else {
            return walked;
        };
        let Walked { end, mut possible } = walked;
        for one in &mut possible {
            one.path.extend_from_slice(rest);
        }
        let end = match end {
            End::Written(mut path) => {
                path.extend_from_slice(rest);
                End::Written(path)
            }
            End::Imported(mut one) => {
                one.path.extend_from_slice(rest);
                End::Imported(one)
            }
            End::Local(Decl::Module(inside), within) => {
                let own = namespace_of_first(behind, namespace);
                let named = self.named(&entered(&within, &inside), name, own, false, lookup);
                let next = Walked {
                    end: named.end.unwrap_or(End::Nothing),
                    possible: named.possible,
                };
                let mut next = self.onward(next, behind, namespace, lookup);
                next.possible.append(&mut possible);
                return next;
            }
            // Which item of a type it is does not matter: it is declared in the body.
            End::Local(_, within) => End::Local(Decl::Type(Rc::default()), within),
            End::Nothing => End::Nothing,
        };
        Walked { end, possible }
    }

    /// What the last scope of `chain` itself provides by a name. `public_only`: as seen by a
    /// `use ..::*` outside the `mod`.
    fn named(
        &self,
        chain: &[Rc<BlockScope>],
        name: &str,
        namespace: Namespace,
        public_only: bool,
        lookup: &mut Lookup,
    ) -> Named {
        let Some(scope) = chain.last() else {
            return Named::default();
        };
        let address = Rc::as_ptr(scope).addr();
        let key = (address, bare(name).to_string(), namespace, public_only);
        if let Some(known) = lookup.0.get(&key) {
            return known.clone();
        }
        lookup.0.insert(key.clone(), Named::default());
        let named = self.named_in(scope, chain, name, namespace, public_only, lookup);
        lookup.0.insert(key, named.clone());
        named
    }

    /// [`Self::named`], for a name that was not resolved in this lookup before.
    fn named_in(
        &self,
        scope: &BlockScope,
        chain: &[Rc<BlockScope>],
        name: &str,
        namespace: Namespace,
        public_only: bool,
        lookup: &mut Lookup,
    ) -> Named {
        let declared = |end: End| Named {
            end: Some(end),
            is_declared: true,
            possible: Vec::new(),
        };
        let table = match namespace {
            Namespace::Value => &scope.values,
            Namespace::Type => &scope.types,
        };
        let item = table.get(bare(name));
        if let Some(item) = item.filter(|item| item.is_public || !public_only) {
            return declared(End::Local(item.decl.clone(), chain.to_vec()));
        }
        let alias = scope.aliases.get(bare(name));
        let alias = alias.filter(|(_, is_public)| *is_public || !public_only);
        if let Some((target, _)) = alias.filter(|_| namespace == Namespace::Type) {
            let walked = self.walk(chain, target, namespace, lookup);
            return Named {
                possible: walked.possible,
                ..declared(walked.end)
            };
        }
        let uses = if public_only {
            &scope.public_uses
        } else {
            &scope.uses
        };
        if let Some((_, target)) = uses.named(name) {
            let walked = self.walk(chain, target, namespace, lookup);
            let presence = self.presence_of_target(chain, target, &walked, namespace, lookup);
            if presence != Presence::Absent {
                return Named {
                    end: Some(walked.end),
                    is_declared: presence == Presence::Declared,
                    possible: walked.possible,
                };
            }
        }
        let mut possible = Vec::new();
        for glob in &uses.globs {
            let named = self.through_glob(chain, glob, name, namespace, lookup);
            possible.extend(named.possible);
            if named.end.is_some() {
                return Named {
                    end: named.end,
                    is_declared: named.is_declared,
                    possible,
                };
            }
        }
        Named {
            possible,
            ..Named::default()
        }
    }

    /// Whether a `use` of `target`, which resolves to `walked`, provides its name in `namespace`.
    /// Since rustc accepts the `use`, the target exists in at least one namespace.
    fn presence_of_target(
        &self,
        chain: &[Rc<BlockScope>],
        target: &[String],
        walked: &Walked,
        namespace: Namespace,
        lookup: &mut Lookup,
    ) -> Presence {
        match self.presence(&walked.end, namespace) {
            Presence::Absent if !walked.possible.is_empty() => Presence::Named,
            Presence::Absent => {
                let other = namespace.other();
                let elsewhere = self.walk(chain, target, other, lookup);
                let is_elsewhere = self.presence(&elsewhere.end, other) != Presence::Absent;
                // The path of a crate is its name alone.
                let is_crate = target.len() == 1 && namespace == Namespace::Value;
                if is_elsewhere || is_crate {
                    Presence::Absent
                } else {
                    Presence::Named
                }
            }
            Presence::Possible => Presence::Named,
            known => known,
        }
    }

    fn presence(&self, end: &End, namespace: Namespace) -> Presence {
        match end {
            End::Local(..) => Presence::Declared,
            End::Nothing => Presence::Absent,
            End::Written(_) | End::Imported(_) => {
                let found = self.expand(end);
                self.symbols.presence(&found, namespace, self.module)
            }
        }
    }

    /// What `use glob::*;` in the last scope of `chain` imports by a name.
    fn through_glob(
        &self,
        chain: &[Rc<BlockScope>],
        glob: &[String],
        name: &str,
        namespace: Namespace,
        lookup: &mut Lookup,
    ) -> Named {
        // What may be imported on the way to the module of the glob does not have this name.
        let glob = match self.walk(chain, glob, Namespace::Type, lookup).end {
            End::Local(Decl::Module(inside), within) => {
                // Inside the module of the glob, its private items are visible as well.
                let is_inside = chain.iter().any(|one| Rc::ptr_eq(one, &inside));
                let chain = entered(&within, &inside);
                return self.named(&chain, name, namespace, !is_inside, lookup);
            }
            End::Local(Decl::Type(of), within) if of.has_variant(name, namespace) => {
                return Named {
                    end: Some(End::Local(Decl::Type(Rc::default()), within)),
                    is_declared: true,
                    possible: Vec::new(),
                };
            }
            End::Local(..) | End::Nothing => return Named::default(),
            End::Written(glob) => glob,
            End::Imported(one) => [one.glob, one.path].concat(),
        };
        let import = Import {
            glob,
            path: vec![name.to_string()],
        };
        let end = End::Imported(import.clone());
        match self.presence(&end, namespace) {
            Presence::Absent => Named::default(),
            Presence::Possible => Named {
                possible: vec![import],
                ..Named::default()
            },
            presence => Named {
                end: Some(end),
                is_declared: presence == Presence::Declared,
                possible: Vec::new(),
            },
        }
    }

    // ---- types ----

    /// The item, with the types in it resolved in the last scope of `within`, which declares it.
    fn local(&self, decl: Decl, within: &[Rc<BlockScope>]) -> LocalItem {
        match decl {
            Decl::Function(ret) => {
                LocalItem::Function(ret.map(|ret| self.type_within(within, ret, None)))
            }
            Decl::Foreign => LocalItem::Foreign,
            Decl::Static(types) => LocalItem::Static {
                is_state: types.iter().any(|ty| {
                    ty.as_ref()
                        .is_none_or(|ty| self.is_state(within, ty, &mut BTreeSet::new()))
                }),
            },
            Decl::Const => LocalItem::Const,
            Decl::Module(_) => LocalItem::Module,
            Decl::Type(_) => LocalItem::Type,
        }
    }

    /// Whether a `static` of this type, written in the last scope of `chain`, is mutable state.
    /// `seen` holds the types of the body that contain it.
    fn is_state(&self, chain: &[Rc<BlockScope>], ty: &Ty, seen: &mut BTreeSet<usize>) -> bool {
        if ty.args.iter().any(|arg| self.is_state(chain, arg, seen)) {
            return true;
        }
        let head = Ty {
            args: Vec::new(),
            ..ty.clone()
        };
        match self.type_head(chain, head, None) {
            TypeHead::Local(Decl::Type(decl), within) => {
                seen.insert(Rc::as_ptr(&decl).addr())
                    && decl
                        .fields
                        .iter()
                        .any(|field| self.is_state(&within, field, seen))
            }
            TypeHead::Local(..) => false,
            TypeHead::Outside(ty) => self.symbols.holds_state(&ty),
        }
    }

    /// [`Self::resolve_type`], for a type written in the last scope of `chain`.
    fn type_within(&self, chain: &[Rc<BlockScope>], mut ty: Ty, owner: Option<&str>) -> Ty {
        let args: Vec<Ty> = std::mem::take(&mut ty.args)
            .into_iter()
            .map(|arg| self.type_within(chain, arg, owner))
            .collect();
        let by_ref = ty.by_ref;
        let mut resolved = match self.type_head(chain, ty, owner) {
            TypeHead::Local(decl, _) => {
                let home = match decl {
                    Decl::Type(decl) => decl.home.clone(),
                    _ => Home::Unknown,
                };
                let local = Ty::local().at(home);
                return if by_ref { local.referenced() } else { local };
            }
            TypeHead::Outside(ty) => ty,
        };
        // An alias may have type arguments of its own (`type Bytes = Vec<u8>;`).
        if resolved.args.is_empty() || resolved.args.len() == args.len() {
            resolved.args = args;
        }
        resolved
    }

    fn type_head(&self, chain: &[Rc<BlockScope>], mut ty: Ty, owner: Option<&str>) -> TypeHead {
        let (path, is_bound) = match &ty.home {
            Home::Written(path) if ty.is_known() => (path.clone(), false),
            Home::Bound(path) if ty.is_known() => (path.clone(), true),
            _ => return TypeHead::Outside(self.symbols.resolve_type(ty, self.module)),
        };
        if path.as_slice() == ["Self"] {
            let ty = match owner {
                Some(owner) => ty.replace_self(owner),
                None => ty,
            };
            return TypeHead::Outside(self.symbols.resolve_type(ty, self.module));
        }
        let walked = self.walk(chain, &path, Namespace::Type, &mut Lookup::default());
        let found = self.candidates(&walked);
        let (name, module) = match walked.end {
            End::Local(decl, within) => return TypeHead::Local(decl, within),
            End::Written(written) if written == path => (None, self.module),
            // The body has another name for it, or another item of its name.
            _ => {
                let Some(first) = found.first() else {
                    return TypeHead::Outside(Ty::unknown());
                };
                (first.path.last().cloned(), first.module.as_str())
            }
        };
        let is_outside = name.is_some() && found.first().is_some_and(|one| one.path.len() > 1);
        ty.home = match self.symbols.home_among(found.clone()) {
            // A trait of another crate does not tell which crate the type of the value is from.
            Home::Outside if is_bound => Home::Unknown,
            home => home,
        };
        if let Some(name) = name {
            ty.name = name;
        }
        // The name of a type of another crate means nothing in a module of the program.
        TypeHead::Outside(if is_outside {
            ty
        } else {
            self.symbols.resolve_type(ty, module)
        })
    }
}

/// The namespace of a segment that `rest` follows, in a path to resolve in `namespace`.
fn namespace_of_first(rest: &[String], namespace: Namespace) -> Namespace {
    if rest.is_empty() {
        namespace
    } else {
        Namespace::Type
    }
}

/// `chain` with the scope of a `mod` in its last scope.
fn entered(chain: &[Rc<BlockScope>], inside: &Rc<BlockScope>) -> Chain {
    let mut chain = chain.to_vec();
    chain.push(Rc::clone(inside));
    chain
}

#[cfg(test)]
mod tests {
    use super::{LocalItem, Namespace, Resolved, Scopes};
    use crate::domain::symbols::{Symbols, Ty};

    /// What the value `path` is inside these blocks, the innermost last.
    fn resolved(blocks: &[&str], path: &str) -> Resolved {
        let symbols = Symbols::default();
        let mut scopes = Scopes::new(&symbols, "");
        for block in blocks {
            scopes.enter_block(&syn::parse_str(block).unwrap(), 0);
        }
        let path: Vec<String> = path.split("::").map(str::to_string).collect();
        scopes.resolve(&path, Namespace::Value)
    }

    fn local(blocks: &[&str], path: &str) -> Option<LocalItem> {
        resolved(blocks, path).parts().1
    }

    fn outside(blocks: &[&str], path: &str) -> Vec<String> {
        let found = resolved(blocks, path).parts().0;
        found.iter().map(|one| one.path.join("::")).collect()
    }

    /// Whether a block with these statements shadows a variable `name` bound outside it.
    fn hides(block: &str, name: &str) -> bool {
        let symbols = Symbols::default();
        let mut scopes = Scopes::new(&symbols, "");
        scopes.enter_block(&syn::parse_str(block).unwrap(), 1);
        scopes.hides_variable(name, 0)
    }

    #[test]
    fn an_item_is_of_the_whole_block_and_of_its_namespace() {
        let block = r#"{ abs(); unsafe extern "C" { fn abs(); } mod abs {} }"#;
        assert!(matches!(local(&[block], "abs"), Some(LocalItem::Foreign)));
        assert!(local(&["{ mod abs {} }"], "abs").is_none());
    }

    #[test]
    fn an_inner_use_hides_an_outer_item() {
        let blocks = ["{ fn abs() {} }", "{ use m::abs; }"];
        assert_eq!(outside(&blocks, "abs"), ["m::abs"]);
    }

    #[test]
    fn a_use_shadows_only_in_the_namespaces_of_its_target() {
        let blocks = ["{ fn env() {} }", "{ use std::env; }"];
        assert!(matches!(
            local(&blocks, "env"),
            Some(LocalItem::Function(_))
        ));
        assert!(!hides("{ use std::env; }", "env"));
        assert!(!hides("{ mod c { pub mod env {} } use c::env; }", "env"));
        assert!(hides("{ use std::fs::read; }", "read"));
        assert!(hides("{ mod c { pub fn env() {} } use c::env; }", "env"));
        // Which it is of the two is not known: see `Presence`.
        assert!(!hides("{ use other::env; }", "env"));
    }

    #[test]
    fn a_use_reaches_a_mod_of_the_same_block() {
        let block = "{ mod c { pub fn abs() {} fn own() {} } use c::abs; }";
        assert!(matches!(
            local(&[block], "abs"),
            Some(LocalItem::Function(_))
        ));
        let globbed = "{ mod c { pub fn abs() {} fn own() {} } use c::*; }";
        assert!(matches!(
            local(&[globbed], "abs"),
            Some(LocalItem::Function(_))
        ));
        assert!(local(&[globbed], "own").is_none());
    }

    #[test]
    fn uses_that_name_one_another_end() {
        let block = "{ use b::x as a; use a::y as b; }";
        assert!(local(&[block], "a").is_none());
    }

    #[test]
    fn globs_that_import_one_another_end_soon() {
        // Every `mod` imports all the others: the number of ways through them is factorial.
        let names: Vec<String> = (0..24).map(|at| format!("m{at}")).collect();
        let globs: String = names
            .iter()
            .map(|name| format!("pub use super::{name}::*; "))
            .collect();
        let mods: String = names
            .iter()
            .map(|name| format!("pub mod {name} {{ {globs} }} "))
            .collect();
        let last = "pub mod last { pub fn abs() {} }";
        let block = format!("{{ mod o {{ {mods} {last} }} use o::m0::*; }}");
        assert!(local(&[&block], "abs").is_none());
        let block = format!("{{ mod o {{ {mods} {last} }} use o::m0::*; use o::last::*; }}");
        assert!(local(&[&block], "abs").is_some());
    }

    #[test]
    fn the_return_type_is_resolved_where_the_function_is_declared() {
        let ret = |blocks: &[&str], path: &str| match local(blocks, path) {
            Some(LocalItem::Function(ret)) => ret,
            _ => None,
        };
        let own = "{ mod c { pub struct File; pub fn open() -> File { File } } }";
        assert_eq!(ret(&[own], "c::open"), Some(Ty::local()));
        let renamed = "{ mod c { use std::fs::File as F; pub fn open() -> F { todo!() } } }";
        assert_eq!(ret(&[renamed], "c::open"), Some(Ty::named("File")));
        let shadowed = ["{ fn open() -> File { todo!() } }", "{ struct File; }"];
        assert_eq!(ret(&shadowed, "open"), Some(Ty::named("File")));
    }

    #[test]
    fn of_two_items_of_one_name_the_one_that_requires_an_effect_is_kept() {
        let block = r#"{
            #[cfg(a)] fn abs() {}
            #[cfg(b)] unsafe extern "C" { fn abs(); }
        }"#;
        assert!(matches!(local(&[block], "abs"), Some(LocalItem::Foreign)));
    }

    #[test]
    fn a_mod_sees_none_of_the_blocks_around_it() {
        let symbols = Symbols::default();
        let mut scopes = Scopes::new(&symbols, "");
        scopes.enter_block(&syn::parse_str("{ fn abs() {} }").unwrap(), 0);
        scopes.enter_module(&[], 1);
        let abs = ["abs".to_string()];
        assert!(scopes.resolve(&abs, Namespace::Value).parts().1.is_none());
        assert!(scopes.hides_variable("abs", 0));
    }
}
