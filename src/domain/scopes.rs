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
//!              3. a name that an item of a macro call may have, if the call cannot be expanded
//!                                                 --> Resolved::Outside, with no candidate
//!              4. a `use ..::*` that imports it   --> resolve it in the module of the glob
//!          no scope of the body has the name      --> Resolved::Outside
//! ```
//!
//! The items and `use`s that a macro call among the statements or the items generates are of the
//! scope as well, like written ones ([`generated_at`]): every scope is made in the
//! [text](CodeText) that its code is in, which determines what the call generates.
//!
//! Values (`fn`, `static`, `const`, the constructor of a unit or tuple struct) and types (types,
//! traits, `mod`s) are two [namespaces](Namespace), and an item, a `use` or a glob shadows a name
//! only in the namespaces in which it provides it: after `use std::env;`, a variable `env` is still
//! the variable. [`Presence`] is that decision, also for a crate that rsfx does not read.
//!
//! [`Scopes::shape`] tells which struct or variant a path names, declared in the body or in a
//! module, and [`Scopes::constructed`] the type of the value that an expression makes with it:
//!
//! ```text
//! path --> Self, Self::V    the type of the enclosing `impl`
//!          in the body      its declaration there
//!          outside of it    Symbols::shape_among(the candidates)
//!      --> Shape --> Scopes::declaration --> its form: `L { .. }`, `L(..)` or `L` makes a value
//! ```
//!
//! Of two items of one name in one namespace, of which `#[cfg(..)]` removes one, the one that
//! requires an effect is kept. Each name of each scope is resolved once per lookup, so every lookup
//! terminates, in a time that does not multiply with the number of nested globs.

use std::collections::hash_map::Entry;
use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

use syn::{Item, Stmt};

use crate::domain::generated_items::{
    CallPosition, CodeText, GeneratedItem, GeneratedItems, bang_of, generated_at,
};
use crate::domain::macros::MacroId;
use crate::domain::symbols::{
    Callee, Declaration, Fields, FnSig, Form, Found, Home, Imports, Shape, Symbols, Ty,
    foreign_item, is_console_macro, is_from_std, names_of, static_type, thread_locals, type_params,
};
use crate::domain::word::{Word, joined};

/// The text in which a type of a body is declared: positions in two texts are not comparable.
#[derive(Debug, Clone, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TextId {
    /// The body or the contract that is read.
    #[default]
    Written,
    /// The text of a call whose code is not in the text with the call, `around`. Its `!` is at
    /// `call` there.
    Own { around: Rc<TextId>, call: usize },
    /// The piece of this number in the expansion of the call in the body whose `!` is at `call`.
    Piece { call: usize, number: usize },
    /// All the rules of a macro.
    Rules(MacroId),
}

/// How an expression uses a path to make a value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Construction {
    /// `L { .. }`
    Literal,
    /// `L(..)`
    Call,
    /// `L`
    Value,
}

impl Construction {
    /// The namespace of the path.
    fn namespace(self) -> Namespace {
        match self {
            Self::Literal => Namespace::Type,
            Self::Call | Self::Value => Namespace::Value,
        }
    }

    /// Whether it makes a value of a struct or a variant of this form. `L` alone is a function if
    /// it has fields.
    fn fits(self, form: Form) -> bool {
        match self {
            Self::Literal => true,
            Self::Call => form == Form::Tuple,
            Self::Value => form == Form::Unit,
        }
    }
}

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
    pub fn callee(&self, owner: Option<&Ty>) -> Callee<'_> {
        match &self.foreign {
            Some(sig) => Callee::Known(Box::new(std::borrow::Cow::Borrowed(sig))),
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
    /// Also any item of a type, as `Type::name`: then without a home.
    Type(Rc<TypeDecl>),
    /// Only what a path leads to: a scope declares the enum.
    Variant {
        of: Rc<TypeDecl>,
        name: Word,
    },
}

/// A type or a trait that a scope declares.
#[derive(Debug, Clone, Default)]
struct TypeDecl {
    /// [`Home::Body`] (`Unknown`: it is an alias of a type that has no path).
    home: Home,
    /// The types of its fields, of those of all variants for an `enum`.
    fields: Vec<Ty>,
    declaration: Declaration,
}

impl TypeDecl {
    /// A type or a trait of this name in `text`, without what is in it.
    fn named(name: &syn::Ident, text: &CodeText) -> Self {
        Self {
            home: Home::Body {
                text: text.id(),
                name: Word::of(name),
                at: name.span().byte_range().start,
            },
            ..Self::default()
        }
    }

    fn of<'f>(
        name: &syn::Ident,
        text: &CodeText,
        generics: &syn::Generics,
        fields: impl IntoIterator<Item = &'f syn::Field>,
        declaration: Declaration,
    ) -> Self {
        let params = type_params(generics);
        let fields = fields.into_iter();
        Self {
            fields: fields
                .map(|field| Ty::full(&field.ty).mark_params(&params))
                .collect(),
            declaration,
            ..Self::named(name, text)
        }
    }

    /// The variant that `name` refers to in this namespace: one with named fields is no value.
    fn variant(self: &Rc<Self>, name: &Word, namespace: Namespace) -> Option<Decl> {
        let (name, fields) = self.declaration.variant(name)?;
        let is_there = fields.form != Form::Named || namespace == Namespace::Type;
        is_there.then(|| Decl::Variant {
            of: Rc::clone(self),
            name: name.clone(),
        })
    }
}

/// `type Name<T> = path::Target<Args>;`, which resolves to that path.
#[derive(Debug, Clone)]
struct Alias {
    target: Vec<Word>,
    /// The type arguments of the target, as written, with each type parameter of the alias as
    /// [`Ty::param`].
    args: Vec<Ty>,
    /// The names of these parameters.
    params: Vec<Word>,
    /// Whether it is not private.
    is_public: bool,
}

/// The type arguments that a type has through an alias, by those that the alias is given.
#[derive(Debug, Clone)]
struct AliasArgs {
    args: Vec<Ty>,
    params: Vec<Word>,
}

/// The maximum number of parts of the type arguments that an alias gives. Beyond it, they are not
/// known: each of a list of aliases may double those of the one before.
const MAX_ALIAS_PARTS: usize = 256;

impl AliasArgs {
    /// The type arguments of the target, where the alias has these. One that depends on an
    /// argument that is not known is not known.
    fn given(&self, args: &[Ty]) -> Vec<Ty> {
        let own = self.args.iter().cloned();
        own.map(|own| own.with_args(&self.params, args, true))
            .collect()
    }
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
                one.declaration.join(two.declaration);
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
    values: HashMap<Word, Declared>,
    types: HashMap<Word, Declared>,
    uses: Imports,
    /// Those of [`Self::uses`] that are not private to the `mod`.
    public_uses: Imports,
    aliases: HashMap<Word, Alias>,
    /// The names of what macro calls generate here, each with the calls in the body that lead to
    /// it, by the position of their `!`.
    generated: HashMap<Word, BTreeSet<usize>>,
    /// The names that the items of macro calls that cannot be expanded may have.
    unexpanded: BTreeSet<Word>,
    is_module: bool,
}

impl BlockScope {
    fn of_block(block: &syn::Block, text: &CodeText) -> Self {
        let mut scope = Self::default();
        for stmt in &block.stmts {
            match stmt {
                Stmt::Item(item) => scope.add(item, text),
                Stmt::Macro(stmt) => {
                    scope.add_thread_locals(&stmt.mac);
                    scope.add_generated(&stmt.mac, CallPosition::Statement, text);
                }
                _ => {}
            }
        }
        scope
    }

    fn of_module(items: &[Item], text: &CodeText) -> Self {
        let mut scope = Self {
            is_module: true,
            ..Self::default()
        };
        for item in items {
            scope.add(item, text);
        }
        scope
    }

    /// Adds the types that it declares, with those of the `mod`s in it.
    fn add_types_to(&self, all: &mut Vec<Rc<TypeDecl>>) {
        for declared in self.types.values() {
            match &declared.decl {
                Decl::Type(decl) if matches!(decl.home, Home::Body { .. }) => {
                    all.push(Rc::clone(decl));
                }
                Decl::Module(inside) => inside.add_types_to(all),
                _ => {}
            }
        }
    }

    /// Whether it has no effect on any path.
    fn is_empty(&self) -> bool {
        !self.is_module
            && self.values.is_empty()
            && self.types.is_empty()
            && self.uses.names.is_empty()
            && self.uses.globs.is_empty()
            && self.aliases.is_empty()
            && self.unexpanded.is_empty()
    }

    /// Whether it declares or imports something by this name, in any namespace.
    fn has(&self, name: &Word) -> bool {
        self.values.contains_key(name)
            || self.types.contains_key(name)
            || self.aliases.contains_key(name)
            || self.uses.named(name).is_some()
    }

    /// Adds what a macro call in `text` generates in this scope.
    fn add_generated(&mut self, call: &syn::Macro, position: CallPosition, text: &CodeText) {
        let GeneratedItems { items, unexpanded } = generated_at(call, position, text);
        let names = unexpanded.into_iter().flat_map(|call| call.names);
        self.unexpanded.extend(names);
        let mut generated = Self::default();
        for (item, text) in &items {
            match item {
                GeneratedItem::Item(item) => generated.add(item, text),
                GeneratedItem::Extern(item) => generated.add_foreign(item, text),
                // The members of a type are no names of a scope.
                GeneratedItem::Impl(_) | GeneratedItem::Trait(_) => {}
            }
        }
        if let Some(call) = text.call_in_body(bang_of(call)) {
            let names = generated.values.keys().chain(generated.types.keys());
            let names = names.chain(generated.aliases.keys());
            let imported = generated.uses.names.keys();
            let names = names.chain(imported);
            for name in names {
                let calls = self.generated.entry(name.clone()).or_default();
                calls.insert(call);
            }
        }
        self.merge(generated);
    }

    /// Records what an item in `text` declares.
    fn add(&mut self, item: &Item, text: &CodeText) {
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
                    text,
                    &item.generics,
                    &item.fields,
                    Declaration::Struct(Fields::of(&item.fields)),
                )));
                // `struct Name;` and `struct Name(..);` are values as well.
                if !matches!(item.fields, syn::Fields::Named(_)) {
                    declare(&mut self.values, &item.ident, decl.clone(), &item.vis);
                }
                declare(&mut self.types, &item.ident, decl, &item.vis);
            }
            Item::Enum(item) => {
                let fields = item.variants.iter().flat_map(|variant| &variant.fields);
                let decl = Decl::Type(Rc::new(TypeDecl::of(
                    &item.ident,
                    text,
                    &item.generics,
                    fields,
                    Declaration::of_enum(item),
                )));
                declare(&mut self.types, &item.ident, decl, &item.vis);
            }
            Item::Union(item) => {
                let decl = Decl::Type(Rc::new(TypeDecl::of(
                    &item.ident,
                    text,
                    &item.generics,
                    &item.fields.named,
                    Declaration::Other,
                )));
                declare(&mut self.types, &item.ident, decl, &item.vis);
            }
            Item::Trait(item) => {
                let decl = Decl::Type(Rc::new(TypeDecl::named(&item.ident, text)));
                declare(&mut self.types, &item.ident, decl, &item.vis);
            }
            Item::TraitAlias(item) => declare(&mut self.types, &item.ident, opaque(), &item.vis),
            Item::Type(item) => self.add_alias(item),
            Item::Mod(item) => {
                let inside = item.content.as_ref();
                let inside = inside.map_or_else(opaque, |(_, items)| {
                    Decl::Module(Rc::new(Self::of_module(items, text)))
                });
                declare(&mut self.types, &item.ident, inside, &item.vis);
            }
            Item::ForeignMod(block) => {
                for item in &block.items {
                    self.add_foreign(item, text);
                }
            }
            Item::Use(item) => {
                self.uses.add(&item.tree, &mut Vec::new());
                if is_public(&item.vis) {
                    self.public_uses.add(&item.tree, &mut Vec::new());
                }
            }
            Item::Macro(item) => {
                self.add_thread_locals(&item.mac);
                self.add_generated(&item.mac, CallPosition::Module, text);
            }
            _ => {}
        }
    }

    /// Records what an item of an `extern` block in `text` declares.
    fn add_foreign(&mut self, item: &syn::ForeignItem, text: &CodeText) {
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
                let opaque = Decl::Type(Rc::default());
                declare(&mut self.types, &item.ident, opaque, &item.vis);
            }
            syn::ForeignItem::Macro(item) => {
                self.add_generated(&item.mac, CallPosition::Extern, text);
            }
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
            !params.any(|param| {
                target
                    .first()
                    .is_some_and(|first| Word::of(&param.ident) == *first)
            })
        });
        match target {
            Some(target) => {
                let name = Word::of(&item.ident);
                let params = type_params(&item.generics);
                // The name of a `const` parameter reads as a type, but is no type argument.
                let consts = item.generics.const_params();
                let consts: Vec<Word> = consts.map(|param| Word::of(&param.ident)).collect();
                let mut args = Ty::full(&item.ty).args;
                args.retain(|arg| {
                    !matches!(&arg.home, Home::Written(path) if path.len() == 1 && consts.contains(&path[0]))
                });
                let args = args.into_iter().map(|arg| arg.mark_params(&params));
                let alias = Alias {
                    target,
                    args: args.collect(),
                    params: params
                        .iter()
                        .map(|param| Ty::param(param.key()).name)
                        .collect(),
                    is_public: is_public(&item.vis),
                };
                self.aliases.insert(name, alias);
            }
            None => {
                let decl = Decl::Type(Rc::default());
                declare(&mut self.types, &item.ident, decl, &item.vis);
            }
        }
    }

    /// Adds what another declaration of the same `mod`, or a macro call in this scope, declares.
    fn merge(&mut self, other: Self) {
        for (name, declared) in other.values {
            put(&mut self.values, name, declared);
        }
        for (name, declared) in other.types {
            put(&mut self.types, name, declared);
        }
        self.uses.names.extend(other.uses.names);
        self.uses.unnamed.extend(other.uses.unnamed);
        self.uses.globs.extend(other.uses.globs);
        self.public_uses.names.extend(other.public_uses.names);
        self.public_uses.unnamed.extend(other.public_uses.unnamed);
        self.public_uses.globs.extend(other.public_uses.globs);
        self.aliases.extend(other.aliases);
        for (name, calls) in other.generated {
            self.generated.entry(name).or_default().extend(calls);
        }
        self.unexpanded.extend(other.unexpanded);
    }
}

fn is_public(vis: &syn::Visibility) -> bool {
    match vis {
        syn::Visibility::Public(_) => true,
        syn::Visibility::Restricted(within) => !within.path.is_ident("self"),
        syn::Visibility::Inherited => false,
    }
}

fn declare(
    table: &mut HashMap<Word, Declared>,
    name: &syn::Ident,
    decl: Decl,
    vis: &syn::Visibility,
) {
    let declared = Declared {
        decl,
        is_public: is_public(vis),
    };
    put(table, Word::of(name), declared);
}

fn put(table: &mut HashMap<Word, Declared>, name: Word, declared: Declared) {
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
    glob: Vec<Word>,
    path: Vec<Word>,
}

/// Where the resolution of a path inside the body ends.
#[derive(Debug, Clone)]
enum End {
    /// At an item declared in the last scope of the chain.
    Local(Decl, Chain),
    /// Not in the body: the path to resolve from the module of the function.
    Written(Vec<Word>),
    Imported(Import),
    /// A `mod` declared in the body has nothing of the name, or it may be that of an item that a
    /// macro call generates which cannot be expanded.
    Nothing,
}

#[derive(Debug)]
struct Walked {
    end: End,
    /// What a `use ..::*` may import by the name from a crate that rsfx does not read.
    possible: Vec<Import>,
    /// If the path is an alias of the body, or a `use` of one: the type arguments that it gives.
    args: Option<AliasArgs>,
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
    /// [`Walked::args`].
    args: Option<AliasArgs>,
}

/// One lookup: what each scope provides by each name so far, by the address of the scope, the name,
/// the namespace, and whether only what is not private counts. A name that is still being resolved
/// provides nothing to itself.
#[derive(Default)]
struct Lookup(HashMap<(usize, Word, Namespace, bool), Named>);

/// A type as written in a scope, without its type arguments.
enum TypeHead {
    /// Declared in the last scope of the chain.
    Local(Decl, Chain),
    /// Resolved from the module.
    Outside(Ty),
    /// To resolve in this module of the program, once its type arguments are in it.
    Module(Ty, String),
}

/// The items and `use`s of a block, or of a `mod` in a body, for a caller that enters it with
/// [`Scopes::enter`] when it no longer has the syntax tree at hand.
#[derive(Debug, Clone)]
pub struct BlockItems(Rc<BlockScope>);

impl BlockItems {
    /// Whether they have no effect on any path.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

/// The types and the traits that the `use`s of the blocks around a place bring into scope, whatever
/// name each gets ([`Scopes::imported`]).
#[derive(Default)]
pub struct ImportedInBody {
    pub types: Vec<Ty>,
    /// Each `use ..::*` that leads out of the body, as seen from the module of the function.
    pub globs: Vec<Vec<Word>>,
    /// Whether a macro call that cannot be expanded may bring others.
    pub from_unknown: bool,
    /// Whether the place is in a `mod` of the body: nothing of the module of the function is in
    /// scope there.
    pub is_in_mod: bool,
}

/// The scopes around a place, for code that is read later as if it were there
/// ([`Scopes::within`]).
#[derive(Clone, Default)]
pub struct ScopesAround {
    frames: Vec<Frame>,
    /// [`Scopes::declared`]
    declared: Rc<HashMap<Home, Rc<TypeDecl>>>,
}

impl ScopesAround {
    /// What resolves the names there: the scopes that declare or import anything, by their address,
    /// each once, where it is the innermost. Equal lists resolve every path alike, as long as these
    /// scopes are kept.
    pub fn marks(&self) -> Vec<usize> {
        marks_among(&self.frames, |_| true)
    }
}

/// [`Scopes::marks_among`]
fn marks_among(frames: &[Frame], counts: impl Fn(usize) -> bool) -> Vec<usize> {
    let mut marks = Vec::new();
    for (at, frame) in frames.iter().enumerate().rev() {
        let mark = Rc::as_ptr(&frame.scope).addr();
        if counts(at) && !frame.scope.is_empty() && !marks.contains(&mark) {
            marks.push(mark);
        }
    }
    marks
}

/// The scopes that enclose the current place in the body of a function of `module`, the innermost
/// last.
#[derive(Clone)]
pub struct Scopes<'a> {
    symbols: &'a Symbols,
    module: &'a str,
    /// The text of the blocks and the `mod`s that are entered.
    text: CodeText,
    frames: Vec<Frame>,
    /// The types of the scopes entered so far, by their [`Home::Body`]: a value may leave the block
    /// that declares its type.
    declared: Rc<HashMap<Home, Rc<TypeDecl>>>,
}

impl<'a> Scopes<'a> {
    /// Those of code in `text`, outside of every block.
    pub fn new(symbols: &'a Symbols, module: &'a str, text: CodeText) -> Self {
        Self {
            symbols,
            module,
            text,
            frames: Vec::new(),
            declared: Rc::default(),
        }
    }

    /// Those of code in `text` that stands where the scopes `around` are.
    pub fn within(
        symbols: &'a Symbols,
        module: &'a str,
        text: CodeText,
        around: &ScopesAround,
    ) -> Self {
        Self {
            symbols,
            module,
            text,
            frames: around.frames.clone(),
            declared: Rc::clone(&around.declared),
        }
    }

    /// The scopes around the current place.
    pub fn around(&self) -> ScopesAround {
        ScopesAround {
            frames: self.frames.clone(),
            declared: Rc::clone(&self.declared),
        }
    }

    /// The text of the code that is read.
    pub fn text(&self) -> &CodeText {
        &self.text
    }

    /// From here on, the code that is read is in this text. Returns the one before.
    pub fn in_text(&mut self, text: CodeText) -> CodeText {
        std::mem::replace(&mut self.text, text)
    }

    /// The items and `use`s of a block in the current text.
    pub fn items_of_block(&self, block: &syn::Block) -> BlockItems {
        BlockItems(Rc::new(BlockScope::of_block(block, &self.text)))
    }

    /// Those of a `mod` in the current text.
    pub fn items_of_module(&self, items: &[Item]) -> BlockItems {
        BlockItems(Rc::new(BlockScope::of_module(items, &self.text)))
    }

    /// Enters a block, around which `bound` variables are bound.
    pub fn enter_block(&mut self, block: &syn::Block, bound: usize) {
        self.enter(&self.items_of_block(block), bound);
    }

    /// Enters a `mod` in a body, around which `bound` variables are bound: none of them is in scope
    /// in it.
    pub fn enter_module(&mut self, items: &[Item], bound: usize) {
        self.enter(&self.items_of_module(items), bound);
    }

    /// Whether `path` is the name of an item or of a `use` that the call in the body whose `!` is
    /// at `call` generates in a scope around it. In the arguments of that call, the name is that of
    /// the item to declare, and what the item is used for shows only in the generated code.
    pub fn is_generated_by(&self, path: &[Word], call: usize) -> bool {
        let [name] = path else {
            return false;
        };
        for frame in self.frames.iter().rev() {
            if frame.scope.has(name) {
                let calls = frame.scope.generated.get(name);
                return calls.is_some_and(|calls| calls.contains(&call));
            }
            if frame.scope.is_module {
                return false;
            }
        }
        false
    }

    /// Enters the block or the `mod` that has these items, around which `bound` variables are
    /// bound.
    pub fn enter(&mut self, items: &BlockItems, bound: usize) {
        let mut types = Vec::new();
        items.0.add_types_to(&mut types);
        types.retain(|one| {
            let held = self.declared.get(&one.home);
            !held.is_some_and(|held| Rc::ptr_eq(held, one))
        });
        if !types.is_empty() {
            let types = types.into_iter().map(|one| (one.home.clone(), one));
            Rc::make_mut(&mut self.declared).extend(types);
        }
        self.frames.push(Frame {
            scope: Rc::clone(&items.0),
            bound,
        });
    }

    /// [`ScopesAround::marks`], as if there were only the scopes that `counts` accepts. It is given the
    /// number of scopes around each.
    pub fn marks_among(&self, counts: impl Fn(usize) -> bool) -> Vec<usize> {
        marks_among(&self.frames, counts)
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
    pub fn resolve(&self, path: &[Word], namespace: Namespace) -> Resolved {
        let walked = self.walk(&self.chain(), path, namespace, &mut Lookup::default());
        match walked.end {
            End::Local(decl, within) => Resolved::Local(self.local(decl, &within)),
            _ => Resolved::Outside(self.candidates(&walked)),
        }
    }

    /// Whether a call of a macro by this path counts as one that writes to the console: it has the
    /// name of one of the standard library, and no `use` gives this name to another macro here
    /// (`use m::note as dbg;`).
    pub fn is_console(&self, path: &[Word]) -> bool {
        if !path.last().is_some_and(|name| is_console_macro(name.key())) {
            return false;
        }
        let (found, _) = self.resolve(path, Namespace::Value).parts();
        let is_other = |one: &Found| self.symbols.is_other_than_console(one);
        found.is_empty() || !found.iter().all(is_other)
    }

    /// The same as [`Self::resolve`] for a path in value position, with what a use of it requires.
    pub fn value(&self, path: &[Word]) -> Value<'a> {
        self.value_of(path, self.resolve(path, Namespace::Value))
    }

    /// What a path in value position is that was resolved here.
    pub fn value_of(&self, path: &[Word], resolved: Resolved) -> Value<'a> {
        let (found, local) = resolved.parts();
        let foreign = matches!(local, Some(LocalItem::Foreign))
            .then(|| Symbols::foreign_sig(self.module, &Word::from_source(&joined(path))));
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
    pub fn resolve_type(&self, ty: Ty, owner: Option<&Ty>) -> Ty {
        self.type_within(&self.chain(), ty, owner)
    }

    pub fn symbols(&self) -> &'a Symbols {
        self.symbols
    }

    /// The module of the function.
    pub fn module(&self) -> &'a str {
        self.module
    }

    /// The type that `Self` refers to in an `impl` written here.
    /// Each type parameter of the `impl` in it is a [`Ty::param`].
    pub fn owner_in_impl(&self, item: &syn::ItemImpl, outer: Option<&Ty>) -> Ty {
        let params = type_params(&item.generics);
        self.resolve_type(Ty::full(&item.self_ty).mark_params(&params), outer)
    }

    /// The type that `Self` refers to in a trait declared here.
    pub fn owner_in_trait(&self, item: &syn::ItemTrait) -> Ty {
        let name = Word::of(&item.ident);
        let home = Home::Written(vec![name.clone()]);
        let of = Ty::placed(name.written(), Vec::new(), home);
        self.resolve_type(of, None)
    }

    /// The declaration of a type of a module, or of a scope entered so far (`None`: it is not known
    /// which type it is, or it is of another crate).
    pub fn declaration(&self, home: &Home) -> Option<&Declaration> {
        match home {
            Home::Own { module, name } => self.symbols.declaration_at(module, name),
            Home::Body { .. } => self.declared.get(home).map(|decl| &decl.declaration),
            Home::Unknown | Home::Written(_) | Home::Bound(_) | Home::Outside => None,
        }
    }

    /// The struct or the variant that a path written here names. `owner` is the type that `Self`
    /// refers to.
    pub fn shape(&self, path: &[Word], namespace: Namespace, owner: Option<&Ty>) -> Shape {
        if let Some((first, rest)) = path.split_first()
            && first == "Self"
        {
            return self.shape_of_owner(rest, owner);
        }
        let walked = self.walk(&self.chain(), path, namespace, &mut Lookup::default());
        match &walked.end {
            End::Local(Decl::Variant { of, name }, _) => Shape::Variant {
                of: of.home.clone(),
                name: name.clone(),
            },
            End::Local(Decl::Type(decl), _) => match decl.declaration {
                Declaration::Struct(_) => Shape::Struct(decl.home.clone()),
                Declaration::Enum(_) | Declaration::Other => Shape::Other,
            },
            End::Local(..) => Shape::Other,
            _ => {
                let found = self.candidates(&walked);
                self.symbols.shape_among(found, namespace, self.module)
            }
        }
    }

    /// What `Self`, with these segments behind it, names.
    fn shape_of_owner(&self, rest: &[Word], owner: Option<&Ty>) -> Shape {
        let Some(home) = owner.map(|owner| &owner.home) else {
            return Shape::Unknown;
        };
        let Some(declaration) = self.declaration(home) else {
            return match home {
                Home::Outside => Shape::Other,
                _ => Shape::Unknown,
            };
        };
        match (declaration, rest) {
            (Declaration::Struct(_), []) => Shape::Struct(home.clone()),
            (Declaration::Enum(_), [name]) => match declaration.variant(name) {
                Some((name, _)) => Shape::Variant {
                    of: home.clone(),
                    name: name.clone(),
                },
                None => Shape::Other,
            },
            _ => Shape::Other,
        }
    }

    /// The type of the value that an expression makes with this path (`None`: the path names no
    /// struct or variant that rsfx knows, or this use of it makes no value of it). `owner` is the
    /// type that `Self` refers to.
    pub fn constructed(&self, path: &[Word], by: Construction, owner: Option<&Ty>) -> Option<Ty> {
        let shape = self.shape(path, by.namespace(), owner);
        let (home, form) = match shape {
            Shape::Struct(home) => match self.declaration(&home)? {
                Declaration::Struct(fields) => {
                    let form = fields.form;
                    (home, form)
                }
                Declaration::Enum(_) | Declaration::Other => return None,
            },
            Shape::Variant { of, name } => {
                let form = self.declaration(&of)?.variant(&name)?.1.form;
                (of, form)
            }
            Shape::Other | Shape::Unknown => return None,
        };
        if !by.fits(form) {
            return None;
        }
        // The type arguments of `Self` are those of the `impl`.
        if let Some(owner) = owner.filter(|_| path.first().is_some_and(|first| first == "Self")) {
            return Some(self.own_type(owner).owned());
        }
        Some(match &home {
            Home::Own { name, .. } => Ty::placed(name.written(), Vec::new(), home.clone()),
            _ => Ty::local(Vec::new()).at(home),
        })
    }

    /// The type that `Self` refers to, under the name of its declaration.
    fn own_type(&self, owner: &Ty) -> Ty {
        match &owner.home {
            Home::Own { name, .. } => Ty {
                name: name.clone(),
                ..owner.clone()
            },
            Home::Body { .. } => owner.clone(),
            _ => self.symbols.resolve_type(owner.clone(), self.module),
        }
    }

    /// Whether `name` as a value is not the variable number `var`: a block entered since it was
    /// bound shadows it, or a `mod` was entered.
    pub fn hides_variable(&self, name: &Word, var: usize) -> bool {
        let from = self.frames.partition_point(|frame| frame.bound <= var);
        self.hides_since(name, from)
    }

    /// The same for a parameter of a function in a body, which is bound where there were `depth`
    /// scopes.
    pub fn hides_since(&self, name: &Word, depth: usize) -> bool {
        self.hides_in(name, depth, Namespace::Value)
    }

    /// Whether `name` as a type is not the type parameter that an item declares where there were
    /// `depth` scopes: a block entered since shadows it, or a `mod` was entered.
    pub fn hides_param(&self, name: &Word, depth: usize) -> bool {
        self.hides_in(name, depth, Namespace::Type)
    }

    fn hides_in(&self, name: &Word, depth: usize, namespace: Namespace) -> bool {
        if depth >= self.frames.len() {
            return false;
        }
        let chain = self.chain();
        let mut lookup = Lookup::default();
        (depth..chain.len()).any(|at| {
            let within = &chain[..=at];
            chain[at].is_module
                || self
                    .named(within, name, namespace, false, &mut lookup)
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
        path: &[Word],
        namespace: Namespace,
        lookup: &mut Lookup,
    ) -> Walked {
        let written = |path: &[Word]| Walked {
            end: End::Written(path.to_vec()),
            possible: Vec::new(),
            args: None,
        };
        let Some((first, rest)) = path.split_first() else {
            return Walked {
                end: End::Nothing,
                possible: Vec::new(),
                args: None,
            };
        };
        match first.key() {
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
                walked.args = named.args;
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
        path: &[Word],
        namespace: Namespace,
        lookup: &mut Lookup,
    ) -> Walked {
        let mods: Vec<usize> = (0..chain.len()).filter(|at| chain[*at].is_module).collect();
        // The number of `mod`s of the body that enclose the place the path refers to.
        let mut level = mods.len();
        let mut rest = path;
        while level > 0
            && let Some((first, behind)) = rest.split_first()
            && matches!(first.key(), "self" | "super")
        {
            level -= usize::from(first == "super");
            rest = behind;
        }
        let end = match level.checked_sub(1).and_then(|below| mods.get(below)) {
            Some(&at) => {
                let inside = Decl::Module(Rc::clone(&chain[at]));
                let end = End::Local(inside, chain[..at].to_vec());
                let inside = Walked {
                    end,
                    possible: Vec::new(),
                    args: None,
                };
                return self.onward(inside, rest, namespace, lookup);
            }
            // From the module of the function on, `Symbols` resolves the path.
            None => {
                let mut written = rest.to_vec();
                if !matches!(written.first().map(Word::key), Some("self" | "super")) {
                    written.insert(0, Word::from_source("self"));
                }
                End::Written(written)
            }
        };
        Walked {
            end,
            possible: Vec::new(),
            args: None,
        }
    }

    /// Resolves the segments `rest` after what was reached.
    fn onward(
        &self,
        walked: Walked,
        rest: &[Word],
        namespace: Namespace,
        lookup: &mut Lookup,
    ) -> Walked {
        let Some((name, behind)) = rest.split_first() else {
            return walked;
        };
        let Walked {
            end, mut possible, ..
        } = walked;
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
                    args: named.args,
                };
                let mut next = self.onward(next, behind, namespace, lookup);
                next.possible.append(&mut possible);
                return next;
            }
            End::Local(decl, within) => {
                let variant = match &decl {
                    Decl::Type(of) if behind.is_empty() => of.variant(name, namespace),
                    _ => None,
                };
                // Which other item of a type it is does not matter: it is declared in the body.
                let item = variant.unwrap_or_else(|| Decl::Type(Rc::default()));
                End::Local(item, within)
            }
            End::Nothing => End::Nothing,
        };
        Walked {
            end,
            possible,
            args: None,
        }
    }

    /// What the last scope of `chain` itself provides by a name. `public_only`: as seen by a
    /// `use ..::*` outside the `mod`.
    fn named(
        &self,
        chain: &[Rc<BlockScope>],
        name: &Word,
        namespace: Namespace,
        public_only: bool,
        lookup: &mut Lookup,
    ) -> Named {
        let Some(scope) = chain.last() else {
            return Named::default();
        };
        let address = Rc::as_ptr(scope).addr();
        let key = (address, name.clone(), namespace, public_only);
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
        name: &Word,
        namespace: Namespace,
        public_only: bool,
        lookup: &mut Lookup,
    ) -> Named {
        let declared = |end: End| Named {
            end: Some(end),
            is_declared: true,
            ..Named::default()
        };
        let table = match namespace {
            Namespace::Value => &scope.values,
            Namespace::Type => &scope.types,
        };
        let item = table.get(name);
        if let Some(item) = item.filter(|item| item.is_public || !public_only) {
            return declared(End::Local(item.decl.clone(), chain.to_vec()));
        }
        let alias = scope.aliases.get(name);
        let alias = alias.filter(|alias| alias.is_public || !public_only);
        if let Some(alias) = alias.filter(|_| namespace == Namespace::Type) {
            let walked = self.walk(chain, &alias.target, namespace, lookup);
            let args = self.args_of_alias(chain, alias, &walked, lookup);
            return Named {
                possible: walked.possible,
                args: Some(args),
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
                    args: walked.args,
                };
            }
        }
        if scope.unexpanded.contains(name) {
            // It is not known in which namespace, so it does not hide a variable.
            return Named {
                end: Some(End::Nothing),
                ..Named::default()
            };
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
                    args: named.args,
                };
            }
        }
        Named {
            possible,
            ..Named::default()
        }
    }

    /// The type arguments that an alias in the last scope of `chain`, whose target resolves to
    /// `walked`, gives to the type at the end of it. The target may be an alias as well: one of the
    /// body gives its own arguments, and what one of a module does with those that it is given is
    /// not known.
    fn args_of_alias(
        &self,
        chain: &[Rc<BlockScope>],
        alias: &Alias,
        walked: &Walked,
        lookup: &mut Lookup,
    ) -> AliasArgs {
        let written = alias.args.iter().cloned();
        let written: Vec<Ty> = written
            .map(|arg| self.type_in(chain, arg, None, lookup))
            .collect();
        let is_of_module = match &walked.end {
            _ if written.is_empty() => false,
            End::Written(path) => self.symbols.leads_through_alias(None, path, self.module),
            End::Imported(one) => {
                let glob = Some(one.glob.as_slice());
                self.symbols
                    .leads_through_alias(glob, &one.path, self.module)
            }
            End::Local(..) | End::Nothing => false,
        };
        let mut args = match &walked.args {
            Some(of_target) => of_target.given(&written),
            None => written,
        };
        if is_of_module || args.iter().map(Ty::parts).sum::<usize>() > MAX_ALIAS_PARTS {
            args.fill_with(Ty::unknown);
        }
        AliasArgs {
            args,
            params: alias.params.clone(),
        }
    }

    /// Whether a `use` of `target`, which resolves to `walked`, provides its name in `namespace`.
    /// Since rustc accepts the `use`, the target exists in at least one namespace.
    fn presence_of_target(
        &self,
        chain: &[Rc<BlockScope>],
        target: &[Word],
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
        glob: &[Word],
        name: &Word,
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
            End::Local(Decl::Type(of), within) => {
                let variant = of.variant(name, namespace);
                return variant.map_or_else(Named::default, |variant| Named {
                    end: Some(End::Local(variant, within)),
                    is_declared: true,
                    ..Named::default()
                });
            }
            End::Local(..) | End::Nothing => return Named::default(),
            End::Written(glob) => glob,
            End::Imported(one) => [one.glob, one.path].concat(),
        };
        let import = Import {
            glob,
            path: vec![name.clone()],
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
                ..Named::default()
            },
        }
    }

    /// What the `use`s of the blocks around the current place bring into scope as a type or a
    /// trait.
    pub fn imported(&self) -> ImportedInBody {
        let chain = self.chain();
        let mut all = ImportedInBody::default();
        for at in (0..chain.len()).rev() {
            self.add_imported(&chain[..=at], false, &mut Vec::new(), &mut all);
            if chain[at].is_module {
                all.is_in_mod = true;
                break;
            }
        }
        all
    }

    /// Adds what the last scope of `chain` itself imports. `public_only` as in [`Self::named`];
    /// `read` are the scopes that were read, by their address.
    fn add_imported(
        &self,
        chain: &[Rc<BlockScope>],
        public_only: bool,
        read: &mut Vec<usize>,
        all: &mut ImportedInBody,
    ) {
        let Some(scope) = chain.last() else {
            return;
        };
        let address = Rc::as_ptr(scope).addr();
        if read.contains(&address) {
            return;
        }
        read.push(address);
        all.from_unknown |= !scope.unexpanded.is_empty();
        let uses = match public_only {
            true => &scope.public_uses,
            false => &scope.uses,
        };
        for target in uses.targets() {
            let ty = self.type_within(chain, Ty::written(target.clone()), None);
            all.types.push(ty);
        }
        for glob in &uses.globs {
            let walked = self.walk(chain, glob, Namespace::Type, &mut Lookup::default());
            match walked.end {
                End::Local(Decl::Module(inside), within) => {
                    self.add_imported(&entered(&within, &inside), true, read, all);
                }
                End::Local(..) => {}
                End::Nothing => all.from_unknown = true,
                End::Written(glob) => all.globs.push(glob),
                End::Imported(one) => all.globs.push([one.glob, one.path].concat()),
            }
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
            Decl::Type(_) | Decl::Variant { .. } => LocalItem::Type,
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
        match self.type_head(chain, head, None, &mut Lookup::default()).0 {
            TypeHead::Local(Decl::Type(decl), within) => {
                seen.insert(Rc::as_ptr(&decl).addr())
                    && decl
                        .fields
                        .iter()
                        .any(|field| self.is_state(&within, field, seen))
            }
            TypeHead::Local(..) => false,
            TypeHead::Outside(ty) => self.symbols.holds_state(&ty),
            TypeHead::Module(ty, module) => {
                let ty = self.symbols.resolve_applied(ty, &module);
                self.symbols.holds_state(&ty)
            }
        }
    }

    /// [`Self::resolve_type`], for a type written in the last scope of `chain`.
    fn type_within(&self, chain: &[Rc<BlockScope>], ty: Ty, owner: Option<&Ty>) -> Ty {
        self.type_in(chain, ty, owner, &mut Lookup::default())
    }

    /// The same, as a part of a lookup.
    fn type_in(
        &self,
        chain: &[Rc<BlockScope>],
        mut ty: Ty,
        owner: Option<&Ty>,
        lookup: &mut Lookup,
    ) -> Ty {
        let args: Vec<Ty> = std::mem::take(&mut ty.args)
            .into_iter()
            .map(|arg| self.type_in(chain, arg, owner, lookup))
            .collect();
        let (by_ref, hides_reference) = (ty.by_ref, ty.hides_reference);
        let (head, of_alias) = self.type_head(chain, ty, owner, lookup);
        let args = match of_alias {
            Some(of_alias) => of_alias.given(&args),
            None => args,
        };
        let mut resolved = match head {
            TypeHead::Local(decl, _) => {
                let home = match decl {
                    Decl::Type(decl) => decl.home.clone(),
                    _ => Home::Unknown,
                };
                let mut local = Ty::local(args).at(home);
                local.hides_reference = hides_reference;
                return if by_ref { local.referenced() } else { local };
            }
            TypeHead::Outside(ty) => ty,
            // A `type` of a module puts the arguments where its parameters are.
            TypeHead::Module(mut ty, module) => {
                ty.args = args;
                return self.symbols.resolve_applied(ty, &module);
            }
        };
        // An alias may have type arguments of its own (`type Bytes = Vec<u8>;`).
        if resolved.args.is_empty() || resolved.args.len() == args.len() {
            resolved.args = args;
        }
        resolved
    }

    /// The type without its type arguments, and if an alias of the body leads to it, those that the
    /// alias gives.
    fn type_head(
        &self,
        chain: &[Rc<BlockScope>],
        mut ty: Ty,
        owner: Option<&Ty>,
        lookup: &mut Lookup,
    ) -> (TypeHead, Option<AliasArgs>) {
        let outside = |ty: Ty| (TypeHead::Outside(ty), None);
        let here = |ty: Ty| (TypeHead::Module(ty, self.module.to_string()), None);
        // `<H as Trait>::Name`: its arguments say what it is.
        if ty.param_name().is_some() {
            return here(ty);
        }
        let (path, is_bound) = match &ty.home {
            Home::Written(path) if ty.is_known() => (path.clone(), false),
            Home::Bound(path) if ty.is_known() => (path.clone(), true),
            _ => return here(ty),
        };
        if path.as_slice() == ["Self"] {
            return outside(match owner {
                Some(owner) => {
                    let mut of = self.own_type(owner);
                    of.hides_reference |= ty.hides_reference || (ty.by_ref && of.by_ref);
                    of.by_ref |= ty.by_ref;
                    of
                }
                None => return here(ty),
            });
        }
        let walked = self.walk(chain, &path, Namespace::Type, lookup);
        let found = self.candidates(&walked);
        let args = walked.args;
        let (name, module) = match walked.end {
            End::Local(decl, within) => return (TypeHead::Local(decl, within), args),
            End::Written(written) if written == path => (None, self.module),
            // The body has another name for it, or another item of its name.
            _ => {
                let Some(first) = found.first() else {
                    return outside(Ty::unknown());
                };
                (first.path.last().cloned(), first.module.as_str())
            }
        };
        ty.of_std = is_from_std(&found);
        // The name of a type of another crate means nothing in a module of the program.
        if name.is_some() && found.first().is_some_and(|one| one.path.len() > 1) {
            ty.home = match self.symbols.home_among(found.clone()) {
                // A trait of another crate does not tell which crate the type of the value is from.
                Home::Outside if is_bound => Home::Unknown,
                home => home,
            };
            if let Some(name) = name {
                ty.name = name;
            }
            return (TypeHead::Outside(ty), args);
        }
        if let Some(name) = name {
            ty.name = name.clone();
            ty.home = match is_bound {
                true => Home::Bound(vec![name]),
                false => Home::Written(vec![name]),
            };
        }
        (TypeHead::Module(ty, module.to_string()), args)
    }
}

/// The namespace of a segment that `rest` follows, in a path to resolve in `namespace`.
fn namespace_of_first(rest: &[Word], namespace: Namespace) -> Namespace {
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
    use crate::domain::word::{Word, joined};
    use std::rc::Rc;

    use super::{Construction, LocalItem, Namespace, Resolved, Scopes};
    use crate::domain::generated_items::CodeText;
    use crate::domain::macros::{CodeOfCall, Configured};
    use crate::domain::parser::parse_program;
    use crate::domain::symbols::{Declaration, Home, Shape, Symbols, Ty};

    /// Declared in a body and in a module, for the same answers.
    const TYPES: &str = "
        pub struct T { pub a: u8 }
        pub struct P(pub u8);
        pub struct U;
        impl U { pub fn new() -> U { U } }
        pub enum E { B(u8), A, C { x: u8 } }
        pub fn go() {}
        pub const K: u8 = 1;
        pub mod m { pub struct Q(pub u8); pub enum F { G } }
        pub use m::Q as R;
        pub use E::*;
        pub type S = P;
    ";

    fn symbols_of(program: &str) -> Symbols {
        let program = parse_program(program).unwrap();
        Symbols::of(&Configured::of(&program, None))
    }

    /// Those of code at the root without a macro call of the program.
    fn scopes_of(symbols: &Symbols) -> Scopes<'_> {
        Scopes::new(symbols, "", CodeText::without_calls())
    }

    fn names(path: &str) -> Vec<Word> {
        path.split("::").map(Word::from_source).collect()
    }

    /// Calls `test` with the scopes of a body that declares [`TYPES`], and with those of a body in a
    /// module that does.
    fn in_both(test: impl Fn(&str, &Scopes<'_>)) {
        let none = Symbols::default();
        let mut scopes = scopes_of(&none);
        let block = syn::parse_str(&format!("{{ {TYPES} }}")).unwrap();
        scopes.enter_block(&block, 0);
        test("body", &scopes);
        let of_module = symbols_of(TYPES);
        let mut scopes = scopes_of(&of_module);
        scopes.enter_block(&syn::parse_str("{}").unwrap(), 0);
        test("module", &scopes);
    }

    /// The type that `name` is there.
    fn type_named(scopes: &Scopes<'_>, name: &str) -> Ty {
        scopes.resolve_type(Ty::full(&syn::parse_str(name).unwrap()), None)
    }

    fn declared_name(home: &Home) -> String {
        match home {
            Home::Own { name, .. } | Home::Body { name, .. } => name.written().to_string(),
            other => format!("{other:?}"),
        }
    }

    /// What the value `path` is inside these blocks, the innermost last.
    fn resolved(blocks: &[&str], path: &str) -> Resolved {
        let symbols = Symbols::default();
        let mut scopes = scopes_of(&symbols);
        for block in blocks {
            scopes.enter_block(&syn::parse_str(block).unwrap(), 0);
        }
        let path: Vec<Word> = path.split("::").map(Word::from_source).collect();
        scopes.resolve(&path, Namespace::Value)
    }

    fn local(blocks: &[&str], path: &str) -> Option<LocalItem> {
        resolved(blocks, path).parts().1
    }

    fn outside(blocks: &[&str], path: &str) -> Vec<String> {
        let found = resolved(blocks, path).parts().0;
        found.iter().map(|one| joined(&one.path)).collect()
    }

    /// Whether a block with these statements shadows a variable `name` bound outside it.
    fn hides(block: &str, name: &str) -> bool {
        let symbols = Symbols::default();
        let mut scopes = scopes_of(&symbols);
        scopes.enter_block(&syn::parse_str(block).unwrap(), 1);
        scopes.hides_variable(&Word::from_source(name), 0)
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
        // Where the type is declared is not what is compared here.
        let is = |ret: Option<Ty>, ty: Ty| ret.is_some_and(|ret| ret.same_shape(&ty));
        assert!(is(ret(&[own], "c::open"), Ty::local(Vec::new())));
        let renamed = "{ mod c { use std::fs::File as F; pub fn open() -> F { todo!() } } }";
        assert!(is(
            ret(&[renamed], "c::open"),
            Ty::unplaced("File", Vec::new())
        ));
        let shadowed = ["{ fn open() -> File { todo!() } }", "{ struct File; }"];
        assert!(is(ret(&shadowed, "open"), Ty::unplaced("File", Vec::new())));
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
    fn a_path_has_the_shape_of_its_declaration() {
        let cases = [
            ("T", Namespace::Type, "struct T"),
            ("P", Namespace::Value, "struct P"),
            ("R", Namespace::Value, "struct Q"),
            ("S", Namespace::Type, "struct P"),
            ("m::Q", Namespace::Value, "struct Q"),
            ("E::A", Namespace::Value, "E::A"),
            ("E::B", Namespace::Value, "E::B"),
            ("E::C", Namespace::Type, "E::C"),
            ("A", Namespace::Value, "E::A"),
            ("m::F::G", Namespace::Value, "F::G"),
            ("E", Namespace::Type, "other"),
            ("go", Namespace::Value, "other"),
            ("K", Namespace::Value, "other"),
            ("std::cmp::Ordering::Less", Namespace::Value, "other"),
            ("nowhere", Namespace::Value, "unknown"),
        ];
        in_both(|place, scopes| {
            for (path, namespace, expected) in cases {
                let shape = match scopes.shape(&names(path), namespace, None) {
                    Shape::Struct(home) => format!("struct {}", declared_name(&home)),
                    Shape::Variant { of, name } => {
                        format!("{}::{}", declared_name(&of), name.written())
                    }
                    Shape::Other => "other".to_string(),
                    Shape::Unknown => "unknown".to_string(),
                };
                assert_eq!(shape, expected, "{path} in a {place}");
            }
        });
    }

    #[test]
    fn a_value_is_constructed_by_a_path_in_the_form_of_its_declaration() {
        use Construction::{Call, Literal, Value};
        let cases = [
            ("T", Literal, Some("T")),
            ("P", Call, Some("P")),
            ("P", Literal, Some("P")),
            // It is a function.
            ("P", Value, None),
            ("U", Value, Some("U")),
            ("U", Call, None),
            ("U::new", Call, None),
            ("R", Call, Some("Q")),
            ("S", Literal, Some("P")),
            ("m::Q", Call, Some("Q")),
            ("E::A", Value, Some("E")),
            ("E::A", Call, None),
            ("E::B", Call, Some("E")),
            ("E::B", Value, None),
            ("E::C", Literal, Some("E")),
            ("A", Value, Some("E")),
            ("B", Call, Some("E")),
            ("C", Literal, Some("E")),
            ("m::F::G", Value, Some("F")),
            ("E::Z", Value, None),
            ("go", Call, None),
            ("K", Value, None),
        ];
        in_both(|place, scopes| {
            for (path, by, expected) in cases {
                let ty = scopes.constructed(&names(path), by, None);
                let name = ty.as_ref().map(|ty| declared_name(&ty.home));
                assert_eq!(name.as_deref(), expected, "{path} by {by:?} in a {place}");
                assert_eq!(
                    ty.is_some_and(|ty| ty.is_local()),
                    expected.is_some() && place == "body",
                    "{path} by {by:?} in a {place}"
                );
            }
            let of_self = [
                ("P", "Self", Call, true),
                ("P", "Self", Value, false),
                ("E", "Self::A", Value, true),
                ("E", "Self::B", Value, false),
                ("E", "Self::go", Call, false),
                ("U", "Self::new", Call, false),
            ];
            for (owner, path, by, is_value) in of_self {
                let owner = type_named(scopes, owner);
                let ty = scopes.constructed(&names(path), by, Some(&owner));
                let home = ty.map(|ty| ty.home);
                let expected = is_value.then_some(owner.home);
                assert_eq!(home, expected, "{path} by {by:?} in a {place}");
            }
            assert!(scopes.constructed(&names("Self"), Call, None).is_none());
        });
    }

    #[test]
    fn a_type_is_known_after_its_block() {
        let none = Symbols::default();
        let mut scopes = scopes_of(&none);
        let block = "{ enum E { B(u8), A } mod m { pub struct Q { a: u8 } } }";
        scopes.enter_block(&syn::parse_str(block).unwrap(), 0);
        let homes = ["E", "m::Q"].map(|name| type_named(&scopes, name).home);
        scopes.leave();
        assert!(!type_named(&scopes, "E").is_local());
        let [of_enum, of_struct] = homes.map(|home| scopes.declaration(&home).cloned());
        let Some(Declaration::Enum(variants)) = of_enum else {
            panic!("{of_enum:?}");
        };
        let variants: Vec<&str> = variants.iter().map(|(name, _)| name.written()).collect();
        assert_eq!(variants, ["B", "A"]);
        assert!(matches!(of_struct, Some(Declaration::Struct(fields)) if fields.names == ["a"]));
    }

    #[test]
    fn a_type_of_a_body_is_told_by_its_text_and_keeps_its_arguments() {
        let none = Symbols::default();
        let block = syn::parse_str("{ struct W<T> { v: T } }").unwrap();
        let ty_in = |text: CodeText| {
            let mut scopes = scopes_of(&none);
            scopes.in_text(text);
            scopes.enter_block(&block, 0);
            type_named(&scopes, "W<String>")
        };
        let written = ty_in(CodeText::without_calls());
        assert_eq!(written.args, [Ty::std("String", Vec::new())]);
        assert_eq!(written.home, ty_in(CodeText::without_calls()).home);
        let symbols = symbols_of("macro_rules! m { () => {}; }");
        let calls = symbols.calls_of_body("m!()".parse().unwrap(), "", None);
        let CodeOfCall::Expanded { expansion, .. } = &calls.at(1).unwrap().code else {
            panic!("not expanded");
        };
        let piece = |call, number| {
            let expansion = Rc::clone(expansion);
            let text = CodeText::Piece {
                call,
                expansion,
                number,
            };
            ty_in(text).home
        };
        assert_ne!(written.home, piece(0, 0));
        assert_ne!(piece(0, 0), piece(1, 0));
        assert_ne!(piece(0, 0), piece(0, 1));
    }

    #[test]
    fn enums_of_one_name_are_told_by_their_module() {
        let symbols = symbols_of("mod a { pub enum E { A } } mod b { pub enum E { B } struct F; }");
        let of = |module: &str| Home::Own {
            module: module.to_string(),
            name: Word::from_source("E"),
        };
        assert_eq!(
            symbols.enums_of(&Ty::unplaced("E", Vec::new())),
            [of("a"), of("b")]
        );
        assert!(symbols.enums_of(&Ty::unplaced("F", Vec::new())).is_empty());
        let scopes = scopes_of(&symbols);
        let shape = scopes.shape(&names("b::E::B"), Namespace::Value, None);
        let expected = Shape::Variant {
            of: of("b"),
            name: Word::from_source("B"),
        };
        assert_eq!(shape, expected);
        let shape = scopes.shape(&names("b::E::A"), Namespace::Value, None);
        assert_eq!(shape, Shape::Unknown);
    }

    #[test]
    fn a_mod_sees_none_of_the_blocks_around_it() {
        let symbols = Symbols::default();
        let mut scopes = scopes_of(&symbols);
        scopes.enter_block(&syn::parse_str("{ fn abs() {} }").unwrap(), 0);
        scopes.enter_module(&[], 1);
        let abs = [Word::from_source("abs")];
        assert!(scopes.resolve(&abs, Namespace::Value).parts().1.is_none());
        assert!(scopes.hides_variable(&Word::from_source("abs"), 0));
    }
}
