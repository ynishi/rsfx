//! Name resolution: the effects, functions, methods, fields and types that the names of a program
//! refer to.

mod code;
mod collect;
mod declarations;
mod effects;
mod impls;
mod lookup;
mod macro_calls;
mod paths;
mod reach;
mod resolve;
mod ty;
mod values;

use std::borrow::Cow;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use crate::domain::ast::{Effect, EffectSet, FnDecl, LinearMark, StateTransition};
use crate::domain::expanded_body::ExpandedBody;
#[cfg(test)]
use crate::domain::macros::Configured;
use crate::domain::macros::{BodyCalls, Macros};
use crate::domain::scopes::TextId;
use crate::domain::word::Word;

pub use code::{
    bounds_of, contracts_with_args, head_of, idents_of, lines_of_functions, macro_at, params_of,
};
pub use collect::{foreign_item, is_param_alias, static_type, thread_locals, type_params};
pub use impls::is_for_any_type;
pub use macro_calls::is_console_macro;
pub use paths::{function_name, is_std, is_within, module_at, parent, seen_in, submodule};
pub use resolve::is_from_std;
pub use ty::{names_of, names_of_expr, same_shape};
pub(crate) use ty::{names_with_qself, names_with_type};
pub use values::any_of;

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

/// A type or a trait as a value, a path or a bound names it.
#[derive(Debug, Clone, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TypeRef {
    pub name: Word,
    pub home: Home,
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

/// Which reference a type with [`Ty::by_ref`] is.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum Reference {
    #[default]
    Unknown,
    /// `&T`
    Shared,
    /// `&mut T`
    Mut,
    /// A field that is read through a reference: in an expression a place of the type `T`, and in a
    /// pattern a reference to it.
    Field,
}

/// A type, with as much detail as the checks need: its last path segment and its type arguments.
///
/// Two types are equal whatever their [`reference`](Self::reference), [`of_std`](Self::of_std) and
/// [`hides_reference`](Self::hides_reference) are: these tell more of the same type, where it is
/// known.
#[derive(Debug, Clone)]
pub struct Ty {
    pub name: Word,
    pub args: Vec<Ty>,
    pub by_ref: bool,
    /// For a reference.
    pub reference: Reference,
    /// The other trait bounds, when trait bounds are all that is known (`impl Read + Write`).
    pub also: Vec<TraitRef>,
    /// Whether a reference around the type may be left out: `&&T` is told as `&T`.
    pub hides_reference: bool,
    /// An `#[effect] struct` constructed in the code at hand: its ports were checked at the
    /// construction.
    pub is_constructed: bool,
    pub home: Home,
    /// For a type that the program does not declare: whether the path that names it leads to the
    /// standard library, and not to another crate ([`Ty::is_of_std`]).
    pub of_std: Option<bool>,
}

/// A type as written, with the module it is written in.
struct Written {
    ty: Ty,
    /// The same type, including the element types of slices, arrays and iterators.
    full: Ty,
    module: String,
}

const TUPLE: &str = "(..)";
/// The name of every type declared in a function body ([`Ty::local`]).
const LOCAL: &str = "{local}";
/// The names that `Ty::full` gives to `[T]` and `[T; N]`.
pub const SLICE: &str = "[]";
pub const ARRAY: &str = "[;]";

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

/// The functions of the list that have code, each at its [`FnId`] ([`Symbols::code_of_fns`]).
pub struct CodeOfFns<'a>(Vec<Placed<'a>>);

impl<'a> CodeOfFns<'a> {
    /// `None`: an operation of an effect, or a function of an `extern` block.
    pub fn get(&self, id: FnId) -> Option<&Placed<'a>> {
        self.0.get(id.0)
    }

    pub fn iter(&self) -> impl Iterator<Item = (FnId, &Placed<'a>)> {
        self.0
            .iter()
            .enumerate()
            .map(|(at, placed)| (FnId(at), placed))
    }
}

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
    /// The methods among them that take `&mut self`.
    takes_mut_self: BTreeSet<FnId>,
    /// Those among them that a macro call generates ([`Placed::expanded_from`]).
    from_macros: BTreeSet<FnId>,
    /// [`Placed::built_in_owner`] of those that have one.
    built_in_owners: BTreeMap<FnId, Ty>,
    /// [`Symbols::provided_return`] of those that have one.
    provided_returns: BTreeMap<FnId, Ty>,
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
    /// `Implemented::has_clone_in_macro`, in `impls`, of any code of the program.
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
    ///
    /// [`Program::shadowed_effects`]: crate::domain::ast::Program::shadowed_effects
    shadowed_effects: BTreeMap<Effect, Word>,
}

/// The modules in which the items of one name are visible, submodules included: one for the item in
/// each namespace.
#[derive(Default)]
struct SeenIn {
    value: Option<String>,
    ty: Option<String>,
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
    /// [`Imports::unnamed`]
    unnamed: Vec<Use>,
    globs: Vec<Use>,
}

/// The names and globs a `use` imports into a module or a block.
#[derive(Debug, Default, Clone)]
pub struct Imports {
    /// By the local name.
    pub names: HashMap<Word, Vec<Word>>,
    /// Each `use .. as _;`, of which [`Self::names`] has only the last one: a trait is in scope
    /// without a name.
    pub unnamed: Vec<Vec<Word>>,
    pub globs: Vec<Vec<Word>>,
}

/// The types and the traits that the `use`s of a module bring into scope, whatever name each gets.
#[derive(Debug, Default)]
pub struct Imported {
    /// Each under its name there, `_` if it has none.
    pub types: Vec<(Word, Ty)>,
    /// Whether a `use ..::*` of the standard library may bring others.
    pub from_std: bool,
    /// Whether a `use ..::*` may bring others of which it is not known where it leads.
    pub from_unknown: bool,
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
    /// The slice or the array that the `impl` is for, of which the `owner` says nothing.
    pub built_in_owner: Option<Ty>,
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
    ///
    /// [`parses_function`]: crate::domain::parser::parses_function
    pub is_parsed_function: bool,
    /// The position of its body in the raw Rust it was found in, which rsfx emits unchanged.
    pub raw_at: Option<usize>,
    /// The macro of the program that it was expanded from, as [`Item::RawRust`],
    /// [`RawMember`](crate::domain::ast::RawMember) and [`MemberExpansion`] have it.
    ///
    /// [`Item::RawRust`]: crate::domain::ast::Item::RawRust
    /// [`MemberExpansion`]: crate::domain::ast::MemberExpansion
    pub expanded_from: Option<Word>,
    /// For a macro call in the place of an item or a member, which the expansion of the program
    /// left as it is: the position of its `!` in the body.
    pub unexpanded: Option<usize>,
}

/// The line range of a function, in its file.
#[derive(Debug, Clone)]
pub struct Lines {
    file: Option<String>,
    lines: std::ops::RangeInclusive<usize>,
}

impl Symbols {
    /// The file a module is in.
    pub fn file_of(&self, module: &str) -> Option<&str> {
        self.modules.get(module)?.as_deref()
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

/// The globs along a path, keyed by the number of trailing segments from the name each glob
/// imports: the value is the innermost module that contains all the modules the globs are written
/// in. All of those modules are inside a module exactly when this one is, and one module per
/// length keeps the number of search states small.
type GlobsOnPath = BTreeMap<usize, String>;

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

/// The maximum number of resolution steps through `use`s: enough for any program, and a bound for
/// cycles.
pub const MAX_STEPS: usize = 8;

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

#[cfg(test)]
mod tests {
    use crate::domain::word::Word;
    use quote::ToTokens;

    use super::{Configured, Imports, Last, Reach, Source, Symbols, foreign_item};
    use crate::domain::parser::parse_program;

    fn symbols_of(program: &str) -> Symbols {
        Symbols::of(&Configured::of(&parse_program(program).unwrap(), None))
    }

    #[test]
    fn the_code_of_each_function_of_the_list_is_at_its_id() {
        let source = r#"
#[effect]
trait Store {
    fn put(&mut self, n: u64);
    fn twice(&self) -> u64 { 2 }
}
unsafe extern "C" {
    fn abs(x: i32) -> i32;
}
const ONE: u64 = 1;
struct W;
impl W {
    fn make(&self) -> u64 requires true { ONE }
}
macro_rules! more { () => { fn made() {} }; }
more!();
mod low {
    pub fn f() {}
    pub trait T { fn t(&self) {} }
}
fn main() {}
"#;
        let program = parse_program(source).unwrap();
        let configured = Configured::of(&program, None);
        let symbols = Symbols::of(&configured);
        let code = symbols.code_of_fns(&configured.expanded);
        for (id, sig) in symbols.sigs() {
            let placed = code.get(id);
            let found = placed.map(|placed| (&placed.func.name, &placed.module));
            match sig.source {
                Source::Code => assert_eq!(found, Some((&sig.name, &sig.module))),
                Source::Operation | Source::Foreign => assert_eq!(found, None),
            }
        }
        let coded = symbols.sigs().filter(|(_, sig)| sig.source == Source::Code);
        assert_eq!(code.iter().count(), coded.count());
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
