use std::borrow::Cow;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::ops::Range;

use serde::{Deserialize, Serialize};

use crate::domain::cfg;
use crate::domain::code::{Code, RsfxCode};
use crate::domain::word::{Word, joined, text_key};

/// Source location (1-based line number) for diagnostics and span mapping.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct Span {
    pub line: usize,
}

impl Span {
    pub fn new(line: usize) -> Self {
        Self { line }
    }
}

/// The source text of a doc comment (`///`, `//!`, `/** */` or `/*! */`), which may span several
/// lines, and the line it starts on.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DocComment {
    pub text: String,
    pub span: Span,
}

/// The source text of an outer attribute (`#[must_use]`), and the line it starts on.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Attr {
    pub text: String,
    pub span: Span,
    /// Whether it is an inner attribute (`#![...]`) at the start of a function body.
    pub is_inner: bool,
}

impl Attr {
    /// Whether it is `#[property]`, with or without options: `rsfx test` tests the function.
    pub fn is_property(&self) -> bool {
        !self.is_inner && self.text.trim().starts_with("#[property")
    }

    /// Whether it is `#[generator]`, with or without arguments: `rsfx test` constructs the values of
    /// a type with the function.
    pub fn is_generator(&self) -> bool {
        // Most attributes need no parsing.
        !self.is_inner
            && self.text.contains("generator")
            && cfg::outer(&self.text).iter().any(is_generator_attr)
    }

    /// Whether it is `#[no_alloc]`: the annotated item allocates nothing on the heap.
    pub fn is_no_alloc(&self) -> bool {
        !self.is_inner && self.text.trim() == "#[no_alloc]"
    }

    /// Whether it is `#[no_swallow]`: patterns that silently discard the error of a `Result` are
    /// rejected statically.
    pub fn is_no_swallow(&self) -> bool {
        !self.is_inner && self.text.trim() == "#[no_swallow]"
    }

    /// Whether it is `#[no_wildcard_match]`: a catch-all `match` arm that hides variants of an enum
    /// of the program is rejected statically.
    pub fn is_no_wildcard_match(&self) -> bool {
        !self.is_inner && self.text.trim() == "#[no_wildcard_match]"
    }

    /// Whether it is `#[test]`: the function is a test for `cargo test`.
    pub fn is_test(&self) -> bool {
        matches!(self.text.trim(), "#[test]" | "#[r#test]")
    }
}

/// The same as [`Attr::is_generator`], for an attribute in raw Rust.
pub fn is_generator_attr(attr: &syn::Attribute) -> bool {
    attr.path().is_ident("generator")
}

/// Generates `from_name` and `name` for an enum from a table of names. The first name of a variant
/// is its canonical spelling; the other names are accepted when parsing. A variant missing from the
/// table is a compile error.
macro_rules! names {
    (
        $of:ident { $($value:ident => $name:literal $(| $also:literal)*,)* }
        $(or $other:ident)? $(and $wrapped:ident)?
    ) => {
        impl $of {
            pub(crate) fn from_name(name: &str) -> Option<Self> {
                match name {
                    $($name $(| $also)* => Some(Self::$value),)*
                    _ => None,
                }
            }

            pub fn name(&self) -> &str {
                match self {
                    $(Self::$value => $name,)*
                    $(Self::$other(name) => name.written(),)?
                    $(Self::$wrapped(of) => of.name(),)?
                }
            }
        }
    };
}

names! {
    Effect {
        Console => "Console",
        Fs => "FS" | "Fs",
        Clock => "Clock",
        Net => "Net",
        Stm => "STM" | "Stm",
        Async => "Async",
        Blocking => "Blocking",
        Alloc => "Alloc",
    } or Custom and Implicit
}

names! {
    ImplicitEffect {
        Env => "Env",
        Process => "Process",
        Thread => "Thread",
        Random => "Random",
        Static => "Static",
        Ffi => "Ffi",
    }
}

/// An effect that is not built in, but that rsfx itself assigns to code: a call of the standard
/// library, the use of a shared `static`, a foreign function. It is an [`Effect::Implicit`], which is
/// distinct from every effect of the program, even one with the same name.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum ImplicitEffect {
    Env,
    Process,
    Thread,
    Random,
    Static,
    Ffi,
}

impl ImplicitEffect {
    /// See [`Effect::is_external_io`]. `Random` and `Static` read and write nothing outside of the
    /// program. The behaviour of an `Ffi` function is unknown; it may be a pure function.
    fn is_external_io(self) -> bool {
        match self {
            Self::Env | Self::Process | Self::Thread => true,
            Self::Random | Self::Static | Self::Ffi => false,
        }
    }
}

impl From<ImplicitEffect> for Effect {
    fn from(implicit: ImplicitEffect) -> Self {
        Self::Implicit(implicit)
    }
}

/// First-class effect tracked in function signatures (`with { Console, FS, ... }`).
///
/// An effect of rsfx (a built-in one, or an [`ImplicitEffect`]) and an effect of the program are distinct,
/// even when they have the same name: with an `#[effect] trait Clock`, declaring that effect does
/// not allow a function to read the clock of the standard library.
/// [`effect_names`](crate::domain::effect_names) resolves a written name to one of them.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Effect {
    Console,
    Fs,
    Clock,
    Net,
    Stm,
    Async,
    Blocking,
    Alloc,
    Implicit(ImplicitEffect),
    /// An effect of the program: an `#[effect]` it declares, a type parameter of a function, or a
    /// name that is not resolved yet.
    Custom(Word),
}

impl Effect {
    /// Returns the built-in effect of this name, or else a custom one. This parses the written name
    /// only: the name of an [`ImplicitEffect`] is also returned as custom, because an alias of that name
    /// takes precedence.
    pub fn parse(name: &str) -> Self {
        let name = Word::from_source(name);
        Self::from_name(name.key()).unwrap_or(Self::Custom(name))
    }

    /// The name as it is compared (see [`Word::key`]).
    pub fn key(&self) -> &str {
        match self {
            Self::Custom(name) => name.key(),
            _ => self.name(),
        }
    }

    /// Returns the effect of rsfx that has this name, built-in or an [`ImplicitEffect`].
    pub fn of_rsfx(name: &str) -> Option<Self> {
        Self::from_name(name).or_else(|| ImplicitEffect::from_name(name).map(Self::from))
    }

    /// Whether it is this built-in effect, or an effect of the program that has its name: a rule
    /// that forbids the built-in effect applies to both.
    pub fn has_name_of(&self, built_in: &Effect) -> bool {
        match self {
            Self::Custom(name) => Self::from_name(name.key()).as_ref() == Some(built_in),
            Self::Console
            | Self::Fs
            | Self::Clock
            | Self::Net
            | Self::Stm
            | Self::Async
            | Self::Blocking
            | Self::Alloc
            | Self::Implicit(_) => self == built_in,
        }
    }

    /// Whether it is known to perform external I/O, which a transaction (`STM`) cannot roll back.
    /// An effect of the program is classified like the effect of rsfx with the same name.
    pub fn is_external_io(&self) -> bool {
        match self {
            Self::Console | Self::Fs | Self::Net | Self::Blocking => true,
            Self::Implicit(implicit) => implicit.is_external_io(),
            Self::Custom(name) => Self::of_rsfx(name.key()).is_some_and(|of| of.is_external_io()),
            Self::Clock | Self::Stm | Self::Async | Self::Alloc => false,
        }
    }

    pub fn capability_param_name(&self) -> String {
        match self {
            Self::Custom(name) => format!("__eff_{}", name.stem()),
            _ => format!("__eff_{self}"),
        }
    }

    /// Returns a distinct number for each variant, the built-in ones in the order of their table.
    fn variant(&self) -> usize {
        match self {
            Self::Console => 0,
            Self::Fs => 1,
            Self::Clock => 2,
            Self::Net => 3,
            Self::Stm => 4,
            Self::Async => 5,
            Self::Blocking => 6,
            Self::Alloc => 7,
            Self::Implicit(_) => 8,
            Self::Custom(_) => 9,
        }
    }
}

/// Orders by the built-in effect whose name it has (all other effects sort after these), then by
/// name, and then by variant. Sets of effects and the capabilities of a function use this order, so
/// an effect of the program sorts next to the built-in effect of the same name.
impl Ord for Effect {
    fn cmp(&self, other: &Self) -> Ordering {
        let key = |effect: &Self| {
            let built_in = Self::from_name(effect.key());
            built_in.map_or(usize::MAX, |built_in| built_in.variant())
        };
        key(self)
            .cmp(&key(other))
            .then_with(|| self.key().cmp(other.key()))
            .then_with(|| self.variant().cmp(&other.variant()))
    }
}

impl PartialOrd for Effect {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Effect {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// Usage count grade for an effect (`Effect[1]` vs `Effect` / `Effect[*]`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum EffectGrade {
    Any,
    Exact(usize),
}

/// State transition index for an effect (`Effect(Pre -> Post)`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StateTransition {
    pub from: Word,
    pub to: Word,
}

/// Effect requirement entry in a `with { ... }` clause.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EffectSpec {
    pub effect: Effect,
    pub is_mut: bool,
    pub grade: EffectGrade,
    pub transition: Option<StateTransition>,
}

impl EffectSpec {
    /// Returns the modifiers written on the name, or `None` for a plain name. `[*]` is the same as
    /// no grade, and is not a modifier.
    pub fn marks(&self) -> Option<Marks> {
        let grade = match self.grade {
            EffectGrade::Exact(n) => Some(Mark::Grade(n)),
            EffectGrade::Any => None,
        };
        let step = self.transition.clone().map(Mark::Step);
        let mut written = [self.is_mut.then_some(Mark::Mut), grade, step]
            .into_iter()
            .flatten();
        let first = written.next()?;
        let more = written.collect();
        Some(Marks { first, more })
    }
}

/// A modifier written on the name of an effect.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Mark {
    /// `mut Name`.
    Mut,
    /// `Name[1]`.
    Grade(usize),
    /// `Name(A -> B)`.
    Step(StateTransition),
}

impl fmt::Display for Mark {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Mut => f.write_str("mut"),
            Self::Grade(n) => write!(f, "[{n}]"),
            Self::Step(step) => {
                write!(f, "({} -> {})", step.from.written(), step.to.written())
            }
        }
    }
}

/// The modifiers of one entry: at least one, ordered as `mut`, then grade, then transition,
/// regardless of the order in which the last two are written.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Marks {
    first: Mark,
    more: Vec<Mark>,
}

impl Marks {
    /// Iterates over the modifiers, in that order.
    pub fn iter(&self) -> impl Iterator<Item = &Mark> {
        std::iter::once(&self.first).chain(&self.more)
    }
}

/// Ordered set of effect specifications declared on a function or effect alias.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct EffectSet {
    specs: BTreeMap<Effect, EffectSpec>,
}

impl EffectSet {
    pub fn empty() -> Self {
        Self {
            specs: BTreeMap::new(),
        }
    }

    pub fn insert_mut(&mut self, effect: Effect, is_mut: bool) {
        if let Some(existing) = self.specs.get_mut(&effect) {
            existing.is_mut |= is_mut;
            return;
        }
        self.insert_spec(EffectSpec {
            effect,
            is_mut,
            grade: EffectGrade::Any,
            transition: None,
        });
    }

    pub fn insert_spec(&mut self, spec: EffectSpec) {
        if let Some(existing) = self.specs.get_mut(&spec.effect) {
            existing.is_mut |= spec.is_mut;
            if spec.grade != EffectGrade::Any {
                existing.grade = spec.grade;
            }
            if spec.transition.is_some() {
                existing.transition = spec.transition;
            }
            return;
        }
        self.specs.insert(spec.effect.clone(), spec);
    }

    pub fn remove(&mut self, effect: &Effect) {
        self.specs.remove(effect);
    }

    pub fn extend_from(&mut self, other: &EffectSet) {
        for spec in other.specs() {
            self.insert_spec(spec.clone());
        }
    }

    pub fn is_empty(&self) -> bool {
        self.specs.is_empty()
    }

    pub fn contains(&self, effect: &Effect) -> bool {
        self.specs.contains_key(effect)
    }

    pub fn get(&self, effect: &Effect) -> Option<&EffectSpec> {
        self.specs.get(effect)
    }

    pub fn iter(&self) -> impl Iterator<Item = &Effect> {
        self.specs.keys()
    }

    pub fn specs(&self) -> impl Iterator<Item = &EffectSpec> {
        self.specs.values()
    }
}

/// Named effect boundary policy declared as `type OrderWrite = { OrderTx(Open -> Committed), Audit[1] };`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EffectAliasDecl {
    pub name: Word,
    pub effects: EffectSet,
    /// The names in it that are rejected, each with its [`Why`].
    pub unresolved: Vec<UnresolvedEffect>,
    /// The names in it that are written with a path and resolve to an alias.
    pub alias_uses: Vec<AliasUse>,
    pub span: Span,
}

/// A name in a `with` or in an alias that is written with a path (`with crate::low::A`) and
/// resolves to an alias: [`deps`](crate::domain::deps) checks the path against `#[deps(..)]`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AliasUse {
    /// The name as it is written.
    pub written: String,
    /// The module that declares the alias it resolves to.
    pub module: String,
}

/// A name in a `with`, an `#[allow_effects(..)]` or an alias that
/// [`effect_names`](crate::domain::effect_names) rejected: it resolves to no effect and to no
/// single alias, or it is an alias written with a modifier.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnresolvedEffect {
    pub name: Word,
    pub why: Why,
}

/// Why a name is rejected: it does not resolve, or it is an alias written with a modifier.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Why {
    /// No effect and no alias has this name.
    Unknown,
    /// Aliases in more than one module have this name: their module paths, sorted.
    Ambiguous(Vec<String>),
    /// One module declares the alias more than once, with different definitions.
    Duplicate(String),
    /// The name leads back to the alias whose body contains it.
    Circular,
    /// `with Store`, where `Store` is an effect: the name to write in the braces instead.
    NotAnAlias(String),
    /// `with { ports::Store }`, where `Store` is an effect: an effect is written without its path.
    PathToEffect(String),
    /// A type parameter of the enclosing `impl` or trait: only a type parameter of the function can
    /// be an effect.
    ParamOfBlock,
    /// `with { Store<u64> }`.
    TypeArguments,
    /// `with { Io[1] }`, where `Io` is an alias.
    Marked(Marks),
    /// Already reported at another place: at the alias, or at a module that could not be read.
    ReportedElsewhere,
}

impl Why {
    /// Returns the problem with `name` as a clause that follows "... names `name`". `None`: it is
    /// reported at another place.
    pub fn message(&self, name: &str) -> Option<String> {
        let short = name.rsplit_once("::").map_or(name, |(_, short)| short);
        Some(match self {
            Self::Unknown => format!(
                "which is not a declared effect or alias: declare it with `#[effect]`, or as `type {short} = {{ .. }};`"
            ),
            Self::Ambiguous(modules) => {
                let listed: Vec<String> = modules.iter().map(|path| format!("`{path}`")).collect();
                let listed = listed.join(", ");
                let one = modules.first().map_or("", String::as_str);
                format!("which is an ambiguous alias, declared in {listed}: write its path, such as `{one}::{short}`")
            }
            Self::Duplicate(path) => format!(
                "which has conflicting definitions as `{path}`: keep one of them"
            ),
            Self::Circular => {
                "which is a cyclic alias reference: remove it from one of the aliases"
                    .to_string()
            }
            Self::NotAnAlias(written) => {
                format!("which is an effect, not an alias: write it as `with {{ {written} }}`")
            }
            Self::PathToEffect(effect) => format!(
                "which is an effect: write it as `{effect}` without its path (import it with `use`)"
            ),
            Self::ParamOfBlock => {
                "which is a type parameter of the enclosing `impl` or trait: only a type parameter of the function can be an effect"
                    .to_string()
            }
            Self::TypeArguments => {
                "which has type arguments: effects and aliases take none".to_string()
            }
            Self::Marked(marks) => {
                let listed: Vec<String> = marks.iter().map(|mark| format!("`{mark}`")).collect();
                let listed = listed.join(", ");
                format!(
                    "which is an alias, and an alias takes no modifiers ({listed}): remove them here, and write them on the effects in `type {short} = {{ .. }};`"
                )
            }
            Self::ReportedElsewhere => return None,
        })
    }
}

/// Contract clause attached to a function (`requires` / `ensures` / `covers`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Contract {
    pub kind: ContractKind,
    pub expr: String,
    pub span: Span,
    /// Filled in for the whole program at once, by [`old::resolve`](crate::domain::old::resolve).
    #[serde(skip)]
    pub olds: Olds,
}

impl Contract {
    /// Returns its `old(..)` values, in source order. A contract with a misused `old(..)` has none.
    pub fn before(&self) -> &[Old] {
        match &self.olds {
            Olds::Before(all) => all,
            Olds::Misused(_) => &[],
        }
    }

    /// Returns the expression for a caller that needs only which values it refers to, not when they
    /// are evaluated: each `old(x)` reads as `(x)`. The word `old` and a trailing comma in the
    /// parentheses (which would make a tuple) are replaced by blanks, so that all other text keeps
    /// its position.
    pub fn expr_without_old(&self) -> Cow<'_, str> {
        let mut text = Cow::Borrowed(self.expr.as_str());
        for old in self.before() {
            let word = old.whole.start..old.whole.start + Old::WORD.len();
            let after_inner = old.inner.end..old.whole.end;
            let text = text.to_mut();
            text.replace_range(word, &" ".repeat(Old::WORD.len()));
            let without = text[after_inner.clone()].replace(',', " ");
            text.replace_range(after_inner, &without);
        }
        text
    }
}

/// The result of resolving the `old(..)`s of a contract.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Olds {
    /// Each is a value from before the call, in source order. Most contracts have none.
    Before(Vec<Old>),
    /// One of them cannot denote such a value.
    Misused(Misused),
}

impl Default for Olds {
    fn default() -> Self {
        Self::Before(Vec::new())
    }
}

/// An `old(..)`: its range in the text of its contract, and the range of its argument.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Old {
    pub whole: Range<usize>,
    /// From after the `(` to the end of the expression, excluding a trailing comma.
    pub inner: Range<usize>,
}

impl Old {
    pub const WORD: &'static str = "old";
}

/// Why an `old(..)` cannot denote a value from before the call.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Misused {
    InRequires,
    /// It refers to `result`.
    OfResult,
    InAnother,
    /// Its parentheses do not contain exactly one expression.
    NotOne,
    /// It refers to this name, which the contract itself binds outside of it.
    OfBound(String),
    /// It is among the arguments of this macro, which cannot be parsed.
    InMacro(String),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ContractKind {
    Requires,
    Ensures,
    /// Not a guarantee to the caller: a condition that `rsfx test` has to cover at least once.
    Covers,
}

impl ContractKind {
    pub const ALL: [Self; 3] = [Self::Requires, Self::Ensures, Self::Covers];

    /// Returns the keyword that starts a clause of this kind.
    pub fn word(self) -> &'static str {
        match self {
            Self::Requires => "requires",
            Self::Ensures => "ensures",
            Self::Covers => "covers",
        }
    }
}

/// Method metadata on an `#[effect] trait`, including optional `#[transition(A -> B)]`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EffectMethod {
    pub name: Word,
    pub generics: String,
    pub takes_mut: bool,
    pub return_type: Option<String>,
    pub transition: Option<StateTransition>,
    /// The effects its handlers receive in addition to their arguments (`with { .. }`).
    pub effects: EffectSet,
    /// The names of its `with` clauses without braces, until they are resolved.
    pub effect_aliases: Vec<String>,
    /// The names of its `with` that are rejected, each with its [`Why`].
    pub unresolved: Vec<UnresolvedEffect>,
    /// The names of its `with` that are written with a path and resolve to an alias.
    pub alias_uses: Vec<AliasUse>,
    /// The offset in `raw_trait` where the capability parameters are inserted: the `)` of its
    /// parameters.
    pub params_end: usize,
    /// Whether this method declared an explicit `with` clause.
    pub declares: bool,
    /// Byte range of the default method body `{ ... }` inside `raw_trait`, if present.
    pub body_range: Option<std::ops::Range<usize>>,
    pub span: Span,
}

/// User-defined effect trait declared with `#[effect] trait Name { ... }`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EffectTraitDecl {
    pub docs: Vec<DocComment>,
    pub effect: Effect,
    pub name: Word,
    /// The trait as Rust, with rsfx-specific syntax replaced by blanks.
    pub raw_trait: String,
    /// The byte offset of `raw_trait` in its file.
    pub raw_at: usize,
    pub methods: Vec<EffectMethod>,
    /// The lines of `raw_trait` (the first is 0) that start with blanks left by a removed rsfx
    /// attribute, and the empty lines that follow a line it left empty.
    pub blanked: BTreeSet<usize>,
    /// The parts of `raw_trait` that macro calls among the members expanded to.
    pub members_from: Vec<MemberExpansion>,
    pub span: Span,
}

/// The members that a macro call in a block (an `impl`, a trait or an `extern` block) expanded to.
/// Only [`Configured::of`](crate::domain::macros::Configured::of) creates them.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MemberExpansion {
    /// Their position in the text of the block.
    pub range: Range<usize>,
    /// The name of the macro.
    pub name: Word,
}

/// A struct with an rsfx attribute: a linear resource (`#[linear] struct Name { ... }`), or a
/// struct that holds ports (`#[effect] struct Name { ... }`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StructDecl {
    pub docs: Vec<DocComment>,
    pub name: Word,
    pub raw_struct: String,
    /// As in [`EffectTraitDecl`], for the lines of `raw_struct`.
    pub blanked: BTreeSet<usize>,
    pub span: Span,
}

/// The options of a `#[linear(..)]` attribute. Each value of the struct is consumed exactly once
/// with any options.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct LinearMark {
    /// `or_error`: a proof token, which may be dropped where the function exits with an error.
    pub or_error: bool,
    /// `ghost`: a value of it holds nothing at run time (see [`ghost`](crate::domain::ghost)).
    pub ghost: bool,
}

impl EffectMethod {
    /// Returns the names of its type parameters.
    pub fn type_params(&self) -> Vec<Word> {
        type_params_in(&self.generics)
    }
}

/// Returns the names of the type parameters in a `<..>`.
fn type_params_in(generics: &str) -> Vec<Word> {
    // rustc reports generics that cannot be parsed.
    syn::parse_str::<syn::Generics>(generics)
        .map(|generics| param_names(&generics))
        .unwrap_or_default()
}

pub fn param_names(generics: &syn::Generics) -> Vec<Word> {
    let params = generics.type_params();
    params.map(|param| Word::of(&param.ident)).collect()
}

/// The visibility of an item, as it is written.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub enum Visibility {
    #[default]
    Private,
    /// `pub`
    Public,
    /// `pub(..)`, with the text after `pub`: `(crate)`, `(in crate::a)`.
    Restricted(String),
}

impl Visibility {
    /// Whether it is written with `pub`: `pub(crate)`, `pub(super)` and `pub(self)` also count as
    /// public.
    pub fn is_public(&self) -> bool {
        match self {
            Self::Private => false,
            Self::Public | Self::Restricted(_) => true,
        }
    }
}

/// Writes the visibility as in a function signature, followed by a space, or nothing.
impl fmt::Display for Visibility {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Private => Ok(()),
            Self::Public => f.write_str("pub "),
            Self::Restricted(limit) => write!(f, "pub{limit} "),
        }
    }
}

/// The qualifiers between the visibility of a function and its `fn`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Qualifiers {
    pub is_const: bool,
    pub is_async: bool,
    pub is_unsafe: bool,
}

/// Writes the qualifiers in the order Rust requires, each followed by a space.
impl fmt::Display for Qualifiers {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let words = [
            (self.is_const, "const "),
            (self.is_async, "async "),
            (self.is_unsafe, "unsafe "),
        ];
        for (is_there, word) in words {
            if is_there {
                f.write_str(word)?;
            }
        }
        Ok(())
    }
}

/// Parsed top-level function declaration in `.rsfx`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FnDecl {
    pub docs: Vec<DocComment>,
    /// The inner doc comments at the start of the body; `body` has blanks in their place.
    pub inner_docs: Vec<DocComment>,
    /// Its attributes (`#[must_use]`, ...), passed through to Rust. The outer attributes are
    /// followed by the inner attributes of the body, converted to outer ones; `body` has blanks in
    /// their place.
    pub attrs: Vec<Attr>,
    pub visibility: Visibility,
    pub qualifiers: Qualifiers,
    pub name: Word,
    pub generics: String,
    pub params: String,
    pub return_type: Option<String>,
    pub effects: EffectSet,
    /// Whether it has a `with`: without one, the ports among its parameters determine its effects.
    pub declares: bool,
    /// The names of its `with` clauses without braces, until they are resolved.
    pub effect_aliases: Vec<String>,
    /// The names of its `with` that are rejected, each with its [`Why`].
    pub unresolved: Vec<UnresolvedEffect>,
    /// The names of its `with` that are written with a path and resolve to an alias.
    pub alias_uses: Vec<AliasUse>,
    pub contracts: Vec<Contract>,
    pub body: String,
    /// The byte offset of the body's `{` in its file. Only the parser sets it.
    pub body_at: usize,
    /// The line the `(` of the parameters is on.
    pub params_span: Span,
    /// The line the type after the `->` starts on (the line of `head_span` if there is no `->`).
    pub return_span: Span,
    /// The line of a `where` that is separate from the return type: one with no type before it, or
    /// one after a clause of the signature. It is also `None` when the `where` is parsed as part of
    /// the return type, whose lines then include it.
    pub where_span: Option<Span>,
    /// The line the body's `{` is on (a signature may span several lines).
    pub body_span: Span,
    /// The line the signature starts on, after the attributes.
    pub head_span: Span,
    /// The line of the first attribute, or of the signature; its doc comments precede it.
    pub span: Span,
}

/// `impl Type { ... }` whose methods may declare effects and contracts, or an
/// `impl Trait for Type { ... }` that uses rsfx-specific syntax.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImplBlock {
    pub docs: Vec<DocComment>,
    /// The inner doc comments before the members.
    pub inner_docs: Vec<DocComment>,
    pub header: String,
    pub methods: Vec<FnDecl>,
    /// Items that are not methods (`const`, `type`, macros), passed through to Rust.
    pub raw_items: Vec<RawMember>,
    pub span: Span,
}

/// A member of an `impl` block that is not a method.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RawMember {
    pub docs: Vec<DocComment>,
    /// One member as it is written, or all the members a macro call at this place expands to.
    pub text: String,
    /// The name of the program macro it was expanded from, as in [`Item::RawRust`].
    pub expanded_from: Option<Word>,
    pub span: Span,
}

/// A field that `#[seal_fields(..)]` names, such as `ast::Attr::text`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SealedField {
    /// The path of its struct, relative to the module.
    pub of: Vec<Word>,
    pub field: Word,
}

impl SealedField {
    /// The path as it is written in the attribute, with normal spacing.
    pub fn path(&self) -> String {
        format!("{}::{}", joined(&self.of), self.field.written())
    }
}

/// Architecture-level contract attached to a `mod` declaration:
/// `#[allow_effects(...)]`, `#[deps(...)]`, `#[seal_fields(...)]`, and `#[require_contracts]`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ModuleContract {
    pub allow_effects: Option<EffectSet>,
    /// The names of `#[allow_effects(..)]` that are rejected, each with its [`Why`].
    pub unresolved: Vec<UnresolvedEffect>,
    pub allowed_deps: Option<BTreeSet<Word>>,
    pub owns: Option<BTreeSet<Word>>,
    pub require_contracts: bool,
    pub no_alloc: bool,
    pub no_swallow: bool,
    pub no_wildcard_match: bool,
    /// For each `#[seal_fields(..)]`, the fields it names, or the parse error.
    pub seal_fields: Vec<Result<Vec<SealedField>, String>>,
}

/// Top-level item in an `.rsfx` source file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Item {
    ModDecl {
        docs: Vec<DocComment>,
        attrs: String,
        visibility: Visibility,
        name: Word,
        contract: ModuleContract,
        /// If the file of the module was searched for and not read, the reason.
        missing: Option<String>,
        span: Span,
    },
    ModInline {
        docs: Vec<DocComment>,
        attrs: String,
        visibility: Visibility,
        name: Word,
        contract: ModuleContract,
        program: Program,
        span: Span,
    },
    EffectAlias(EffectAliasDecl),
    EffectTrait(EffectTraitDecl),
    LinearStruct(StructDecl, LinearMark),
    EffectStruct(StructDecl),
    ImplBlock(ImplBlock),
    Function(FnDecl),
    RawRust {
        docs: Vec<DocComment>,
        text: String,
        /// The byte offset of `text` in its file. Only the parser sets it.
        text_at: usize,
        /// As in [`EffectTraitDecl`], for the lines of `text`.
        blanked: BTreeSet<usize>,
        /// The name of the outermost program macro it was expanded from. Only
        /// [`Configured::of`](crate::domain::macros::Configured::of) creates items with this set.
        expanded_from: Option<Word>,
        /// The parts of `text` that macro calls among the members of a block expanded to. Empty if
        /// all of it was expanded from a macro.
        members_from: Vec<MemberExpansion>,
        span: Span,
    },
}

/// `#[mock(Store, Clock)]` on a type: `rsfx test` generates values of it to handle these effects.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MockDecl {
    pub ty: Word,
    pub of: MockOf,
    /// The `#[cfg(..)]` of the type.
    pub cfg: String,
    pub span: Span,
}

/// The argument of a `#[mock(..)]`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MockOf {
    /// `#[mock]` or `#[mock()]`.
    Nothing,
    /// At least one name: an empty list is `Nothing`.
    Effects(Vec<Word>),
    /// It cannot be parsed: the error.
    Malformed(String),
}

impl MockOf {
    /// Returns the names of `Effects`, and an empty slice for the other variants.
    pub fn effects(&self) -> &[Word] {
        match self {
            Self::Effects(names) => names,
            Self::Nothing | Self::Malformed(_) => &[],
        }
    }
}

/// Parsed `.rsfx` compilation unit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Program {
    /// The file it was read from (`None`: the file of the enclosing module).
    pub file: Option<String>,
    pub items: Vec<Item>,
    /// The types annotated with `#[mock(..)]`. The attribute itself is removed from the text of the
    /// item.
    pub mocks: Vec<MockDecl>,
    /// The effects of rsfx whose name is shared by an `#[effect]` of the program, each with that
    /// name, as [`effect_names`](crate::domain::effect_names) found them in the whole program. Only
    /// the root records them: the `Program` of a nested module has none.
    pub shadowed_effects: BTreeMap<Effect, Word>,
}

impl FnDecl {
    /// Returns its attributes joined by newlines, for a caller that parses them as Rust.
    pub fn attr_text(&self) -> String {
        let texts: Vec<&str> = self.attrs.iter().map(|attr| attr.text.as_str()).collect();
        texts.join("\n")
    }

    /// Returns the names of its type parameters.
    pub fn type_params(&self) -> Vec<Word> {
        type_params_in(&self.generics)
    }

    /// Iterates over its `requires` and `ensures` contracts.
    pub fn requires_and_ensures(&self) -> impl Iterator<Item = &Contract> {
        self.contracts.iter().filter(|one| match one.kind {
            ContractKind::Requires | ContractKind::Ensures => true,
            ContractKind::Covers => false,
        })
    }

    /// Whether `rsfx test` tests it even without `#[property]`: it has an `ensures` or a `covers`.
    pub fn is_tested(&self) -> bool {
        self.contracts.iter().any(|one| match one.kind {
            ContractKind::Ensures | ContractKind::Covers => true,
            ContractKind::Requires => false,
        })
    }
}

/// Diagnostic severity level.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Severity {
    Error,
    Warning,
}

impl Severity {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Error => "error",
            Self::Warning => "warning",
        }
    }
}

/// Structured compiler diagnostic suitable for both humans and AI agents.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Diagnostic {
    pub severity: Severity,
    pub code: Code,
    pub message: String,
    /// The `.rsfx` file of the line (`None`: the program was not read from a file).
    pub file: Option<String>,
    pub line: usize,
    pub about: About,
}

/// The subject of a diagnostic. It determines whether a diagnostic that occurs in only some
/// `#[cfg(..)]` configurations applies to the program.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum About {
    /// The behaviour of the code: an error in one configuration is an error.
    #[default]
    Code,
    /// An unresolved name in rsfx-specific syntax. It is misspelled only if it is unresolved in
    /// every configuration.
    Name,
    /// Something unnecessary. It is necessary if one configuration needs it.
    Unused,
}

impl Diagnostic {
    /// Whether the other one says the same. Two configurations may write a name in two ways, with
    /// `r#` and without it.
    pub fn is_same(&self, other: &Self) -> bool {
        let place = |one: &Self| (one.severity, one.line, one.about);
        place(self) == place(other)
            && self.code == other.code
            && self.file == other.file
            && (self.message == other.message
                || text_key(&self.message) == text_key(&other.message))
    }

    /// Creates a diagnostic with a code of rsfx, which determines the severity.
    pub fn new(code: RsfxCode, message: impl Into<String>, line: usize) -> Self {
        Self {
            severity: code.severity(),
            code: code.into(),
            message: message.into(),
            file: None,
            line,
            about: About::Code,
        }
    }

    /// Creates an error with a foreign code (see [`Code::Other`]).
    pub fn other(code: impl Into<String>, message: impl Into<String>, line: usize) -> Self {
        Self {
            severity: Severity::Error,
            code: Code::Other(code.into()),
            message: message.into(),
            file: None,
            line,
            about: About::Code,
        }
    }

    pub fn is_error(&self) -> bool {
        self.severity == Severity::Error
    }

    /// Adds to the message the macro whose expansion contains the code, if it comes from one: the
    /// line of the diagnostic is that of the call.
    pub fn name_macro(&mut self, expanded_from: Option<&str>) {
        if let Some(name) = expanded_from {
            self.message
                .push_str(&format!(" (in the expansion of `{name}!`)"));
        }
    }

    pub fn about(mut self, about: About) -> Self {
        self.about = about;
        self
    }

    pub fn in_file(mut self, file: Option<&str>) -> Self {
        self.file = file.map(str::to_string);
        self
    }
}

impl fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}[{}] ", self.severity.as_str(), self.code)?;
        match &self.file {
            Some(file) => write!(f, "{file}:{}", self.line)?,
            None => write!(f, "(line {})", self.line)?,
        }
        write!(f, ": {}", self.message)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_visibility_round_trips_and_reports_whether_it_is_public() {
        let limited = |limit: &str| Visibility::Restricted(limit.to_string());
        for (visibility, written, is_public) in [
            (Visibility::Public, "pub ", true),
            (limited("(crate)"), "pub(crate) ", true),
            (limited("(in crate::a)"), "pub(in crate::a) ", true),
            (Visibility::Private, "", false),
        ] {
            assert_eq!(visibility.to_string(), written);
            assert_eq!(visibility.is_public(), is_public, "{written}");
        }
    }

    #[test]
    fn qualifiers_are_written_in_the_order_rust_requires() {
        for (is_const, is_async, is_unsafe, written) in [
            (false, false, false, ""),
            (true, false, false, "const "),
            (false, true, false, "async "),
            (false, false, true, "unsafe "),
            (true, true, false, "const async "),
            (true, false, true, "const unsafe "),
            (false, true, true, "async unsafe "),
            (true, true, true, "const async unsafe "),
        ] {
            let qualifiers = Qualifiers {
                is_const,
                is_async,
                is_unsafe,
            };
            assert_eq!(qualifiers.to_string(), written);
        }
    }

    #[test]
    fn an_effect_is_parsed_from_the_name_it_is_written_with() {
        for name in [
            "Console", "FS", "Clock", "Net", "STM", "Async", "Blocking", "Alloc",
        ] {
            let effect = Effect::parse(name);
            assert!(!matches!(effect, Effect::Custom(_)), "{name}");
            assert_eq!(effect.to_string(), name);
        }
        assert_eq!(Effect::parse("Fs"), Effect::Fs);
        assert_eq!(Effect::parse("Stm"), Effect::Stm);
        assert_eq!(Effect::parse("Mine").to_string(), "Mine");
    }

    const IMPLICIT: [(ImplicitEffect, &str, bool); 6] = [
        (ImplicitEffect::Env, "Env", true),
        (ImplicitEffect::Process, "Process", true),
        (ImplicitEffect::Thread, "Thread", true),
        (ImplicitEffect::Random, "Random", false),
        (ImplicitEffect::Static, "Static", false),
        (ImplicitEffect::Ffi, "Ffi", false),
    ];

    const BUILT_IN: [&str; 8] = [
        "Console", "FS", "Clock", "Net", "STM", "Async", "Blocking", "Alloc",
    ];

    #[test]
    fn an_effect_assigned_by_rsfx_differs_from_an_effect_of_the_program() {
        for (implicit, name, is_external_io) in IMPLICIT {
            let effect = Effect::from(implicit);
            assert_eq!(effect, Effect::Implicit(implicit));
            assert_eq!(effect.to_string(), name);
            // A written name is an effect of the program until names are resolved.
            assert_eq!(Effect::parse(name), Effect::Custom(Word::from_source(name)));
            assert_eq!(Effect::of_rsfx(name), Some(effect.clone()));
            assert_ne!(effect, Effect::Custom(Word::from_source(name)));
            assert_eq!(effect.is_external_io(), is_external_io, "{name}");
            // An effect of the program with that name is classified the same way.
            let own = Effect::Custom(Word::from_source(name));
            assert_eq!(own.is_external_io(), is_external_io, "{name}");
        }
    }

    #[test]
    fn an_effect_of_the_program_differs_from_a_built_in_one_of_the_same_name() {
        for name in BUILT_IN {
            let built_in = Effect::parse(name);
            let own = Effect::Custom(Word::from_source(name));
            assert_ne!(own, built_in, "{name}");
            assert!(own.has_name_of(&built_in), "{name}");
            assert!(built_in.has_name_of(&built_in), "{name}");
            assert_eq!(own.is_external_io(), built_in.is_external_io(), "{name}");
        }
        assert!(Effect::Custom(Word::from_source("Fs")).has_name_of(&Effect::Fs));
        assert!(!Effect::Custom(Word::from_source("Mine")).has_name_of(&Effect::Fs));
        assert!(!Effect::Clock.has_name_of(&Effect::Fs));
    }

    #[test]
    fn effects_are_ordered_by_name_and_equal_only_to_themselves() {
        let own = |name: &str| Effect::Custom(Word::from_source(name));
        let ordered = [
            Effect::Console,
            own("Console"),
            Effect::Fs,
            own("FS"),
            own("Fs"),
            Effect::Clock,
            own("Clock"),
            Effect::Net,
            Effect::Stm,
            Effect::Async,
            Effect::Blocking,
            Effect::Alloc,
            own("Audit"),
            Effect::from(ImplicitEffect::Env),
            own("Env"),
            own("Mine"),
        ];
        for (at, one) in ordered.iter().enumerate() {
            for (of, other) in ordered.iter().enumerate() {
                assert_eq!(one.cmp(other), at.cmp(&of), "{one:?} {other:?}");
                assert_eq!(one == other, at == of, "{one:?} {other:?}");
            }
        }
    }
}
