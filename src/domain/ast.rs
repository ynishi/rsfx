use std::borrow::Cow;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::ops::Range;

use serde::{Deserialize, Serialize};

use crate::domain::code::{Code, RsfxCode};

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

/// A doc comment as it is written (`///`, `//!`, `/** */` or `/*! */`), which may take several
/// lines, and the line it starts on.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DocComment {
    pub text: String,
    pub span: Span,
}

/// An outer attribute (`#[must_use]`) as it is written, and the line it starts on.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Attr {
    pub text: String,
    pub span: Span,
    /// Written as `#![...]` at the start of a function body.
    pub is_inner: bool,
}

impl Attr {
    /// `#[property]`, with options or without: `rsfx test` tries the function.
    pub fn is_property(&self) -> bool {
        !self.is_inner && self.text.trim().starts_with("#[property")
    }

    /// `#[no_alloc]`: what it marks allocates nothing on the heap.
    pub fn is_no_alloc(&self) -> bool {
        !self.is_inner && self.text.trim() == "#[no_alloc]"
    }

    /// `#[no_swallow]`: silent error-discarding patterns on `Result` are rejected statically.
    pub fn is_no_swallow(&self) -> bool {
        !self.is_inner && self.text.trim() == "#[no_swallow]"
    }

    /// `#[no_wildcard_match]`: a catch-all `match` arm that hides variants of an enum of the
    /// program is rejected statically.
    pub fn is_no_wildcard_match(&self) -> bool {
        !self.is_inner && self.text.trim() == "#[no_wildcard_match]"
    }

    /// `#[test]`: the function is there for `cargo test`.
    pub fn is_test(&self) -> bool {
        self.text.trim() == "#[test]"
    }
}

/// The names of the values of an enum, for reading and for writing. The first name of a value is
/// the one it is written with. A value that is not in the table does not compile.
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
                    $(Self::$other(name) => name,)?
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
    } or Custom and Given
}

names! {
    Given {
        Env => "Env",
        Process => "Process",
        Thread => "Thread",
        Random => "Random",
        Static => "Static",
        Ffi => "Ffi",
    }
}

/// An effect that is not built in, but that rsfx itself says something has: a call of the standard
/// library, the use of a shared `static`, a foreign function. It is an [`Effect::Given`], which no
/// effect of the program stands for, whatever its name is.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Given {
    Env,
    Process,
    Thread,
    Random,
    Static,
    Ffi,
}

impl Given {
    /// See [`Effect::is_external_io`]. `Random` and `Static` read and write nothing outside of the
    /// program. What is behind an `Ffi` is not known, and may as well be a pure function.
    fn is_external_io(self) -> bool {
        match self {
            Self::Env | Self::Process | Self::Thread => true,
            Self::Random | Self::Static | Self::Ffi => false,
        }
    }
}

impl From<Given> for Effect {
    fn from(given: Given) -> Self {
        Self::Given(given)
    }
}

/// First-class effect tracked in function signatures (`with { Console, FS, ... }`).
///
/// An effect of rsfx (a built-in one, or a [`Given`]) and one of the program are two, also where
/// they have one name: with an `#[effect] trait Clock`, the calls on that trait do not let a
/// function read the clock of the standard library.
/// [`effect_names`](crate::domain::effect_names) says which of them a written name stands for.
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
    Given(Given),
    /// One of the program: an `#[effect]` it declares, a type parameter of a function, or a name
    /// that is not settled yet.
    Custom(String),
}

impl Effect {
    /// The built-in effect of this name, or else a custom one. This reads what is written: the
    /// name of a [`Given`] stays custom, too, as an alias of that name comes before it.
    pub fn parse(name: &str) -> Self {
        Self::from_name(name).unwrap_or_else(|| Self::Custom(name.to_string()))
    }

    /// The effect of rsfx that has this name, built in or a [`Given`].
    pub fn of_rsfx(name: &str) -> Option<Self> {
        Self::from_name(name).or_else(|| Given::from_name(name).map(Self::from))
    }

    /// Whether it is this built-in effect, or one of the program that has its name: a rule that
    /// forbids something holds for both.
    pub fn has_name_of(&self, built_in: &Effect) -> bool {
        match self {
            Self::Custom(name) => Self::from_name(name).as_ref() == Some(built_in),
            Self::Console
            | Self::Fs
            | Self::Clock
            | Self::Net
            | Self::Stm
            | Self::Async
            | Self::Blocking
            | Self::Alloc
            | Self::Given(_) => self == built_in,
        }
    }

    /// Whether it is known to reach outside of the program, which a transaction (`STM`) cannot
    /// take back. One of the program says what the effect of rsfx of its name does.
    pub fn is_external_io(&self) -> bool {
        match self {
            Self::Console | Self::Fs | Self::Net | Self::Blocking => true,
            Self::Given(given) => given.is_external_io(),
            Self::Custom(name) => Self::of_rsfx(name).is_some_and(|of| of.is_external_io()),
            Self::Clock | Self::Stm | Self::Async | Self::Alloc => false,
        }
    }

    pub fn capability_param_name(&self) -> String {
        format!("__eff_{self}")
    }

    /// One number for each variant, the built-in ones in the order of their table.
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
            Self::Given(_) => 8,
            Self::Custom(_) => 9,
        }
    }
}

/// By the built-in effect whose name it has (the others come behind all of these), then by name,
/// and then by whose it is. A set of effects is in this order, and so are the capabilities of a
/// function: whether a name is of the program does not move it.
impl Ord for Effect {
    fn cmp(&self, other: &Self) -> Ordering {
        let key = |effect: &Self| {
            let built_in = Self::from_name(effect.name());
            built_in.map_or(usize::MAX, |built_in| built_in.variant())
        };
        key(self)
            .cmp(&key(other))
            .then_with(|| self.name().cmp(other.name()))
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
    pub from: String,
    pub to: String,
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
    /// What is written beside the name. `None`: a plain name. `[*]` is the same as no grade, and
    /// is no mark.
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

/// What is written beside the name of an effect.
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
            Self::Step(step) => write!(f, "({} -> {})", step.from, step.to),
        }
    }
}

/// The marks of one entry: at least one, `mut` first, then the grade, then the transition, in
/// whatever order the last two are written.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Marks {
    first: Mark,
    more: Vec<Mark>,
}

impl Marks {
    /// The marks, in that order.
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
    pub name: String,
    pub effects: EffectSet,
    /// The names in it that are refused, each with its [`Why`].
    pub unresolved: Vec<UnresolvedEffect>,
    /// The names in it that are written with a path and stand for an alias.
    pub alias_uses: Vec<AliasUse>,
    pub span: Span,
}

/// A name in a `with` or in an alias that is written with a path (`with crate::low::A`) and stands
/// for an alias: [`deps`](crate::domain::deps) holds the path to `#[deps(..)]`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AliasUse {
    /// The name as it is written.
    pub written: String,
    /// The module that declares the alias it stands for.
    pub module: String,
}

/// A name in a `with`, an `#[allow_effects(..)]` or an alias that stands for no effect and no one
/// alias, or is an alias written with a mark, as [`effect_names`](crate::domain::effect_names)
/// settled it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnresolvedEffect {
    pub name: String,
    pub why: Why,
}

/// Why a name is refused: it gave no effect, or is an alias written with a mark.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Why {
    /// No effect and no alias has this name.
    Unknown,
    /// Aliases of more than one module have it: their paths, sorted.
    Ambiguous(Vec<String>),
    /// One module declares the alias more than once, and not the same each time.
    Twice(String),
    /// The alias this name stands in is a part of what the name stands for.
    Circular,
    /// `with Store`, where `Store` is an effect: what to write in the braces instead.
    NotAnAlias(String),
    /// `with { ports::Store }`, where `Store` is an effect: it is written without its path.
    PathToEffect(String),
    /// A type parameter of the `impl` or the trait: only one of the function can be an effect.
    ParamOfBlock,
    /// `with { Store<u64> }`.
    TypeArguments,
    /// `with { Io[1] }`, where `Io` is an alias.
    Marked(Marks),
    /// Said at another place: at the alias, or at a module that could not be read.
    SaidElsewhere,
}

impl Why {
    /// What is wrong with `name`, to stand behind that something names it. `None`: it is said at
    /// another place.
    pub fn said(&self, name: &str) -> Option<String> {
        let short = name.rsplit_once("::").map_or(name, |(_, short)| short);
        Some(match self {
            Self::Unknown => format!(
                "which is no effect and no alias: declare it with `#[effect]`, or as `type {short} = {{ .. }};`"
            ),
            Self::Ambiguous(modules) => {
                let listed: Vec<String> = modules.iter().map(|path| format!("`{path}`")).collect();
                let listed = listed.join(", ");
                let one = modules.first().map_or("", String::as_str);
                format!("which is an alias of {listed}: write its path, such as `{one}::{short}`")
            }
            Self::Twice(path) => format!(
                "which is declared more than once, as `{path}`, and not the same each time: keep one of them"
            ),
            Self::Circular => {
                "which is an alias that leads back to the one it stands in: take it out of one of them"
                    .to_string()
            }
            Self::NotAnAlias(written) => {
                format!("which is an effect, and no alias: write it as `with {{ {written} }}`")
            }
            Self::PathToEffect(effect) => format!(
                "which is an effect: write it as `{effect}`, without its path (`use` brings it here)"
            ),
            Self::ParamOfBlock => {
                "which is a type parameter of the `impl` or trait it is in: only one of the function can be an effect"
                    .to_string()
            }
            Self::TypeArguments => {
                "which has type arguments: neither an effect nor an alias takes any".to_string()
            }
            Self::Marked(marks) => {
                let listed: Vec<String> = marks.iter().map(|mark| format!("`{mark}`")).collect();
                let listed = listed.join(", ");
                format!(
                    "which is an alias, and an alias takes no mark ({listed}): leave it out here, and write it at the effects in `type {short} = {{ .. }};`"
                )
            }
            Self::SaidElsewhere => return None,
        })
    }
}

/// Contract clause attached to a function (`requires` / `ensures` / `covers`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Contract {
    pub kind: ContractKind,
    pub expr: String,
    pub span: Span,
    /// Told of the whole program at once, by [`old::resolve`](crate::domain::old::resolve).
    #[serde(skip)]
    pub olds: Olds,
}

impl Contract {
    /// Its values from before the call, in the order they stand. One that is misused has none.
    pub fn before(&self) -> &[Old] {
        match &self.olds {
            Olds::Before(all) => all,
            Olds::Misused(_) => &[],
        }
    }

    /// The expression for who asks what it speaks of, and not when: an `old(..)` is there as what is
    /// in it. The word is blank, and a comma behind what is in it (which would make a tuple of it), so
    /// that all the rest stands where it stood.
    pub fn read_through(&self) -> Cow<'_, str> {
        let mut text = Cow::Borrowed(self.expr.as_str());
        for old in self.before() {
            let word = old.whole.start..old.whole.start + Old::WORD.len();
            let behind = old.inner.end..old.whole.end;
            let text = text.to_mut();
            text.replace_range(word, &" ".repeat(Old::WORD.len()));
            let without = text[behind.clone()].replace(',', " ");
            text.replace_range(behind, &without);
        }
        text
    }
}

/// What the `old(..)`s of a contract stand for.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Olds {
    /// Each a value from before the call, in the order they stand. Of most contracts there is none.
    Before(Vec<Old>),
    /// One cannot stand for such a value.
    Misused(Misused),
}

impl Default for Olds {
    fn default() -> Self {
        Self::Before(Vec::new())
    }
}

/// An `old(..)`: where it stands in the text of its contract, and what is in its parentheses.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Old {
    pub whole: Range<usize>,
    /// From behind the `(` to the end of the expression: a comma behind that is not in it.
    pub inner: Range<usize>,
}

impl Old {
    pub const WORD: &'static str = "old";
}

/// Why an `old(..)` cannot stand for a value from before the call.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Misused {
    InRequires,
    /// It speaks of `result`.
    OfResult,
    InAnother,
    /// Not one expression is in its parentheses.
    NotOne,
    /// It speaks of this name, which the contract itself binds outside of it.
    OfBound(String),
    /// It stands among the arguments of this macro, which cannot be read.
    InMacro(String),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ContractKind {
    Requires,
    Ensures,
    /// No promise to who calls it: what `rsfx test` has to come to at least once.
    Covers,
}

impl ContractKind {
    pub const ALL: [Self; 3] = [Self::Requires, Self::Ensures, Self::Covers];

    /// The word a clause of this kind starts with.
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
    pub name: String,
    pub generics: String,
    pub takes_mut: bool,
    pub return_type: Option<String>,
    pub transition: Option<StateTransition>,
    /// What its handlers are given beside their arguments (`with { .. }`).
    pub effects: EffectSet,
    /// The names of its `with` clauses without braces, until they are settled.
    pub effect_aliases: Vec<String>,
    /// The names of its `with` that are refused, each with its [`Why`].
    pub unresolved: Vec<UnresolvedEffect>,
    /// The names of its `with` that are written with a path and stand for an alias.
    pub alias_uses: Vec<AliasUse>,
    /// Where in `raw_trait` the capabilities go: the `)` of its parameters.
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
    pub name: String,
    /// The trait as Rust, with blanks in place of what only rsfx reads.
    pub raw_trait: String,
    pub methods: Vec<EffectMethod>,
    /// The lines of `raw_trait` (the first is 0) that start with the blanks a mark of rsfx left,
    /// and the empty lines that follow one it left empty.
    pub blanked: BTreeSet<usize>,
    pub span: Span,
}

/// A struct rsfx knows more of: a linear resource (`#[linear] struct Name { ... }`), or one that
/// holds ports (`#[effect] struct Name { ... }`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StructDecl {
    pub docs: Vec<DocComment>,
    pub name: String,
    pub raw_struct: String,
    /// As in [`EffectTraitDecl`], for the lines of `raw_struct`.
    pub blanked: BTreeSet<usize>,
    pub span: Span,
}

/// What a `#[linear(..)]` says of its struct, beside that each value is used once.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct LinearMark {
    /// `or_error`: a proof, which may be dropped where the function leaves by an error.
    pub or_error: bool,
    /// `ghost`: a value of it holds nothing at run time (see [`ghost`](crate::domain::ghost)).
    pub ghost: bool,
}

impl EffectMethod {
    /// The names of its type parameters.
    pub fn type_params(&self) -> Vec<String> {
        type_params_in(&self.generics)
    }
}

/// The names of the type parameters in a `<..>`.
fn type_params_in(generics: &str) -> Vec<String> {
    // One that cannot be read is said by rustc.
    syn::parse_str::<syn::Generics>(generics)
        .map(|generics| param_names(&generics))
        .unwrap_or_default()
}

pub fn param_names(generics: &syn::Generics) -> Vec<String> {
    let params = generics.type_params();
    params.map(|param| param.ident.to_string()).collect()
}

/// Who may name an item, as it is written.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub enum Visibility {
    #[default]
    Private,
    /// `pub`
    Public,
    /// `pub(..)`, with what stands behind the `pub`: `(crate)`, `(in crate::a)`.
    Limited(String),
}

impl Visibility {
    /// Whether it says `pub`: `pub(crate)`, `pub(super)` and `pub(self)` count as public, too.
    pub fn is_public(&self) -> bool {
        match self {
            Self::Private => false,
            Self::Public | Self::Limited(_) => true,
        }
    }
}

/// The text of the head, with a space behind it, or nothing.
impl fmt::Display for Visibility {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Private => Ok(()),
            Self::Public => f.write_str("pub "),
            Self::Limited(limit) => write!(f, "pub{limit} "),
        }
    }
}

/// The words between the visibility of a function and its `fn`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Qualifiers {
    pub is_const: bool,
    pub is_async: bool,
    pub is_unsafe: bool,
}

/// The words in the order Rust takes them, each with a space behind it.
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
    /// The inner doc comments at the start of the body, which has blanks in their place.
    pub inner_docs: Vec<DocComment>,
    /// Its attributes (`#[must_use]`, ...), passed through to Rust. Behind the outer ones are the
    /// inner ones of the body, which has blanks in their place, as outer ones.
    pub attrs: Vec<Attr>,
    pub visibility: Visibility,
    pub qualifiers: Qualifiers,
    pub name: String,
    pub generics: String,
    pub params: String,
    pub return_type: Option<String>,
    pub effects: EffectSet,
    /// Whether it has a `with`: without one, the ports among its parameters say its effects.
    pub declares: bool,
    /// The names of its `with` clauses without braces, until they are settled.
    pub effect_aliases: Vec<String>,
    /// The names of its `with` that are refused, each with its [`Why`].
    pub unresolved: Vec<UnresolvedEffect>,
    /// The names of its `with` that are written with a path and stand for an alias.
    pub alias_uses: Vec<AliasUse>,
    pub contracts: Vec<Contract>,
    pub body: String,
    /// The line the `(` of the parameters is on.
    pub params_span: Span,
    /// The line the type behind the `->` starts on (that of the head, where there is none).
    pub return_span: Span,
    /// The line of a `where` that stands apart from the type that is returned: with no type before
    /// it, or behind a clause of the head. `None` also where the `where` is read as part of the
    /// type, whose lines it then has.
    pub where_span: Option<Span>,
    /// The line the body's `{` is on (a header may take several lines).
    pub body_span: Span,
    /// The line the head starts on, behind the attributes.
    pub head_span: Span,
    /// The line of the first attribute, or of the head; its doc comments stand before it.
    pub span: Span,
}

/// `impl Type { ... }` whose methods may declare effects and contracts, or an
/// `impl Trait for Type { ... }` that uses what only rsfx reads.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImplBlock {
    pub docs: Vec<DocComment>,
    /// The inner doc comments that stand before the members.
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
    /// One member as it is written, or all those that a macro makes in its place.
    pub text: String,
    /// The name of the macro of the program that makes it, as [`Item::RawRust`] has it.
    pub made_by: Option<String>,
    pub span: Span,
}

/// A field that `#[seal_fields(..)]` names: `ast::Attr::text`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SealedField {
    /// The path of its struct, as seen from inside of the module.
    pub of: Vec<String>,
    pub field: String,
}

/// Architecture-level contract attached to a `mod` declaration:
/// `#[allow_effects(...)]`, `#[deps(...)]`, `#[seal_fields(...)]`, and `#[require_contracts]`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ModuleContract {
    pub allow_effects: Option<EffectSet>,
    /// The names of `#[allow_effects(..)]` that are refused, each with its [`Why`].
    pub unresolved: Vec<UnresolvedEffect>,
    pub allowed_deps: Option<BTreeSet<String>>,
    pub owns: Option<BTreeSet<String>>,
    pub require_contracts: bool,
    pub no_alloc: bool,
    pub no_swallow: bool,
    pub no_wildcard_match: bool,
    /// What each `#[seal_fields(..)]` names, or what is wrong with it.
    pub seal_fields: Vec<Result<Vec<SealedField>, String>>,
}

/// Top-level item in an `.rsfx` source file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Item {
    ModDecl {
        docs: Vec<DocComment>,
        attrs: String,
        visibility: Visibility,
        name: String,
        contract: ModuleContract,
        /// Why the file it names was not read, where it was looked for.
        missing: Option<String>,
        span: Span,
    },
    ModInline {
        docs: Vec<DocComment>,
        attrs: String,
        visibility: Visibility,
        name: String,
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
        /// As in [`EffectTraitDecl`], for the lines of `text`.
        blanked: BTreeSet<usize>,
        /// The name of the macro of the program whose call it stands in the place of: the
        /// outermost one. Only [`expanded`](crate::domain::macros::expanded) makes such an item.
        made_by: Option<String>,
        span: Span,
    },
}

/// `#[mock(Store, Clock)]` on a type: `rsfx test` makes values of it to handle these effects.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MockDecl {
    pub ty: String,
    pub of: MockOf,
    /// The `#[cfg(..)]` of the type.
    pub cfg: String,
    pub span: Span,
}

/// What a `#[mock(..)]` names.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MockOf {
    /// `#[mock]` or `#[mock()]`.
    Nothing,
    /// At least one: no name at all is `Nothing`.
    Effects(Vec<String>),
    /// It cannot be read: what is wrong with it.
    Malformed(String),
}

impl MockOf {
    /// The names of `Effects`, and nothing of the other two.
    pub fn effects(&self) -> &[String] {
        match self {
            Self::Effects(names) => names,
            Self::Nothing | Self::Malformed(_) => &[],
        }
    }
}

/// Parsed `.rsfx` compilation unit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Program {
    /// The file it was read from (`None`: the one of the module it stands in).
    pub file: Option<String>,
    pub items: Vec<Item>,
    /// The types marked `#[mock(..)]`. The mark itself is taken out of the text of the item.
    pub mocks: Vec<MockDecl>,
    /// The effects of rsfx whose name an `#[effect]` of the program has, each with that name, as
    /// [`effect_names`](crate::domain::effect_names) found them in the whole program. The root
    /// alone holds them: the program of a module has none.
    pub taken: BTreeMap<Effect, String>,
}

impl FnDecl {
    /// Its attributes as one text, one behind the other, for who reads them as Rust.
    pub fn attr_text(&self) -> String {
        let texts: Vec<&str> = self.attrs.iter().map(|attr| attr.text.as_str()).collect();
        texts.join("\n")
    }

    /// The names of its type parameters.
    pub fn type_params(&self) -> Vec<String> {
        type_params_in(&self.generics)
    }

    /// What it promises, or asks of who calls it.
    pub fn promises(&self) -> impl Iterator<Item = &Contract> {
        self.contracts.iter().filter(|one| match one.kind {
            ContractKind::Requires | ContractKind::Ensures => true,
            ContractKind::Covers => false,
        })
    }

    /// Whether `rsfx test` tries it also where it is no `#[property]`: it says something of what
    /// it does.
    pub fn is_tried(&self) -> bool {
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
    /// The `.rsfx` file the line is in (`None`: the program was not read from one).
    pub file: Option<String>,
    pub line: usize,
    pub about: About,
}

/// What a diagnostic is about: whether it holds of a program that says it only in some of the ways
/// its `#[cfg(..)]`s can go.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum About {
    /// What the code does: what is wrong in one way is wrong.
    #[default]
    Code,
    /// A name that leads to nothing, in what rsfx alone reads. It is misspelled where it does so
    /// in every way.
    Name,
    /// Something that is not needed. It is, if one way needs it.
    Need,
}

impl Diagnostic {
    /// One of rsfx: its code says how grave it is.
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

    /// An error with a code that is not one of rsfx (see [`Code::Other`]).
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
    fn a_visibility_is_written_as_it_was_and_says_whether_it_is_public() {
        let limited = |limit: &str| Visibility::Limited(limit.to_string());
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
    fn qualifiers_are_written_in_the_order_rust_takes_them() {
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
    fn an_effect_is_read_by_the_name_it_is_written_with() {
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

    const GIVEN: [(Given, &str, bool); 6] = [
        (Given::Env, "Env", true),
        (Given::Process, "Process", true),
        (Given::Thread, "Thread", true),
        (Given::Random, "Random", false),
        (Given::Static, "Static", false),
        (Given::Ffi, "Ffi", false),
    ];

    const BUILT_IN: [&str; 8] = [
        "Console", "FS", "Clock", "Net", "STM", "Async", "Blocking", "Alloc",
    ];

    #[test]
    fn what_rsfx_gives_is_no_effect_of_the_program() {
        for (given, name, is_external_io) in GIVEN {
            let effect = Effect::from(given);
            assert_eq!(effect, Effect::Given(given));
            assert_eq!(effect.to_string(), name);
            // What is written stays of the program until its names are settled.
            assert_eq!(Effect::parse(name), Effect::Custom(name.to_string()));
            assert_eq!(Effect::of_rsfx(name), Some(effect.clone()));
            assert_ne!(effect, Effect::Custom(name.to_string()));
            assert_eq!(effect.is_external_io(), is_external_io, "{name}");
            // One of the program of that name says the same.
            let own = Effect::Custom(name.to_string());
            assert_eq!(own.is_external_io(), is_external_io, "{name}");
        }
    }

    #[test]
    fn an_effect_of_the_program_has_the_name_of_a_built_in_one_and_is_another() {
        for name in BUILT_IN {
            let built_in = Effect::parse(name);
            let own = Effect::Custom(name.to_string());
            assert_ne!(own, built_in, "{name}");
            assert!(own.has_name_of(&built_in), "{name}");
            assert!(built_in.has_name_of(&built_in), "{name}");
            assert_eq!(own.is_external_io(), built_in.is_external_io(), "{name}");
        }
        assert!(Effect::Custom("Fs".to_string()).has_name_of(&Effect::Fs));
        assert!(!Effect::Custom("Mine".to_string()).has_name_of(&Effect::Fs));
        assert!(!Effect::Clock.has_name_of(&Effect::Fs));
    }

    #[test]
    fn effects_are_in_the_order_of_their_names_and_equal_only_to_themselves() {
        let own = |name: &str| Effect::Custom(name.to_string());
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
            Effect::from(Given::Env),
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
