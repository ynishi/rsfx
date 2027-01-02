//! Local type inference for function bodies: the types of method receivers, as far as they can be
//! inferred without the compiler, through patterns, closures, iterators and the containers of the
//! standard library.
//!
//! The checks of effects and linear values have their own analysis (`flow`), which does not look
//! inside containers and asks this module where linear values may be. This module only infers
//! types, and `None` (unknown) is a valid result.
//!
//! It also tells which names of a body refer to a variable ([`BodyTypes::names`]). The code that a
//! macro call generates is read in the place of the call by [`infer_expanded`]. A call whose code
//! does not fit there has a text of its own, which [`infer_call`] reads from what is around the
//! call ([`Around`]).

mod bindings;
mod calls;
mod expressions;
mod items;
mod macro_calls;
mod merge;
mod resolve;
mod std_methods;

use std::collections::{BTreeMap, BTreeSet, HashMap};

use proc_macro2::Span;
use syn::Expr;
use syn::spanned::Spanned;

use crate::domain::ast::FnDecl;
use crate::domain::body::{Body, parse_body};
use crate::domain::expanded_body::{ExpandedBody, SourceMap, ident_tokens};
use crate::domain::generated_items::CodeText;
use crate::domain::macros::{MacroId, Origin};
use crate::domain::no_alloc::uses_and_names;
use crate::domain::scopes::{Scopes, ScopesAround, TextId};
use crate::domain::symbols::{
    ARRAY, Found, Imports, Placed, Receiver, SLICE, Symbols, Ty, params_of,
};
use crate::domain::word::Word;

use bindings::at;
use merge::{Joined, known};

pub(crate) use bindings::innermost_variable;
pub use bindings::member;
pub(crate) use macro_calls::macros_of_text;
pub use std_methods::{inserted_type_args, is_inserting, is_std, iteration_item};

/// The return types of the functions of the program.
pub trait ReturnTypes {
    fn of_path(
        &self,
        found: &[Found],
        owner: Option<&Ty>,
        bounds: &HashMap<Word, Ty>,
    ) -> Option<Ty>;
    fn of_method(&self, on: &Ty, name: &Word) -> Option<Ty>;
}

/// What a name of one segment is, where it refers to no item.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NameUse {
    /// It refers to a variable or a parameter.
    Variable(Certainty),
    /// A pattern binds it.
    Binding,
    /// The name of a named argument of a macro: `width` in `format!("{width}", width = 3)`.
    Label,
}

/// How certain it is that a name is bound as a variable.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Certainty {
    Certain,
    /// It is among tokens after a `let`, a `for` or a `|` in the arguments of a macro that are no
    /// expressions. A call of it may still be of a function.
    Guessed,
}

impl Certainty {
    /// Whether the name is to be read as the variable, where it is called or not.
    pub fn is_variable(self, is_called: bool) -> bool {
        match self {
            Self::Certain => true,
            Self::Guessed => !is_called,
        }
    }
}

impl NameUse {
    /// How certain it is that the name refers to no item.
    pub fn certainty(self) -> Certainty {
        match self {
            Self::Variable(certainty) => certainty,
            Self::Binding | Self::Label => Certainty::Certain,
        }
    }
}

/// What binds a variable. It tells apart two variables of one name.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Binding {
    /// The token at this position of this text: of a body, also in the code of a macro there, or of
    /// the code of a call that stays there.
    Token(TextId, usize),
    /// The head of the function, which has only one variable of a name.
    Param(Word),
}

/// A variable in scope at a macro call.
#[derive(Debug, Clone)]
pub struct Variable {
    pub name: Word,
    /// `None`: it is not known which token binds it.
    pub binding: Option<Binding>,
    pub certainty: Certainty,
    pub ty: Option<Ty>,
}

/// The names among some tokens that refer to a variable in scope around them, by their position.
pub type Passed = BTreeMap<usize, Variable>;

/// What is known around a macro call, or around a piece in the text of a call.
#[derive(Clone, Default)]
pub(crate) struct Around {
    /// The variables that the arguments name: by their position in the text with the call, and for a
    /// piece by the number of the argument.
    pub(crate) variables: Passed,
    pub(crate) scopes: ScopesAround,
    /// The type that `Self` refers to.
    pub(crate) owner: Option<Ty>,
    pub(crate) bounds: HashMap<Word, Ty>,
    /// [`Inferrer::params`]
    pub(crate) params: Vec<(Word, usize)>,
}

/// What the rules of a macro name that is known where it is defined, by their position in the rules.
#[derive(Clone, Default)]
pub(crate) struct AroundMacro {
    /// The variables around it.
    pub(crate) variables: Passed,
    /// [`BodyTypes::names`]
    pub(crate) names: BTreeMap<usize, NameUse>,
    /// [`BodyTypes::receivers`]
    pub(crate) receivers: BTreeMap<usize, Ty>,
}

/// The same for the macros that the texts of calls define. They are also in scope after such a call,
/// and so for the code of the calls that follow it.
pub(crate) type AroundMacros = BTreeMap<MacroId, AroundMacro>;

/// The inferred types of a body, and which of its names refer to variables.
#[derive(Default)]
pub struct BodyTypes {
    /// The receiver type of each method call, keyed by the position of the method name.
    pub receivers: BTreeMap<usize, Ty>,
    /// The names of one segment that refer to no item, keyed by their position. A name that is not
    /// here refers to an item, or was not read.
    pub names: BTreeMap<usize, NameUse>,
    /// What binds the variable of each [`NameUse::Variable`], as far as it is known.
    pub bindings: BTreeMap<usize, Binding>,
    /// The variables in scope at each macro call that its arguments name, keyed by the position of
    /// its `!`, and those at each `macro_rules!` that its rules name, by the position of its name.
    pub given: BTreeMap<usize, Passed>,
    /// What is around each call that stays although its code is known, by the position of its `!`. A
    /// call in a pattern or in a type is not here.
    pub(crate) calls: BTreeMap<usize, Around>,
    exprs: HashMap<(usize, usize), Ty>,
    pats: HashMap<(usize, usize), Ty>,
}

impl BodyTypes {
    pub fn expr(&self, expr: &Expr) -> Option<&Ty> {
        self.exprs.get(&range_of(expr))
    }

    /// The type of the value that a pattern matches.
    pub fn pat(&self, span: Span) -> Option<&Ty> {
        self.pats.get(&at(span))
    }
}

/// The range of an expression. To ask it for its span reads all of its tokens: for each part of a
/// long sum or chain, that takes too long.
fn range_of(expr: &Expr) -> (usize, usize) {
    let mut first = expr;
    loop {
        first = match first {
            Expr::Binary(both) if both.attrs.is_empty() => &both.left,
            Expr::Call(call) if call.attrs.is_empty() => &call.func,
            Expr::MethodCall(call) if call.attrs.is_empty() => &call.receiver,
            _ => break,
        };
    }
    let mut last = expr;
    while let Expr::Binary(both) = last {
        last = &both.right;
    }
    let end = match last {
        Expr::Call(call) => call.paren_token.span.close().byte_range().end,
        Expr::MethodCall(call) => call.paren_token.span.close().byte_range().end,
        _ => at(last.span()).1,
    };
    (at(first.span()).0, end)
}

/// The names that the `use`s in a body import.
pub fn uses_in(func: &FnDecl) -> Imports {
    let mut uses = Imports::default();
    // A body that cannot be parsed is reported elsewhere.
    if let Ok(tokens) = func.body.parse() {
        uses_and_names(tokens, &mut uses, &mut BTreeSet::new());
    }
    uses
}

/// Infers the types in a piece of code of the program.
pub fn infer_types(placed: &Placed<'_>, symbols: &Symbols, returns: &dyn ReturnTypes) -> BodyTypes {
    let func = &*placed.func;
    // A body that cannot be parsed is reported elsewhere.
    let Ok(body) = parse_body(&func.body, func.body_span.line) else {
        return BodyTypes::default();
    };
    let text = CodeText::of(placed, symbols);
    infer_in(&body, (text, None), placed, symbols, returns)
}

/// Infers the types in a piece of code of the program, with those in the code that its macro calls
/// generate. As in rustc, a name refers only to a variable that a token of the same [`Origin`]
/// binds, or for a name in the rules of a macro of the body, to one that is in scope where the
/// macro is defined.
pub fn infer_expanded(
    code: &ExpandedBody,
    placed: &Placed<'_>,
    symbols: &Symbols,
    returns: &dyn ReturnTypes,
) -> BodyTypes {
    let text = (code.text(), Some(&code.map));
    infer_in(&code.body, text, placed, symbols, returns)
}

/// `text` is that of the body, with its source map if it is an [`ExpandedBody`].
fn infer_in(
    body: &Body,
    text: (CodeText, Option<&SourceMap>),
    placed: &Placed<'_>,
    symbols: &Symbols,
    returns: &dyn ReturnTypes,
) -> BodyTypes {
    let (text, map) = text;
    let params = params_of(&placed.func);
    let mut bounds = placed.bounds.clone();
    bounds.extend(params.bounds);
    let type_params = placed.type_params.iter().chain(&params.type_params);
    let mut inferrer = Inferrer {
        module: &placed.module,
        owner: placed.owner_type(),
        params: type_params.map(|name| (name.clone(), 0)).collect(),
        bounds,
        scopes: Scopes::new(symbols, &placed.module, text),
        symbols,
        returns,
        map: None,
        values: None,
        vars: Vec::new(),
        macros: BTreeMap::new(),
        late: Vec::new(),
        targets: Vec::new(),
        reading: BodyTypes::default(),
    };
    if params.receiver != Receiver::None {
        inferrer.bind_self(params.receiver == Receiver::Ref, None);
    }
    for param in &params.typed {
        let ty = inferrer.annotated(&param.ty);
        inferrer.bind(&param.pat, ty);
    }
    // The head is a text of its own: a position in it is not one in the body.
    inferrer.reading.names.clear();
    for var in &mut inferrer.vars {
        var.binding = Some(Binding::Param(var.name.clone()));
    }
    inferrer.map = map;
    inferrer.block(&body.block);
    inferrer.reading
}

/// Infers the types in the text of a call, and that of its value, from what is around the call.
/// `in_rules` are the variables that its tokens from the rules of macros name which are defined
/// outside of the text, by their position, and `values` the types of the calls that stay in it, by
/// the position of their `!`. The code of a declaration, which no variable is around, is read in the
/// same way.
pub(crate) fn infer_call(
    code: &ExpandedBody,
    around: &Around,
    in_rules: &Passed,
    scopes: Scopes<'_>,
    returns: &dyn ReturnTypes,
    values: &BTreeMap<usize, Ty>,
) -> (BodyTypes, Option<Ty>) {
    let mut scopes = scopes;
    scopes.detach();
    let mut inferrer = Inferrer {
        module: scopes.module(),
        owner: around.owner.clone(),
        params: around.params.clone(),
        bounds: around.bounds.clone(),
        symbols: scopes.symbols(),
        scopes,
        returns,
        map: Some(&code.map),
        values: Some(values),
        vars: variables_outside(code, around, in_rules),
        macros: BTreeMap::new(),
        late: Vec::new(),
        targets: Vec::new(),
        reading: BodyTypes::default(),
    };
    let ty = inferrer.root(code.root());
    (inferrer.reading, ty)
}

/// The variables that the names in the text of a call refer to outside of it. Each has the origin of
/// the name, which no token in the text binds before it.
fn variables_outside(code: &ExpandedBody, around: &Around, in_rules: &Passed) -> Vec<Var> {
    let mut names = Vec::new();
    ident_tokens(code.tokens.clone(), &mut names);
    let mut all: BTreeMap<(Word, Origin), Var> = BTreeMap::new();
    for name in names {
        let at = name.span().byte_range().start;
        let argument = code.map.around(at);
        let argument = argument.and_then(|at| around.variables.get(&at));
        let variable = argument.or_else(|| in_rules.get(&at));
        if let Some(variable) = variable
            && let Some(written) = code.map.written(at)
        {
            let origin = written.origin;
            let key = (variable.name.clone(), origin.clone());
            all.entry(key).or_insert_with(|| Var {
                name: variable.name.clone(),
                origin,
                binding: variable.binding.clone(),
                ty: variable.ty.clone(),
                certainty: variable.certainty,
            });
        }
    }
    all.into_values().collect()
}

/// The type name of an iterator whose item type is its only type argument.
pub const ITERATOR: &str = "{iterator}";
/// The type name of `a..b`. It cannot collide with a type of the program named `Range`.
pub const RANGE: &str = "{range}";
/// The result type of `collect` when no annotation names it.
pub const COLLECTED: &str = "{collected}";

/// Whether the values of a type are `Copy`, as far as the type alone shows.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Copies {
    Yes,
    No,
    Unknown,
}

/// Whether it is the name of a numeric type, `bool` or `char`.
pub fn is_primitive(name: &str) -> bool {
    is_number(name) || matches!(name, "bool" | "char")
}

/// The types that are certainly `Copy`: primitives, `&T`, `PhantomData<..>` and tuples of these.
pub fn copies(ty: &syn::Type) -> Copies {
    match ty {
        syn::Type::Reference(inner) if inner.mutability.is_some() => Copies::No,
        syn::Type::Reference(_) => Copies::Yes,
        syn::Type::Paren(inner) => copies(&inner.elem),
        syn::Type::Group(inner) => copies(&inner.elem),
        syn::Type::Tuple(tuple) => {
            let parts = tuple.elems.iter().map(copies);
            parts.fold(Copies::Yes, |all, part| match (all, part) {
                (Copies::No, _) | (_, Copies::No) => Copies::No,
                (Copies::Yes, Copies::Yes) => Copies::Yes,
                _ => Copies::Unknown,
            })
        }
        syn::Type::Path(path) if path.qself.is_none() => {
            let name = path.path.get_ident();
            let last = path.path.segments.last();
            if name.is_some_and(|name| is_primitive(Word::of(name).key()))
                || last.is_some_and(|last| Word::of(&last.ident) == "PhantomData")
            {
                Copies::Yes
            } else {
                Copies::Unknown
            }
        }
        _ => Copies::Unknown,
    }
}

/// A variable in scope.
struct Var {
    name: Word,
    /// The origin of the token that binds it.
    origin: Origin,
    /// [`Variable::binding`]
    binding: Option<Binding>,
    ty: Option<Ty>,
    certainty: Certainty,
}

struct Inferrer<'a> {
    module: &'a str,
    /// The type that `Self` refers to.
    owner: Option<Ty>,
    /// The type parameters in scope, each with the number of scopes around the item that declares
    /// it.
    params: Vec<(Word, usize)>,
    /// The trait bounding each of them that has a bound.
    bounds: HashMap<Word, Ty>,
    /// The items and `use`s of the enclosing blocks and `mod`s of the body.
    scopes: Scopes<'a>,
    symbols: &'a Symbols,
    returns: &'a dyn ReturnTypes,
    /// Where the tokens of an [`ExpandedBody`] are written (`None`: it is none).
    map: Option<&'a SourceMap>,
    /// The types of the calls that stay in the text of a call, as far as they are known (`None`: it
    /// is no such text).
    values: Option<&'a BTreeMap<usize, Ty>>,
    vars: Vec<Var>,
    /// The number of variables in scope at each `macro_rules!` read so far, by the position of its
    /// name. As long as the macro is in scope, they are the first ones of `vars`.
    macros: BTreeMap<usize, usize>,
    /// The variables that get the rest of their type from what is assigned to them.
    late: Vec<Late>,
    /// The loops and labeled blocks around the current place, which a `break` may leave.
    targets: Vec<Target>,
    reading: BodyTypes,
}

/// A variable whose `let` does not determine its type (`let token;`, `let mut all = None;`).
struct Late {
    binding: Binding,
    /// Whether the `let` gives it a value.
    initialized: bool,
    /// The type that it had before the first assignment that added to it.
    before: Option<Option<Ty>>,
}

/// What a `break` may leave.
struct Target {
    label: Option<(Word, Origin)>,
    /// A block: a `break` without a label leaves the loop around it.
    is_block: bool,
    value: Joined,
}

fn option_of(ty: Option<Ty>) -> Option<Ty> {
    Some(Ty::std("Option", vec![ty.unwrap_or_else(Ty::unknown)]))
}

fn iterator_of(ty: Option<Ty>) -> Option<Ty> {
    Some(Ty::built_in(ITERATOR, vec![ty.unwrap_or_else(Ty::unknown)]))
}

fn arg(ty: &Ty, at: usize) -> Option<Ty> {
    known(ty.args.get(at).cloned())
}

/// Whether it is a collection: it holds any number of values of its type arguments.
pub fn is_container(name: &str) -> bool {
    is_sequence(name) || is_set(name) || is_map(name) || is_iterator(name) || name == COLLECTED
}

pub fn is_iterator(name: &str) -> bool {
    matches!(name, ITERATOR | "Iterator" | "IntoIterator")
}

pub fn is_map(name: &str) -> bool {
    matches!(name, "HashMap" | "BTreeMap")
}

fn is_sequence(name: &str) -> bool {
    matches!(name, "Vec" | "VecDeque" | "BinaryHeap" | "LinkedList")
        || name == SLICE
        || name == ARRAY
}

fn is_set(name: &str) -> bool {
    matches!(name, "HashSet" | "BTreeSet")
}

fn is_number(name: &str) -> bool {
    matches!(
        name,
        "u8" | "u16"
            | "u32"
            | "u64"
            | "u128"
            | "usize"
            | "i8"
            | "i16"
            | "i32"
            | "i64"
            | "i128"
            | "isize"
            | "f32"
            | "f64"
    )
}
