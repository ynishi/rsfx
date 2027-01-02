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
//!
//! What a call returns is told by one of two ([`Returns`]):
//!
//! ```text
//! a call --+--> a table of return types (ReturnTypes)
//!          \--> callees: the function and its return type --> BodyTypes::targets
//! ```

mod bindings;
mod calls;
mod expressions;
mod items;
mod macro_calls;
mod merge;
mod resolve;
mod std_methods;

use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};

use proc_macro2::Span;
use syn::Expr;
use syn::spanned::Spanned;

use crate::domain::ast::FnDecl;
use crate::domain::body::{Body, parse_body};
use crate::domain::callees::{Callees, Known, Site, Targets};
use crate::domain::expanded_body::{ExpandedBody, SourceMap, ident_tokens};
use crate::domain::generated_items::CodeText;
use crate::domain::macros::{MacroId, Origin};
use crate::domain::members::Members;
use crate::domain::no_alloc::uses_and_names;
use crate::domain::scopes::{Scopes, ScopesAround, TextId};
use crate::domain::symbols::{
    ARRAY, Found, Imports, Open, Placed, Receiver, SLICE, Symbols, Ty, params_of,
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

/// Whom the inference asks what a call returns.
#[derive(Clone, Copy)]
pub(crate) enum Returns<'a> {
    /// A table of return types, which does not tell which function is called.
    Before(&'a dyn ReturnTypes),
    /// [`callees`](crate::domain::callees): what each call leads to is kept
    /// ([`BodyTypes::targets`]).
    Callees(Asking<'a>),
}

/// What [`callees`](crate::domain::callees) is asked with, for a whole text.
#[derive(Clone, Copy)]
pub(crate) struct Asking<'a> {
    callees: &'a Callees<'a>,
    /// Which of the calls give a type.
    wanted: Known,
    /// [`Self::with_aliases`]
    takes_aliases: bool,
    /// [`Site::std_traits_by_path`](crate::domain::callees::Site::std_traits_by_path)
    std_traits_by_path: bool,
    /// [`Site::only_certain`](crate::domain::callees::Site::only_certain)
    only_certain: bool,
    /// For the text of a call ([`infer_call`]): what the body around it declares, and which type
    /// parameters are effects there. A body has its own.
    around: Option<(&'a Members, &'a Open)>,
}

impl<'a> Asking<'a> {
    pub(crate) fn new(callees: &'a Callees<'a>, wanted: Known) -> Self {
        Self {
            callees,
            wanted,
            takes_aliases: false,
            std_traits_by_path: false,
            only_certain: false,
            around: None,
        }
    }

    /// What `#[no_alloc]` asks: the type of every call, and only what is certain.
    pub(crate) fn for_no_alloc(callees: &'a Callees<'a>) -> Self {
        Self::new(callees, Known::All)
            .with_std_traits_by_path()
            .only_certain()
    }

    /// What `self` asks.
    pub(crate) fn callees(self) -> &'a Callees<'a> {
        self.callees
    }

    /// The [`Site`] of a name that the inference does not read, by what is around it.
    pub(crate) fn site<'b, 's>(
        self,
        scopes: &'b Scopes<'s>,
        members: &'b Members,
        owner: Option<&'b Ty>,
        bounds: &'b HashMap<Word, Ty>,
        open: &'b Open,
    ) -> Site<'b, 's> {
        Site {
            module: scopes.module(),
            scopes: Some(scopes),
            members: Some(members),
            owner,
            bounds,
            open,
            std_traits_by_path: self.std_traits_by_path,
            only_certain: self.only_certain,
        }
    }

    /// Tells an answer that is only likely as one that is not certain
    /// ([`Site::only_certain`](crate::domain::callees::Site::only_certain)).
    fn only_certain(self) -> Self {
        Self {
            only_certain: true,
            ..self
        }
    }

    /// Takes a type of another crate for the one of the standard library with its name, where a
    /// method call may lead to a method of that one or to one of the program
    /// ([`Why::OrAlias`](crate::domain::callees::Why::OrAlias)). The call then gives the type that
    /// the former returns.
    pub(crate) fn with_aliases(self) -> Self {
        Self {
            takes_aliases: true,
            ..self
        }
    }

    /// Takes a trait for the one of the standard library with its name only if its path tells that
    /// it is.
    pub(crate) fn with_std_traits_by_path(self) -> Self {
        Self {
            std_traits_by_path: true,
            ..self
        }
    }

    pub(crate) fn within(self, members: &'a Members, open: &'a Open) -> Self {
        Self {
            around: Some((members, open)),
            ..self
        }
    }
}

impl<'a> From<&'a dyn ReturnTypes> for Returns<'a> {
    fn from(table: &'a dyn ReturnTypes) -> Self {
        Self::Before(table)
    }
}

impl<'a> From<&'a Symbols> for Returns<'a> {
    fn from(table: &'a Symbols) -> Self {
        Self::Before(table)
    }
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
    /// What each call leads to, and each path that is passed on as a value. `None`: the types were
    /// inferred from a table of return types ([`Returns::Before`]), which does not tell it.
    pub(crate) targets: Option<Targets>,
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
pub(crate) fn infer_types<'a>(
    placed: &Placed<'_>,
    symbols: &Symbols,
    returns: impl Into<Returns<'a>>,
) -> BodyTypes {
    let returns = returns.into();
    let func = &*placed.func;
    // A body that cannot be parsed is reported elsewhere.
    let Ok(body) = parse_body(&func.body, func.body_span.line) else {
        return unread(returns);
    };
    let text = CodeText::of(placed, symbols);
    infer_in(&body, (text, None), placed, symbols, returns)
}

/// Infers the types in a piece of code of the program, with those in the code that its macro calls
/// generate. As in rustc, a name refers only to a variable that a token of the same [`Origin`]
/// binds, or for a name in the rules of a macro of the body, to one that is in scope where the
/// macro is defined.
pub(crate) fn infer_expanded<'a>(
    code: &ExpandedBody,
    placed: &Placed<'_>,
    symbols: &Symbols,
    returns: impl Into<Returns<'a>>,
) -> BodyTypes {
    let text = (code.text(), Some(&code.map));
    infer_in(&code.body, text, placed, symbols, returns.into())
}

/// What the inferrer has for its answers, before anything is read: a table of targets only if the
/// targets are asked for.
fn unread(returns: Returns<'_>) -> BodyTypes {
    BodyTypes {
        targets: matches!(returns, Returns::Callees(..)).then(Targets::default),
        ..BodyTypes::default()
    }
}

/// `text` is that of the body, with its source map if it is an [`ExpandedBody`].
fn infer_in<'a>(
    body: &'a Body,
    text: (CodeText, Option<&'a SourceMap>),
    placed: &'a Placed<'_>,
    symbols: &'a Symbols,
    returns: Returns<'a>,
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
        declares: Declares::Body {
            block: &body.block,
            members: OnceCell::new(),
        },
        open: match returns {
            Returns::Callees(..) => symbols.open_effects(&placed.func, &placed.module),
            Returns::Before(_) => Open::new(),
        },
        expected: BTreeMap::new(),
        map: None,
        values: None,
        vars: Vec::new(),
        macros: BTreeMap::new(),
        late: Vec::new(),
        targets: Vec::new(),
        reading: unread(returns),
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
    // The innermost call is the first to ask for these, which are read by recursion too: here, more
    // of the stack is left.
    if let Returns::Callees(asking) = returns {
        asking.callees.read_modules();
        inferrer.members();
    }
    inferrer.block(&body.block);
    inferrer.reading
}

/// Infers the types in the text of a call, and that of its value, from what is around the call.
/// `in_rules` are the variables that its tokens from the rules of macros name which are defined
/// outside of the text, by their position, and `values` the types of the calls that stay in it, by
/// the position of their `!`. The code of a declaration, which no variable is around, is read in the
/// same way.
pub(crate) fn infer_call<'a>(
    code: &ExpandedBody,
    around: &Around,
    in_rules: &Passed,
    scopes: Scopes<'_>,
    returns: impl Into<Returns<'a>>,
    values: &BTreeMap<usize, Ty>,
) -> (BodyTypes, Option<Ty>) {
    let returns = returns.into();
    let mut scopes = scopes;
    scopes.detach();
    // What is declared around the call, and in the text, such as a type in the code of the call.
    let (members, open) = match returns {
        Returns::Callees(asking) => {
            asking.callees.read_modules();
            let (members, open) = asking.around.unzip();
            let mut members = members.cloned().unwrap_or_default();
            members.add_code(&code.root(), &mut scopes.clone());
            (members, open.cloned().unwrap_or_default())
        }
        Returns::Before(_) => (Members::default(), Open::new()),
    };
    let mut inferrer = Inferrer {
        module: scopes.module(),
        owner: around.owner.clone(),
        params: around.params.clone(),
        bounds: around.bounds.clone(),
        symbols: scopes.symbols(),
        scopes,
        returns,
        declares: Declares::Text(members),
        open,
        expected: BTreeMap::new(),
        map: Some(&code.map),
        values: Some(values),
        vars: variables_outside(code, around, in_rules),
        macros: BTreeMap::new(),
        late: Vec::new(),
        targets: Vec::new(),
        reading: unread(returns),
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

/// What the text that is read declares, which [`callees`](crate::domain::callees) asks for. It is
/// read only for [`Returns::Callees`].
enum Declares<'a> {
    /// A body: read from it before its first expression.
    Body {
        block: &'a syn::Block,
        members: OnceCell<Members>,
    },
    /// The text of a call: what the body around the call declares, and what the text adds.
    Text(Members),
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
    returns: Returns<'a>,
    declares: Declares<'a>,
    /// The effect type parameters of the function.
    open: Open,
    /// The annotations that the values of calls are bound under, by the position of the name that
    /// the call has: the arguments of one may have a `let` with another.
    expected: BTreeMap<usize, Ty>,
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

#[cfg(test)]
mod tests {
    use syn::visit::{self, Visit};

    use super::*;
    use crate::domain::callees::{Target as Leads, Why};
    use crate::domain::macros::Configured;
    use crate::domain::parser::parse_program;

    /// The positions of the methods and the paths with a name, in the order of the text.
    struct Named<'n> {
        name: &'n str,
        at: Vec<usize>,
    }

    impl<'ast> Visit<'ast> for Named<'_> {
        fn visit_expr_method_call(&mut self, call: &'ast syn::ExprMethodCall) {
            visit::visit_expr_method_call(self, call);
            if call.method == self.name {
                self.at.push(call.method.span().byte_range().start);
            }
        }

        fn visit_expr_path(&mut self, path: &'ast syn::ExprPath) {
            if let Some(last) = path.path.segments.last()
                && last.ident == self.name
            {
                self.at.push(last.ident.span().byte_range().start);
            }
        }
    }

    /// [`probe_by`] asking `callees` for all that it knows.
    fn probe<T>(source: &str, name: &str, read: impl FnOnce(&BodyTypes, usize) -> T) -> T {
        probe_by(Some(Known::All), source, name, read)
    }

    /// Reads the types of `probe`, a function or a `const`, with the position of the first method or
    /// path of the name `name` in it. They are inferred by asking `callees` for what is `wanted`
    /// (`None`: by the table of effects).
    fn probe_by<T>(
        wanted: Option<Known>,
        source: &str,
        name: &str,
        read: impl FnOnce(&BodyTypes, usize) -> T,
    ) -> T {
        let parsed = parse_program(source).expect("it parses");
        let configured = Configured::of(&parsed, None);
        let symbols = Symbols::of(&configured);
        let callees = Callees::new(&configured.expanded, &symbols);
        let (code, unreadable) = symbols.code_of(&configured.expanded);
        assert!(unreadable.is_empty(), "{unreadable:?}");
        let placed = code
            .iter()
            .find(|placed| placed.func.name.written() == "probe");
        let placed = placed.expect("a probe");
        let body = symbols.expanded_body(placed).expect("the probe parses");
        let returns = match wanted {
            Some(wanted) => Returns::Callees(Asking::new(&callees, wanted)),
            None => Returns::from(&symbols),
        };
        let types = infer_expanded(&body, placed, &symbols, returns);
        let mut named = Named {
            name,
            at: Vec::new(),
        };
        named.visit_block(&body.body.block);
        let at = *named.at.first().expect("the name is in the probe");
        read(&types, at)
    }

    fn shown(ty: &Ty) -> String {
        let name = match &ty.home {
            crate::domain::symbols::Home::Body { name, .. } => name.written(),
            _ => ty.name.written(),
        };
        if ty.args.is_empty() {
            return name.to_string();
        }
        let args: Vec<String> = ty.args.iter().map(shown).collect();
        format!("{name}<{}>", args.join(", "))
    }

    /// The type of the receiver of the method `seen`, which no program declares.
    fn receiver(source: &str) -> Option<String> {
        receiver_by(Some(Known::All), source)
    }

    /// The same, inferred as by [`probe_by`].
    fn receiver_by(wanted: Option<Known>, source: &str) -> Option<String> {
        probe_by(wanted, source, "seen", |types, at| {
            types.receivers.get(&at).map(shown)
        })
    }

    /// What is kept for the first method or path of the name `name`.
    fn leads<T>(source: &str, name: &str, read: impl FnOnce(&Leads) -> T) -> T {
        probe(source, name, |types, at| {
            let targets = types.targets.as_ref().expect("targets are kept");
            read(targets.at(at).expect("it was read"))
        })
    }

    fn types_of(cases: &[(&str, Option<&str>)]) {
        for (source, expected) in cases {
            assert_eq!(receiver(source).as_deref(), *expected, "{source}");
        }
    }

    #[test]
    fn what_a_call_returns_follows_from_what_it_leads_to() {
        types_of(&[
            // A function of the program, an operation of an effect, a function of the body.
            (
                "struct W; fn made() -> W { W } fn probe() { made().seen(); }",
                Some("W"),
            ),
            (
                "#[effect] trait Store { fn get(&self) -> u32; } \
                 fn probe() with { Store } { Store::get().seen(); }",
                Some("u32"),
            ),
            (
                "fn probe() { fn made() -> u8 { 1 } made().seen(); }",
                Some("u8"),
            ),
            // It is not known what `Self` is: the type that every `impl` of the trait gives.
            (
                "trait Tr { fn make() -> u8 { 1 } } struct A; impl Tr for A {} \
                 fn probe() { Tr::make().seen(); }",
                Some("u8"),
            ),
            // The types differ.
            (
                "trait Tr { fn make() -> Self; } struct A; struct B; \
                 impl Tr for A { fn make() -> Self { A } } \
                 impl Tr for B { fn make() -> Self { B } } \
                 fn probe() { Tr::make().seen(); }",
                None,
            ),
            // The one `impl` of the program for a trait of the standard library.
            (
                "struct A; impl Default for A { fn default() -> Self { A } } \
                 fn probe() { Default::default().seen(); }",
                Some("A"),
            ),
            // What is cloned tells the type.
            (
                "struct A; impl Clone for A { fn clone(&self) -> Self { A } } \
                 fn probe() { let x = lost(); Clone::clone(&x).seen(); }",
                None,
            ),
            // Only the name fits: nothing is known of the receiver, or of what is in it.
            (
                "struct A; impl A { fn get(&self) -> u8 { 1 } } \
                 fn probe() { let x = lost(); x.get().seen(); }",
                None,
            ),
            (
                "struct A; impl A { fn get(&self) -> u8 { 1 } } \
                 fn probe() { let x = Box::new(lost()); x.get().seen(); }",
                None,
            ),
            (
                "fn probe() { let x = lost(); x.to_string().seen(); }",
                Some("String"),
            ),
            // A method of a type of the body whose return type is not known.
            (
                "fn probe() { struct Here; Here.to_string().seen(); }",
                Some("String"),
            ),
            // A derived `clone`.
            (
                "#[derive(Clone)] struct W; fn probe(x: &W) { x.clone().seen(); }",
                Some("W"),
            ),
            // A struct with a type argument from its field.
            (
                "struct Wide<T>(T); fn probe() { Wide(1u8).seen(); }",
                Some("Wide<u8>"),
            ),
            // Outside of the program: by the path that the call resolves to.
            (
                "use std::iter::once as single; fn probe() { single(1u8).seen(); }",
                Some("{iterator}<u8>"),
            ),
            (
                "type Names = Vec<u8>; fn probe() { Names::new().seen(); }",
                Some("Vec<u8>"),
            ),
            (
                "fn probe(x: Result<u8, u16>) { x.ok().seen(); }",
                Some("Option<u8>"),
            ),
        ]);
    }

    /// What the path of the target names may be something else where the call is written.
    #[test]
    fn a_type_of_the_standard_library_is_that_of_the_target() {
        types_of(&[
            // Beside a `use ..::*` of a crate.
            (
                "use std::collections::*; struct Token; fn probe() { Some(Token).seen(); }",
                Some("Option<Token>"),
            ),
            (
                "use std::fmt::*; fn probe() { Ok(1u8).seen(); }",
                Some("Result<u8, _>"),
            ),
            (
                "use dep::*; struct Id(u32); fn probe() { Id(0).seen(); }",
                Some("Id"),
            ),
            // Beside a type of the program with the same name.
            (
                "struct Vec; fn probe() { std::vec::Vec::from([1u8]).seen(); }",
                Some("Vec<u8>"),
            ),
            (
                "mod m { pub struct VecDeque; } struct Token; \
                 fn probe() { std::collections::VecDeque::from([Token]).seen(); }",
                Some("VecDeque<Token>"),
            ),
            // The body has another type under the name of an alias.
            (
                "type Names = Vec<u8>; \
                 fn probe() { use std::string::String as Names; Names::new().seen(); }",
                Some("String"),
            ),
        ]);
    }

    /// The way of the rules that ask the table of effects.
    #[test]
    fn a_type_as_before_is_that_of_the_table_of_effects() {
        for (source, expected) in [
            // A `clone` that the program writes, by the path of its trait.
            (
                "struct T0; impl Clone for T0 { fn clone(&self) -> T0 { T0 } } \
                 fn probe(x: &T0) { Clone::clone(x).seen(); }",
                "T0",
            ),
            (
                "struct T0; impl Clone for T0 { fn clone(&self) -> T0 { T0 } } \
                 fn probe(x: Option<&T0>) { x.map(Clone::clone).seen(); }",
                "Option<T0>",
            ),
            // Only the name fits, and an operation of an effect is none of its functions.
            (
                "#[effect] trait Store { fn get(&self) -> u32; } \
                 struct A; impl A { fn get(&self) -> u8 { 1 } } \
                 fn probe() { let x = Box::new(lost()); x.get().seen(); }",
                "u8",
            ),
            // A default method is not looked for, and the name has a type of its own.
            (
                "struct W; trait Tr { fn as_str(&self) -> u8 { 1 } } impl Tr for W {} \
                 fn probe(x: &W) { x.as_str().seen(); }",
                "str",
            ),
            // The functions of the program differ, and the type has a method of this name.
            (
                "struct A; struct B; \
                 trait P { fn take(self) -> u8; } trait Q { fn take(self) -> u16; } \
                 impl P for Option<A> { fn take(self) -> u8 { 1 } } \
                 impl Q for Option<B> { fn take(self) -> u16 { 1 } } \
                 fn probe() { let x = Some(lost()); x.take().seen(); }",
                "Option<_>",
            ),
        ] {
            let by_table = receiver_by(None, source);
            assert_eq!(by_table.as_deref(), Some(expected), "{source}");
            let as_before = receiver_by(Some(Known::AsBefore), source);
            assert_eq!(as_before, by_table, "{source}");
        }
    }

    #[test]
    fn the_type_of_one_call_is_the_receiver_of_the_next() {
        types_of(&[
            // Through a default method.
            (
                "struct W; impl W { fn tick(&self) -> u16 { 1 } } \
                 trait Tr { fn make(&self) -> W { W } } struct A; impl Tr for A {} \
                 fn probe(a: &A) { a.make().tick().seen(); }",
                Some("u16"),
            ),
            // Through a `Deref`.
            (
                "use std::ops::Deref; struct Inner; impl Inner { fn get(&self) -> u8 { 1 } } \
                 struct Outer(Inner); \
                 impl Deref for Outer { type Target = Inner; fn deref(&self) -> &Inner { &self.0 } } \
                 fn probe(o: &Outer) { o.get().seen(); }",
                Some("u8"),
            ),
        ]);
    }

    /// `rustc` rejects each call through such a type.
    #[test]
    fn a_deref_that_leads_back_to_itself_comes_to_an_end() {
        types_of(&[(
            "use std::ops::Deref; struct A; struct B; \
             impl Deref for A { type Target = B; fn deref(&self) -> &B { &B } } \
             impl Deref for B { type Target = A; fn deref(&self) -> &A { &A } } \
             fn probe(a: &A) { a.lost().seen(); }",
            None,
        )]);
    }

    #[test]
    fn a_type_that_a_const_or_the_code_of_a_macro_declares_is_known() {
        types_of(&[
            (
                "const probe: () = { #[derive(Clone)] struct In; In.clone().seen(); };",
                Some("In"),
            ),
            (
                "macro_rules! declare { () => { #[derive(Clone)] struct Made; }; } \
                 fn probe() { declare!(); Made.clone().seen(); }",
                Some("Made"),
            ),
        ]);
    }

    /// A call whose code is nested too deeply stays, and the code is a text of its own.
    #[test]
    fn what_the_body_around_a_call_declares_is_known_in_the_code_of_the_call() {
        let (open, close) = ("(".repeat(70), ")".repeat(70));
        let source = format!(
            "macro_rules! again {{ ($e:expr) => {{ {open}$e.clone(){close} }}; }} \
             fn probe() {{ #[derive(Clone)] struct Out; let x = Out; let y = again!(x); }}"
        );
        let parsed = parse_program(&source).expect("it parses");
        let configured = Configured::of(&parsed, None);
        let symbols = Symbols::of(&configured);
        let callees = Callees::new(&configured.expanded, &symbols);
        let (code, _) = symbols.code_of(&configured.expanded);
        let placed = code
            .iter()
            .find(|placed| placed.func.name.written() == "probe");
        let placed = placed.expect("a probe");
        let body = symbols.expanded_body(placed).expect("the probe parses");
        let asking = Asking::new(&callees, Known::All);
        let types = infer_expanded(&body, placed, &symbols, Returns::Callees(asking));
        let scopes = Scopes::new(&symbols, &placed.module, body.text());
        let (members, open) = (Members::of_body(&body.body.block, scopes), Open::new());
        let texts = types.calls.iter().filter_map(|(bang, around)| {
            let text = symbols.text_of_call(&body, *bang, usize::MAX, &placed.module)?;
            Some((around, text))
        });
        let texts: Vec<_> = texts.collect();
        let [(around, text)] = texts.as_slice() else {
            panic!("one call stays with its code, not {}", texts.len());
        };
        let derives = |asking: Asking<'_>| {
            let scopes = Scopes::within(&symbols, &placed.module, text.text(), &around.scopes);
            let (in_rules, values) = (Passed::new(), BTreeMap::new());
            let returns = Returns::Callees(asking);
            let (types, _) = infer_call(text, around, &in_rules, scopes, returns, &values);
            let mut named = Named {
                name: "clone",
                at: Vec::new(),
            };
            named.visit_block(&text.body.block);
            let at = *named.at.first().expect("a call of `clone`");
            let targets = types.targets.expect("targets are kept");
            matches!(targets.at(at), Some(Leads::DerivedClone(_)))
        };
        assert!(derives(asking.within(&members, &open)));
        assert!(!derives(asking));
    }

    #[test]
    fn what_a_trait_provides_returns_the_type_that_it_is_called_on() {
        let same = "trait Tr: Sized { fn same(self) -> Self { self } } struct A; impl Tr for A {}";
        let any = "trait Tr: Sized { fn same(self) -> Self; } struct A; \
                   impl<T> Tr for T { fn same(self) -> T { self } }";
        let of_reference = "trait Tr: Sized { fn same(self) -> Self; } struct A; \
                            impl<'a, T> Tr for &'a T { fn same(self) -> Self { self } }";
        let none = "trait Tr<K> { type Out; fn out(&self) -> Self::Out { loop {} } \
                    fn arg(&self) -> K { loop {} } fn some(&self) -> Option<K> { loop {} } \
                    fn both(&self) -> Option<&Self> { None } } \
                    struct A; impl Tr<u8> for A { type Out = u8; }";
        for (items, probe, expected) in [
            (same, "fn probe(a: A) { a.same().seen(); }", Some("A")),
            (same, "fn probe(a: &A) { a.same().seen(); }", Some("A")),
            (same, "fn probe(a: A) { Tr::same(a).seen(); }", Some("A")),
            (same, "fn probe(a: A) { A::same(a).seen(); }", Some("A")),
            // The bound, and the trait of a path, are what is known of the value.
            (
                same,
                "fn probe<T: Tr>(a: T) { a.same().seen(); }",
                Some("Tr"),
            ),
            (same, "fn probe() { Tr::same(lost()).seen(); }", Some("Tr")),
            (any, "fn probe(a: A) { a.same().seen(); }", Some("A")),
            (any, "fn probe(a: A) { Tr::same(a).seen(); }", Some("A")),
            (
                of_reference,
                "fn probe(a: A) { a.same().seen(); }",
                Some("A"),
            ),
            // What only the `impl` tells.
            (none, "fn probe(a: A) { a.out().seen(); }", None),
            (none, "fn probe(a: A) { a.arg().seen(); }", None),
            (
                none,
                "fn probe(a: A) { a.some().seen(); }",
                Some("Option<_>"),
            ),
            (
                none,
                "fn probe(a: A) { a.both().seen(); }",
                Some("Option<A>"),
            ),
        ] {
            let source = format!("{items} {probe}");
            assert_eq!(receiver(&source).as_deref(), expected, "{source}");
        }
    }

    #[test]
    fn a_pattern_by_a_name_of_result_may_be_a_variant_of_the_program() {
        let of = |before: &str, within: &str| {
            format!(
                "struct A; {before} fn probe() {{ {within} let x = Ok(A); \
                 match x {{ Ok(a) => {{ a.seen(); }} _ => {{}} }} }}"
            )
        };
        let own = "enum Ev { Ok(A), No } use Ev::*;";
        for source in [of("", ""), of(own, ""), of("", own)] {
            assert_eq!(receiver(&source).as_deref(), Some("A"), "{source}");
            let by_table = receiver_by(None, &source);
            assert_eq!(by_table.as_deref(), Some("A"), "{source}");
        }
        // The table takes the pattern for one of `Result`.
        let probe = "fn probe(x: Ev) { if let Ok(a) = x { a.seen(); } }";
        let given = format!("struct A; {own} {probe}");
        assert_eq!(receiver(&given).as_deref(), Some("A"));
        assert_eq!(receiver_by(None, &given), None);
    }

    #[test]
    fn the_annotation_of_a_let_tells_what_self_is() {
        let items = "trait Build { fn build() -> Self; } \
                     struct Made; impl Build for Made { fn build() -> Self { Made } } \
                     struct Other; impl Build for Other { fn build() -> Self { Other } }";
        let count = |source: &str| {
            leads(source, "build", |target| match target {
                Leads::Functions { all, why, .. } => (all.len(), *why),
                other => panic!("{other:?}"),
            })
        };
        let annotated = format!("{items} fn probe() {{ let x: Made = Build::build(); }}");
        assert_eq!(count(&annotated), (1, Why::One));
        let plain = format!("{items} fn probe() {{ let x = Build::build(); }}");
        assert_eq!(count(&plain), (2, Why::SelfUnknown));
    }

    #[test]
    fn a_let_in_the_arguments_of_a_call_has_an_annotation_of_its_own() {
        let source = "trait Build { fn build(from: u8) -> Self; } \
                      struct Made; impl Build for Made { fn build(from: u8) -> Self { Made } } \
                      struct Other; impl Build for Other { fn build(from: u8) -> Self { Other } } \
                      fn one() -> u8 { 1 } \
                      fn probe() { let x: Made = Build::build({ let y: u8 = one(); y }); }";
        let (count, why) = leads(source, "build", |target| match target {
            Leads::Functions { all, why, .. } => (all.len(), *why),
            other => panic!("{other:?}"),
        });
        assert_eq!((count, why), (1, Why::One));
    }

    #[test]
    fn the_method_of_the_standard_library_is_asked_for_in_one_way() {
        let is_ok = |source: &str| leads(source, "ok", |target| target.is_std("Result", "ok"));
        assert!(is_ok("fn probe(x: Result<u8, u8>) { x.ok(); }"));
        assert!(is_ok("fn probe(x: Result<u8, u8>) { Result::ok(x); }"));
        assert!(is_ok(
            "type Saved = Result<u32, String>; fn save() -> Saved { Ok(1) } \
             fn probe() { Saved::ok(save()); }"
        ));
        assert!(!is_ok(
            "struct Result; impl Result { fn ok(self) -> u32 { 1 } } \
             fn probe() { Result::ok(Result); }"
        ));
    }

    #[test]
    fn a_passed_path_and_an_own_method_lead_where_rustc_resolves_them_to() {
        let label = "#[derive(Clone)] struct Label; \
                     fn probe(label: Option<&Label>) { label.map(Clone::clone); }";
        assert!(leads(label, "clone", |target| matches!(
            target,
            Leads::DerivedClone(_)
        )));
        let string = "struct W; impl Clone for W { fn clone(&self) -> W { W } } \
                      fn probe(x: Option<&String>) { x.map(Clone::clone); }";
        assert!(leads(string, "clone", |target| matches!(
            target,
            Leads::Outside { .. }
        )));
        let slot = "struct Token; trait Drain { fn take(&mut self) -> u32; } \
                    impl Drain for Option<Token> { fn take(&mut self) -> u32 { 0 } } \
                    fn probe(slot: &mut Option<Token>) { slot.take(); }";
        assert!(leads(slot, "take", |target| target.is_std("Option", "take")));
    }

    #[test]
    fn a_position_that_was_not_read_is_told_apart_from_an_unknown_target() {
        let source = "fn probe() { lost(); }";
        probe(source, "lost", |types, at| {
            let targets = types.targets.as_ref().expect("targets are kept");
            assert!(matches!(targets.at(at), Some(Leads::Unknown(_))));
            assert!(targets.at(at + 1).is_none());
        });
        let parsed = parse_program(source).expect("it parses");
        let configured = Configured::of(&parsed, None);
        let symbols = Symbols::of(&configured);
        let (code, _) = symbols.code_of(&configured.expanded);
        for placed in &code {
            assert!(infer_types(placed, &symbols, &symbols).targets.is_none());
        }
        // Nothing is read of a body that cannot be parsed, and the targets were asked for.
        let callees = Callees::new(&configured.expanded, &symbols);
        let mut unparsed = code.first().expect("a probe").clone();
        unparsed.func.to_mut().body = "{ let = ; }".to_string();
        let returns = Returns::Callees(Asking::new(&callees, Known::All));
        let types = infer_types(&unparsed, &symbols, returns);
        assert!(types.targets.is_some_and(|targets| targets.at(0).is_none()));
    }

    /// Infers every function of the program by the table of effects, and by asking `callees`, on
    /// the default stack of a thread.
    fn infer_on_a_small_stack(source: String) {
        let infer = move || {
            let parsed = parse_program(&source).expect("it parses");
            let configured = Configured::of(&parsed, None);
            let symbols = Symbols::of(&configured);
            let callees = Callees::new(&configured.expanded, &symbols);
            let (code, _) = symbols.code_of(&configured.expanded);
            for placed in &code {
                if let Some(body) = symbols.expanded_body(placed) {
                    infer_expanded(&body, placed, &symbols, &symbols);
                    let returns = Returns::Callees(Asking::new(&callees, Known::All));
                    infer_expanded(&body, placed, &symbols, returns);
                }
            }
        };
        let thread = std::thread::Builder::new().stack_size(2 << 20);
        let done = thread.spawn(infer).expect("a thread").join();
        done.expect("it is inferred");
    }

    /// The programs of the tests of `flow` with code of a macro that is nested to the maximum.
    #[test]
    fn code_that_is_nested_to_the_maximum_does_not_overflow_the_stack() {
        for step in [
            "if k { X } else { 0u64 }",
            "match n { 0 => X, _ => 0u64 }",
            "{ let m = X; m }",
            "Some(X).map_or(0, |m| m)",
            "(|| X)()",
            "1u64.max(X)",
            "id(X)",
        ] {
            for levels in (10..=120).step_by(10) {
                let step = step.replace('X', "deep!($($t)*)");
                infer_on_a_small_stack(format!(
                    "macro_rules! deep {{ () => {{ {{ let _ = std::time::Instant::now(); 1u64 }} }}; (a $($t:tt)*) => {{ {step} }}; }}\n\
                     fn f(k: bool, n: u8) -> u64 with {{}} {{ deep!({}) }}\n\
                     fn id(n: u64) -> u64 {{ n }}\n",
                    "a ".repeat(levels)
                ));
            }
        }
    }

    /// Code that is written in the body may be nested deeper than that of a macro, which has a text
    /// of its own from some depth on. Each level is a call, in the receiver or in the arguments of
    /// another one: these are read in other functions than the rest of the expressions.
    #[test]
    fn a_long_chain_of_calls_does_not_overflow_the_stack() {
        for (before, after, levels) in [
            ("", ".min(1)", 120),
            ("", ".clone()", 120),
            ("", ".same()", 120),
            ("", ".checked_add(1).unwrap_or(0)", 50),
            ("Wrap { inner: ", " }.inner", 50),
            ("Some(", ").unwrap_or(0)", 50),
            ("Some(", ")", 50),
            ("1u64.max(", ")", 100),
            ("id(", ")", 90),
        ] {
            infer_on_a_small_stack(format!(
                "struct Wrap<T> {{ inner: T }}\n\
                 trait Same: Sized {{ fn same(self) -> Self {{ self }} }}\n\
                 impl Same for u64 {{}}\n\
                 fn id(n: u64) -> u64 {{ n }}\n\
                 fn f() {{ let _ = {}1u64{}; }}\n",
                before.repeat(levels),
                after.repeat(levels)
            ));
        }
    }

    /// The programs of the test of `no_alloc` with a chain of texts.
    #[test]
    fn a_chain_of_macros_does_not_overflow_the_stack() {
        let chain = format!("deep!($($t)*){}", ".max(1)".repeat(10));
        for (step, levels) in [("Some(deep!($($t)*)).unwrap_or(0)", 60), (&chain, 35)] {
            infer_on_a_small_stack(format!(
                "macro_rules! deep {{\n\
                     () => {{ vec![1].len() }};\n\
                     (a $($t:tt)*) => {{ {step} }};\n\
                 }}\n\
                 #[no_alloc]\n\
                 fn f() -> usize {{ deep!({}) }}\n",
                "a ".repeat(levels)
            ));
        }
    }
}
