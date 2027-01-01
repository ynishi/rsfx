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

use std::collections::{BTreeMap, BTreeSet, HashMap};

use proc_macro2::{Delimiter, Ident, Span, TokenStream, TokenTree};
use syn::spanned::Spanned;
use syn::{Expr, Pat, Stmt};

use crate::domain::ast::FnDecl;
use crate::domain::body::{Body, parse_body, take_blocks};
use crate::domain::expanded_body::{ExpandedBody, Root, SourceMap, ident_tokens};
use crate::domain::generated_items::CodeText;
use crate::domain::linear_parts::clone_copies_reference;
use crate::domain::macro_args::{Matches, macro_args, matches_args};
use crate::domain::macros::{CodeOfCall, MacroId, Origin, Written};
use crate::domain::no_alloc::uses_and_names;
use crate::domain::pattern::is_plain;
use crate::domain::scopes::{
    Construction, LocalItem, Namespace, Resolved, Scopes, ScopesAround, TextId,
};
use crate::domain::symbols::{
    ARRAY, FieldsOf, Found, Home, Imports, Meant, Placed, Receiver, SLICE, Shape, Symbols, Ty,
    TypeRef, bounds_of, names_of, names_of_expr, params_of, type_params,
};
use crate::domain::word::Word;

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

impl Binding {
    /// What binds the variable that this token declares, in the text of these scopes.
    pub(crate) fn of(name: &Ident, scopes: &Scopes<'_>) -> Self {
        let at = name.span().byte_range().start;
        Self::Token(scopes.text().id(), at)
    }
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

/// The macros that this text of a call defines.
pub(crate) fn macros_of_text(code: &ExpandedBody, types: &BodyTypes) -> AroundMacros {
    let defined = code.map.defined().map(|one| {
        let around = types.given.get(&one.name_at);
        let mut known = AroundMacro::default();
        for (at, there) in one.rules {
            let variable = around.and_then(|around| around.get(there));
            known
                .variables
                .extend(variable.map(|one| (*at, one.clone())));
            let name = types.names.get(there);
            known.names.extend(name.map(|name| (*at, *name)));
            let receiver = types.receivers.get(there);
            known.receivers.extend(receiver.map(|ty| (*at, ty.clone())));
        }
        (one.id.clone(), known)
    });
    defined.collect()
}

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

fn at(span: Span) -> (usize, usize) {
    let range = span.byte_range();
    (range.start, range.end)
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

/// The type that the values of several places have in common.
enum Joined {
    /// There is no value yet.
    Nothing,
    Of(Ty),
    /// One of the values has no known type, or two differ.
    Lost,
}

impl Joined {
    fn add(&mut self, ty: Option<Ty>) {
        let joined = match (std::mem::replace(self, Self::Lost), ty) {
            (Self::Nothing, Some(ty)) => Some(ty),
            (Self::Of(one), Some(other)) => agreed(one, other),
            _ => None,
        };
        if let Some(ty) = joined {
            *self = Self::Of(ty);
        }
    }

    fn ty(self) -> Option<Ty> {
        match self {
            Self::Of(ty) => Some(ty),
            Self::Nothing | Self::Lost => None,
        }
    }
}

/// One type that both describe: each fills in what the other does not know (`Option<_>` and
/// `Option<u8>`). `None`: they differ.
fn agreed(one: Ty, other: Ty) -> Option<Ty> {
    if !one.is_known() {
        return Some(other);
    }
    if !other.is_known() {
        return Some(one);
    }
    let homes_differ =
        one.home != Home::Unknown && other.home != Home::Unknown && one.home != other.home;
    if one.name != other.name || one.by_ref != other.by_ref || homes_differ {
        return None;
    }
    let args = match (one.args.is_empty(), other.args.is_empty()) {
        (true, _) => other.args,
        (_, true) => one.args,
        _ if one.args.len() == other.args.len() => {
            let both = one.args.into_iter().zip(other.args);
            both.map(|(one, other)| agreed(one, other))
                .collect::<Option<Vec<_>>>()?
        }
        _ => return None,
    };
    let home = match one.home {
        Home::Unknown => other.home,
        home => home,
    };
    Some(Ty { args, home, ..one })
}

/// Whether any part of the type is unknown.
fn is_partial(ty: &Ty) -> bool {
    !ty.is_known() || ty.args.iter().any(is_partial)
}

fn known(ty: Option<Ty>) -> Option<Ty> {
    ty.filter(|ty| ty.is_known() && ty.name != COLLECTED)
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

/// The element type of a container, borrowed if `by_ref`: the element of a map is a pair.
fn element_type(ty: &Ty, by_ref: bool) -> Option<Ty> {
    let borrow_if = |ty: Ty| if by_ref { ty.referenced() } else { ty };
    if is_map(ty.std_key()) {
        let parts = [0, 1].map(|at| arg(ty, at).map(borrow_if));
        return Some(Ty::tuple(parts.into()));
    }
    let has = is_sequence(ty.std_key())
        || ty.name == COLLECTED
        || is_set(ty.std_key())
        || matches!(ty.std_key(), "Option" | "Result");
    if has { arg(ty, 0).map(borrow_if) } else { None }
}

/// The item type that `for` and `into_iter` yield from a value.
pub fn iteration_item(ty: &Ty) -> Option<Ty> {
    let ty = ty.pointee();
    match ty.std_key() {
        ITERATOR | RANGE | "Iterator" | "IntoIterator" => arg(ty, 0),
        _ => element_type(ty, ty.by_ref),
    }
}

/// The type of `*value`.
fn deref_type(ty: Ty) -> Ty {
    if !ty.by_ref && matches!(ty.std_key(), "Box" | "Rc" | "Arc") {
        return arg(&ty, 0).unwrap_or_else(Ty::unknown);
    }
    ty.owned()
}

/// The type that `as_deref` returns.
fn as_deref_type(ty: Ty) -> Ty {
    match ty.std_key() {
        "String" => Ty::std("str", Vec::new()),
        "Vec" => Ty::built_in(SLICE, ty.args),
        "Box" | "Rc" | "Arc" => arg(&ty, 0).unwrap_or_else(Ty::unknown),
        _ => ty,
    }
    .referenced()
}

/// The type of its clone, or of `to_owned` on it.
fn owned_clone(ty: Ty) -> Ty {
    match ty.std_key() {
        "str" => Ty::std("String", Vec::new()),
        SLICE => Ty::std("Vec", ty.args),
        _ => ty.owned(),
    }
}

/// The annotated type, with its unknown parts (`Vec<_>`) filled in from the inferred type.
fn fill_unknown(annotated: Ty, inferred: Option<Ty>) -> Ty {
    let Some(inferred) = inferred else {
        return annotated;
    };
    if inferred.name == COLLECTED {
        let Some(item) = arg(&inferred, 0) else {
            return annotated;
        };
        // `collect::<Result<Vec<_>, _>>()`
        if annotated.is_wrapper() && item.name == annotated.name {
            let mut parts = item.args.into_iter();
            let all = Ty::built_in(COLLECTED, vec![parts.next().unwrap_or_else(Ty::unknown)]);
            let inferred = Ty::unplaced(
                annotated.name.written(),
                std::iter::once(all).chain(parts).collect(),
            );
            return fill_unknown(annotated, Some(inferred));
        }
        let parts = if is_map(annotated.std_key()) && item.is_tuple() {
            item.args
        } else if is_sequence(annotated.std_key()) || is_set(annotated.std_key()) {
            vec![item]
        } else {
            return annotated;
        };
        let args = annotated.args.iter().enumerate();
        let args = args.map(|(at, arg)| match parts.get(at) {
            Some(part) if !arg.is_known() => part.clone(),
            _ => arg.clone(),
        });
        return Ty {
            args: args.collect(),
            ..annotated
        };
    }
    if !annotated.is_known() {
        return inferred;
    }
    // Every type of a body has the same name.
    if let (Home::Body { .. }, Home::Body { .. }) = (&annotated.home, &inferred.home)
        && annotated.home != inferred.home
    {
        return annotated;
    }
    if annotated.name == inferred.name && annotated.args.is_empty() {
        return Ty {
            by_ref: annotated.by_ref,
            home: match annotated.home {
                Home::Unknown => inferred.home,
                home => home,
            },
            ..inferred
        };
    }
    if annotated.name != inferred.name || annotated.args.len() != inferred.args.len() {
        return annotated;
    }
    let args = annotated.args.iter().cloned().zip(inferred.args);
    Ty {
        args: args
            .map(|(annotated, inferred)| fill_unknown(annotated, Some(inferred)))
            .collect(),
        ..annotated
    }
}

/// Joins the types of two control-flow paths.
fn join(one: Option<Ty>, other: Option<Ty>) -> Option<Ty> {
    match known(one) {
        Some(one) => Some(fill_unknown(one, other)),
        None => other,
    }
}

/// The innermost of `count` variables in scope that a name of this origin refers to. `is_it` tells
/// whether the variable of a number has the name and an origin. Without one, a name in the rules of a
/// macro of the body refers to the variable that it refers to where the macro is defined:
///
/// ```text
/// let n = 1; macro_rules! g { () => { n } } let n = 2; g!()     the first `n`
/// ```
///
/// `around_macro` returns how many of the variables are in scope there, for the number of an
/// [expansion](Origin::expansion) of the macro and the origin of the name where it is defined (`None` for a macro of a module, whose rules see no
/// variable but their own). Labels are looked up in the same way, as in rustc.
pub(crate) fn innermost_variable(
    count: usize,
    origin: &Origin,
    is_it: impl Fn(usize, &Origin) -> bool,
    around_macro: impl Fn(usize, &Origin) -> Option<usize>,
) -> Option<usize> {
    let mut origin = origin;
    let mut in_scope = count;
    loop {
        if let Some(at) = (0..in_scope).rev().find(|at| is_it(*at, origin)) {
            return Some(at);
        }
        let (number, outer) = origin.expansion()?;
        in_scope = around_macro(number, outer).filter(|around| *around <= count)?;
        origin = outer;
    }
}

impl Inferrer<'_> {
    // ---- names ----

    /// The items of the modules, or of another crate, that a path may resolve to: none if it
    /// resolves to an item declared in the body.
    fn expand(&self, names: &[Word], namespace: Namespace) -> Vec<Found> {
        self.scopes.resolve(names, namespace).parts().0
    }

    /// Where a name is written (`None`: it is not in a source text).
    fn written(&self, name: &Ident) -> Option<Written> {
        let at = name.span().byte_range().start;
        match self.map {
            Some(map) => map.written(at),
            None => Some(Written::at_call_site(at)),
        }
    }

    /// What binds a variable that this token declares.
    fn binding_of(&self, name: &Ident) -> Binding {
        Binding::of(name, &self.scopes)
    }

    fn origin_of(&self, name: &Ident) -> Origin {
        let written = self.written(name);
        written.map(|written| written.origin).unwrap_or_default()
    }

    /// The variable a name refers to: the innermost of that name and origin, unless a scope of the
    /// body shadows it.
    fn var_named(&self, name: &Ident) -> Option<usize> {
        self.var_from(&Word::of(name), &self.origin_of(name))
    }

    fn var_from(&self, name: &Word, origin: &Origin) -> Option<usize> {
        let at = self.last_var(name, origin)?;
        (!self.scopes.hides_variable(name, at)).then_some(at)
    }

    /// Calls [`innermost_variable`].
    fn last_var(&self, name: &Word, origin: &Origin) -> Option<usize> {
        let is_it = |at: usize, origin: &Origin| {
            let var = &self.vars[at];
            var.name == *name && var.origin == *origin
        };
        let around = |number, _: &Origin| self.macros.get(&self.map?.defined_at(number)?).copied();
        innermost_variable(self.vars.len(), origin, is_it, around)
    }

    /// Records a name that refers to no item.
    fn record(&mut self, name: &syn::Ident, is: NameUse) {
        let at = name.span().byte_range().start;
        self.reading.names.insert(at, is);
    }

    /// Records a name that refers to this variable.
    fn record_variable(&mut self, name: &syn::Ident, var: usize) {
        let var = &self.vars[var];
        let (certainty, binding) = (var.certainty, var.binding.clone());
        self.record(name, NameUse::Variable(certainty));
        let at = name.span().byte_range().start;
        match binding {
            Some(binding) => self.reading.bindings.insert(at, binding),
            None => self.reading.bindings.remove(&at),
        };
    }

    /// The variable that an expression of one name refers to, which is recorded.
    fn variable(&mut self, path: &syn::ExprPath) -> Option<usize> {
        let name = path.path.get_ident()?;
        let at = self.var_named(name)?;
        self.record_variable(name, at);
        Some(at)
    }

    /// Adds a variable that a pattern binds.
    fn add_variable(&mut self, name: &syn::Ident, ty: Option<Ty>) {
        self.record(name, NameUse::Binding);
        self.vars.push(Var {
            name: Word::of(name),
            origin: self.origin_of(name),
            binding: Some(self.binding_of(name)),
            ty,
            certainty: Certainty::Certain,
        });
    }

    /// Adds the receiver of a function, which the token `receiver` declares (`None`: that of the
    /// function with the body).
    fn bind_self(&mut self, by_ref: bool, receiver: Option<&syn::Token![self]>) {
        let ty = self.owner.clone();
        let ty = ty.map(|ty| if by_ref { ty.referenced() } else { ty });
        let receiver = receiver.map(|word| Ident::new("self", word.span));
        let origin = receiver.as_ref().map(|name| self.origin_of(name));
        let binding = receiver.map(|name| self.binding_of(&name));
        self.vars.push(Var {
            name: Word::from_source("self"),
            origin: origin.unwrap_or_default(),
            binding,
            ty,
            certainty: Certainty::Certain,
        });
    }

    /// Resolves a type annotation written in this body.
    fn annotated(&self, ty: &syn::Type) -> Option<Ty> {
        let params = self.params.iter();
        let params = params.filter(|(name, depth)| !self.scopes.hides_param(name, *depth));
        let params: Vec<Word> = params.map(|(name, _)| name.clone()).collect();
        let ty = Ty::full(ty);
        let ty = self
            .symbols
            .place_associated(ty, self.owner.as_ref(), self.module);
        let ty = ty.mark_params(&params);
        let ty = self.scopes.resolve_type(ty, self.owner.as_ref());
        Some(self.bounded(ty))
    }

    /// The type of the value that an expression makes with this path.
    fn constructed(&self, names: &[Word], by: Construction) -> Option<Ty> {
        let known = self.scopes.constructed(names, by, self.owner.as_ref());
        known.or_else(|| {
            let (shape, home) = self.named_alike(names, Namespace::Type)?;
            Some(Ty::placed(shape.of.name.written(), Vec::new(), home))
        })
    }

    /// The struct, or the variant (`Enum::Variant`), of a module that a pattern of this path
    /// destructures, and the home of its type (`None` also for one of the body: the types of its
    /// fields are not known). `whole` is the type of the value.
    fn destructured(
        &self,
        names: &[Word],
        namespace: Namespace,
        whole: Option<&Ty>,
    ) -> Option<(FieldsOf, Home)> {
        let last = names.last()?;
        let of_whole = whole.map(Ty::type_ref);
        if let Some(of) = of_whole.filter(|of| self.symbols.has_variant(of, last)) {
            return Some((FieldsOf::of_variant(&of, last), of.home));
        }
        match self.scopes.shape(names, namespace, self.owner.as_ref()) {
            Shape::Struct(home) => match &home {
                Home::Own { name, .. } => {
                    let of = TypeRef {
                        name: name.clone(),
                        home: home.clone(),
                    };
                    Some((FieldsOf::of_struct(&of), home))
                }
                _ => None,
            },
            Shape::Variant { of, name } => match &of {
                Home::Own { name: of_name, .. } => {
                    let held = TypeRef {
                        name: of_name.clone(),
                        home: of.clone(),
                    };
                    Some((FieldsOf::of_variant(&held, &name), of))
                }
                _ => None,
            },
            Shape::Other | Shape::Unknown => self.named_alike(names, namespace),
        }
    }

    /// The struct, or the variant (`Enum::Variant`), of the program with the name of one that no
    /// module is known to declare, and the home of that one: in another crate, or unknown.
    fn named_alike(&self, names: &[Word], namespace: Namespace) -> Option<(FieldsOf, Home)> {
        let found = self.expand(names, namespace);
        let is_declared = |found: &Found, name: &Word| {
            let there = self.symbols.declaration_at(&found.module, name);
            there.is_some()
        };
        let unplaced = |name: &Word| TypeRef {
            name: name.clone(),
            home: Home::Unknown,
        };
        let shape = found.iter().find_map(|found| match found.path.as_slice() {
            [of] | [of, _] if is_declared(found, of) => None,
            [.., of, variant] if self.symbols.has_variant(&unplaced(of), variant) => {
                Some(FieldsOf::of_variant(&unplaced(of), variant))
            }
            // It is an item of that type.
            [.., of, _] if self.symbols.declares_type(of) => None,
            [.., name] => self
                .symbols
                .declares_type(name)
                .then(|| FieldsOf::of_struct(&unplaced(name))),
            [] => None,
        })?;
        Some((shape, self.symbols.home_among(found)))
    }

    /// Replaces a type parameter with its bound, which is all that is known of it. Nothing is known
    /// of one without a bound.
    fn bounded(&self, mut ty: Ty) -> Ty {
        let name = ty.param_name().map(Word::from_source);
        if let Some(bound) = self.bounds.get(name.as_ref().unwrap_or(&ty.name)) {
            let bound = self.symbols.resolve_type(bound.clone(), self.module);
            (ty.name, ty.also, ty.home) = (bound.name, bound.also, bound.home);
        }
        ty.args = ty.args.into_iter().map(|arg| self.bounded(arg)).collect();
        ty
    }

    // ---- patterns ----

    fn bind(&mut self, pat: &Pat, ty: Option<Ty>) {
        if let Some(ty) = ty.as_ref().filter(|ty| ty.is_known()) {
            self.reading.pats.insert(at(pat.span()), ty.clone());
        }
        let ty = known(ty);
        match pat {
            Pat::Ident(name) => {
                let is_value = Word::of(&name.ident) == "None"
                    || ty.as_ref().is_some_and(|ty| {
                        self.symbols
                            .has_variant(&ty.type_ref(), &Word::of(&name.ident))
                    })
                    || (is_plain(name)
                        && self.symbols.is_unit_struct(
                            &self.expand(&[Word::of(&name.ident)], Namespace::Value),
                        ));
                if is_value {
                    return;
                }
                if let Some((_, inner)) = &name.subpat {
                    self.bind(inner, ty.clone());
                }
                let ty = ty.map(|ty| {
                    if name.by_ref.is_some() {
                        ty.referenced()
                    } else {
                        ty
                    }
                });
                self.add_variable(&name.ident, ty);
            }
            Pat::Type(typed) => {
                let annotated = self
                    .annotated(&typed.ty)
                    .map(|named| fill_unknown(named, ty));
                self.bind(&typed.pat, annotated);
            }
            Pat::Paren(inner) => self.bind(&inner.pat, ty),
            Pat::Reference(inner) => self.bind(&inner.pat, ty.map(Ty::owned)),
            Pat::Or(cases) => cases
                .cases
                .iter()
                .for_each(|case| self.bind(case, ty.clone())),
            Pat::Tuple(parts) => {
                let whole = ty.filter(|ty| ty.is_tuple());
                let of = |at: usize| {
                    let whole = whole.as_ref()?;
                    let part = whole.args.get(at)?.clone();
                    Some(if whole.by_ref {
                        part.referenced()
                    } else {
                        part
                    })
                };
                let count = whole.as_ref().map_or(0, |whole| whole.args.len());
                self.bind_elements(parts.elems.iter().collect(), count, of);
            }
            Pat::TupleStruct(parts) => {
                let names = names_of(&parts.path);
                let last = names.last().map(Word::key);
                if matches!(last, Some("Ok" | "Some" | "Err")) {
                    let whole = ty.filter(Ty::is_wrapper);
                    let at = usize::from(last == Some("Err"));
                    let part = whole.and_then(|ty| {
                        let part = arg(&ty, at)?;
                        Some(if ty.by_ref { part.referenced() } else { part })
                    });
                    parts
                        .elems
                        .iter()
                        .for_each(|inner| self.bind(inner, part.clone()));
                    return;
                }
                let named = self.destructured(&names, Namespace::Value, ty.as_ref());
                let (shape, _) = named.unwrap_or_default();
                let symbols = self.symbols;
                let count = symbols.fields_of(&shape).len();
                let of = |at: usize| {
                    let at = Word::from_source(&at.to_string());
                    symbols.full_field(&shape, &at, ty.as_ref())
                };
                self.bind_elements(parts.elems.iter().collect(), count, of);
            }
            Pat::Struct(parts) => {
                let named = self.destructured(&names_of(&parts.path), Namespace::Type, ty.as_ref());
                let (shape, _) = named.unwrap_or_default();
                for part in &parts.fields {
                    let member = member(&part.member);
                    let field = self.symbols.full_field(&shape, &member, ty.as_ref());
                    self.bind(&part.pat, field);
                }
            }
            Pat::Slice(parts) => {
                let whole = ty.filter(|ty| is_sequence(ty.std_key()));
                let part = whole.as_ref().and_then(|ty| element_type(ty, ty.by_ref));
                for inner in &parts.elems {
                    match inner {
                        // `rest @ ..`
                        Pat::Ident(name) if name.subpat.is_some() => {
                            let rest = whole.clone().map(|ty| Ty {
                                name: Word::from_source(SLICE),
                                ..ty
                            });
                            self.add_variable(&name.ident, rest);
                        }
                        _ => self.bind(inner, part.clone()),
                    }
                }
            }
            _ => {}
        }
    }

    /// Binds positional sub-patterns; those after `..` are counted from the end.
    fn bind_elements(&mut self, parts: Vec<&Pat>, count: usize, of: impl Fn(usize) -> Option<Ty>) {
        let rest = parts.iter().position(|part| matches!(part, Pat::Rest(_)));
        for (idx, part) in parts.iter().enumerate() {
            let at = match rest {
                Some(rest) if idx > rest => (count + idx).saturating_sub(parts.len()),
                _ => idx,
            };
            self.bind(part, of(at));
        }
    }

    // ---- the text of a call ----

    /// Reads a whole text, and returns the type of its value.
    fn root(&mut self, root: Root<'_>) -> Option<Ty> {
        match root {
            Root::Block(block) => self.block(block),
            Root::Statements(stmts) => self.statements(stmts),
            Root::Value(value) => self.expr(value),
            Root::Pattern(pat) => {
                self.bind(pat, None);
                None
            }
            Root::Impl(items) => {
                items.iter().for_each(|item| self.impl_item(item));
                None
            }
            Root::Trait(items) => {
                items.iter().for_each(|item| self.trait_item(item));
                None
            }
            Root::Tokens(tokens) => {
                self.unparsed(tokens);
                None
            }
            Root::Type(_) | Root::Extern(_) => None,
        }
    }

    /// What is around the current place, with these variables.
    fn around(&self, variables: Passed) -> Around {
        Around {
            variables,
            scopes: self.scopes.around(),
            owner: self.owner.clone(),
            bounds: self.bounds.clone(),
            params: self.params.clone(),
        }
    }

    /// The variable of this number, as the code of a macro gets it.
    fn passed(&self, var: usize) -> Variable {
        let var = &self.vars[var];
        Variable {
            name: var.name.clone(),
            binding: var.binding.clone(),
            certainty: var.certainty,
            ty: var.ty.clone(),
        }
    }

    // ---- statements ----

    fn block(&mut self, block: &syn::Block) -> Option<Ty> {
        let base = self.vars.len();
        self.scopes.enter_block(block, base);
        let ty = self.statements(&block.stmts);
        self.scopes.leave();
        self.vars.truncate(base);
        ty
    }

    /// Reads statements in the current scope, and returns the type of the last one.
    fn statements(&mut self, stmts: &[Stmt]) -> Option<Ty> {
        let mut last = None;
        for stmt in stmts {
            last = None;
            match stmt {
                Stmt::Local(local) => {
                    let mut ty = None;
                    if let Some(init) = &local.init {
                        ty = self.expr(&init.expr);
                        if let Some((_, otherwise)) = &init.diverge {
                            self.expr(otherwise);
                        }
                    }
                    self.bind_local(local, ty);
                }
                Stmt::Expr(expr, semi) => {
                    let ty = self.expr(expr);
                    last = ty.filter(|_| semi.is_none());
                }
                Stmt::Macro(call) => {
                    let ty = self.macro_call(&call.mac);
                    last = ty.filter(|_| call.semi_token.is_none());
                }
                Stmt::Item(item) => self.item(item),
            }
        }
        last
    }

    /// Reads a member of an `impl` in a body.
    fn impl_item(&mut self, item: &syn::ImplItem) {
        match item {
            syn::ImplItem::Fn(item) => self.function(&item.sig, &item.block),
            syn::ImplItem::Const(item) => self.value(&item.expr),
            syn::ImplItem::Macro(item) => self.member_call(&item.mac),
            _ => {}
        }
    }

    /// Reads a member of a trait in a body.
    fn trait_item(&mut self, item: &syn::TraitItem) {
        match item {
            syn::TraitItem::Fn(item) => {
                if let Some(block) = &item.default {
                    self.function(&item.sig, block);
                }
            }
            syn::TraitItem::Const(item) => {
                if let Some((_, value)) = &item.default {
                    self.value(value);
                }
            }
            syn::TraitItem::Macro(item) => self.member_call(&item.mac),
            _ => {}
        }
    }

    /// Reads the code of an item declared in a body.
    fn item(&mut self, item: &syn::Item) {
        match item {
            syn::Item::Fn(item) => self.function(&item.sig, &item.block),
            syn::Item::Const(item) => self.value(&item.expr),
            syn::Item::Static(item) => self.value(&item.expr),
            syn::Item::Impl(item) => self.generic(&item.generics, |this| {
                let owner = this.scopes.owner_in_impl(item, this.owner.as_ref());
                let owner = Some(this.bounded(owner)).filter(Ty::is_known);
                let outer = std::mem::replace(&mut this.owner, owner);
                item.items.iter().for_each(|item| this.impl_item(item));
                this.owner = outer;
            }),
            syn::Item::Trait(item) => self.generic(&item.generics, |this| {
                let of = this.scopes.owner_in_trait(item);
                let outer = this.owner.replace(of);
                item.items.iter().for_each(|item| this.trait_item(item));
                this.owner = outer;
            }),
            syn::Item::Macro(item) => match &item.ident {
                // The rules of a `macro_rules!` may name the variables around it.
                Some(name) => {
                    let at = name.span().byte_range().start;
                    self.macros.insert(at, self.vars.len());
                    self.record_passed(name.span(), &item.mac.tokens);
                    self.unparsed(&item.mac.tokens);
                }
                None => {
                    self.macro_call(&item.mac);
                }
            },
            syn::Item::Mod(item) => {
                if let Some((_, items)) = &item.content {
                    self.scopes.enter_module(items, self.vars.len());
                    for item in items {
                        self.item(item);
                    }
                    self.scopes.leave();
                }
            }
            _ => {}
        }
    }

    /// Reads code of an item in a body: none of the variables around the item is in scope in it.
    fn detached(&mut self, read: impl FnOnce(&mut Self)) {
        let outer = std::mem::take(&mut self.vars);
        let macros = std::mem::take(&mut self.macros);
        let bound = self.scopes.detach();
        read(self);
        self.scopes.restore(bound);
        self.macros = macros;
        self.vars = outer;
    }

    /// Reads a function or a method in a body.
    fn function(&mut self, sig: &syn::Signature, block: &syn::Block) {
        let read = |this: &mut Self| {
            for input in &sig.inputs {
                match input {
                    syn::FnArg::Receiver(receiver) => {
                        let by_ref = receiver.reference.is_some() || Ty::of(&receiver.ty).by_ref;
                        this.bind_self(by_ref, Some(&receiver.self_token));
                    }
                    syn::FnArg::Typed(param) => {
                        let ty = this.annotated(&param.ty);
                        this.bind(&param.pat, ty);
                    }
                }
            }
            this.block(block);
        };
        self.detached(|this| this.generic(&sig.generics, read));
    }

    /// Reads a macro call in the place of a member of an `impl` or a trait in a body.
    fn member_call(&mut self, call: &syn::Macro) {
        self.detached(|this| {
            this.macro_call(call);
        });
    }

    /// Reads the value of a `const` or a `static` in a body.
    fn value(&mut self, value: &Expr) {
        self.detached(|this| {
            this.expr(value);
        });
    }

    /// Reads an item in a body that has these type parameters. Each shadows an outer one of its
    /// name.
    fn generic(&mut self, generics: &syn::Generics, read: impl FnOnce(&mut Self)) {
        let (bounds, params) = (self.bounds.clone(), self.params.len());
        let depth = self.scopes.depth();
        for name in type_params(generics) {
            self.bounds.remove(&name);
            self.params.push((name, depth));
        }
        for (name, bound) in bounds_of(generics) {
            let bound = self.scopes.resolve_type(bound, self.owner.as_ref());
            self.bounds.insert(name, bound);
        }
        read(self);
        self.params.truncate(params);
        self.bounds = bounds;
    }

    // ---- macros ----

    /// Records the variables in scope among the arguments of a macro call, or among the rules of a
    /// `macro_rules!`, by the position of `at` ([`BodyTypes::given`]).
    fn record_passed(&mut self, at: Span, tokens: &TokenStream) {
        let mut names = Vec::new();
        ident_tokens(tokens.clone(), &mut names);
        let variables = names.into_iter().filter_map(|name| {
            let variable = self.passed(self.var_named(&name)?);
            Some((name.span().byte_range().start, variable))
        });
        let variables: Passed = variables.collect();
        let at = at.byte_range().start;
        if self.has_own_text(at) {
            let around = self.around(variables.clone());
            self.reading.calls.insert(at, around);
        }
        self.reading.given.insert(at, variables);
    }

    /// Whether a call in an [`ExpandedBody`], whose `!` is at this position, stays there although
    /// its code is known.
    fn has_own_text(&self, bang: usize) -> bool {
        let (Some(_), CodeText::Body(calls)) = (self.map, self.scopes.text()) else {
            return false;
        };
        let call = calls.at(bang);
        call.is_some_and(|call| matches!(call.code, CodeOfCall::Expanded { .. }))
    }

    /// Reads the tokens of a macro that are no expressions: each `{ .. }` that is a block, and the
    /// variables among the rest. What a `let`, a loop or a closure in the rest binds is in scope in
    /// all of these tokens.
    fn unparsed(&mut self, tokens: &TokenStream) {
        let base = self.vars.len();
        let mut blocks = Vec::new();
        let rest = take_blocks(tokens.clone(), &mut blocks);
        let mut names = BTreeSet::new();
        uses_and_names(rest.clone(), &mut Imports::default(), &mut names);
        let mut idents = Vec::new();
        ident_tokens(rest.clone(), &mut idents);
        let bound = idents.iter().map(|name| (Word::of(name), name));
        let bound = bound.filter(|(name, _)| names.contains(name));
        let mut bound: BTreeSet<(Word, Origin)> = bound
            .map(|(name, token)| (name, self.origin_of(token)))
            .collect();
        // A variable that is certainly in scope stays certain.
        bound.retain(|(name, origin)| self.var_from(name, origin).is_none());
        self.vars
            .extend(bound.into_iter().map(|(name, origin)| Var {
                name,
                origin,
                binding: None,
                ty: None,
                certainty: Certainty::Guessed,
            }));
        self.unparsed_calls(tokens.clone());
        self.unparsed_names(rest);
        for block in &blocks {
            self.block(block);
        }
        self.vars.truncate(base);
    }

    /// Records the macro calls among such tokens. Those in a block are recorded again with it.
    fn unparsed_calls(&mut self, tokens: TokenStream) {
        let tokens: Vec<TokenTree> = tokens.into_iter().collect();
        for (at, token) in tokens.iter().enumerate() {
            match (token, tokens.get(at + 1)) {
                (TokenTree::Group(group), _) => self.unparsed_calls(group.stream()),
                (TokenTree::Punct(p), Some(TokenTree::Group(args))) if p.as_char() == '!' => {
                    self.record_passed(p.span(), &args.stream());
                }
                _ => {}
            }
        }
    }

    /// Records the variables among such tokens.
    fn unparsed_names(&mut self, tokens: TokenStream) {
        let tokens: Vec<TokenTree> = tokens.into_iter().collect();
        for (at, token) in tokens.iter().enumerate() {
            match token {
                TokenTree::Group(group) => self.unparsed_names(group.stream()),
                TokenTree::Ident(name) => {
                    let is_called = matches!(tokens.get(at + 1), Some(TokenTree::Group(args)) if args.delimiter() == Delimiter::Parenthesis);
                    let var = self.var_named(name);
                    let is_variable =
                        |var: &usize| self.vars[*var].certainty.is_variable(is_called);
                    if let Some(var) = var.filter(is_variable) {
                        self.record_variable(name, var);
                    }
                }
                _ => {}
            }
        }
    }

    fn all<'e>(&mut self, exprs: impl IntoIterator<Item = &'e Expr>) -> Vec<Option<Ty>> {
        exprs.into_iter().map(|expr| self.expr(expr)).collect()
    }

    // ---- expressions ----

    /// The type of an expression. The variables bound by a `let` condition stay in scope for the
    /// caller.
    fn expr(&mut self, expr: &Expr) -> Option<Ty> {
        let ty = self.type_of(expr);
        if let Some(ty) = ty.as_ref().filter(|ty| ty.is_known()) {
            self.reading.exprs.insert(range_of(expr), ty.clone());
        }
        ty
    }

    fn type_of(&mut self, expr: &Expr) -> Option<Ty> {
        match expr {
            Expr::Path(path) => {
                if let Some(at) = self.variable(path) {
                    return self.vars[at].ty.clone();
                }
                self.constructed(&names_of_expr(path), Construction::Value)
            }
            Expr::Lit(lit) => match &lit.lit {
                syn::Lit::Str(_) => Some(Ty::std("str", Vec::new()).referenced()),
                syn::Lit::Bool(_) => Some(Ty::std("bool", Vec::new())),
                syn::Lit::Char(_) => Some(Ty::std("char", Vec::new())),
                syn::Lit::Int(int) if !int.suffix().is_empty() => {
                    Some(Ty::std(int.suffix(), Vec::new()))
                }
                _ => None,
            },
            Expr::Paren(inner) => self.expr(&inner.expr),
            Expr::Group(inner) => self.expr(&inner.expr),
            Expr::Reference(inner) => self.reference_of(&inner.expr),
            Expr::RawAddr(inner) => {
                self.expr(&inner.expr);
                None
            }
            Expr::Unary(unary) => self.unary_of(unary),
            Expr::Field(field) => {
                let base = self.expr(&field.base)?;
                let base = base.pointee();
                let name = member(&field.member);
                if base.is_tuple() {
                    let part = arg(base, name.key().parse().ok()?)?;
                    return Some(if base.by_ref { part.referenced() } else { part });
                }
                let ty = self.symbols.full_field(
                    &FieldsOf::of_struct(&base.type_ref()),
                    &name,
                    Some(base),
                );
                let ty = ty.or_else(|| pipe_of(base, name.key()));
                known(ty.map(|ty| self.bounded(ty)))
            }
            Expr::Index(index) => {
                let base = self.expr(&index.expr);
                let at = self.expr(&index.index);
                let base = base?.pointee().clone();
                if at.is_some_and(|at| at.name == RANGE) {
                    let name = if is_sequence(base.std_key()) {
                        SLICE
                    } else {
                        "str"
                    };
                    return Some(
                        Ty {
                            name: Word::from_source(name),
                            ..base
                        }
                        .owned(),
                    );
                }
                let at = usize::from(is_map(base.std_key()));
                arg(&base, at).filter(|_| is_map(base.std_key()) || is_sequence(base.std_key()))
            }
            Expr::Range(range) => {
                let ends = self.all(range.start.iter().chain(&range.end).map(|end| &**end));
                let of = ends.into_iter().flatten().next();
                Some(Ty::built_in(RANGE, vec![of.unwrap_or_else(Ty::unknown)]))
            }
            Expr::Tuple(parts) => {
                let parts = self.all(&parts.elems);
                Some(Ty::tuple(parts))
            }
            Expr::Array(parts) => {
                let of = self.all(&parts.elems).into_iter().fold(None, join);
                Some(Ty::built_in(ARRAY, vec![of.unwrap_or_else(Ty::unknown)]))
            }
            Expr::Repeat(repeat) => {
                let of = self.expr(&repeat.expr);
                self.expr(&repeat.len);
                Some(Ty::built_in(ARRAY, vec![of.unwrap_or_else(Ty::unknown)]))
            }
            Expr::Cast(cast) => {
                self.expr(&cast.expr);
                self.annotated(&cast.ty)
            }
            Expr::Call(call) => self.call(call),
            Expr::MethodCall(call) => self.method_call(call),
            Expr::Macro(call) => self.macro_call(&call.mac),
            Expr::Try(inner) => self.expr(&inner.expr).and_then(|ty| ty.payload()),
            Expr::Block(inner) if inner.label.is_none() => self.block(&inner.block),
            Expr::Block(inner) => self.labeled_block(inner),
            Expr::Unsafe(inner) => self.block(&inner.block),
            Expr::Const(inner) => self.block(&inner.block),
            Expr::Async(inner) => {
                self.block(&inner.block);
                None
            }
            Expr::Loop(inner) => self.loop_of(inner),
            Expr::If(branch) => {
                let base = self.vars.len();
                self.expr(&branch.cond);
                let ty = self.block(&branch.then_branch);
                self.vars.truncate(base);
                let other = branch
                    .else_branch
                    .as_ref()
                    .and_then(|(_, other)| self.expr(other));
                join(ty, other)
            }
            Expr::While(turn) => {
                let base = self.vars.len();
                self.enter_target(turn.label.as_ref(), false);
                self.expr(&turn.cond);
                self.block(&turn.body);
                self.leave_loop();
                self.vars.truncate(base);
                None
            }
            Expr::ForLoop(turn) => {
                let over = self.expr(&turn.expr);
                let base = self.vars.len();
                self.bind(&turn.pat, over.as_ref().and_then(iteration_item));
                self.enter_target(turn.label.as_ref(), false);
                self.block(&turn.body);
                self.leave_loop();
                self.vars.truncate(base);
                None
            }
            Expr::Let(let_expr) => {
                let ty = self.expr(&let_expr.expr);
                self.bind(&let_expr.pat, ty);
                Some(Ty::std("bool", Vec::new()))
            }
            Expr::Match(choice) => {
                let on = self.expr(&choice.expr);
                let mut ty = None;
                for arm in &choice.arms {
                    let base = self.vars.len();
                    self.bind(&arm.pat, on.clone());
                    if let Some((_, guard)) = &arm.guard {
                        self.expr(guard);
                    }
                    let of_arm = self.expr(&arm.body);
                    ty = join(ty, of_arm);
                    self.vars.truncate(base);
                }
                ty
            }
            Expr::Closure(closure) => {
                self.closure(closure, &[]);
                None
            }
            Expr::Binary(both) => {
                use syn::BinOp;
                let left = self.expr(&both.left);
                let right = self.expr(&both.right);
                match both.op {
                    BinOp::Eq(_)
                    | BinOp::Ne(_)
                    | BinOp::Lt(_)
                    | BinOp::Le(_)
                    | BinOp::Gt(_)
                    | BinOp::Ge(_)
                    | BinOp::And(_)
                    | BinOp::Or(_) => Some(Ty::std("bool", Vec::new())),
                    // The output type of an operator implemented by the program is not looked up.
                    _ => {
                        let is_number = |ty: &Ty| is_number(ty.std_key());
                        let ty = left.filter(|ty| is_number(ty) || ty.std_key() == "String");
                        ty.or(right.filter(is_number)).map(Ty::owned)
                    }
                }
            }
            Expr::Assign(assign) => self.assignment(assign),
            Expr::Return(leave) => {
                self.all(leave.expr.as_deref());
                None
            }
            Expr::Break(leave) => {
                self.leave_by(leave);
                None
            }
            Expr::Await(wait) => {
                self.expr(&wait.base);
                None
            }
            Expr::Struct(literal) => self.struct_of(literal),
            _ => None,
        }
    }

    /// The return type of a closure whose parameters have these types.
    fn closure(&mut self, closure: &syn::ExprClosure, given: &[Option<Ty>]) -> Option<Ty> {
        let base = self.vars.len();
        for (at, param) in closure.inputs.iter().enumerate() {
            self.bind(param, given.get(at).cloned().flatten());
        }
        let ty = self.expr(&closure.body);
        self.vars.truncate(base);
        match &closure.output {
            syn::ReturnType::Type(_, output) => {
                self.annotated(output).map(|named| fill_unknown(named, ty))
            }
            syn::ReturnType::Default => ty,
        }
    }

    /// The return type of an argument that is called with values of these types.
    fn callable_return(&mut self, arg: Option<&Expr>, given: &[Option<Ty>]) -> Option<Ty> {
        match arg? {
            Expr::Closure(closure) => self.closure(closure, given),
            Expr::Path(path) => {
                if self.variable(path).is_some() {
                    return None;
                }
                let names = names_of_expr(path);
                let first = given.first().cloned().flatten();
                match names.last()?.key() {
                    "Some" => option_of(first),
                    "Ok" => Some(Ty::std(
                        "Result",
                        vec![first.unwrap_or_else(Ty::unknown), Ty::unknown()],
                    )),
                    "clone" => first.map(Ty::owned),
                    "to_owned" => first.map(owned_clone),
                    "to_string" => Some(Ty::std("String", Vec::new())),
                    _ => self.path_return(&names),
                }
            }
            other => {
                self.expr(other);
                None
            }
        }
    }

    /// The return type of a call of this path, inferred from the path alone.
    fn path_return(&self, names: &[Word]) -> Option<Ty> {
        let found = match self.scopes.resolve(names, Namespace::Value) {
            Resolved::Local(LocalItem::Function(ret)) => return known(ret),
            Resolved::Local(_) => return self.constructed(names, Construction::Call),
            Resolved::Outside(found) => found,
        };
        if let Some(ty) = self
            .returns
            .of_path(&found, self.owner.as_ref(), &self.bounds)
        {
            return known(Some(ty));
        }
        // `Effect::op(..)`
        let op = found.iter().find_map(|found| match found.path.as_slice() {
            [.., effect, op] => self
                .symbols
                .op(self.symbols.effect_at(&found.module, effect)?, op)?
                .ret
                .clone(),
            _ => None,
        });
        if op.is_some() {
            return op;
        }
        if let Some(ty) = self.constructed(names, Construction::Call) {
            return Some(ty);
        }
        let [.., _, name] = names else {
            return None;
        };
        let ty = self
            .symbols
            .resolve_type(Ty::written(names[..names.len() - 1].to_vec()), self.module);
        let is_constructor = matches!(
            name.key(),
            "new" | "with_capacity" | "from" | "from_iter" | "default"
        );
        let is_std = is_sequence(ty.std_key())
            || is_set(ty.std_key())
            || is_map(ty.std_key())
            || is_number(ty.std_key());
        (is_constructor && (is_std || ty.std_key() == "String")).then_some(ty)
    }

    fn call(&mut self, call: &syn::ExprCall) -> Option<Ty> {
        let given = self.all(&call.args);
        let Expr::Path(path) = &*call.func else {
            self.expr(&call.func);
            return None;
        };
        let names = names_of_expr(path);
        if let Some(name) = path.path.get_ident()
            && let Some(var) = self.var_named(name)
            && self.vars[var].certainty.is_variable(true)
        {
            self.variable(path);
            return None;
        }
        let first = given.first().cloned().flatten();
        let or_unknown = |ty: Option<Ty>| ty.unwrap_or_else(Ty::unknown);
        match names.iter().map(Word::key).collect::<Vec<_>>().as_slice() {
            ["Some"] => option_of(first),
            ["Ok"] => Some(Ty::std("Result", vec![or_unknown(first), Ty::unknown()])),
            ["Err"] => Some(Ty::std("Result", vec![Ty::unknown(), or_unknown(first)])),
            [.., of @ ("Box" | "Rc" | "Arc"), "new"] => Some(Ty::std(of, vec![or_unknown(first)])),
            [.., "Rc" | "Arc" | "Clone", "clone"] => first.map(|ty| {
                // `Clone::clone(&x)` of a reference `x`.
                match clone_copies_reference(self.symbols, &ty) {
                    true => ty,
                    false => ty.owned(),
                }
            }),
            [.., "mem", "take" | "replace"] => first.map(Ty::owned),
            [.., "iter", "once"] => iterator_of(first),
            [.., "from" | "from_iter"] if names.len() > 1 => {
                let constructed = self.path_return(&names)?;
                let item = first
                    .as_ref()
                    .filter(|_| constructed.args.is_empty())
                    .and_then(iteration_item);
                let is_std = is_container(constructed.std_key())
                    && !self.symbols.is_program_type(&constructed);
                Some(match item.filter(|_| is_std) {
                    Some(item) if is_map(constructed.std_key()) => Ty {
                        args: item.args,
                        ..constructed
                    },
                    Some(item) => Ty {
                        args: vec![item],
                        ..constructed
                    },
                    None => constructed,
                })
            }
            _ => self.path_call(&names, given),
        }
    }

    fn macro_call(&mut self, mac: &syn::Macro) -> Option<Ty> {
        let bang = mac.bang_token.span();
        self.record_passed(bang, &mac.tokens);
        let at = bang.byte_range().start;
        let of_text = self.values.and_then(|values| values.get(&at)).cloned();
        let of_args = self.macro_args(mac);
        of_text.or(of_args)
    }

    /// Reads the arguments of a macro call, and returns the type of the call if the macro is one
    /// of the standard library.
    fn macro_args(&mut self, mac: &syn::Macro) -> Option<Ty> {
        let name = Word::of(&mac.path.segments.last()?.ident);
        if name == "matches" {
            let Some(Matches { value, pat, guard }) = matches_args(mac) else {
                self.unparsed(&mac.tokens);
                return None;
            };
            let on = self.expr(&value);
            let base = self.vars.len();
            self.bind(&pat, on);
            self.all(&guard);
            self.vars.truncate(base);
            return None;
        }
        let Some(args) = macro_args(name.key(), mac) else {
            self.unparsed(&mac.tokens);
            return None;
        };
        let given = args.iter().map(|arg| match arg {
            // `name = value` is a named format argument.
            Expr::Assign(named) => {
                if let Expr::Path(path) = &*named.left
                    && let Some(name) = path.path.get_ident()
                {
                    self.record(name, NameUse::Label);
                } else {
                    self.expr(&named.left);
                }
                self.expr(&named.right)
            }
            _ => self.expr(arg),
        });
        let first = given.collect::<Vec<_>>().into_iter().fold(None, join);
        match name.key() {
            "vec" => Some(Ty::std("Vec", vec![first.unwrap_or_else(Ty::unknown)])),
            "format" => Some(Ty::std("String", Vec::new())),
            _ => None,
        }
    }

    // ---- methods ----

    fn method_call(&mut self, call: &syn::ExprMethodCall) -> Option<Ty> {
        let name = Word::of(&call.method);
        let ty = known(self.expr(&call.receiver));
        let Some(ty) = ty else {
            self.all(&call.args);
            return self.by_method_name(&name, None);
        };
        self.reading
            .receivers
            .insert(call.method.span().byte_range().start, ty.clone());
        if self.is_clone_of_reference(&name, &ty) {
            return self.same_reference(call, &ty);
        }
        // `clone` on an `Rc` clones the `Rc`, not its pointee.
        let on = if name == "clone" { &ty } else { ty.pointee() };
        if self.symbols.is_program_type(on) || !is_std(on.std_key()) {
            let on = on.clone();
            self.all(&call.args);
            let ty = self.returns.of_method(&on, &name);
            return known(ty.map(|ty| self.bounded(ty)))
                .or_else(|| self.by_method_name(&name, Some(&on)));
        }
        let mut on = on.clone();
        on.by_ref |= ty.by_ref;
        let given = match on.std_key() {
            "Option" | "Result" => self.on_wrapper(call, name.key(), &on),
            ITERATOR | "Iterator" | RANGE => self.on_iterator(call, name.key(), &on),
            "str" | "String" => self.on_text(call, name.key()),
            _ => self.on_container(call, name.key(), &on),
        };
        given.unwrap_or_else(|| {
            self.all(&call.args);
            self.by_method_name(&name, Some(&on))
        })
    }

    /// Whether the call only copies a reference. It and [`Self::same_reference`] are apart from
    /// [`Self::method_call`], which is recursive, to keep its frame small.
    fn is_clone_of_reference(&self, name: &Word, ty: &Ty) -> bool {
        matches!(name.key(), "clone" | "to_owned") && clone_copies_reference(self.symbols, ty)
    }

    fn same_reference(&mut self, call: &syn::ExprMethodCall, ty: &Ty) -> Option<Ty> {
        self.all(&call.args);
        Some(ty.clone())
    }

    /// Infers the type arguments of a container constructed without them (`Vec::new()`) from the
    /// values inserted into it.
    fn infer_args(&mut self, into: &Expr, args: Option<Vec<Ty>>) {
        if let (Expr::Path(path), Some(args)) = (into, args)
            && let Some(name) = path.path.get_ident()
            && let Some(var) = self.last_var(&Word::of(name), &self.origin_of(name))
            && let Some(ty) = &mut self.vars[var].ty
        {
            let inferred = Ty { args, ..ty.clone() };
            *ty = fill_unknown(ty.clone(), Some(inferred));
        }
    }

    /// The return types of methods that are recognized by name.
    fn by_method_name(&self, name: &Word, on: Option<&Ty>) -> Option<Ty> {
        match name.key() {
            "to_string" => Some(Ty::std("String", Vec::new())),
            "clone" => on.cloned().map(Ty::owned),
            "to_owned" => on.cloned().map(owned_clone),
            "borrow" | "borrow_mut" if on.is_some_and(|on| on.std_key() == "RefCell") => {
                on.and_then(|on| arg(on, 0)).map(Ty::referenced)
            }
            "lock" | "read" | "write"
                if on.is_some_and(|on| matches!(on.std_key(), "Mutex" | "RwLock")) =>
            {
                let inside = on.and_then(|on| arg(on, 0)).map(Ty::referenced)?;
                Some(Ty::std("Result", vec![inside, Ty::unknown()]))
            }
            _ if on.is_some_and(|on| returns_receiver(on.std_key(), name.key())) => {
                on.cloned().map(Ty::referenced)
            }
            "as_ref" | "as_mut" | "borrow" | "borrow_mut" => on.cloned().map(Ty::referenced),
            "as_str" => Some(Ty::std("str", Vec::new()).referenced()),
            "min" | "max" | "abs" | "pow" | "clamp" | "saturating_sub" | "saturating_add"
            | "wrapping_add" => on
                .filter(|on| is_number(on.std_key()))
                .cloned()
                .map(Ty::owned),
            _ => None,
        }
    }

    /// `Some(..)` with the return type, where the method is known.
    fn on_wrapper(
        &mut self,
        call: &syn::ExprMethodCall,
        name: &str,
        on: &Ty,
    ) -> Option<Option<Ty>> {
        let is_option = on.std_key() == "Option";
        let borrow_if = |ty: Ty| if on.by_ref { ty.referenced() } else { ty };
        let inside = arg(on, 0).map(borrow_if);
        let error = arg(on, 1).map(borrow_if);
        let borrowed = |ty: &Option<Ty>| ty.clone().map(Ty::referenced);
        let (first, second) = (call.args.first(), call.args.get(1));
        let whole = |ty: Option<Ty>| {
            let args = std::iter::once(ty).chain((!is_option).then(|| error.clone()));
            let args = args.map(|ty| ty.unwrap_or_else(Ty::unknown)).collect();
            Some(Ty::placed(on.name.written(), args, on.home.clone()))
        };
        let result = |ok: Option<Ty>, error: Option<Ty>| {
            let args = [ok, error].map(|ty| ty.unwrap_or_else(Ty::unknown));
            Some(Ty::std("Result", args.into()))
        };
        Some(match name {
            "unwrap" | "expect" | "unwrap_or_default" => {
                self.all(&call.args);
                inside
            }
            "unwrap_or" => {
                let other = first.and_then(|other| self.expr(other));
                inside.or(other)
            }
            "unwrap_or_else" => {
                let other = self.callable_return(first, &[error]);
                inside.or(other)
            }
            "unwrap_err" | "expect_err" => {
                self.all(&call.args);
                error
            }
            "map" => {
                let mapped = self.callable_return(first, &[inside]);
                whole(mapped)
            }
            "and_then" => self.callable_return(first, &[inside]),
            "filter" | "inspect" | "is_some_and" | "is_ok_and" | "is_none_or" | "is_err_and" => {
                let given = match name {
                    "filter" | "inspect" => borrowed(&inside),
                    "is_err_and" => error.clone(),
                    _ => inside.clone(),
                };
                self.callable_return(first, &[given]);
                if name.starts_with("is") {
                    Some(Ty::std("bool", Vec::new()))
                } else {
                    whole(inside)
                }
            }
            "map_or" => {
                let other = first.and_then(|other| self.expr(other));
                let mapped = self.callable_return(second, &[inside]);
                known(other).or(mapped)
            }
            "map_or_else" => {
                let other = self.callable_return(first, &[error]);
                let mapped = self.callable_return(second, &[inside]);
                known(other).or(mapped)
            }
            "map_err" => {
                let mapped = self.callable_return(first, &[error]);
                result(inside, mapped)
            }
            "ok_or" => {
                let error = first.and_then(|error| self.expr(error));
                result(inside, error)
            }
            "ok_or_else" => {
                let error = self.callable_return(first, &[]);
                result(inside, error)
            }
            "context" | "with_context" => {
                self.all(&call.args);
                result(inside, None)
            }
            "ok" => option_of(inside),
            "err" => option_of(error),
            "or" | "xor" => {
                self.all(&call.args);
                whole(inside)
            }
            "or_else" => {
                self.callable_return(first, std::slice::from_ref(&error));
                whole(inside)
            }
            "and" => first.and_then(|other| self.expr(other)),
            "as_ref" | "as_mut" => {
                let args = on.args.iter().cloned().map(Ty::referenced).collect();
                Some(Ty::placed(on.name.written(), args, on.home.clone()))
            }
            "as_deref" | "as_deref_mut" => whole(inside.map(as_deref_type)),
            "clone" | "take" | "replace" => {
                self.all(&call.args);
                Some(on.clone().owned())
            }
            "cloned" | "copied" => whole(inside.map(Ty::owned)),
            "flatten" => inside,
            "zip" => {
                let other = first
                    .and_then(|other| self.expr(other))
                    .and_then(|other| other.payload());
                option_of(Some(Ty::tuple(vec![inside, other])))
            }
            "iter" | "iter_mut" => iterator_of(borrowed(&inside)),
            "into_iter" => iterator_of(inside),
            "is_some" | "is_none" | "is_ok" | "is_err" => Some(Ty::std("bool", Vec::new())),
            "insert" | "get_or_insert" | "get_or_insert_with" => {
                self.all(&call.args);
                borrowed(&inside)
            }
            _ => return None,
        })
    }

    fn on_iterator(
        &mut self,
        call: &syn::ExprMethodCall,
        name: &str,
        on: &Ty,
    ) -> Option<Option<Ty>> {
        let item = arg(on, 0);
        let borrowed = item.clone().map(Ty::referenced);
        let (first, second) = (call.args.first(), call.args.get(1));
        Some(match name {
            "map" => {
                let mapped = self.callable_return(first, &[item]);
                iterator_of(known(mapped))
            }
            "filter_map" | "map_while" => {
                let mapped = self.callable_return(first, &[item]);
                iterator_of(mapped.and_then(|ty| ty.payload()))
            }
            "flat_map" => {
                let mapped = self.callable_return(first, &[item]);
                iterator_of(mapped.as_ref().and_then(iteration_item))
            }
            "flatten" => iterator_of(item.as_ref().and_then(iteration_item)),
            "find_map" => self.callable_return(first, &[item]),
            "filter" | "skip_while" | "take_while" | "inspect" => {
                self.callable_return(first, &[borrowed]);
                iterator_of(item)
            }
            "find" | "rfind" | "max_by_key" | "min_by_key" => {
                self.callable_return(first, &[borrowed]);
                option_of(item)
            }
            "max_by" | "min_by" => {
                self.callable_return(first, &[borrowed.clone(), borrowed]);
                option_of(item)
            }
            "reduce" => {
                self.callable_return(first, &[item.clone(), item.clone()]);
                option_of(item)
            }
            "any" | "all" => {
                self.callable_return(first, &[item]);
                Some(Ty::std("bool", Vec::new()))
            }
            "position" | "rposition" => {
                self.callable_return(first, &[item]);
                option_of(Some(Ty::std("usize", Vec::new())))
            }
            "for_each" | "try_for_each" => {
                self.callable_return(first, &[item]);
                None
            }
            "fold" | "try_fold" => {
                let start = first.and_then(|start| self.expr(start));
                self.callable_return(second, &[start.clone(), item]);
                start.filter(|_| name == "fold")
            }
            "partition" => {
                self.callable_return(first, &[borrowed]);
                let part = Some(Ty::built_in(
                    COLLECTED,
                    vec![item.unwrap_or_else(Ty::unknown)],
                ));
                Some(Ty::tuple(vec![part.clone(), part]))
            }
            "enumerate" => iterator_of(Some(Ty::tuple(vec![
                Some(Ty::std("usize", Vec::new())),
                item,
            ]))),
            "zip" => {
                let other = first.and_then(|other| self.expr(other));
                iterator_of(Some(Ty::tuple(vec![
                    item,
                    other.as_ref().and_then(iteration_item),
                ])))
            }
            "chain" => {
                let other = first.and_then(|other| self.expr(other));
                iterator_of(join(item, other.as_ref().and_then(iteration_item)))
            }
            "by_ref" => iterator_of(item).map(Ty::referenced),
            "unzip" => {
                let all = |part| Some(Ty::built_in(COLLECTED, vec![part]));
                let parts = item.filter(Ty::is_tuple)?.args;
                Some(Ty::tuple(parts.into_iter().map(all).collect()))
            }
            "rev" | "skip" | "take" | "step_by" | "fuse" | "cycle" | "peekable" | "iter"
            | "into_iter" | "clone" => {
                self.all(&call.args);
                iterator_of(item)
            }
            "cloned" | "copied" => iterator_of(item.map(Ty::owned)),
            "next" | "last" | "nth" | "next_back" | "max" | "min" => {
                self.all(&call.args);
                option_of(item)
            }
            "peek" => option_of(borrowed),
            "count" | "len" => Some(Ty::std("usize", Vec::new())),
            "sum" | "product" => item.map(Ty::owned),
            "collect" => {
                let inferred = Some(Ty::built_in(
                    COLLECTED,
                    vec![item.unwrap_or_else(Ty::unknown)],
                ));
                let turbofish = call.turbofish.as_ref().and_then(|fish| fish.args.first());
                match turbofish {
                    Some(syn::GenericArgument::Type(named)) => self
                        .annotated(named)
                        .map(|named| fill_unknown(named, inferred)),
                    _ => inferred,
                }
            }
            _ => return None,
        })
    }

    fn on_text(&mut self, call: &syn::ExprMethodCall, name: &str) -> Option<Option<Ty>> {
        let text = || Some(Ty::std("str", Vec::new()).referenced());
        let given = match name {
            "chars" => iterator_of(Some(Ty::std("char", Vec::new()))),
            "bytes" => iterator_of(Some(Ty::std("u8", Vec::new()))),
            "char_indices" => iterator_of(Some(Ty::tuple(vec![
                Some(Ty::std("usize", Vec::new())),
                Some(Ty::std("char", Vec::new())),
            ]))),
            "lines"
            | "split"
            | "splitn"
            | "rsplit"
            | "rsplitn"
            | "split_whitespace"
            | "split_terminator"
            | "split_inclusive"
            | "split_ascii_whitespace"
            | "matches" => iterator_of(text()),
            "trim" | "trim_start" | "trim_end" | "trim_matches" | "trim_start_matches"
            | "trim_end_matches" | "as_str" => text(),
            "strip_prefix" | "strip_suffix" | "get" => option_of(text()),
            "split_once" | "rsplit_once" => option_of(Some(Ty::tuple(vec![text(), text()]))),
            "split_at" => Some(Ty::tuple(vec![text(), text()])),
            "find" | "rfind" => option_of(Some(Ty::std("usize", Vec::new()))),
            "as_bytes" => Some(Ty::built_in(SLICE, vec![Ty::std("u8", Vec::new())]).referenced()),
            "into_bytes" => Some(Ty::std("Vec", vec![Ty::std("u8", Vec::new())])),
            "to_uppercase" | "to_lowercase" | "to_ascii_uppercase" | "to_ascii_lowercase"
            | "replace" | "replacen" | "repeat" | "to_string" | "to_owned" => {
                Some(Ty::std("String", Vec::new()))
            }
            "len" => Some(Ty::std("usize", Vec::new())),
            "is_empty" | "contains" | "starts_with" | "ends_with" => {
                Some(Ty::std("bool", Vec::new()))
            }
            "parse" => {
                let target = call
                    .turbofish
                    .as_ref()
                    .and_then(|fish| fish.args.first())
                    .and_then(|arg| match arg {
                        syn::GenericArgument::Type(ty) => self.annotated(ty),
                        _ => None,
                    })
                    .unwrap_or_else(Ty::unknown);
                Some(Ty::std("Result", vec![target, Ty::unknown()]))
            }
            _ => return None,
        };
        for arg in &call.args {
            // `text.split(|c| ..)`
            self.callable_return(Some(arg), &[Some(Ty::std("char", Vec::new()))]);
        }
        Some(given)
    }

    fn on_container(
        &mut self,
        call: &syn::ExprMethodCall,
        name: &str,
        on: &Ty,
    ) -> Option<Option<Ty>> {
        let is_map = is_map(on.std_key());
        let first = call.args.first();
        let borrowed = |at: usize| arg(on, at).map(Ty::referenced);
        let slice = || {
            Some(
                Ty {
                    name: Word::from_source(SLICE),
                    ..on.clone()
                }
                .referenced(),
            )
        };
        if is_inserting(name) {
            let given = self.all(&call.args);
            self.infer_args(&call.receiver, inserted_type_args(name, on, &given));
            return Some(if name == "insert" && is_map {
                option_of(arg(on, 1))
            } else {
                None
            });
        }
        let given = match name {
            "iter" | "iter_mut" => iterator_of(element_type(on, true)),
            "into_iter" => iterator_of(element_type(on, on.by_ref)),
            "drain" => iterator_of(element_type(on, false)),
            "keys" => iterator_of(borrowed(0)),
            "values" | "values_mut" => iterator_of(borrowed(1)),
            "into_keys" => iterator_of(arg(on, 0)),
            "into_values" => iterator_of(arg(on, 1)),
            "range" => iterator_of(element_type(on, true)),
            "get" | "get_mut" if is_map => option_of(borrowed(1)),
            "get" | "get_mut" => {
                let at = first.and_then(|at| self.expr(at));
                let is_range = at.is_some_and(|at| at.name == RANGE);
                return Some(option_of(if is_range { slice() } else { borrowed(0) }));
            }
            "first" | "last" | "first_mut" | "last_mut" | "front" | "back" | "front_mut"
            | "back_mut" | "peek" => option_of(borrowed(0)),
            "get_key_value" | "first_key_value" | "last_key_value" => {
                option_of(element_type(on, true))
            }
            "pop" | "pop_front" | "pop_back" => option_of(element_type(on, false)),
            "pop_first" | "pop_last" => option_of(element_type(on, false)),
            "remove" | "insert" if is_map => option_of(arg(on, 1)),
            "remove" if on.std_key() == "Vec" => arg(on, 0),
            "remove" if on.std_key() == "VecDeque" => option_of(arg(on, 0)),
            "swap_remove" => arg(on, 0),
            "take" => option_of(arg(on, 0)),
            "windows" | "chunks" | "chunks_exact" | "rchunks" => iterator_of(slice()),
            "as_slice" | "as_mut_slice" => slice(),
            "to_vec" | "into_vec" | "into_sorted_vec" | "split_off" => {
                Some(Ty::std("Vec", on.args.clone()))
            }
            "split_at" => Some(Ty::tuple(vec![slice(), slice()])),
            "split_first" => option_of(Some(Ty::tuple(vec![borrowed(0), slice()]))),
            "split_last" => option_of(Some(Ty::tuple(vec![borrowed(0), slice()]))),
            "union" | "intersection" | "difference" | "symmetric_difference" => {
                iterator_of(borrowed(0))
            }
            "len" => Some(Ty::std("usize", Vec::new())),
            "is_empty" | "contains" | "contains_key" | "starts_with" | "ends_with" => {
                Some(Ty::std("bool", Vec::new()))
            }
            "retain" | "retain_mut" if is_map => {
                self.callable_return(first, &[borrowed(0), borrowed(1)]);
                return Some(None);
            }
            "sort_by" | "sort_unstable_by" | "dedup_by" => {
                self.callable_return(first, &[borrowed(0), borrowed(0)]);
                return Some(None);
            }
            "retain"
            | "retain_mut"
            | "sort_by_key"
            | "sort_unstable_by_key"
            | "sort_by_cached_key"
            | "partition_point"
            | "dedup_by_key"
            | "binary_search_by"
            | "split" => {
                self.callable_return(first, &[borrowed(0)]);
                return Some(iterator_of(slice()).filter(|_| name == "split"));
            }
            "binary_search_by_key" => {
                self.all(first);
                self.callable_return(call.args.get(1), &[borrowed(0)]);
                return Some(None);
            }
            _ => return None,
        };
        self.all(&call.args);
        Some(given)
    }
}

/// The types that come from more than one place: what is assigned to a variable later, what a
/// `break` gives, what the fields of a literal tell of its type arguments, and a capability used as
/// a value. A type that these do not determine stays unknown.
///
/// The recursion over a body goes through [`Inferrer::type_of`] and the functions that call it
/// again. What they would keep for these types is in functions of their own, which are not inlined:
/// it would add to the stack that each level of nesting takes.
impl Inferrer<'_> {
    #[inline(never)]
    fn bind_local(&mut self, local: &syn::Local, ty: Option<Ty>) {
        let base = self.vars.len();
        // Not `known`: the pattern may annotate what is collected.
        match &local.pat {
            Pat::Type(typed) => {
                let annotated = self
                    .annotated(&typed.ty)
                    .map(|named| fill_unknown(named, ty));
                self.bind(&typed.pat, annotated);
            }
            pat => self.bind(pat, ty),
        }
        self.expect_assignments(base, local.init.is_some());
    }

    #[inline(never)]
    fn reference_of(&mut self, inner: &Expr) -> Option<Ty> {
        let ty = self.expr(inner);
        ty.or_else(|| self.capability(inner)).map(Ty::referenced)
    }

    #[inline(never)]
    fn unary_of(&mut self, unary: &syn::ExprUnary) -> Option<Ty> {
        let ty = self.expr(&unary.expr);
        match unary.op {
            // `*Struct`: a copy of the capability for an `#[effect] struct`.
            syn::UnOp::Deref(_) => {
                known(ty.map(deref_type)).or_else(|| self.copied_capability(&unary.expr))
            }
            _ => ty.map(Ty::owned),
        }
    }

    #[inline(never)]
    fn loop_of(&mut self, inner: &syn::ExprLoop) -> Option<Ty> {
        self.enter_target(inner.label.as_ref(), false);
        self.block(&inner.body);
        self.leave_target().ty()
    }

    /// Leaves a `while` or a `for`, which have no value.
    #[inline(never)]
    fn leave_loop(&mut self) {
        self.targets.pop();
    }

    #[inline(never)]
    fn assignment(&mut self, assign: &syn::ExprAssign) -> Option<Ty> {
        self.expr(&assign.left);
        let ty = self.expr(&assign.right);
        let ty = self.given_value(&assign.right, ty);
        self.assign(&assign.left, ty);
        None
    }

    #[inline(never)]
    fn struct_of(&mut self, literal: &syn::ExprStruct) -> Option<Ty> {
        let mut given = Vec::new();
        for field in &literal.fields {
            let ty = self.expr(&field.expr);
            given.push((member(&field.member), known(ty)));
        }
        self.all(literal.rest.as_deref());
        let names = names_of(&literal.path);
        let ty = self.constructed(&names, Construction::Literal)?;
        Some(self.with_field_args(ty, &names, Namespace::Type, &given))
    }

    /// The type of a call of a path that is no function of the standard library: `args` are the
    /// types of its arguments.
    #[inline(never)]
    fn path_call(&self, names: &[Word], args: Vec<Option<Ty>>) -> Option<Ty> {
        let ty = self.path_return(names)?;
        let args = args.into_iter().enumerate();
        let args = args.map(|(at, ty)| (Word::from_source(&at.to_string()), known(ty)));
        let args: Vec<_> = args.collect();
        Some(self.with_field_args(ty, names, Namespace::Value, &args))
    }

    /// Lets the variables of a `let`, those from `base` on, whose types are not complete, get the
    /// rest from assignments.
    #[inline(never)]
    fn expect_assignments(&mut self, base: usize, initialized: bool) {
        for var in &self.vars[base..] {
            if var.ty.as_ref().is_none_or(is_partial)
                && let Some(binding) = var.binding.clone()
            {
                self.late.push(Late {
                    binding,
                    initialized,
                    before: None,
                });
            }
        }
    }

    /// The type of a value that is assigned or broken with: `None` alone is an `Option` of
    /// something.
    fn given_value(&self, value: &Expr, ty: Option<Ty>) -> Option<Ty> {
        known(ty).or_else(|| {
            let Expr::Path(path) = value else {
                return None;
            };
            let is_variable = path
                .path
                .get_ident()
                .is_some_and(|name| self.var_named(name).is_some());
            let is_none = path.path.get_ident().is_some_and(|name| name == "None");
            (is_none && !is_variable).then(|| option_of(None)).flatten()
        })
    }

    /// Takes the type of a value for the places it is assigned to. Of a destructuring assignment,
    /// the parts of tuples and arrays are followed.
    fn assign(&mut self, left: &Expr, ty: Option<Ty>) {
        match left {
            Expr::Path(path) => {
                if let Some(name) = path.path.get_ident()
                    && let Some(var) = self.var_named(name)
                {
                    self.assign_variable(var, ty);
                }
            }
            Expr::Paren(inner) => self.assign(&inner.expr, ty),
            Expr::Group(inner) => self.assign(&inner.expr, ty),
            Expr::Tuple(parts) => {
                let whole = ty
                    .filter(|ty| ty.is_tuple() && !ty.by_ref && ty.args.len() == parts.elems.len());
                for (at, part) in parts.elems.iter().enumerate() {
                    let of = whole.as_ref().and_then(|whole| arg(whole, at));
                    self.assign(part, of);
                }
            }
            Expr::Array(parts) => {
                let whole = ty.filter(|ty| ty.name == ARRAY && !ty.by_ref);
                let of = whole.and_then(|whole| arg(&whole, 0));
                for part in &parts.elems {
                    self.assign(part, of.clone());
                }
            }
            _ => {}
        }
    }

    fn assign_variable(&mut self, var: usize, ty: Option<Ty>) {
        let Some(binding) = &self.vars[var].binding else {
            return;
        };
        let Some(at) = self.late.iter().rposition(|late| late.binding == *binding) else {
            return;
        };
        let now = self.vars[var].ty.clone();
        // A reference is coerced to the type of the first value, which may not be known.
        let coerced = |ty: &Ty| ty.by_ref && now.is_none() && self.late[at].initialized;
        let joined = ty.filter(|ty| !coerced(ty)).and_then(|ty| match &now {
            Some(now) => agreed(now.clone(), ty),
            None => Some(ty),
        });
        match joined {
            Some(joined) => {
                self.late[at].before.get_or_insert(now);
                self.vars[var].ty = Some(joined);
            }
            None => {
                if let Some(before) = self.late.remove(at).before {
                    self.vars[var].ty = before;
                }
            }
        }
    }

    fn label_of(&self, label: &syn::Lifetime) -> (Word, Origin) {
        (Word::of(&label.ident), self.origin_of(&label.ident))
    }

    #[inline(never)]
    fn enter_target(&mut self, label: Option<&syn::Label>, is_block: bool) {
        let label = label.map(|label| self.label_of(&label.name));
        self.targets.push(Target {
            label,
            is_block,
            value: Joined::Nothing,
        });
    }

    /// The values that left it.
    fn leave_target(&mut self) -> Joined {
        let target = self.targets.pop();
        target.map_or(Joined::Lost, |target| target.value)
    }

    #[inline(never)]
    fn leave_by(&mut self, leave: &syn::ExprBreak) {
        let value = leave.expr.as_deref().map(|value| {
            let ty = self.expr(value);
            self.given_value(value, ty)
        });
        let label = leave.label.as_ref().map(|label| self.label_of(label));
        let target = self.targets.iter_mut().rev().find(|target| match &label {
            Some(label) => target.label.as_ref() == Some(label),
            None => !target.is_block,
        });
        if let Some(target) = target {
            target.value.add(value.flatten());
        }
    }

    /// The type of the last expression of the block, which the values of its `break`s complete. If
    /// it has none, that of the `break`s.
    #[inline(never)]
    fn labeled_block(&mut self, inner: &syn::ExprBlock) -> Option<Ty> {
        self.enter_target(inner.label.as_ref(), true);
        let last = self.block(&inner.block);
        let broken = self.leave_target().ty();
        match (known(last.clone()), broken) {
            (Some(last), Some(broken)) => Some(agreed(last.clone(), broken).unwrap_or(last)),
            (None, Some(broken)) => Some(broken),
            (_, None) => last,
        }
    }

    /// Adds the type arguments that the fields of a new struct or variant determine, if it is known
    /// which declaration it is of. `given` are the types of the values of the fields.
    fn with_field_args(
        &self,
        mut ty: Ty,
        names: &[Word],
        namespace: Namespace,
        given: &[(Word, Option<Ty>)],
    ) -> Ty {
        let is_one = matches!(self.symbols.declarations(&ty), Meant::One(_));
        if !ty.args.is_empty() || !is_one {
            return ty;
        }
        let of = ty.type_ref();
        let owner = match self.scopes.shape(names, namespace, self.owner.as_ref()) {
            Shape::Struct(home) if home == ty.home => FieldsOf::of_struct(&of),
            Shape::Variant { of: home, name } if home == ty.home => {
                FieldsOf::of_variant(&of, &name)
            }
            _ => return ty,
        };
        // An argument that holds a linear value stays unknown: with it, the false positives that
        // the check of linear values has, such as for a value that is taken out of a container or
        // passes through an `enum`, would reach such a struct as well.
        let given = given.iter().map(|(field, ty)| {
            let ty = ty.clone().filter(|ty| !self.symbols.is_linear(ty));
            (field.clone(), ty)
        });
        let given: Vec<_> = given.collect();
        ty.args = self.symbols.constructed_type(&owner, &given).args;
        ty
    }

    /// The type of the capability that a path in value position names: an effect, or a type
    /// parameter that one bounds.
    fn capability(&self, value: &Expr) -> Option<Ty> {
        let Expr::Path(path) = value else {
            return None;
        };
        if path.qself.is_some() {
            return None;
        }
        let names = names_of_expr(path);
        let is_variable = path
            .path
            .get_ident()
            .is_some_and(|name| self.var_named(name).is_some());
        let is_local = matches!(
            self.scopes.resolve(&names, Namespace::Value),
            Resolved::Local(_)
        );
        if is_variable || is_local {
            return None;
        }
        let written = syn::Type::Path(syn::TypePath {
            qself: None,
            path: path.path.clone(),
        });
        let ty = self.annotated(&written)?;
        let effect = self.symbols.effect_of(&ty.type_ref())?;
        let is_type = self.symbols.is_program_type(&ty);
        (!is_type || self.symbols.is_port_struct(effect)).then_some(ty)
    }

    fn copied_capability(&self, value: &Expr) -> Option<Ty> {
        let ty = self.capability(value)?;
        let effect = self.symbols.effect_of(&ty.type_ref())?;
        self.symbols.is_port_struct(effect).then_some(ty)
    }
}

/// Methods that insert values into a container.
pub fn is_inserting(name: &str) -> bool {
    matches!(
        name,
        "push" | "push_back" | "push_front" | "insert" | "extend" | "append"
    )
}

/// The type arguments of a container, inferred from the arguments of one of these methods.
pub fn inserted_type_args(name: &str, on: &Ty, given: &[Option<Ty>]) -> Option<Vec<Ty>> {
    let first = given.first().cloned().flatten();
    let of_map = is_map(on.std_key());
    match name {
        "extend" | "append" => {
            let item = first.as_ref().map(|from| Ty {
                by_ref: from.by_ref && name == "extend",
                ..from.clone()
            });
            let item = item.as_ref().and_then(iteration_item)?;
            Some(if of_map { item.args } else { vec![item] })
        }
        "insert" if of_map => Some(
            given
                .iter()
                .map(|ty| ty.clone().unwrap_or_else(Ty::unknown))
                .collect(),
        ),
        // `Vec::insert(at, value)`
        "insert" if is_sequence(on.std_key()) => given.get(1).cloned().flatten().map(|ty| vec![ty]),
        _ => first.map(|ty| vec![ty]),
    }
}

/// `child.stdin` and the like.
fn pipe_of(on: &Ty, field: &str) -> Option<Ty> {
    let pipe = match field {
        "stdin" => "ChildStdin",
        "stdout" => "ChildStdout",
        "stderr" => "ChildStderr",
        _ => return None,
    };
    (on.std_key() == "Child").then(|| Ty::std("Option", vec![Ty::std(pipe, Vec::new())]))
}

/// The methods that return their receiver, for method chaining.
fn returns_receiver(on: &str, name: &str) -> bool {
    match on {
        "Command" => matches!(
            name,
            "arg"
                | "args"
                | "env"
                | "envs"
                | "env_remove"
                | "env_clear"
                | "current_dir"
                | "stdin"
                | "stdout"
                | "stderr"
        ),
        "OpenOptions" => matches!(
            name,
            "read"
                | "write"
                | "append"
                | "truncate"
                | "create"
                | "create_new"
                | "mode"
                | "custom_flags"
        ),
        "DirBuilder" => matches!(name, "recursive" | "mode"),
        _ => name == "by_ref",
    }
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

/// The types whose methods are listed here.
pub fn is_std(name: &str) -> bool {
    matches!(
        name,
        "Option" | "Result" | ITERATOR | "Iterator" | RANGE | "str" | "String"
    ) || is_sequence(name)
        || is_set(name)
        || is_map(name)
}

pub fn member(member: &syn::Member) -> Word {
    match member {
        syn::Member::Named(name) => Word::of(name),
        syn::Member::Unnamed(at) => Word::from_source(&at.index.to_string()),
    }
}
