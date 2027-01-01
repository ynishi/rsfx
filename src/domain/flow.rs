//! A single traversal of a function body along its control flow. It determines how often each
//! effect is used, the current state of each indexed effect, whether each linear value was
//! consumed, and what each call means. The lowering edits the source according to the call
//! meanings.
//!
//! The walk reads the [`ExpandedBody`]: the code of the macros stands in the place of their calls and
//! is walked like written code. Every position is one of this text.
//!
//! ```text
//! ExpandedBody --> Walk --> diagnostics: the line, the macro and the place of a token
//!                    |                   (CodeOfFn::location), each place once
//!                    +----> TextEdits --> Edits of the body as written
//!                    |                \-> E0107: rsfx cannot write the edit
//!                    +----> moves: written at once, or the destructuring is recorded (spent)
//! ```
//!
//! ## Names
//!
//! A variable and a label have a name and the [`Origin`] of its token, as in `rustc`: what the rules
//! of a macro bind is not what the code around the call names alike ([`innermost_variable`]).
//!
//! ## The calls that stay
//!
//! Some calls [stay](crate::domain::expanded_body) in the text with their arguments:
//!
//! ```text
//!                             its arguments              its code
//! cannot be expanded          all, as written            the rules are searched for effects
//! which macro is not certain  the same                   the same
//! is too large                those that its code has,   its code is searched for effects
//!                             with the same meaning
//! ```
//!
//! An argument that means something else in the code of a call that is too large is searched there
//! for effects, and does not count where it is written ([`used_args`](crate::domain::used_args)).
//!
//! The code of such a call may leave the function or a loop ([`leaving`](crate::domain::leaving)).
//! The state after it then counts only as long as no other path is certain ([`State::doubts`]):
//! without knowing what the call does, the walk does not report a linear value that it might
//! consume.

use std::borrow::Cow;
use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::ops::Range;
use std::rc::Rc;

use anyhow::{Result, anyhow};
use proc_macro2::{Ident, Span, TokenStream, TokenTree};
use quote::ToTokens;
use syn::parse::Parser;
use syn::punctuated::Punctuated;
use syn::spanned::Spanned;
use syn::{Expr, Pat, Stmt};

use crate::domain::ast::{
    About, Diagnostic, Effect, EffectGrade, EffectSet, EffectSpec, FnDecl, StateTransition,
};
use crate::domain::body::{Body, parse_body, take_blocks};
use crate::domain::cfg;
use crate::domain::code::RsfxCode;
use crate::domain::edits::{Purpose, Spot, TextEdits, Unwritable, Why};
use crate::domain::expanded_body::{CodeOfFn, ExpandedBody, SourcePlace, Staying, TextKind};
use crate::domain::generated_items::{CallPosition, bang_of};
use crate::domain::leaving::{
    MacroExit, args_may_leave, expansion_may_leave, macro_exit, rules_may_leave,
};
use crate::domain::macro_args::{MacroArgs, macro_args, matches_args, std_macro};
use crate::domain::macro_code::{
    CodeReader, Context, Environment, Members, Method, NameVisitor, Role, Site as NameSite,
};
use crate::domain::macros::Origin;
use crate::domain::pattern::{field_at, is_irrefutable, is_plain, is_rest};
use crate::domain::scopes::{LocalItem, Namespace, Resolved, Scopes};
use crate::domain::spent::{Destructured, Step, Use};
use crate::domain::std_effects::{io_function, outside, outside_effect, static_effect};
use crate::domain::symbols::{
    self, ARRAY, Callee, FnSig, Found, Hidden, Open, Placed, Receiver, Shadowing, Symbols, Ty,
    any_of, is_console_macro, names_of, names_of_expr, params_of,
};
use crate::domain::types::{
    self, BodyTypes, Copies, copies, innermost_variable, inserted_type_args, is_container,
    is_inserting, is_iterator, iteration_item,
};
use crate::domain::used_args::{CallArgs, Counted, OtherNames, start_of_path};

/// Source edits for the generated Rust: each replaces a piece of the body as it is written. The key
/// is the range of the piece and the byte the edit refers to (`0`: no byte, as for a capability).
/// The second traversal of a loop makes the same edit again, which replaces the first. Different
/// edits at one position are ordered as in the source.
pub type Edits = BTreeMap<(usize, usize, usize), String>;

pub struct Analysis {
    pub diagnostics: Vec<Diagnostic>,
    pub edits: Edits,
    /// The edits that move a linear struct out when a pattern destructures it. In Rust, a pattern
    /// that binds only `Copy` fields moves nothing, so the value could be used again. A variable
    /// holds the moved value until the end of the block, so that its `Drop` does not run at once:
    ///
    /// ```text
    /// let T { id } = t;       let __rsfx_taken = t; let T { id } = __rsfx_taken;
    /// go(match t { .. })      go(match { t } { .. })      no statement to insert before
    /// ```
    ///
    /// Inside another pattern, only the control-flow path where that pattern matched may move
    /// anything. So the pattern of the struct binds the value itself, and the body destructures it.
    /// The number is the byte where that pattern starts:
    ///
    /// ```text
    /// let n = match t { Some(T { id }) => id, None => 0 };
    /// let __rsfx_held24; let n = match t { Some(__rsfx_taken24 @ T { id: _ }) => { __rsfx_held24 = __rsfx_taken24; let T { id } = __rsfx_held24; id }, None => 0 };
    /// ```
    ///
    /// The Rust that is passed through unchanged gets these edits too.
    pub moves: Edits,
}

pub fn analyze(placed: &Placed<'_>, symbols: &Symbols) -> Result<Analysis> {
    let func = &*placed.func;
    let Some(code) = symbols.expanded_body(placed) else {
        parse_body(&func.body, func.body_span.line)?;
        return Err(anyhow!("rsfx cannot read the body of `{}`", func.name));
    };
    let body = &code.body;
    let mut available = func.effects.clone();
    for using in body.usings.values() {
        available.insert_mut(symbols.used_as(&using.name), using.is_mut);
    }
    let mut walk = Walk {
        placed,
        func,
        module: &placed.module,
        owner: placed.owner.as_deref(),
        owner_type: placed.owner_type(),
        symbols,
        body,
        code: &code,
        place: CodeOfFn::new(placed, Rc::clone(&code), TextKind::Body),
        available,
        port_effects: symbols.parameter_effects(placed),
        open: symbols.open_effects(func, &placed.module),
        withheld: BTreeMap::new(),
        closure_params: BTreeSet::new(),
        bounds: placed.bounds.clone(),
        unrestricted: placed.handles.is_some(),
        in_async: false,
        lowered: placed.lowered,
        scopes: Scopes::new(symbols, &placed.module, code.text()),
        members: OnceCell::new(),
        counted: Counted::All,
        others: OtherNames::default(),
        args_of: Vec::new(),
        state: State::start(func),
        next_doubt: 0,
        uncounted: BTreeSet::new(),
        loops: Vec::new(),
        macros: BTreeMap::new(),
        floor: None,
        exits: Vec::new(),
        next_var: 0,
        reported_vars: BTreeSet::new(),
        reused_patterns: BTreeSet::new(),
        destructured_on_exit: Vec::new(),
        reported_state_errors: BTreeSet::new(),
        diagnostics: Vec::new(),
        missing: Vec::new(),
        edits: TextEdits::default(),
        moves: Edits::new(),
        statements_of: BTreeMap::new(),
        cfgs: BTreeMap::new(),
        reading: Rc::new(reading_of(placed, &code, symbols)),
        behind_ref: false,
        frames: Vec::new(),
        is_value: placed.nameless,
        inner_fns: Vec::new(),
    };
    walk.function();
    let (edits, unwritable) = std::mem::take(&mut walk.edits).into_written(&code.map);
    for one in &unwritable {
        walk.report_unwritable(one);
    }
    let covers = |held: &Effect, effect: &Effect| held != effect && walk.covers(held, effect);
    let diagnostics = walk.diagnostics.iter().map(|(one, _)| one.clone());
    let diagnostics = merge_missing_effects(diagnostics.collect(), &walk.missing, covers);
    Ok(Analysis {
        diagnostics,
        edits,
        moves: walk.moves,
    })
}

/// Merges the diagnostics about missing effects. One effect missing from a `with` is one mistake,
/// however many lines need it. The diagnostic is reported at the first line that needs it, and
/// only for the effect that covers the other missing ones. `missing` pairs each such diagnostic with
/// its missing effect.
fn merge_missing_effects(
    diagnostics: Vec<Diagnostic>,
    missing: &[(Diagnostic, Effect)],
    covers: impl Fn(&Effect, &Effect) -> bool,
) -> Vec<Diagnostic> {
    let about = |one: &Diagnostic| {
        missing
            .iter()
            .find(|(diagnostic, _)| diagnostic == one)
            .map(|(_, effect)| effect.clone())
    };
    let about: Vec<Option<Effect>> = diagnostics.iter().map(about).collect();
    // For each diagnostic, the first one that reports the same missing effect.
    let first = |at: usize| {
        let effect = about[at].as_ref()?;
        let same = |other: &usize| diagnostics[*other].code == diagnostics[at].code;
        let mut all = (0..diagnostics.len())
            .filter(same)
            .filter(|other| about[*other].is_some());
        let widest = all.clone().find(|other| {
            about[*other]
                .as_ref()
                .is_some_and(|other| covers(other, effect))
        });
        let widest = widest.and_then(|at| about[at].as_ref()).unwrap_or(effect);
        all.find(|other| about[*other].as_ref() == Some(widest))
    };
    let mut lines: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
    let mut kept: Vec<Option<Diagnostic>> = diagnostics.iter().cloned().map(Some).collect();
    for at in 0..diagnostics.len() {
        if let Some(first) = first(at) {
            lines.entry(first).or_default().insert(diagnostics[at].line);
            if first != at {
                kept[at] = None;
            }
        }
    }
    for (at, lines) in lines {
        let Some(one) = &mut kept[at] else { continue };
        let others: Vec<String> = lines
            .iter()
            .filter(|line| **line != one.line)
            .map(ToString::to_string)
            .collect();
        if !others.is_empty() {
            let lines = if others.len() == 1 { "line" } else { "lines" };
            one.message
                .push_str(&format!(" (needed on {lines} {}, too)", others.join(", ")));
        }
    }
    kept.into_iter().flatten().collect()
}

/// Returns the types in the body as written.
pub fn read(placed: &Placed<'_>, symbols: &Symbols) -> BodyTypes {
    types::infer_types(placed, symbols, symbols)
}

/// The types in the expanded body, for expressions the walk cannot type itself: it stops at
/// containers. A contract knows the parameters of its function as variables.
fn reading_of(placed: &Placed<'_>, code: &ExpandedBody, symbols: &Symbols) -> BodyTypes {
    let mut reading = types::infer_expanded(code, placed, symbols, symbols);
    if let Some(with_args) = &placed.with_args
        && let Some(code) = symbols.expanded_body(with_args)
    {
        let with_args = types::infer_expanded(&code, with_args, symbols, symbols);
        reading.names = with_args.names;
        reading.bindings = with_args.bindings;
        reading.given = with_args.given;
    }
    reading
}

/// What a diagnostic has the line of.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Line {
    /// The function, or its parameters.
    Head,
    /// The token at this position of the text.
    Of(usize),
}

/// The name of a variable or of a label. Only a name of the same origin refers to it
/// ([`innermost_variable`]).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct LocalName {
    text: String,
    origin: Origin,
}

impl LocalName {
    /// A name that no macro generates.
    fn plain(text: &str) -> Self {
        Self {
            text: text.to_string(),
            origin: Origin::default(),
        }
    }
}

/// How often an effect was used: at least `min`, at most `max` times (`None`: unbounded).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Count {
    min: usize,
    max: Option<usize>,
}

impl Count {
    const ZERO: Self = Self {
        min: 0,
        max: Some(0),
    };

    fn plus(self, other: Self) -> Self {
        Self {
            min: self.min + other.min,
            max: self.max.zip(other.max).map(|(a, b)| a + b),
        }
    }

    fn or(self, other: Self) -> Self {
        Self {
            min: self.min.min(other.min),
            max: self.max.zip(other.max).map(|(a, b)| a.max(b)),
        }
    }

    fn unbounded(self) -> Self {
        Self { max: None, ..self }
    }

    fn at_most(self, n: usize) -> bool {
        self.max.is_some_and(|max| max <= n)
    }

    fn describe(self) -> String {
        match self.max {
            Some(max) if max == self.min => format!("{max} time(s)"),
            Some(max) => format!("{} to {max} time(s)", self.min),
            None => "an unbounded number of times".to_string(),
        }
    }
}

/// The verb `require` uses in its message when a capability is borrowed, not called.
const LOAN: &str = "lends";
/// The verb when an operation is called on its capability.
const OPERATION: &str = "effect operation";
/// The verb when the callee is a function that is passed the capability.
const GIVEN: &str = "given";
/// The verb when a port held as a value is passed to someone else.
const PASS_ON: &str = "passes on";

/// The verb when a mutable `static` is used.
const STATIC: &str = "static";

type Usage = BTreeMap<Effect, Count>;

fn used(usage: &Usage, effect: &Effect) -> Count {
    usage.get(effect).copied().unwrap_or(Count::ZERO)
}

/// Whether a variable holds a linear value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Holds {
    Nothing,
    Linear,
    /// Consumed on some control-flow paths to here, not on others.
    Maybe,
}

#[derive(Debug, Clone)]
struct Var {
    id: usize,
    name: LocalName,
    ty: Option<Ty>,
    line: Line,
    holds: Holds,
    /// The linear structs that patterns destructured on some control-flow path to here, where the
    /// generated Rust moves nothing: rustc lets them be used again, so the walk reports that.
    destructured: BTreeSet<Destructured>,
}

#[derive(Debug, Clone)]
struct State {
    reachable: bool,
    vars: Vec<Var>,
    usage: Usage,
    index: BTreeMap<Effect, String>,
    /// The calls on the way to here that may have left the function or a loop instead, each with a
    /// number of its own. Where two paths join, one that has more of them than the other does not
    /// count ([`Self::is_surer_than`]).
    doubts: BTreeSet<usize>,
}

impl State {
    /// Whether the other path has every doubt of this one, and more: then it may not get to where the
    /// two join, and this one does, as far as its doubts are those from before the paths parted.
    fn is_surer_than(&self, other: &BTreeSet<usize>) -> bool {
        self.doubts.is_subset(other) && self.doubts.len() < other.len()
    }

    fn start(func: &FnDecl) -> Self {
        Self {
            reachable: true,
            doubts: BTreeSet::new(),
            vars: Vec::new(),
            usage: Usage::new(),
            index: func
                .effects
                .specs()
                .filter_map(|spec| Some((spec.effect.clone(), spec.transition.clone()?.from)))
                .collect(),
        }
    }
}

struct Loop {
    label: Option<LocalName>,
    is_block: bool,
    base: usize,
    breaks: Vec<State>,
    continues: Vec<State>,
    ty: Option<Ty>,
    /// The variable that represents the linear elements a `for` has not yet iterated over.
    rest: Option<usize>,
}

/// The name of the [`Loop::rest`] variable.
const REST: &str = "{rest}";

/// An exit from the function.
struct Exit {
    usage: Usage,
    index: BTreeMap<Effect, String>,
    is_error: bool,
    /// [`State::doubts`]
    doubts: BTreeSet<usize>,
}

/// Where the value of an expression is.
#[derive(Debug, Clone, Copy)]
enum Place {
    Var(usize),
    /// Part of another value (a field, behind a reference): reading it moves nothing.
    Inside,
    /// A temporary: it is dropped if nothing moves it.
    Temp,
}

/// What the caller of a closure knows about its parameters.
#[derive(Default, Clone)]
struct ClosureHint {
    param: Option<Ty>,
    /// The capabilities passed to a `with |..|` closure.
    capabilities: Option<Vec<CapabilityArg>>,
    is_ambiguous: bool,
}

/// A capability that a call passes, with the effect as written at the call.
#[derive(Debug, Clone)]
struct CapabilityArg {
    effect: Effect,
    is_mut: bool,
    /// The callee takes it as a type parameter: the capability is passed unchanged.
    is_open: bool,
}

struct Walk<'a> {
    placed: &'a Placed<'a>,
    func: &'a FnDecl,
    module: &'a str,
    owner: Option<&'a str>,
    /// The same type, with its home.
    owner_type: Option<Ty>,
    symbols: &'a Symbols,
    /// The tree of `code`.
    body: &'a Body,
    code: &'a ExpandedBody,
    /// `code` with its place in the file.
    place: CodeOfFn,
    available: EffectSet,
    /// The effects of the ports the function receives as ordinary arguments (it has no `with`).
    port_effects: BTreeSet<Effect>,
    /// The effects that are type parameters of the function.
    open: Open,
    /// Inside a `with |..|` closure: each capability the closure does not have, since its caller
    /// holds it, mapped to the capability the closure receives instead.
    withheld: BTreeMap<Effect, Effect>,
    /// The parameters that are closures: they run with the function's capabilities.
    closure_params: BTreeSet<LocalName>,
    /// The trait that bounds each type parameter.
    bounds: HashMap<String, Ty>,
    /// In a handler: any effect is allowed here.
    unrestricted: bool,
    /// In an `async` block or closure: blocking the thread here delays other tasks.
    in_async: bool,
    /// Whether rsfx lowers the function: then each capability it uses must be a parameter.
    lowered: bool,
    /// The items and `use`s of the enclosing blocks and `mod`s of the body.
    scopes: Scopes<'a>,
    /// [`Self::members`], once it was asked for.
    members: OnceCell<Members>,
    /// Which code counts at the current place: less than all of it among the arguments of a call that
    /// is too large.
    counted: Counted,
    /// What refers to something else in the code of such a call than where it is written.
    others: OtherNames,
    /// The calls whose arguments the walk is in, by the position of their `!`.
    args_of: Vec<usize>,
    state: State,
    /// The number of the next one of [`State::doubts`].
    next_doubt: usize,
    /// The effects with a use on a path that does not count because of its [`State::doubts`].
    uncounted: BTreeSet<Effect>,
    loops: Vec<Loop>,
    /// How many variables and loops are around each `macro_rules!` of the body, by the position of
    /// its name. As long as the macro is in scope, they are the first ones.
    macros: BTreeMap<usize, (usize, usize)>,
    /// Inside a closure: the index of its first variable. `return` and `?` exit only the closure.
    floor: Option<usize>,
    exits: Vec<Exit>,
    next_var: usize,
    /// The variables already reported on.
    reported_vars: BTreeSet<usize>,
    /// The indexed effects for which a state error (E0302) was already reported.
    reported_state_errors: BTreeSet<Effect>,
    /// The patterns already reported for a second use, by the byte they start at.
    reused_patterns: BTreeSet<usize>,
    /// Inside a closure or an `async` block: the destructured fields of the enclosing variables on
    /// the paths that exit it through `return` or `?`, by their index in [`State::vars`].
    destructured_on_exit: Vec<BTreeSet<Destructured>>,
    /// Each with the place that it is about.
    diagnostics: Vec<(Diagnostic, (TextKind, SourcePlace))>,
    missing: Vec<(Diagnostic, Effect)>,
    /// The edits for capabilities. Their positions are those of the text.
    edits: TextEdits,
    /// See [`Analysis::moves`]. Their positions are those of the body as written: a move has edits
    /// at several places, and is written only if it can be at all of them
    /// ([`Walk::can_write_moves`]).
    moves: Edits,
    /// Maps the start of a value to where the statement in which it is the first expression
    /// ([`first_scrutinee`]) starts in the body as written, if that has the statement.
    statements_of: BTreeMap<usize, usize>,
    /// The `#[cfg(..)]`s of each statement of the body as written that has any, by its start. Code
    /// inserted before the statement gets the same `#[cfg(..)]`s.
    cfgs: BTreeMap<usize, String>,
    /// The types in the body.
    reading: Rc<BodyTypes>,
    /// In a pattern that starts with `&`: nothing is moved.
    behind_ref: bool,
    /// The constructs that enclose the current position, the innermost last.
    frames: Vec<Frame>,
    /// The body is the value of a `const` or a `static`, so the text has no braces around it.
    is_value: bool,
    /// The enclosing functions defined in the body, the innermost last.
    inner_fns: Vec<InnerFn>,
}

/// Gathers the effects that the code or the arguments of a macro may have.
struct HiddenEffects<'a> {
    symbols: &'a Symbols,
    hidden: Hidden,
}

impl NameVisitor for HiddenEffects<'_> {
    fn path(
        &mut self,
        path: &[String],
        _role: Role,
        resolved: Resolved,
        _may_call: bool,
        context: &Context<'_, '_>,
        _site: NameSite,
    ) {
        let value = context.scopes.value_of(path, resolved);
        self.symbols.hide_path(path, &value, &mut self.hidden);
    }

    fn method(&mut self, name: &str, ty: Option<Ty>, members: &Members, _site: NameSite) {
        let symbols = self.symbols;
        let local = ty.as_ref().map(Ty::pointee).filter(|ty| ty.is_local());
        let Some(local) = local else {
            symbols.hide_method(name, ty.as_ref(), &mut self.hidden);
            return;
        };
        match members.callee(symbols, local, name) {
            Method::OfBody => {}
            Method::Provided(callee) => symbols.hide_callee(name, &callee, &mut self.hidden),
            Method::Of(ty) => symbols.hide_method(name, Some(&ty), &mut self.hidden),
        }
    }

    fn unknown_macro(&mut self, path: &[String], _site: NameSite) {
        if path.last().is_some_and(|name| is_console_macro(name)) {
            self.hidden.effects.insert(Effect::Console);
        }
    }
}

/// The method `name` of a value of the type `ty`, or if that has none, of the `Deref` target of the
/// type: any method of this name, because it is not known which type that is.
fn method_behind<'s>(symbols: &'s Symbols, ty: Option<&Ty>, name: &str) -> Callee<'s> {
    match symbols.method(ty, name) {
        Callee::Unknown if !ty.is_some_and(|ty| types::is_std(&ty.pointee().name)) => {
            symbols.method(None, name)
        }
        callee => callee,
    }
}

/// A function defined in the body: the walk binds none of its parameters.
struct InnerFn {
    /// Its variables start at this index: it sees none of the enclosing ones.
    base: usize,
    /// The index of its frame in [`Walk::frames`].
    frame: usize,
    /// The number of scopes around it: those of its body come after them.
    depth: usize,
    /// Its parameters, with their types where these are known.
    params: Vec<(LocalName, Option<Ty>)>,
}

/// What the root name of a place refers to.
enum Root<'w> {
    /// A variable of the walk.
    Var(usize),
    /// A parameter of a function in the body.
    Param(&'w InnerFn, Option<&'w Ty>),
}

/// Whether Rust allows moving a value out of a place. The minimum over the steps of the place
/// applies to the whole place.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Moves {
    Refused,
    /// The type of a step on the path is not known: it may be a reference or another pointer.
    Unknown,
    Taken,
}

/// A construct that encloses a place, as far as it determines where a value can be held.
#[derive(Debug, Clone, Copy)]
enum Frame {
    /// The statements of a block: it declares the variables from `base` on, and `statement` is
    /// where one can be inserted before the current statement in the body as written (`None`:
    /// nowhere, because the block is from the rules of a macro).
    Block {
        base: usize,
        statement: Option<usize>,
    },
    /// The names bound by an arm, a condition, a loop's head or a closure's parameters, from
    /// `base` on. `in_body`: the walk is inside the block where they are in scope, no longer
    /// before it. An arm or a closure whose body is not a block has no such block.
    Scope { base: usize, in_body: bool },
    /// The body of a loop, a closure or an `async` block: it may run more often than the
    /// enclosing code.
    Again,
    /// There is no statement to insert before: a closure without a block, or the value of a
    /// `const` or a `static`.
    Bare,
    /// The condition of a `while`: a value that an inner pattern moved there would be dropped at
    /// the end of the iteration, not at the end of the block, so no pattern moves anything.
    WhileHead,
    /// The guard of an arm: Rust moves nothing out of the arm's bindings there, and the matched
    /// value is still there if the guard is false. The variables that the arm binds are those
    /// from `from` up to `to`: Rust exposes them there by reference.
    Guard { from: usize, to: usize },
}

impl Frame {
    fn base(self) -> Option<usize> {
        match self {
            Self::Block { base, .. } | Self::Scope { base, .. } => Some(base),
            Self::Again | Self::Bare | Self::WhileHead | Self::Guard { .. } => None,
        }
    }
}

/// The code that runs where a pattern matched, by its position in the body as written: it gets the
/// statements that destructure a moved value.
enum Matched {
    /// They are inserted here.
    At(usize),
    /// It is an expression, and gets a block around it.
    Expr(Range<usize>),
}

/// Where the value that an inner pattern moved is held.
#[derive(Debug, Clone, Copy)]
enum Home {
    /// In a variable that is declared here in the body as written, before a statement.
    Before(usize),
    /// In the binding that received it, in the body or after the condition.
    InBody,
    /// It stays in the original variable: any other place would drop it at a different time, which
    /// can be observed.
    Stays,
}

/// The code that runs if the condition of an `if` holds.
#[derive(Clone, Copy)]
struct Then<'e> {
    body: &'e syn::Block,
    /// Whether more conditions follow the current one.
    more: bool,
}

/// The pattern of a linear struct nested in another pattern.
struct Site<'p> {
    pat: &'p Pat,
    /// The path of the struct, as written.
    path: String,
    /// The name of the struct the path resolves to.
    of: String,
    /// The type of the value it is matched against.
    ty: Ty,
    /// The steps to it from the value the whole pattern is matched against.
    at: Vec<Step>,
}

/// Which destructured structs count as linear.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Linear {
    /// Also a struct that only contains a linear value.
    Held,
    /// Only a struct that is marked `#[linear]` itself.
    Marked,
}

/// An outermost linear struct of a pattern.
struct Outer<'p> {
    /// Its occurrences: one in each alternative of an or-pattern.
    sites: Vec<Site<'p>>,
    /// Whether the generated Rust can move it out of its place.
    can_move: bool,
}

/// How a pattern that destructures a linear struct is handled.
enum Destructure {
    /// The pattern receives the struct by a move, so rustc rejects a second use.
    Moved(Part),
    /// The move cannot be written in Rust: the location of the struct is recorded, and the walk
    /// reports a later use.
    Kept(Destructured),
}

/// A struct pattern that receives its value by a move: see [`Walk::classify_destructures`]. Its
/// positions are those of the body as written.
struct Part {
    /// Where it starts: one position, or one in each alternative of an or-pattern.
    at: Vec<usize>,
    /// The byte that numbers its two names.
    number: usize,
    /// The pieces of it that become `_` or lose their `name @`.
    blanks: Vec<(Range<usize>, String)>,
    /// The pattern that binds its names again from the variable that received the value, if it
    /// binds any.
    pattern: Option<String>,
    /// Whether rustc considers that pattern refutable.
    can_fail: bool,
    home: Home,
}

/// The meaning of an identifier in a pattern.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Meaning {
    Binds,
    /// It names a unit struct, a unit variant or a constant.
    Value,
    /// It is capitalized, as those names are, and rsfx knows no item of that name.
    Unknown,
}

/// A name that a pattern binds, or may bind.
struct Binding<'p> {
    name: &'p syn::PatIdent,
    /// The field it is the shorthand for (`T { id }`).
    field: Option<String>,
    is_sure: bool,
}

impl Walk<'_> {
    fn function(&mut self) {
        let func = self.func;
        let params = params_of(func);
        let receiver = params.receiver;
        self.bounds.extend(params.bounds);
        if receiver != Receiver::None {
            let ty = self.owner.map(Ty::named).map(|ty| match receiver {
                Receiver::Ref => ty.referenced(),
                _ => ty,
            });
            self.bind(LocalName::plain("self"), ty, Line::Head);
        }
        for param in &params.typed {
            let is_closure = is_closure_type(&param.ty, &params.closure_type_params);
            if is_closure && let Pat::Ident(name) = &*param.pat {
                let name = LocalName::plain(&name.ident.to_string());
                self.closure_params.insert(name);
            }
            let ty = self.ty(&param.ty);
            self.bind_pat_at(&param.pat, Some(&ty), Place::Temp, Line::Head);
        }
        for (param, _) in self
            .open
            .clone()
            .iter()
            .filter(|(_, bounds)| bounds.is_empty())
        {
            self.report(
                RsfxCode::E0111,
                format!(
                    "function `{}` has the type parameter `{param}` in its `with`, but no `#[effect] trait` bounds it",
                    func.name
                ),
                Line::Head,
            );
        }
        let body = self.body;
        let symbols = self.symbols;
        for using in body.usings.values() {
            let effect = symbols.used_as(&using.name);
            if !symbols.effects.values().any(|e| *e == effect) {
                let message = format!(
                    "`using {}` names no `#[effect]` trait or struct",
                    using.name
                );
                let (one, place) =
                    self.located(RsfxCode::E0106, message, Line::Of(using.header.start));
                self.add((one.about(About::Name), place));
            }
        }
        let used = body.usings.values();
        let used = used.map(|using| symbols.used_as(&using.name));
        for effect in func.effects.iter().cloned().chain(used) {
            let known = symbols.port_structs().get(&effect);
            if known.is_some_and(|known| known.is_generic) {
                let effect = self.shown(&effect);
                self.report(
                    RsfxCode::E0112,
                    format!(
                        "function `{}` takes `{effect}` as a capability, but that struct has type parameters; let it hold a `&dyn` of the trait, or take it as an argument",
                        func.name
                    ),
                    Line::Head,
                );
            }
        }
        self.block(&body.block, true);
        self.leave_scope(0);
        self.check_exits();
    }

    /// Checks every exit against the grades. No exit may exceed a grade. Every exit except an
    /// error exit must use an effect exactly as often as its grade says, and must leave an indexed
    /// effect in its final state.
    fn check_exits(&mut self) {
        let func = self.func;
        let exits = std::mem::take(&mut self.exits);
        for spec in func.effects.specs() {
            let effect = &spec.effect;
            if let EffectGrade::Exact(n) = spec.grade {
                let broken = exits
                    .iter()
                    .map(|exit| (used(&exit.usage, effect), exit.is_error))
                    .find(|(count, is_error)| !count.at_most(n) || (!is_error && count.min != n));
                if let Some((count, _)) = broken {
                    let uncounted = match self.uncounted.contains(effect) {
                        true => {
                            ", not counting its uses on a path with a macro call that may leave the function or a loop"
                        }
                        false => "",
                    };
                    let effect = self.shown(effect);
                    self.report(
                        RsfxCode::E0301,
                        format!(
                            "function `{}` declares `{effect}[{n}]`, but invokes `{effect}` {}{uncounted}",
                            func.name,
                            count.describe()
                        ),
                        Line::Head,
                    );
                }
            }
            if let Some(StateTransition { to, .. }) = &spec.transition
                && !self.reported_state_errors.contains(effect)
                && let Some(end) = exits
                    .iter()
                    .filter(|exit| !exit.is_error)
                    .filter_map(|exit| exit.index.get(effect))
                    .find(|end| *end != to)
            {
                let effect = self.shown(effect);
                self.report(
                    RsfxCode::E0302,
                    format!(
                        "function `{}` must end `{effect}` in state `{to}`, but ended in `{end}`",
                        func.name
                    ),
                    Line::Head,
                );
            }
        }
    }

    // ---- source locations ----

    fn line(&self, span: Span) -> Line {
        Line::Of(span.byte_range().start)
    }

    /// The name at this token of the text.
    fn name(&self, name: &Ident) -> LocalName {
        self.name_in(name.span(), name.to_string())
    }

    /// A name that is in the token of this span, such as in a format string.
    fn name_in(&self, token: Span, text: String) -> LocalName {
        let written = self.code.map.written(token.byte_range().start);
        LocalName {
            text,
            origin: written.map(|written| written.origin).unwrap_or_default(),
        }
    }

    /// The name of an effect as this function writes it.
    fn shown(&self, effect: &Effect) -> String {
        self.symbols.shown(effect, &self.open)
    }

    /// Reports an effect that the function uses but lacks, or has only immutably.
    fn report_missing(&mut self, code: RsfxCode, effect: &Effect, message: String, line: Line) {
        let one = self.located(code, message, line);
        self.missing.push((one.0.clone(), effect.clone()));
        self.add(one);
    }

    fn report(&mut self, code: RsfxCode, message: String, line: Line) {
        let one = self.located(code, message, line);
        self.add(one);
    }

    /// A diagnostic with its line, its macro and its place.
    fn located(
        &self,
        code: RsfxCode,
        message: String,
        line: Line,
    ) -> (Diagnostic, (TextKind, SourcePlace)) {
        let location = match line {
            Line::Head => self.place.location_in_head(0),
            Line::Of(at) => self.place.location(at),
        };
        let mut one = Diagnostic::new(code, message, location.line);
        // The macro that generates the whole function is added to all of its diagnostics later.
        if self.placed.expanded_from.is_none() {
            one.name_macro(location.macro_name.as_deref());
        }
        (one, location.place)
    }

    /// Adds a diagnostic, unless the same is known for its place: a macro may use an argument
    /// twice, and several calls lead to the same rules.
    fn add(&mut self, one: (Diagnostic, (TextKind, SourcePlace))) {
        if !self.diagnostics.contains(&one) {
            self.diagnostics.push(one);
        }
    }

    /// Reports an edit that the generated Rust needs and rsfx cannot write.
    fn report_unwritable(&mut self, one: &Unwritable) {
        let does = match &one.purpose {
            Purpose::Pass { effect, callee } => {
                format!("passes the capability `{effect}` to `{callee}`")
            }
            Purpose::Use { effect } => format!("uses the capability `{effect}`"),
        };
        let why = match (one.why, &one.purpose) {
            (Why::InRules, Purpose::Pass { .. }) => {
                "in the code of a macro, where rsfx cannot write it; write the call outside of the macro"
            }
            (Why::InRules, Purpose::Use { .. }) => {
                "in the code of a macro, where rsfx cannot write it; write this code outside of the macro"
            }
            (Why::CopiesDiffer, _) => {
                "in an argument that a macro uses more than once, and not each use needs it; bind the value with `let` first"
            }
        };
        let message = format!("function `{}` {does} {why}", self.func.name);
        self.report(RsfxCode::E0107, message, Line::Of(one.at));
    }

    /// Makes an edit that passes `effect` to `callee` (`None`: that uses it in another way). If it
    /// cannot be written, that is reported, unless [`Self::require`] reports that the function lacks
    /// the effect. It does not for a handler that rsfx does not lower: that may use any effect, but
    /// has no capability to pass.
    fn edit(&mut self, spot: Spot, text: String, effect: &Effect, callee: Option<&str>) {
        let is_checked = self.lowered || !self.unrestricted;
        let is_reported = is_checked && self.held(effect).is_none();
        let effect = self.shown(effect);
        let purpose = match callee {
            Some(callee) => Purpose::Pass {
                effect,
                callee: callee.to_string(),
            },
            None => Purpose::Use { effect },
        };
        self.edits
            .add(spot, text, (!is_reported).then_some(purpose));
    }

    /// Whether the move of a value into patterns can be written: the keyword (`let`, `match`), the
    /// patterns and the value are in the body as written, and the keyword and the patterns are in the
    /// code once. The edits at the other places of the move have to be possible as well.
    fn can_write_moves(&self, keyword: Span, pats: &[&Pat], value: &Expr) -> bool {
        let map = &self.code.map;
        let is_once = |at: Span| map.copies(at.byte_range().start).len() == 1;
        let is_written = |at: Span| map.written_range(&at.byte_range()).is_some();
        is_once(keyword)
            && is_written(value.span())
            && pats
                .iter()
                .all(|pat| is_written(pat.span()) && is_once(pat.span()))
    }

    /// An irrefutable `pat` destructures the value of `expr`: moves the value out, if it is a
    /// linear struct in a place that Rust can move out of. `keyword` is that of the construct. Returns
    /// whether it moved it.
    fn move_out(&mut self, keyword: Span, pats: &[&Pat], expr: &Expr, ty: Option<&Ty>) -> bool {
        let read = self.reading.expr(expr.span());
        let read = read.filter(|_| ty.is_none_or(|ty| !ty.by_ref));
        let ty = self.or_linear(ty.cloned(), read);
        // For a value of unknown type, the pattern determines the type. (The value may then be
        // behind a reference, so the generated code both moves it and borrows through it.)
        let ty = ty.filter(Ty::is_known);
        let ty = ty.or_else(|| pats.iter().find_map(|pat| self.struct_of(pat)));
        let is_struct = ty.is_some_and(|ty| {
            self.symbols.is_linear(&ty) && !ty.by_ref && self.symbols.is_struct(&ty.name)
        });
        if !is_struct
            || self.can_move_from(expr) == Moves::Refused
            || !pats.iter().any(|pat| self.destructures(pat))
            || !self.can_write_moves(keyword, pats, expr)
        {
            return false;
        }
        let shown = expr.span().byte_range();
        let Some(at) = self.code.map.written_range(&shown) else {
            return false;
        };
        let value = &self.func.body[at.clone()];
        let (held, taken) = match self.statements_of.get(&shown.start) {
            Some(&start) => {
                let is_mut = pats.iter().any(|pat| binds_ref_mut(pat));
                let word = if is_mut { "mut " } else { "" };
                let cfg = self.cfg_at(start);
                let held = format!("{cfg}let {word}{TAKEN} = {value}; ");
                (Some((start, held)), TAKEN.to_string())
            }
            None => (None, format!("{{ {value} }}")),
        };
        self.moves.insert((at.start, at.end, at.start), taken);
        if let Some((start, held)) = held {
            self.moves.insert((start, start, at.start), held);
        }
        true
    }

    // ---- destructuring by inner patterns ----

    /// Returns how to handle each outermost linear struct that `pat` destructures from the value
    /// of `expr`, on the control-flow path where `pat` matches and on no other. Each pattern
    /// receives its value by a move, except in these cases: there is no place to write the move
    /// (`can_write`, [`Self::can_write_moves`], the condition of a `while`, the guard of an arm),
    /// Rust would reject it or rsfx does not know that it would not, or [`Self::part`] returns
    /// `None`. Then the location
    /// of the struct is recorded. For a struct that only contains linear structs, the locations of
    /// those that the pattern destructures in it are recorded. Empty if `pat` destructures no
    /// linear struct, or if the value may be behind a reference.
    fn classify_destructures(
        &self,
        pat: &Pat,
        expr: &Expr,
        ty: Option<&Ty>,
        guard: Option<&Expr>,
        can_write: bool,
    ) -> Vec<Destructure> {
        let moves_nothing = |frame: &Frame| matches!(frame, Frame::WhileHead | Frame::Guard { .. });
        let can_move = can_write
            && !self.frames.iter().any(moves_nothing)
            && self.can_move_from(expr) == Moves::Taken;
        let told = self.type_in_place(expr);
        let ty = told.as_ref().or(ty);
        if ty.is_some_and(|ty| ty.by_ref) {
            return Vec::new();
        }
        let used = guard.map(names_used).unwrap_or_default();
        let by = pat.span().byte_range().start;
        let line = self.place.location(by).line;
        let mut all = Vec::new();
        for one in self.outermost(pat, ty, Linear::Held) {
            let part = if can_move && one.can_move {
                self.part(&one.sites, &used, expr)
            } else {
                None
            };
            match part {
                Some(part) => all.push(Destructure::Moved(part)),
                None => {
                    let places = one.sites.iter().flat_map(|site| self.marked_in(site));
                    all.extend(places.map(|at| {
                        Destructure::Kept(Destructured {
                            at,
                            pattern_at: by,
                            line,
                        })
                    }));
                }
            }
        }
        all
    }

    /// The steps to the outermost structs marked `#[linear]` among those destructured at `site`:
    /// the struct there, or the structs in it, if it only contains them and its other fields are
    /// used like the fields of any struct.
    fn marked_in(&self, site: &Site<'_>) -> Vec<Vec<Step>> {
        let inner = self.outermost(site.pat, Some(&site.ty), Linear::Marked);
        let inner = inner.into_iter().flat_map(|one| one.sites);
        inner
            .map(|one| site.at.iter().cloned().chain(one.at).collect())
            .collect()
    }

    /// The outermost patterns in `pat` of a struct that is `linear`, where `pat` is matched against
    /// a value of `ty`. Empty for a value of unknown type, which may be a reference.
    fn outermost<'p>(&self, pat: &'p Pat, ty: Option<&Ty>, linear: Linear) -> Vec<Outer<'p>> {
        let ty = ty.filter(|ty| ty.is_known()).cloned();
        let read = self.reading.pat(pat.span());
        let read = read.filter(|_| ty.as_ref().is_none_or(|ty| !ty.by_ref));
        let ty = self.or_linear(ty, read).or_else(|| read.cloned());
        let ty = ty.as_ref();
        // A value behind a reference is not moved.
        if ty.is_some_and(|ty| ty.by_ref) {
            return Vec::new();
        }
        let of_each = |parts: &'p Punctuated<Pat, syn::Token![,]>,
                       type_of: &dyn Fn(usize) -> Option<Ty>,
                       fields: usize| {
            let rest = parts.iter().position(|part| matches!(part, Pat::Rest(_)));
            let count = parts.len();
            let all = parts.iter().enumerate();
            all.flat_map(|(idx, part)| {
                let at = field_at(idx, rest, count, fields);
                prepend_step(
                    self.outermost(part, type_of(at).as_ref(), linear),
                    &at.to_string(),
                    fields,
                )
            })
            .collect::<Vec<_>>()
        };
        // The linear struct that a path names, if it names one.
        let named = |path: &syn::Path| {
            let of = self.struct_named(path, ty)?;
            let is_linear = match linear {
                Linear::Held => self.is_linear_struct(&of, ty),
                Linear::Marked => self.symbols.is_marked(&of),
            };
            is_linear.then_some(of)
        };
        let site = |path: &syn::Path, of: String| match ty.filter(|ty| ty.name == of) {
            Some(ty) => vec![Outer {
                sites: vec![Site {
                    pat,
                    path: path.to_token_stream().to_string(),
                    of,
                    ty: ty.clone(),
                    at: Vec::new(),
                }],
                can_move: true,
            }],
            None => Vec::new(),
        };
        match pat {
            Pat::Paren(inner) => self.outermost(&inner.pat, ty, linear),
            Pat::Type(inner) => {
                let annotated = self.ty(&inner.ty);
                let ty = if annotated.is_known() {
                    Some(&annotated)
                } else {
                    ty
                };
                self.outermost(&inner.pat, ty, linear)
            }
            Pat::Ident(name) if self.is_unit_struct(name) => {
                let path = syn::Path::from(name.ident.clone());
                named(&path).map_or_else(Vec::new, |of| site(&path, of))
            }
            Pat::Path(one) => named(&one.path).map_or_else(Vec::new, |of| site(&one.path, of)),
            Pat::Struct(parts) => {
                if let Some(of) = named(&parts.path) {
                    return site(&parts.path, of);
                }
                let owner = self.shape_named(&parts.path, ty);
                let fields = parts.fields.iter();
                let all = fields
                    .flat_map(|part| {
                        let member = member_name(&part.member);
                        let of = self.symbols.full_field(&owner, &member, ty);
                        prepend_step(self.outermost(&part.pat, of.as_ref(), linear), &member, 0)
                    })
                    .collect();
                self.in_shape(all, &parts.path, ty)
            }
            Pat::TupleStruct(parts) => {
                if let Some(of) = named(&parts.path) {
                    return site(&parts.path, of);
                }
                let owner = self.shape_named(&parts.path, ty);
                let (count, part) = self.parts_of(&owner, ty);
                self.in_shape(of_each(&parts.elems, &part, count), &parts.path, ty)
            }
            Pat::Tuple(tuple) => {
                let whole = ty.filter(|ty| ty.is_tuple());
                let part = |at: usize| whole.and_then(|ty| ty.args.get(at).cloned());
                of_each(&tuple.elems, &part, whole.map_or(0, |ty| ty.args.len()))
            }
            Pat::Slice(slice) => {
                let item = ty.and_then(|ty| ty.args.first());
                let count = slice.elems.len();
                // With a `..`, the positions of the parts are unknown: then take the whole array.
                let is_open = slice.elems.iter().any(is_rest);
                let parts = slice.elems.iter().enumerate();
                parts
                    .flat_map(|(idx, part)| {
                        let all = self.outermost(part, item, linear);
                        if is_open {
                            all
                        } else {
                            prepend_step(all, &idx.to_string(), count)
                        }
                    })
                    .collect()
            }
            // All alternatives must bind the same struct for one body to destructure it. If they
            // do not, each is recorded separately.
            Pat::Or(cases) => {
                let mut all = cases
                    .cases
                    .iter()
                    .map(|case| self.outermost(case, ty, linear));
                let Some(mut merged) = all.next() else {
                    return Vec::new();
                };
                let others: Vec<_> = all.collect();
                let is_same = others.iter().all(|other| {
                    merged.len() == other.len()
                        && merged
                            .iter()
                            .zip(other)
                            .all(|(one, two)| self.binds_the_same(&one.sites[0], &two.sites[0]))
                });
                if is_same {
                    for other in others {
                        for (one, two) in merged.iter_mut().zip(other) {
                            one.can_move &= two.can_move;
                            one.sites.extend(two.sites);
                        }
                    }
                } else {
                    merged.extend(others.into_iter().flatten());
                    merged.iter_mut().for_each(|one| one.can_move = false);
                }
                merged
            }
            // An identifier (including what is inside `name @ ..`), and a pattern behind `&`.
            _ => Vec::new(),
        }
    }

    /// Turns the structs found in the parts of a struct or variant that `path` names into structs
    /// found in the whole pattern.
    fn in_shape<'p>(
        &self,
        mut all: Vec<Outer<'p>>,
        path: &syn::Path,
        ty: Option<&Ty>,
    ) -> Vec<Outer<'p>> {
        // Nothing is moved out of a type that has an `impl Drop`.
        if self.is_of_drop(&self.shape_named(path, ty)) {
            all.iter_mut().for_each(|one| one.can_move = false);
        }
        // A variant adds a step to the path; a struct adds none.
        match self.struct_named(path, ty) {
            Some(_) => all,
            None => prepend_step(all, &self.variant_name(path, ty), 0),
        }
    }

    /// Whether two alternatives of an or-pattern have the same path and type, and bind the same
    /// names from it.
    fn binds_the_same(&self, one: &Site<'_>, other: &Site<'_>) -> bool {
        let again = |site: &Site<'_>| match self.bound_again(site.pat, Some(&site.ty)) {
            Some((again, _)) => written(&again),
            None => written(site.pat),
        };
        one.path == other.path
            && self.symbols.is_one_type(&one.ty, &other.ty)
            && again(one) == again(other)
    }

    /// The number of fields of a tuple struct or a variant, and the type of each, for a value of
    /// type `whole`.
    fn parts_of<'t>(
        &'t self,
        owner: &'t str,
        whole: Option<&'t Ty>,
    ) -> (usize, impl Fn(usize) -> Option<Ty> + 't) {
        let argument = match owner {
            "Some" | "Ok" => Some(0),
            "Err" => Some(1),
            _ => None,
        };
        let count = argument.map_or_else(|| self.symbols.fields_of(owner).len(), |_| 1);
        let part = move |at: usize| match argument {
            Some(argument) => {
                let whole = whole.filter(|ty| ty.is_wrapper())?;
                let mut ty = whole.args.get(argument)?.clone();
                ty.by_ref |= whole.by_ref;
                Some(ty)
            }
            None => self.symbols.full_field(owner, &at.to_string(), whole),
        };
        (count, part)
    }

    /// The type of the field `member` of a value of `base`.
    fn field_of(&self, base: &Ty, member: &str) -> Option<Ty> {
        let mut ty = if base.is_tuple() {
            base.args.get(member.parse::<usize>().ok()?)?.clone()
        } else {
            self.symbols.field(&base.name, member, Some(base))?
        };
        ty.by_ref |= base.by_ref;
        Some(self.bounded(ty))
    }

    /// The struct that a path in a pattern names, or else the result of [`Self::owner_of`].
    fn shape_named(&self, path: &syn::Path, whole: Option<&Ty>) -> String {
        self.struct_named(path, whole)
            .unwrap_or_else(|| self.owner_of(path, whole))
    }

    /// The struct that a path in a pattern names (`None`: it names no struct, or a variant).
    fn struct_named(&self, path: &syn::Path, whole: Option<&Ty>) -> Option<String> {
        let owner = self.owner_of(path, whole);
        if owner.contains("::") {
            return None;
        }
        if self.symbols.is_struct(&owner) {
            return Some(owner);
        }
        // Through an alias (`use m::Q as R`).
        let named = self.type_named(&self.expand(&names_of(path), Namespace::Type))?;
        Some(named.name).filter(|name| self.symbols.is_struct(name))
    }

    /// Whether the struct `name` is linear, in a value of `ty`.
    fn is_linear_struct(&self, name: &str, ty: Option<&Ty>) -> bool {
        let named = Ty::named(name);
        let whole = ty.filter(|ty| ty.name == name).unwrap_or(&named);
        self.symbols.is_linear(whole)
    }

    /// Whether a struct, or the enum of a variant (`Enum::Variant`), has an `impl Drop`.
    fn is_of_drop(&self, owner: &str) -> bool {
        self.symbols
            .has_drop(owner.split("::").next().unwrap_or(owner))
    }

    /// Returns how to move the struct pattern at these positions. `None`: it is left unchanged,
    /// because Rust would reject it with the guard, a `ref mut` needs the variable itself, a
    /// literal in it contains a line break (an edit adds no line), a name in it may or may not be
    /// a binding, [`Self::bound_again`] returns `None`, or [`Self::home_of`] returns
    /// [`Home::Stays`].
    fn part(&self, sites: &[Site<'_>], used: &BTreeSet<String>, expr: &Expr) -> Option<Part> {
        let first = sites.first()?;
        let written_start =
            |pat: &Pat| (self.code.map).written_start(pat.span().byte_range().start);
        let number = written_start(first.pat)?;
        let mut bound = Vec::new();
        for site in sites {
            self.bindings(site.pat, None, &mut bound);
        }
        let stays = |one: &Binding<'_>| {
            !one.is_sure || (one.name.by_ref.is_some() && one.name.mutability.is_some())
        };
        if bound.iter().any(stays) || sites.iter().any(|site| written(site.pat).contains('\n')) {
            return None;
        }
        let home = self.home_of(expr, sites);
        if matches!(home, Home::Stays) {
            return None;
        }
        let in_guard = bound
            .iter()
            .any(|one| used.contains(&one.name.ident.to_string()));
        // The guard needs the names before the body, next to the binding of the whole value: Rust
        // allows that only if no binding is by reference and all bound values are `Copy`.
        if in_guard
            && (bound.iter().any(|one| one.name.by_ref.is_some())
                || !sites
                    .iter()
                    .all(|site| self.binds_only_copies(site.pat, None)))
        {
            return None;
        }
        let blanks = if in_guard {
            Vec::new()
        } else {
            let blanks = bound.iter().map(|one| self.blank(one));
            blanks.collect::<Option<Vec<_>>>()?
        };
        let (pattern, can_fail) = if in_guard || bound.is_empty() {
            (None, false)
        } else {
            let (pattern, can_fail) = self.bound_again(first.pat, Some(&first.ty))?;
            (Some(written(&pattern)), can_fail)
        };
        Some(Part {
            at: sites
                .iter()
                .map(|site| written_start(site.pat))
                .collect::<Option<Vec<_>>>()?,
            number,
            blanks,
            pattern,
            can_fail,
            home,
        })
    }

    /// Returns `pat` as it rebinds its names from a value of `ty` that it has already matched,
    /// with `_` for each part that binds nothing, and whether rustc considers the result
    /// refutable: rustc warns about an `else` that is never taken, and rejects a refutable pattern
    /// without one. `None`: rsfx does not know.
    fn bound_again(&self, pat: &Pat, ty: Option<&Ty>) -> Option<(Pat, bool)> {
        let mut bound = Vec::new();
        self.bindings(pat, None, &mut bound);
        if bound.is_empty() {
            let again = match pat {
                Pat::Rest(_) => pat.clone(),
                _ => Pat::Wild(syn::PatWild {
                    attrs: Vec::new(),
                    underscore_token: Default::default(),
                }),
            };
            return Some((again, false));
        }
        let all = |parts: &mut Punctuated<Pat, syn::Token![,]>,
                   type_of: &dyn Fn(usize) -> Option<Ty>,
                   fields: usize| {
            let rest = parts.iter().position(|part| matches!(part, Pat::Rest(_)));
            let count = parts.len();
            let mut can_fail = false;
            for (idx, part) in parts.iter_mut().enumerate() {
                let of = type_of(field_at(idx, rest, count, fields));
                let (again, fails) = self.bound_again(part, of.as_ref())?;
                *part = again;
                can_fail |= fails;
            }
            Some(can_fail)
        };
        match pat {
            Pat::Ident(name) => {
                let Some((at, inner)) = &name.subpat else {
                    return Some((pat.clone(), false));
                };
                let (inner, can_fail) = self.bound_again(inner, ty)?;
                let mut again = name.clone();
                again.subpat = None;
                // Without the `@`, a name with a capital could be that of a constant.
                if !matches!(inner, Pat::Wild(_)) || self.meaning(&again) != Meaning::Binds {
                    again.subpat = Some((*at, Box::new(inner)));
                }
                Some((Pat::Ident(again), can_fail))
            }
            Pat::Struct(parts) => {
                let mut can_fail = self.may_be_another_variant(&parts.path, ty)?;
                let owner = self.shape_named(&parts.path, ty);
                let mut again = parts.clone();
                for part in &mut again.fields {
                    let member = member_name(&part.member);
                    let of = self.symbols.full_field(&owner, &member, ty);
                    let (pat, fails) = self.bound_again(&part.pat, of.as_ref())?;
                    // `T { id }` is `T { id: _ }`.
                    if matches!(pat, Pat::Wild(_)) {
                        part.colon_token.get_or_insert_with(Default::default);
                    }
                    *part.pat = pat;
                    can_fail |= fails;
                }
                Some((Pat::Struct(again), can_fail))
            }
            Pat::TupleStruct(parts) => {
                let may_be_another_variant = self.may_be_another_variant(&parts.path, ty)?;
                let owner = self.shape_named(&parts.path, ty);
                let (count, part) = self.parts_of(&owner, ty);
                let mut again = parts.clone();
                let can_fail = all(&mut again.elems, &part, count)? || may_be_another_variant;
                Some((Pat::TupleStruct(again), can_fail))
            }
            Pat::Tuple(tuple) => {
                let whole = ty.filter(|ty| ty.is_tuple());
                let part = |at: usize| {
                    let whole = whole?;
                    let mut part = whole.args.get(at)?.clone();
                    part.by_ref |= whole.by_ref;
                    Some(part)
                };
                let count = whole.map_or(0, |ty| ty.args.len());
                let mut again = tuple.clone();
                let can_fail = all(&mut again.elems, &part, count)?;
                Some((Pat::Tuple(again), can_fail))
            }
            // An array has a known length: only its element patterns can make it refutable.
            Pat::Slice(slice) => {
                let whole = ty.filter(|ty| ty.name == ARRAY)?;
                let item = |_: usize| {
                    let mut item = whole.args.first()?.clone();
                    item.by_ref |= whole.by_ref;
                    Some(item)
                };
                let mut again = slice.clone();
                let can_fail = all(&mut again.elems, &item, 0)?;
                Some((Pat::Slice(again), can_fail))
            }
            Pat::Paren(inner) => {
                let mut again = inner.clone();
                let (pat, can_fail) = self.bound_again(&inner.pat, ty)?;
                *again.pat = pat;
                Some((Pat::Paren(again), can_fail))
            }
            Pat::Reference(inner) => {
                // The type stays that of the reference: see `sibling_variants`.
                let mut again = inner.clone();
                let (pat, can_fail) = self.bound_again(&inner.pat, ty)?;
                *again.pat = pat;
                Some((Pat::Reference(again), can_fail))
            }
            // The tests that distinguish the alternatives stay: with `_` in their place, another
            // alternative could match.
            Pat::Or(cases) => Some((pat.clone(), self.cases_can_fail(cases, ty)?)),
            _ => None,
        }
    }

    /// Whether a value of `ty` may match none of the cases of an or-pattern (`None`: rsfx does not
    /// know).
    fn cases_can_fail(&self, cases: &syn::PatOr, ty: Option<&Ty>) -> Option<bool> {
        let cases = &cases.cases;
        if cases.iter().any(|case| self.cannot_fail(case)) {
            return Some(false);
        }
        let mut named = Vec::new();
        let mut variants = Vec::new();
        for case in cases {
            let path = match case {
                Pat::Struct(parts) => &parts.path,
                Pat::TupleStruct(parts) => &parts.path,
                _ => return None,
            };
            variants = self.sibling_variants(path, ty)?;
            named.push(self.variant_name(path, ty));
        }
        // A struct has no other variant.
        if variants.is_empty() {
            return None;
        }
        if has_unnamed_variant(&variants, &named)? {
            return Some(true);
        }
        let is_taken =
            |variant: &String| cases.iter().any(|case| self.covers_variant(case, variant));
        named.iter().all(is_taken).then_some(false)
    }

    /// Whether a value of `ty` may be of another variant than the one a path of a pattern names
    /// (`None`: rsfx does not know). Of a struct, there is none.
    fn may_be_another_variant(&self, path: &syn::Path, ty: Option<&Ty>) -> Option<bool> {
        has_unnamed_variant(
            &self.sibling_variants(path, ty)?,
            &[self.variant_name(path, ty)],
        )
    }

    /// The variant a path of a pattern names, by its own name alone.
    fn variant_name(&self, path: &syn::Path, ty: Option<&Ty>) -> String {
        let owner = self.owner_of(path, ty);
        match owner.split_once("::") {
            Some((_, variant)) => variant.to_string(),
            None => owner,
        }
    }

    /// The variants of the enum a path of a pattern names one of, each with whether a value of `ty`
    /// can be it (`None`: rsfx does not know); none, if the path names a struct of the program.
    /// `None`: rsfx does not know what the path names.
    fn sibling_variants(
        &self,
        path: &syn::Path,
        ty: Option<&Ty>,
    ) -> Option<Vec<(String, Option<bool>)>> {
        if self.struct_named(path, None).is_some() {
            return Some(Vec::new());
        }
        let owner = self.owner_of(path, ty);
        let whole = ty.cloned().map(Ty::owned);
        let argument = |at: usize| {
            let whole = whole.as_ref().filter(|ty| ty.is_wrapper())?;
            self.symbols.is_inhabited(whole.args.get(at)?)
        };
        let mut variants = match owner.split_once("::") {
            Some((of, _)) => {
                let whole = whole.as_ref().filter(|ty| ty.name == of);
                let is_inhabited = |variant: &String| {
                    let has = self.symbols.variant_is_inhabited(of, variant, whole);
                    (variant.clone(), has)
                };
                let all = self.symbols.variants_of(of)?;
                all.iter().map(is_inhabited).collect::<Vec<_>>()
            }
            None => match owner.as_str() {
                "Some" => vec![
                    ("Some".to_string(), argument(0)),
                    ("None".to_string(), Some(true)),
                ],
                "Ok" | "Err" => vec![
                    ("Ok".to_string(), argument(0)),
                    ("Err".to_string(), argument(1)),
                ],
                _ => return None,
            },
        };
        // Behind a reference, rustc may ask for a variant that no value can be.
        if ty.is_some_and(|ty| ty.by_ref) {
            for (_, has) in &mut variants {
                *has = has.filter(|has| *has);
            }
        }
        Some(variants)
    }

    /// Whether a name in a pattern binds a value, or is that of one.
    fn meaning(&self, name: &syn::PatIdent) -> Meaning {
        if !is_plain(name) {
            return Meaning::Binds;
        }
        let text = name.ident.to_string();
        let value = self.scopes.value(std::slice::from_ref(&text));
        // Of the items declared in a body, a pattern can shadow only a function.
        let is_local_value = matches!(
            value.local,
            Some(LocalItem::Const | LocalItem::Static { .. } | LocalItem::Type)
        );
        let is_value = text == "None"
            || is_local_value
            || self.is_unit_struct(name)
            || self.symbols.is_constant(&value.found)
            || self.variant_named(&value.found).is_some();
        if is_value {
            Meaning::Value
        } else if text.starts_with(char::is_uppercase) {
            Meaning::Unknown
        } else {
            Meaning::Binds
        }
    }

    /// Whether a name in a pattern binds a value, as far as rsfx knows.
    fn is_binding(&self, name: &syn::PatIdent) -> bool {
        self.meaning(name) != Meaning::Value
    }

    /// The names `pat` binds; `field` is the one it is the shorthand of.
    fn bindings<'p>(&self, pat: &'p Pat, field: Option<String>, out: &mut Vec<Binding<'p>>) {
        match pat {
            Pat::Ident(name) => {
                let meaning = self.meaning(name);
                if meaning != Meaning::Value {
                    out.push(Binding {
                        name,
                        field,
                        is_sure: meaning == Meaning::Binds,
                    });
                }
                if let Some((_, inner)) = &name.subpat {
                    self.bindings(inner, None, out);
                }
            }
            Pat::Struct(parts) => {
                for part in &parts.fields {
                    let short = part.colon_token.is_none();
                    let field = short.then(|| member_name(&part.member));
                    self.bindings(&part.pat, field, out);
                }
            }
            Pat::TupleStruct(parts) => {
                for part in &parts.elems {
                    self.bindings(part, None, out);
                }
            }
            Pat::Tuple(tuple) => {
                for part in &tuple.elems {
                    self.bindings(part, None, out);
                }
            }
            Pat::Slice(slice) => {
                for part in &slice.elems {
                    self.bindings(part, None, out);
                }
            }
            Pat::Or(cases) => {
                for case in &cases.cases {
                    self.bindings(case, None, out);
                }
            }
            Pat::Paren(inner) => self.bindings(&inner.pat, field, out),
            Pat::Reference(inner) => self.bindings(&inner.pat, None, out),
            Pat::Type(inner) => self.bindings(&inner.pat, None, out),
            _ => {}
        }
    }

    /// Whether every name `pat` binds is known to be copied, in a value of the type written as
    /// `ty`.
    fn binds_only_copies(&self, pat: &Pat, ty: Option<&syn::Type>) -> bool {
        // A pattern that matches through a reference binds by reference.
        if matches!(ty, Some(syn::Type::Reference(_)))
            && !matches!(pat, Pat::Ident(_) | Pat::Reference(_))
        {
            let mut bound = Vec::new();
            self.bindings(pat, None, &mut bound);
            return bound.is_empty();
        }
        let all = |parts: &Punctuated<Pat, syn::Token![,]>,
                   type_of: &dyn Fn(usize) -> Option<syn::Type>,
                   fields: usize| {
            let rest = parts.iter().position(|part| matches!(part, Pat::Rest(_)));
            let count = parts.len();
            parts.iter().enumerate().all(|(idx, part)| {
                let at = field_at(idx, rest, count, fields);
                self.binds_only_copies(part, type_of(at).as_ref())
            })
        };
        match pat {
            Pat::Ident(name) => {
                (!self.is_binding(name) || ty.is_some_and(|ty| copies(ty) == Copies::Yes))
                    && name
                        .subpat
                        .as_ref()
                        .is_none_or(|(_, inner)| self.binds_only_copies(inner, ty))
            }
            Pat::Paren(inner) => self.binds_only_copies(&inner.pat, ty),
            Pat::Type(inner) => self.binds_only_copies(&inner.pat, Some(&inner.ty)),
            Pat::Reference(inner) => {
                let of = match ty {
                    Some(syn::Type::Reference(of)) => Some(&*of.elem),
                    _ => None,
                };
                self.binds_only_copies(&inner.pat, of)
            }
            Pat::Or(cases) => cases
                .cases
                .iter()
                .all(|case| self.binds_only_copies(case, ty)),
            Pat::Struct(parts) => {
                let owner = self
                    .struct_named(&parts.path, None)
                    .unwrap_or_else(|| self.owner_of(&parts.path, None));
                parts.fields.iter().all(|part| {
                    let member = member_name(&part.member);
                    let of = self.symbols.field_decl(&owner, &member);
                    self.binds_only_copies(&part.pat, of)
                })
            }
            Pat::TupleStruct(parts) => {
                let owner = self
                    .struct_named(&parts.path, None)
                    .unwrap_or_else(|| self.owner_of(&parts.path, None));
                match owner.as_str() {
                    "Some" | "Ok" => all(&parts.elems, &|_| type_argument(ty, 0), 1),
                    "Err" => all(&parts.elems, &|_| type_argument(ty, 1), 1),
                    _ => all(
                        &parts.elems,
                        &|at| self.symbols.field_decl(&owner, &at.to_string()).cloned(),
                        self.symbols.fields_of(&owner).len(),
                    ),
                }
            }
            Pat::Tuple(tuple) => {
                let whole = match ty {
                    Some(syn::Type::Tuple(whole)) => Some(&whole.elems),
                    _ => None,
                };
                let part = |at: usize| whole.and_then(|whole| whole.iter().nth(at).cloned());
                all(&tuple.elems, &part, whole.map_or(0, Punctuated::len))
            }
            Pat::Slice(slice) => {
                let item = match ty {
                    Some(syn::Type::Array(of)) => Some(&*of.elem),
                    Some(syn::Type::Slice(of)) => Some(&*of.elem),
                    _ => None,
                };
                let mut parts = slice.elems.iter();
                parts.all(|part| self.binds_only_copies(part, item))
            }
            Pat::Wild(_) | Pat::Rest(_) | Pat::Lit(_) | Pat::Range(_) | Pat::Path(_) => true,
            _ => false,
        }
    }

    /// The edit that removes a binding from a pattern of the body as written (`None`: it is not as
    /// written).
    fn blank(&self, binding: &Binding<'_>) -> Option<(Range<usize>, String)> {
        let map = &self.code.map;
        let name = binding.name.span().byte_range();
        let (range, text) = match (&binding.name.subpat, &binding.field) {
            // `name @ sub` is `sub`.
            (Some((_, inner)), _) => {
                let inner = inner.span().byte_range().start;
                (map.written_up_to(name.start, inner)?, String::new())
            }
            (None, Some(field)) => (map.written_range(&name)?, format!("{field}: _")),
            (None, None) => (map.written_range(&name)?, "_".to_string()),
        };
        // An edit neither adds nor removes lines.
        let lines = "\n".repeat(self.func.body[range.clone()].matches('\n').count());
        Some((range, text + &lines))
    }

    /// Whether Rust allows moving a value out of the place `expr`. It does not allow a move out of
    /// a `static`, from behind a pointer other than a `Box`, out of a type that has an `impl
    /// Drop`, or, in the guard of an arm, out of a binding of the arm. (A `const` is a new value
    /// each time.) Whether the value itself is a reference is told by its type.
    fn can_move_from(&self, expr: &Expr) -> Moves {
        match expr {
            Expr::Path(path) => {
                let name = path.path.get_ident();
                match name.and_then(|name| self.root(name)) {
                    None => return Moves::Refused,
                    Some(Root::Var(var)) if self.is_guarded(var) => return Moves::Refused,
                    Some(_) => {}
                }
                match self.type_in_place(expr) {
                    Some(ty) if self.is_concrete_type(&ty) => Moves::Taken,
                    _ => Moves::Unknown,
                }
            }
            Expr::Paren(inner) => self.can_move_from(&inner.expr),
            Expr::Field(field) => {
                let of = self.type_in_place(&field.base);
                let member = member_name(&field.member);
                let step = of.map_or(Moves::Unknown, |of| self.can_move_field(&of, &member));
                step.min(self.can_move_from(&field.base))
            }
            Expr::Unary(inner) if matches!(inner.op, syn::UnOp::Deref(_)) => {
                let step = match self.type_in_place(&inner.expr) {
                    Some(ty) if ty.name == "Box" && !ty.by_ref => Moves::Taken,
                    Some(ty) if self.is_concrete_type(&ty) || is_pointer(&ty.name) => {
                        Moves::Refused
                    }
                    _ => Moves::Unknown,
                };
                step.min(self.can_move_from(&inner.expr))
            }
            _ => Moves::Refused,
        }
    }

    /// The same for the field `field` of a value of `of`.
    fn can_move_field(&self, of: &Ty, field: &str) -> Moves {
        if of.by_ref {
            return Moves::Refused;
        }
        if of.is_tuple() {
            return Moves::Taken;
        }
        match of.name.as_str() {
            "Box" => match of.args.first() {
                Some(inner) => self.can_move_field(inner, field),
                None => Moves::Unknown,
            },
            name if self.symbols.is_struct(name) => {
                // A struct without the field is a pointer to one that has it.
                let has_field = self.symbols.fields_of(name).iter().any(|one| one == field);
                if has_field && !self.symbols.has_drop(name) {
                    Moves::Taken
                } else {
                    Moves::Refused
                }
            }
            name if is_pointer(name) => Moves::Refused,
            _ => Moves::Unknown,
        }
    }

    /// Whether a type is certainly the type its name denotes. A type parameter, a trait or a type
    /// of another crate may denote another type.
    fn is_concrete_type(&self, ty: &Ty) -> bool {
        ty.by_ref
            || ty.is_tuple()
            || ty.is_wrapper()
            || matches!(ty.name.as_str(), "Box" | ARRAY)
            || self.symbols.types.contains(&ty.name)
    }

    /// What a name refers to at the current position (`None`: no variable or parameter).
    fn root(&self, name: &Ident) -> Option<Root<'_>> {
        self.root_of(&self.name(name))
    }

    fn root_of(&self, name: &LocalName) -> Option<Root<'_>> {
        let inner = self.inner_fns.last();
        // The parameters of the innermost function come before its variables.
        let (base, params) = inner.map_or((0, &[][..]), |inner| (inner.base, &inner.params[..]));
        let is_it = |at: usize, origin: &Origin| {
            let one = match at.checked_sub(params.len()) {
                None => &params[at].0,
                Some(at) => &self.state.vars[base + at].name,
            };
            one.text == name.text && one.origin == *origin
        };
        let around = |number| {
            let (names, _) = self.macros.get(&self.code.map.defined_at(number)?)?;
            Some(*names)
        };
        let at = innermost_variable(self.names_in_scope(), &name.origin, is_it, around)?;
        // An item of a block entered since the variable was bound shadows it.
        match (at.checked_sub(params.len()), inner) {
            (Some(at), _) => {
                let var = base + at;
                (!self.scopes.hides_variable(&name.text, var)).then_some(Root::Var(var))
            }
            (None, Some(inner)) => {
                let ty = params[at].1.as_ref();
                let is_hidden = self.scopes.hides_since(&name.text, inner.depth);
                (!is_hidden).then_some(Root::Param(inner, ty))
            }
            (None, None) => None,
        }
    }

    /// The number of variables that the current position sees, with the parameters of a function in
    /// the body.
    fn names_in_scope(&self) -> usize {
        let inner = self.inner_fns.last();
        let (base, params) = inner.map_or((0, 0), |inner| (inner.base, inner.params.len()));
        params + self.state.vars.len().saturating_sub(base)
    }

    /// The variable a name refers to at the current position (`None`: no variable, as for a
    /// parameter of a function in the body).
    fn var_at(&self, name: &Ident) -> Option<usize> {
        self.var_of(&self.name(name))
    }

    fn var_of(&self, name: &LocalName) -> Option<usize> {
        match self.root_of(name) {
            Some(Root::Var(var)) => Some(var),
            Some(Root::Param(..)) | None => None,
        }
    }

    /// Whether a variable is one that the arm binds in whose guard the walk is: Rust shows it
    /// there by reference only.
    fn is_guarded(&self, var: usize) -> bool {
        self.frames
            .iter()
            .any(|frame| matches!(frame, Frame::Guard { from, to } if (*from..*to).contains(&var)))
    }

    // ---- destructurings with no move in the generated Rust ----

    /// The variable that contains a place, and the steps from the variable to the place. `*` and
    /// parentheses add no step. `None` for an indexed place, which uses the indexed value as a
    /// whole.
    fn place_path(&self, expr: &Expr) -> Option<(usize, Vec<String>)> {
        match expr {
            Expr::Path(path) => {
                let var = self.var_at(path.path.get_ident()?)?;
                Some((var, Vec::new()))
            }
            Expr::Paren(inner) => self.place_path(&inner.expr),
            Expr::Group(inner) => self.place_path(&inner.expr),
            Expr::Unary(inner) if matches!(inner.op, syn::UnOp::Deref(_)) => {
                self.place_path(&inner.expr)
            }
            Expr::Field(field) => {
                let (var, mut path) = self.place_path(&field.base)?;
                path.push(member_name(&field.member));
                Some((var, path))
            }
            _ => None,
        }
    }

    /// Records a use of `expr` in the way `how` describes: see [`Self::record_use_of_var`]. Does nothing
    /// if `expr` is not a place in a variable.
    fn record_use(&mut self, expr: &Expr, how: &Use<'_>) {
        if let Some((var, place)) = self.place_path(expr) {
            let at = match how {
                Use::By(pat) | Use::Bound(pat) => pat.span(),
                Use::Whole | Use::Without(_) => expr.span(),
            };
            self.record_use_of_var(var, &place, how, at, at.byte_range().start);
        }
    }

    /// Records that `place` in the variable `var` is used at `at` in the way `how` describes, when
    /// the walk has reached the byte `when`. Reports
    /// [`E0206`](crate::domain::code::RsfxCode::E0206), once for each pattern, if the use
    /// accesses a struct that the pattern destructured.
    fn record_use_of_var(
        &mut self,
        var: usize,
        place: &[String],
        how: &Use<'_>,
        at: Span,
        when: usize,
    ) {
        if !self.state.reachable {
            return;
        }
        let other_variants = |path: &syn::Path| self.may_be_another_variant(path, None);
        let touched: Vec<(usize, usize)> = self.state.vars[var]
            .destructured
            .iter()
            .filter(|record| record.is_accessed(place, how, &other_variants))
            .map(|record| (record.pattern_at, record.line))
            .collect();
        for (by, destructured_on) in touched {
            if !self.reused_patterns.insert(by) {
                continue;
            }
            // The use is before the pattern, or is that pattern again.
            let round = if when <= by {
                " in the next round of the loop"
            } else {
                ""
            };
            let message = format!(
                "linear value `{}` in function `{}` is used again{round}, but the pattern on line {destructured_on} destructured it",
                self.state.vars[var].name.text, self.func.name
            );
            self.report(RsfxCode::E0206, message, self.line(at));
        }
    }

    /// The names that `format`, among the arguments `args` of a macro, captures from the enclosing
    /// (`"{t:?}"`) use their variables as a whole. A name that another argument gives (`t = n`) is
    /// not one of them.
    fn record_format_uses(&mut self, format: &Expr, args: &[Expr]) {
        let Some(text) = text_of(format) else {
            return;
        };
        let given: Vec<String> = args
            .iter()
            .filter_map(|arg| match arg {
                Expr::Assign(named) => root_name(&named.left).map(ToString::to_string),
                _ => None,
            })
            .collect();
        for shown in names_in_format(&text) {
            if given.contains(&shown) {
                continue;
            }
            if let Some(var) = self.var_of(&self.name_in(format.span(), shown)) {
                let at = format.span();
                self.record_use_of_var(var, &[], &Use::Whole, at, at.byte_range().start);
            }
        }
    }

    /// The place `left` gets a new value: what was destructured from it is present again.
    /// Assigning into a destructured part counts as a use of it.
    fn record_overwrite(&mut self, left: &Expr) {
        let Some((var, place)) = self.place_path(left) else {
            return;
        };
        self.state.vars[var]
            .destructured
            .retain(|spent| !spent.is_replaced_by(&place));
        self.record_use(left, &Use::Whole);
    }

    /// Records in the variable at `place` the structs that a pattern destructured with no move in
    /// the generated Rust.
    fn keep(&mut self, kept: Vec<Destructured>, place: Place) {
        if let Place::Var(var) = place {
            self.state.vars[var].destructured.extend(kept);
        }
    }

    /// A value that patterns are matched against, without moving it. Each pattern's use of it is
    /// recorded when the walk reaches the pattern ([`Use::By`]). The guard of an arm only borrows
    /// the bindings of the arm.
    fn scrutinee(&mut self, expr: &Expr) -> (Option<Ty>, Place) {
        match self.place_unchecked(expr) {
            (ty, Place::Var(var)) if self.is_guarded(var) => (ty, Place::Inside),
            answer => answer,
        }
    }

    /// The type of the value at a place, without walking the expression again.
    fn type_in_place(&self, expr: &Expr) -> Option<Ty> {
        let told = match expr {
            Expr::Paren(inner) => return self.type_in_place(&inner.expr),
            Expr::Path(path) => path
                .path
                .get_ident()
                .and_then(|name| match self.root(name)? {
                    Root::Var(idx) => self.state.vars[idx].ty.clone(),
                    Root::Param(_, ty) => ty.cloned(),
                }),
            Expr::Field(field) => self.type_in_place(&field.base).and_then(|mut base| {
                while base.name == "Box"
                    && let Some(inner) = base.args.first()
                {
                    let mut inner = inner.clone();
                    inner.by_ref |= base.by_ref;
                    base = inner;
                }
                self.field_of(&base, &member_name(&field.member))
            }),
            Expr::Unary(inner) if matches!(inner.op, syn::UnOp::Deref(_)) => self
                .type_in_place(&inner.expr)
                .filter(|ty| ty.name == "Box")
                .and_then(|ty| ty.args.first().cloned()),
            _ => None,
        };
        let told = told
            .filter(Ty::is_known)
            .or_else(|| self.reading.expr(expr.span()).cloned());
        told.map(|ty| match self.owner {
            Some(owner) => ty.replace_self(owner),
            None => ty,
        })
    }

    /// Where to hold the values that `sites` move out of `expr`: in a variable declared before a
    /// statement of the block that declares the source variable, so that they are dropped at the
    /// same time as before. If no variable can hold them that long, they are moved only if the
    /// difference cannot be observed.
    fn home_of(&self, expr: &Expr, sites: &[Site<'_>]) -> Home {
        // Where that variable lives. A parameter of the function has no scope but its body.
        let scope = match root_name(expr).and_then(|name| self.root(name)) {
            Some(Root::Var(var)) => self
                .frames
                .iter()
                .rposition(|frame| frame.base().is_some_and(|base| base <= var)),
            Some(Root::Param(inner, _)) => Some(inner.frame),
            None => return Home::Stays,
        };
        let barrier = self
            .frames
            .iter()
            .rposition(|frame| matches!(frame, Frame::Again | Frame::Bare));
        // Declared outside code that may run more than once: held for one run of that code.
        let beyond = barrier.filter(|barrier| scope.is_none_or(|at| at < *barrier));
        let from = beyond.or(scope).unwrap_or(0);
        let mut inside = self.frames.iter().skip(from);
        // The names of a pattern belong to no block: the following block where they are in scope
        // is used.
        let block = inside.find_map(|frame| match frame {
            Frame::Block { statement, .. } => Some(*statement),
            _ => None,
        });
        let around = self.frames.get(from);
        let home = match block {
            Some(statement) if !matches!(around, Some(Frame::Bare)) => match statement {
                Some(statement) => Home::Before(statement),
                None => return Home::Stays,
            },
            _ => Home::InBody,
        };
        let is_as_long = beyond.is_none()
            && matches!(home, Home::Before(_))
            && !matches!(around, Some(Frame::Scope { in_body: false, .. }));
        if is_as_long || sites.iter().all(|site| self.drop_is_unobservable(site)) {
            home
        } else {
            Home::Stays
        }
    }

    /// Whether nobody can observe when the value that a struct pattern takes is dropped: no name
    /// refers to it, and dropping it drops nothing.
    fn drop_is_unobservable(&self, site: &Site<'_>) -> bool {
        let mut bound = Vec::new();
        self.bindings(site.pat, None, &mut bound);
        let is_copied = |field: &String| {
            let ty = self.symbols.field_decl(&site.of, field);
            ty.is_some_and(|ty| copies(ty) == Copies::Yes)
        };
        bound.iter().all(|one| one.name.by_ref.is_none())
            && !self.symbols.has_drop(&site.of)
            && self.symbols.fields_of(&site.of).iter().all(is_copied)
    }

    /// Writes the edits that make each part bind its value by move.
    fn receive(&mut self, parts: &[Part]) {
        for part in parts {
            let number = part.number;
            for &at in &part.at {
                self.moves
                    .insert((at, at, number), format!("{TAKEN}{number} @ "));
            }
            for (range, text) in &part.blanks {
                self.moves
                    .insert((range.start, range.end, number), text.clone());
            }
        }
    }

    /// Declares the variable that holds a part, before the statement that starts at `at`.
    fn hold(&mut self, part: &Part, at: usize) {
        let number = part.number;
        let held = format!("{}let {HELD}{number}; ", self.cfg_at(at));
        self.moves.insert((at, at, number), held);
    }

    /// The `#[cfg(..)]`s of the statement that starts at `at`.
    fn cfg_at(&self, at: usize) -> &str {
        self.cfgs.get(&at).map_or("", String::as_str)
    }

    /// Returns the statements that destructure a part again, after the binding that received it.
    fn destructuring(&mut self, part: &Part, home: Home) -> String {
        let number = part.number;
        match home {
            Home::Before(statement) => {
                self.hold(part, statement);
                let bound = bound_from(part, &format!("{HELD}{number}"));
                format!("{HELD}{number} = {TAKEN}{number}; {bound}")
            }
            Home::InBody | Home::Stays => bound_from(part, &format!("{TAKEN}{number}")),
        }
    }

    /// Those statements for all parts, to insert at the start of the code that runs where their
    /// pattern matched.
    fn at_start(&mut self, parts: &[Part]) -> String {
        let all = parts.iter().map(|part| self.destructuring(part, part.home));
        all.collect()
    }

    /// Where a statement can be inserted at the start of a block, in the body as written.
    fn written_start_of(&self, block: &syn::Block) -> Option<usize> {
        let brace = block.brace_token.span.open().byte_range().start;
        let map = &self.code.map;
        map.written_block_start(brace, start_of(block))
    }

    /// The code that runs where the pattern of an arm with this body matched.
    fn matched_in_arm(&self, body: &Expr) -> Option<Matched> {
        match body {
            Expr::Block(inner) => self.written_start_of(&inner.block).map(Matched::At),
            _ => {
                let written = self.code.map.written_code(&body.span().byte_range());
                written.map(Matched::Expr)
            }
        }
    }

    /// Edits for the parts of an arm's pattern, where `body` is the arm's body.
    fn destructure_in_arm(&mut self, parts: &[Part], body: &Matched) {
        let Some(number) = parts.first().map(|part| part.number) else {
            return;
        };
        self.receive(parts);
        let text = self.at_start(parts);
        if text.is_empty() {
            return;
        }
        match body {
            Matched::At(at) => {
                self.moves.insert((*at, *at, number), text);
            }
            Matched::Expr(at) => {
                self.moves
                    .insert((at.start, at.start, number), format!("{{ {text}"));
                self.moves
                    .insert((at.end, at.end, number), " }".to_string());
            }
        }
    }

    /// Edits for the parts of the pattern of a condition (`let P = scrutinee`). More conditions may
    /// follow: then `then` is the end of this one, and else the start of the code that runs.
    fn destructure_in_condition(&mut self, parts: &[Part], then: usize, has_more: bool) {
        let Some(number) = parts.first().map(|part| part.number) else {
            return;
        };
        self.receive(parts);
        if !has_more {
            let text = self.at_start(parts);
            if !text.is_empty() {
                self.moves.insert((then, then, number), text);
            }
            return;
        }
        // The following conditions may use the names, so bind them after this condition.
        let mut behind = String::new();
        for part in parts {
            let number = part.number;
            let from = match part.home {
                Home::Before(statement) => {
                    self.hold(part, statement);
                    behind.push_str(&format!(" && {{ {HELD}{number} = {TAKEN}{number}; true }}"));
                    format!("{HELD}{number}")
                }
                Home::InBody | Home::Stays => format!("{TAKEN}{number}"),
            };
            if let Some(pattern) = &part.pattern {
                behind.push_str(&format!(" && let {pattern} = {from}"));
            }
        }
        self.moves.insert((then, then, number), behind);
    }

    /// Edits for the parts of the pattern of a `let`, which ends at `at` in the body as written.
    fn destructure_in_let(&mut self, parts: &[Part], local: &syn::Local, at: usize) {
        self.receive(parts);
        let own = self.code.map.written_start(local.span().byte_range().start);
        for part in parts {
            let number = part.number;
            let home = match part.home {
                // The binding that receives it is already a variable of that block.
                Home::Before(statement) if Some(statement) == own => Home::InBody,
                home => home,
            };
            let text = self.destructuring(part, home);
            if !text.is_empty() {
                self.moves
                    .insert((at, at, number), format!(" {}", text.trim_end()));
            }
        }
    }

    /// The struct that a pattern destructures, by the name in the pattern.
    fn struct_of(&self, pat: &Pat) -> Option<Ty> {
        let path = match pat {
            Pat::Struct(parts) => &parts.path,
            Pat::TupleStruct(parts) => &parts.path,
            Pat::Path(path) => &path.path,
            Pat::Paren(inner) => return self.struct_of(&inner.pat),
            Pat::Or(cases) => return cases.cases.iter().find_map(|case| self.struct_of(case)),
            _ => return None,
        };
        self.type_named(&self.expand(&names_of(path), Namespace::Type))
    }

    /// Whether a struct pattern destructures the struct, not just binds the value or ignores it.
    fn destructures(&self, pat: &Pat) -> bool {
        match pat {
            Pat::Struct(_) | Pat::TupleStruct(_) | Pat::Path(_) => true,
            Pat::Ident(name) => self.is_unit_struct(name),
            Pat::Paren(inner) => self.destructures(&inner.pat),
            Pat::Type(inner) => self.destructures(&inner.pat),
            Pat::Or(cases) => cases.cases.iter().any(|case| self.destructures(case)),
            _ => false,
        }
    }

    // ---- names ----

    /// The items of the modules, or of another crate, that a path may resolve to: none if it
    /// resolves to an item declared in the body.
    fn expand(&self, names: &[String], namespace: Namespace) -> Vec<Found> {
        self.scopes.resolve(names, namespace).parts().0
    }

    fn ty(&self, ty: &syn::Type) -> Ty {
        let resolved = |ty: Ty| self.bounded(self.scopes.resolve_type(ty, None));
        let full = resolved(Ty::full(ty));
        if self.symbols.is_linear(&full) {
            full
        } else {
            resolved(Ty::of(ty))
        }
    }

    /// For a type parameter, only its bound is known.
    fn bounded(&self, mut ty: Ty) -> Ty {
        if let Some(bound) = self.bounds.get(&ty.name) {
            let bound = self.symbols.resolve_type(bound.clone(), self.module);
            (ty.name, ty.also) = (bound.name, bound.also);
        }
        ty.args = ty.args.into_iter().map(|arg| self.bounded(arg)).collect();
        ty
    }

    /// The type of the program that a path names.
    fn type_named(&self, found: &[Found]) -> Option<Ty> {
        found
            .iter()
            .filter_map(|found| found.path.last())
            .map(|name| match self.owner {
                Some(owner) if name == "Self" => owner,
                _ => name,
            })
            .find(|name| self.symbols.types.contains(*name))
            .map(Ty::named)
    }

    // ---- linear values ----

    fn is_linear(&self, ty: Option<&Ty>) -> bool {
        ty.is_some_and(|ty| self.symbols.is_linear(ty))
    }

    /// Returns `ty`, or the inferred type if only that one is linear.
    fn or_linear(&self, ty: Option<Ty>, read: Option<&Ty>) -> Option<Ty> {
        match read {
            Some(read) if !self.is_linear(ty.as_ref()) && self.symbols.is_linear(read) => {
                Some(read.clone())
            }
            _ => ty,
        }
    }

    fn bind(&mut self, name: LocalName, ty: Option<Ty>, line: Line) {
        let holds = if self.is_linear(ty.as_ref()) {
            Holds::Linear
        } else {
            Holds::Nothing
        };
        self.state.vars.push(Var {
            id: self.next_var,
            name,
            ty,
            line,
            holds,
            destructured: BTreeSet::new(),
        });
        self.next_var += 1;
    }

    fn take(&mut self, place: Place) {
        if let Place::Var(idx) = place {
            self.state.vars[idx].holds = Holds::Nothing;
        }
    }

    /// A value that nothing moves.
    fn discard(&mut self, ty: Option<&Ty>, line: Line) {
        if self.state.reachable
            && self.is_linear(ty)
            && let Some(ty) = ty
        {
            self.report(
                RsfxCode::E0201,
                format!(
                    "linear value of type `{ty}` in function `{}` is discarded without being consumed",
                    self.func.name
                ),
                line,
            );
        }
    }

    /// The value at `place` was only borrowed.
    fn discard_temporary(&mut self, ty: Option<&Ty>, place: Place, line: Line) {
        if matches!(place, Place::Temp) {
            self.discard(ty, line);
        }
    }

    fn report_unconsumed(&mut self, var: &Var, how: &str) {
        if var.holds == Holds::Nothing || !self.reported_vars.insert(var.id) {
            return;
        }
        let ty = var.ty.as_ref().map(Ty::to_string).unwrap_or_default();
        let message = if var.name.text == REST {
            format!(
                "function `{}` may exit a `for` over linear values (`{ty}`) before it consumes all of them; the rest is dropped",
                self.func.name
            )
        } else {
            format!(
                "linear value `{}: {ty}` in function `{}` {how}",
                var.name.text, self.func.name
            )
        };
        self.report(RsfxCode::E0201, message, var.line);
    }

    /// Drops the variables from `base` on.
    fn leave_scope(&mut self, base: usize) {
        let dropped = self.state.vars.split_off(base.min(self.state.vars.len()));
        if self.state.reachable {
            for var in &dropped {
                self.report_unconsumed(
                    var,
                    if var.holds == Holds::Maybe {
                        "is not consumed on all branches"
                    } else {
                        "is dropped without being consumed"
                    },
                );
            }
        }
    }

    /// The function exits here with an error: the proofs it holds no longer have to be consumed.
    fn release_proofs(&mut self) {
        let from = self.floor.unwrap_or(0);
        for idx in from..self.state.vars.len() {
            let var = &self.state.vars[idx];
            let kind = var.ty.as_ref().and_then(|ty| self.symbols.linear_kind(ty));
            if kind == Some(true) {
                self.state.vars[idx].holds = Holds::Nothing;
            }
        }
    }

    /// `return` or `?`: what the function (or the closure) still holds is dropped.
    fn early_exit(&mut self, is_error: bool) {
        if !self.state.reachable {
            return;
        }
        // Destructurings on this path are still in effect where the closure ends.
        for (exited, var) in self.destructured_on_exit.iter_mut().zip(&self.state.vars) {
            exited.extend(var.destructured.iter().cloned());
        }
        // After `?` the function continues with what it holds.
        let vars = self.state.vars.clone();
        if is_error {
            self.release_proofs();
        }
        self.report_early_drops();
        self.state.vars = vars;
    }

    fn report_early_drops(&mut self) {
        let floor = self.floor.unwrap_or(0);
        for i in floor..self.state.vars.len() {
            let var = self.state.vars[i].clone();
            self.report_unconsumed(
                &var,
                "may be dropped on early return (`?`/`return`) before being consumed",
            );
        }
    }

    fn exit(&mut self, is_error: bool) {
        if self.state.reachable && self.floor.is_none() {
            self.exits.push(Exit {
                usage: self.state.usage.clone(),
                index: self.state.index.clone(),
                is_error,
                doubts: self.state.doubts.clone(),
            });
        }
    }

    // ---- effects ----

    fn require(&mut self, effect: &Effect, needs_mut: bool, kind: &str, callee: &str, line: Line) {
        let needs_param = self.lowered && matches!(kind, OPERATION | LOAN | GIVEN);
        if self.unrestricted && !needs_param {
            return;
        }
        let func = &self.func.name;
        if self.in_async && effect.has_name_of(&Effect::Blocking) {
            let shown = self.shown(effect);
            self.report(
                RsfxCode::E0204,
                format!(
                    "function `{func}` calls `{callee}`, which has the effect `{shown}`, in `async` code; offload blocking work via a dedicated handler"
                ),
                line,
            );
            return;
        }
        let (does, kind) = match kind {
            LOAN | PASS_ON => (kind, String::new()),
            GIVEN => ("calls", "function ".to_string()),
            STATIC => ("uses", "static ".to_string()),
            _ => ("calls", format!("{kind} ")),
        };
        // A port taken out of an available struct: a value, not a capability.
        let within = if needs_param {
            None
        } else {
            self.port_within(effect)
        };
        let instead = self
            .withheld
            .iter()
            .find(|(held, _)| self.covers(held, effect));
        match self.held(effect).and_then(|held| self.available.get(&held)) {
            None if within == Some(true) || (within.is_some() && !needs_mut) => {}
            None if let Some((held, given)) = instead => {
                let (held, given) = (self.shown(held), self.shown(given));
                self.report(
                    RsfxCode::E0111,
                    format!(
                        "function `{func}` uses `{callee}` in a closure that is passed only `{given}` of its `{held}`; let the function that takes the closure take a type parameter (`S: {given}`, `with {{ mut S }}`)"
                    ),
                    line,
                );
            }
            None if within.is_none() => {
                let (shown, missing_hint) = (self.shown(effect), self.missing_hint(effect));
                self.report_missing(
                    RsfxCode::E0101,
                    effect,
                    format!(
                        "function `{func}` {does} {kind}`{callee}` requiring effect `{shown}`, {missing_hint}"
                    ),
                    line,
                );
            }
            Some(spec) if !needs_mut || spec.is_mut || within == Some(true) => {}
            _ => {
                let shown = self.shown(effect);
                self.report_missing(
                    RsfxCode::E0104,
                    effect,
                    format!(
                        "function `{func}` {does} `{callee}` requiring mutable effect `mut {shown}`, but only immutable `{shown}` is available"
                    ),
                    line,
                );
            }
        }
    }

    /// The end of the [`E0101`](crate::domain::code::RsfxCode::E0101) message: how to provide the
    /// effect, or why the item with its name does not provide it.
    fn missing_hint(&self, effect: &Effect) -> String {
        let (name, what) = match self.symbols.shadowing(effect, &self.open) {
            None => {
                return format!(
                    "which is neither declared in `with {{ ... }}` nor provided by `using {effect} = ...`"
                );
            }
            Some(Shadowing::Declared(name)) => (name, "an `#[effect]` of the program"),
            Some(Shadowing::TypeParam(name)) => (name, "a type parameter of the function"),
        };
        format!("which is not declared in `with {{ ... }}`; `{name}` is {what}, not this effect")
    }

    /// Whether an available struct holds a port for `effect`, and if so, whether it may mutate it.
    fn port_within(&self, effect: &Effect) -> Option<bool> {
        let held = self.available.iter();
        let within = held
            .filter_map(|held| self.symbols.port_within(held, effect))
            .max();
        // A struct that holds ports provides, as a value, the effects of its ports.
        within.or_else(|| {
            let ports = self.symbols.held_in(effect);
            let has = |port: &EffectSpec| {
                let held = self
                    .held(&port.effect)
                    .and_then(|held| self.available.get(&held));
                held.is_some_and(|held| held.is_mut || !port.is_mut)
                    || self
                        .port_within(&port.effect)
                        .is_some_and(|is_mut| is_mut || !port.is_mut)
            };
            (!ports.is_empty() && ports.specs().all(has)).then_some(true)
        })
    }

    /// The available effect that provides `effect`: itself, or an effect of which it is a
    /// supertrait.
    fn held(&self, effect: &Effect) -> Option<Effect> {
        if self.available.get(effect).is_some() {
            return Some(effect.clone());
        }
        let mut specs = self.available.specs();
        specs
            .find(|spec| self.covers(&spec.effect, effect))
            .map(|spec| spec.effect.clone())
    }

    /// Whether having `held` provides `effect`: a type parameter provides its bounds.
    fn covers(&self, held: &Effect, effect: &Effect) -> bool {
        self.symbols.covers(held, effect)
            || self.open.get(held).is_some_and(|bounds| {
                bounds
                    .iter()
                    .any(|bound| self.symbols.covers(bound, effect))
            })
    }

    /// The effect that a name refers to: a type parameter of the function, or an effect of the
    /// program.
    fn effect_named(&self, name: &str) -> Option<&Effect> {
        let mut open = self.open.keys();
        open.find(|effect| effect.to_string() == name)
            .or_else(|| self.symbols.effects.get(name))
    }

    /// The callee's signature as instantiated at this call: each of its type parameters is replaced
    /// by the available effect that satisfies its bounds. The capabilities are in the order the
    /// function takes them.
    fn as_called(&self, sig: &FnSig) -> Result<(FnSig, Vec<CapabilityArg>), String> {
        let mut called = sig.clone();
        let mut given = Vec::new();
        if !sig.open.is_empty() {
            called.effects = EffectSet::empty();
            called.given = EffectSet::empty();
        }
        for spec in sig.effects.specs() {
            let bounds = sig.open.get(&spec.effect);
            let mut spec = spec.clone();
            if let Some(bounds) = bounds {
                spec.effect = self.effect_for(&spec.effect, bounds, &sig.name)?;
            }
            let is_given = bounds.is_some() || sig.given.contains(&spec.effect);
            if is_given && self.symbols.is_capability(&spec.effect, &self.open) {
                given.push(CapabilityArg {
                    effect: spec.effect.clone(),
                    is_mut: spec.is_mut,
                    is_open: bounds.is_some(),
                });
            }
            if !sig.open.is_empty() {
                if is_given {
                    called.given.insert_spec(spec.clone());
                }
                called.effects.insert_spec(spec);
            }
        }
        Ok((called, given))
    }

    fn effect_for(
        &self,
        param: &Effect,
        bounds: &[Effect],
        callee: &str,
    ) -> Result<Effect, String> {
        // If nothing bounds it (reported at its declaration), or no available effect satisfies the
        // bounds, the missing bound is reported.
        let Some(first) = bounds.first() else {
            return Ok(param.clone());
        };
        let holds = |held: &Effect| bounds.iter().all(|bound| self.covers(held, bound));
        if self.available.get(first).is_some() && holds(first) {
            return Ok(first.clone());
        }
        let all: Vec<&Effect> = self
            .available
            .iter()
            .filter(|held| self.symbols.is_capability(held, &self.open) && holds(held))
            .collect();
        match all.as_slice() {
            [] => Ok(first.clone()),
            [one] => Ok((*one).clone()),
            [one, other, ..] => {
                let [param, one, other] = [param, *one, *other].map(|effect| self.shown(effect));
                Err(format!(
                    "function `{}` calls `{callee}`, whose type parameter `{param}` is ambiguous here: both `{one}` and `{other}` satisfy its bounds",
                    self.func.name
                ))
            }
        }
    }

    /// Whether the function receives a port with `effect` as an argument.
    fn is_port_argument(&self, effect: &Effect) -> bool {
        let is_among = |effect: &Effect| {
            self.port_effects.iter().any(|port| {
                self.symbols.covers(port, effect)
                    || self.symbols.port_within(port, effect).is_some()
            })
        };
        let ports = self.symbols.held_in(effect);
        is_among(effect) || (!ports.is_empty() && ports.iter().all(is_among))
    }

    /// A port passed on as a value: the receiver may use it, so this function needs its effect.
    fn pass_port(&mut self, ty: Option<&Ty>, line: Line) {
        let ports = ty.map_or_else(Vec::new, |ty| self.symbols.ports(ty));
        for effect in ports {
            if !self.is_port_argument(&effect) {
                let port = self.symbols.capability_type(&effect);
                self.require(&effect, false, PASS_ON, &port, line);
            }
        }
    }

    /// `&Effect` or `&mut Effect`: a borrow of the capability itself, as a value.
    fn borrow_capability(&mut self, loan: &syn::ExprReference) -> Option<Ty> {
        let Expr::Path(path) = &*loan.expr else {
            return None;
        };
        let (name, effect) = self.capability_named(path)?;
        let is_mut = loan.mutability.is_some();
        let borrow = if is_mut { "&mut " } else { "&" };
        let line = self.line(loan.span());
        self.require(&effect, is_mut, LOAN, &format!("{borrow}{name}"), line);
        // The borrower may use it any number of times.
        self.use_effect(&effect, Count { min: 0, max: None });
        let at = loan.and_token.span().byte_range().start..path.span().byte_range().end;
        let text = format!("{borrow}*{}", self.capability(&effect));
        self.edit(Spot::tokens(at), text, &effect, None);
        Some(Ty::named(&name).referenced())
    }

    /// `*Struct`: a copy of the value that is the capability for an `#[effect] struct`.
    fn copied(&mut self, unary: &syn::ExprUnary) -> Option<Ty> {
        let Expr::Path(path) = &*unary.expr else {
            return None;
        };
        let (name, effect) = self.capability_named(path)?;
        if !self.symbols.is_port_struct(&effect) {
            return None;
        }
        self.require(
            &effect,
            false,
            LOAN,
            &format!("*{name}"),
            self.line(unary.span()),
        );
        self.use_effect(&effect, Count { min: 0, max: None });
        let text = format!("*{}", self.capability(&effect));
        self.edit(Spot::tokens(unary.span().byte_range()), text, &effect, None);
        Some(Ty::named(&name))
    }

    /// The effect that a path in value position names.
    fn capability_named(&self, path: &syn::ExprPath) -> Option<(String, Effect)> {
        let names = names_of_expr(path);
        let is_variable = |name: &Ident| self.root(name).is_some();
        if names.len() == 1
            && (path.path.get_ident().is_some_and(is_variable)
                || self.scopes.value(&names).local.is_some())
        {
            return None;
        }
        // An effect is a trait or a struct.
        self.expand(&names, Namespace::Type)
            .iter()
            .find_map(|found| {
                let name = found.path.last()?;
                let effect = self.effect_named(name)?;
                let is_type = self.symbols.types.contains(name);
                (!is_type || self.symbols.is_port_struct(effect))
                    .then(|| (name.clone(), effect.clone()))
            })
    }

    /// The name of the parameter that holds the capability for `effect`.
    fn capability(&self, effect: &Effect) -> String {
        let held = self.held(effect);
        held.as_ref().unwrap_or(effect).capability_param_name()
    }

    fn use_effect(&mut self, effect: &Effect, count: Count) {
        let held = self.held(effect);
        let effect = held.as_ref().unwrap_or(effect);
        let usage = used(&self.state.usage, effect).plus(count);
        self.state.usage.insert(effect.clone(), usage);
    }

    fn transition_state(
        &mut self,
        effect: &Effect,
        step: &StateTransition,
        callee: &str,
        line: Line,
    ) {
        let Some(current) = self.state.index.get(effect).cloned() else {
            return;
        };
        if !self.state.reachable {
            return;
        }
        if current != step.from {
            let shown = self.shown(effect);
            self.report_state_error(
                effect,
                format!(
                    "calls `{callee}` requiring `{shown}` state `{}`, but current state is `{current}`",
                    step.from
                ),
                line,
            );
            return;
        }
        self.state.index.insert(effect.clone(), step.to.clone());
    }

    /// Reports E0302, once per effect. The state of the indexed effect is unknown from here on.
    fn report_state_error(&mut self, effect: &Effect, message: String, line: Line) {
        self.state.index.remove(effect);
        if self.reported_state_errors.insert(effect.clone()) {
            self.report(
                RsfxCode::E0302,
                format!("function `{}` {message}", self.func.name),
                line,
            );
        }
    }

    /// A call to a function of the program: the effects it requires, and the capabilities it is
    /// passed. `line` is that of the name of the function.
    fn call_known(
        &mut self,
        sig: &FnSig,
        callee: &str,
        line: Line,
        paren: syn::token::Paren,
        has_args: ArgsEnd,
    ) {
        match self.as_called(sig) {
            Ok((sig, given)) => {
                self.require_all(&sig.effects, &sig, callee, line);
                self.pass_capabilities(&given, callee, line, paren, has_args);
            }
            Err(message) => self.report(RsfxCode::E0111, message, line),
        }
    }

    /// Requires each effect of a call, counts its use and applies its state transition.
    fn require_all(&mut self, effects: &EffectSet, sig: &FnSig, callee: &str, line: Line) {
        for spec in effects.specs() {
            let is_given = sig.given.contains(&spec.effect)
                && self.symbols.is_capability(&spec.effect, &self.open);
            // A method call on a port that is an argument: the signature declares the effect.
            if is_given || !(sig.handler && self.is_port_argument(&spec.effect)) {
                let kind = if is_given { GIVEN } else { "function" };
                self.require(&spec.effect, spec.is_mut, kind, callee, line);
            }
            self.use_effect(
                &spec.effect,
                match spec.grade {
                    EffectGrade::Exact(n) => Count {
                        min: n,
                        max: Some(n),
                    },
                    EffectGrade::Any => Count { min: 0, max: None },
                },
            );
            if let Some(step) = &spec.transition {
                self.transition_state(&spec.effect, step, callee, line);
            }
        }
    }

    fn pass_capabilities(
        &mut self,
        capabilities: &[CapabilityArg],
        callee: &str,
        line: Line,
        paren: syn::token::Paren,
        args: ArgsEnd,
    ) {
        // One that the function lacks is the one to report.
        let lacks = |one: &&CapabilityArg| self.held(&one.effect).is_none();
        let lacking = capabilities.iter().find(lacks);
        let Some(effect) = lacking.or(capabilities.first()).map(|one| &one.effect) else {
            return;
        };
        self.check_shared_providers(capabilities, line);
        let given: Vec<String> = capabilities
            .iter()
            .map(|given| {
                let name = self.capability(&given.effect);
                if given.is_mut {
                    format!("&mut *{name}")
                } else {
                    format!("&*{name}")
                }
            })
            .collect();
        let comma = if matches!(args, ArgsEnd::Value) {
            ", "
        } else {
            ""
        };
        let end = Spot::EndOf {
            open: paren.span.open().byte_range().start,
            close: paren.span.close().byte_range().start,
        };
        let text = format!("{comma}{}", given.join(", "));
        self.edit(end, text, effect, Some(callee));
    }

    /// Two capabilities of one call may come from one provider that covers both, unless one of
    /// them is `mut`.
    fn check_shared_providers(&mut self, capabilities: &[CapabilityArg], line: Line) {
        let mut from: BTreeMap<Effect, (Effect, bool)> = BTreeMap::new();
        for CapabilityArg { effect, is_mut, .. } in capabilities {
            let Some(held) = self.held(effect) else {
                continue;
            };
            let Some((other, other_mut)) = from.get(&held).cloned() else {
                from.insert(held, (effect.clone(), *is_mut));
                continue;
            };
            if *is_mut || other_mut {
                let (other, effect, held) =
                    (self.shown(&other), self.shown(effect), self.shown(&held));
                self.report(
                    RsfxCode::E0110,
                    format!(
                        "function `{}` makes a call that takes both `{other}` and `{effect}`, but here the same `{held}` provides both, and one of them is `mut`; let the callee take one effect that covers both",
                        self.func.name
                    ),
                    line,
                );
                return;
            }
        }
    }

    fn call_std(&mut self, effect: &Effect, callee: &str, line: Line) {
        self.require(effect, false, "function", callee, line);
        self.use_effect(
            effect,
            Count {
                min: 1,
                max: Some(1),
            },
        );
    }

    fn use_static(&mut self, name: &str, line: Line) {
        let effect = static_effect();
        self.require(&effect, false, STATIC, name, line);
        self.use_effect(
            &effect,
            Count {
                min: 1,
                max: Some(1),
            },
        );
    }

    /// A method that reads from or writes to a value: uses the effect of the std I/O type, if the
    /// value has one.
    fn use_io_method(
        &mut self,
        value: &Expr,
        ty: Option<&Ty>,
        method: &str,
        callee: &str,
        line: Line,
    ) {
        let ty = ty.filter(|ty| ty.is_known()).cloned();
        let ty = ty.or_else(|| self.reading.expr(value.span()).cloned());
        let ty = ty.filter(|ty| !self.symbols.types.contains(&ty.pointee().name));
        if let Some(effect) = ty.and_then(|ty| outside_effect(&ty, method)) {
            self.call_std(&effect, callee, line);
        }
    }

    /// Passing a tracked std I/O resource (e.g. `&mut File`, `&mut TcpStream`, `&mut Command`)
    /// into an unknown/external function requires the corresponding effect.
    fn check_external_io_args(
        &mut self,
        args: &Punctuated<Expr, syn::Token![,]>,
        given: &[Option<Ty>],
        callee: &str,
        line: Line,
    ) {
        for (arg, ty) in args.iter().zip(given) {
            let ty = ty
                .as_ref()
                .filter(|ty| ty.is_known())
                .cloned()
                .or_else(|| self.reading.expr(arg.span()).cloned());
            let ty = ty.filter(|ty| !self.symbols.types.contains(&ty.pointee().name));
            if let Some(effect) = ty.as_ref().and_then(outside) {
                self.call_std(&effect, callee, line);
            }
        }
    }

    fn ambiguous(&mut self, callee: &str, line: Line) {
        self.report(
            RsfxCode::E0105,
            format!(
                "function `{}` calls `{callee}`, which is ambiguous: functions of that name have different effects; name its module, or give the receiver a type",
                self.func.name
            ),
            line,
        );
    }

    // ---- joining control-flow paths ----

    /// Records the effects that a path which does not count uses in another way than `counted`, the
    /// uses that do.
    fn leave_uncounted(&mut self, path: &Usage, counted: &Usage) {
        let effects = path.keys().chain(counted.keys());
        let others = effects.filter(|effect| used(path, effect) != used(counted, effect));
        self.uncounted.extend(others.cloned());
    }

    fn join(&mut self, a: State, b: State, line: Line) -> State {
        if !a.reachable {
            return b;
        }
        if !b.reachable {
            return a;
        }
        // The other one may have left before it gets here.
        if b.is_surer_than(&a.doubts) {
            self.leave_uncounted(&a.usage, &b.usage);
            return b;
        }
        if a.is_surer_than(&b.doubts) {
            self.leave_uncounted(&b.usage, &a.usage);
            return a;
        }
        let mut joined = a;
        joined.doubts.extend(&b.doubts);
        for (var, other) in joined.vars.iter_mut().zip(&b.vars) {
            let held_nothing = var.holds == Holds::Nothing;
            if var.holds != other.holds {
                var.holds = Holds::Maybe;
            }
            if held_nothing && other.holds != Holds::Nothing {
                (var.id, var.line, var.ty) = (other.id, other.line, other.ty.clone());
            }
            if var.ty.is_none() {
                var.ty = other.ty.clone();
            }
            // Destructured on one path, so it must not be used after the join.
            var.destructured.extend(other.destructured.iter().cloned());
        }
        let effects: BTreeSet<Effect> =
            joined.usage.keys().chain(b.usage.keys()).cloned().collect();
        for effect in effects {
            let count = used(&joined.usage, &effect).or(used(&b.usage, &effect));
            joined.usage.insert(effect, count);
        }
        let states = std::mem::take(&mut joined.index);
        for (effect, state) in states {
            match b.index.get(&effect) {
                Some(other) if *other == state => {
                    joined.index.insert(effect, state);
                }
                Some(other) => {
                    let shown = self.shown(&effect);
                    let message = format!(
                        "has divergent `{shown}` states across branches (`{state}` vs `{other}`)"
                    );
                    self.report_state_error(&effect, message, line);
                }
                None => {}
            }
        }
        joined
    }

    fn join_all(&mut self, states: Vec<State>, line: Line) {
        let mut states = states.into_iter();
        match states.next() {
            Some(first) => {
                let joined = states.fold(first, |joined, state| self.join(joined, state, line));
                self.state = joined;
            }
            None => self.state.reachable = false,
        }
    }

    // ---- statements ----

    /// `tail`: the block's value is the function's return value.
    fn block(&mut self, block: &syn::Block, tail: bool) -> Option<Ty> {
        self.scopes.enter_block(block, self.state.vars.len());
        let value = self.statements(block, tail);
        self.scopes.leave();
        value
    }

    /// The walk now enters the block where the names of the innermost scope apply.
    fn enter_body(&mut self) {
        if let Some(Frame::Scope { in_body, .. }) = self.frames.last_mut() {
            *in_body = true;
        }
    }

    fn statements(&mut self, block: &syn::Block, tail: bool) -> Option<Ty> {
        let base = self.state.vars.len();
        // The braces around the value of a `const` or a `static` are not in the text.
        self.frames.push(match std::mem::take(&mut self.is_value) {
            true => Frame::Bare,
            false => Frame::Block {
                base,
                statement: None,
            },
        });
        let code = self.code;
        let brace = block.brace_token.span.open().byte_range().start;
        let mut value = None;
        let mut yielded = false;
        for (idx, stmt) in block.stmts.iter().enumerate() {
            let start = stmt.span().byte_range().start;
            let written = code.map.written_statement(brace, start);
            if let Some(Frame::Block { statement, .. }) = self.frames.last_mut() {
                *statement = written.map(|written| written.at);
            }
            if let Some(written) = written {
                let cfg = match written.cfg_of_call {
                    Some(cfg) => cfg.to_string(),
                    None => cfg::text_of(&cfg::attrs_of(stmt)),
                };
                if !cfg.is_empty() {
                    self.cfgs.insert(written.at, cfg);
                }
                if written.cfg_of_call.is_none()
                    && let Some(value) = first_scrutinee(stmt)
                {
                    self.statements_of
                        .insert(value.span().byte_range().start, written.at);
                }
            }
            let is_last = idx + 1 == block.stmts.len();
            match stmt {
                Stmt::Local(local) => self.local(local),
                Stmt::Expr(expr, None) if is_last => {
                    value = self.value(expr, tail);
                    yielded = true;
                }
                Stmt::Expr(expr, _) => {
                    let ty = self.value(expr, false);
                    self.discard(ty.as_ref(), self.line(expr.span()));
                }
                Stmt::Macro(stmt) => {
                    let ty = self.macro_call(&stmt.mac, Some(CallPosition::Statement));
                    self.discard(ty.as_ref(), self.line(stmt.mac.span()));
                }
                Stmt::Item(item) => self.inner_item(item),
            }
        }
        self.frames.pop();
        if tail && !yielded {
            self.exit(false);
        }
        self.leave_scope(base);
        value
    }

    /// An item in a body: its code is checked with the function's, and may use no effect unless it
    /// is in a handler. The same applies to the code of a macro call in the place of an item or of a
    /// member.
    fn inner_item(&mut self, item: &syn::Item) {
        let mut blocks = Vec::new();
        let mut values = Vec::new();
        let mut calls = Vec::new();
        let mut handler = false;
        match item {
            syn::Item::Fn(item) => blocks.push((&item.sig, &*item.block, None)),
            syn::Item::Const(item) => values.push(&*item.expr),
            syn::Item::Static(item) => values.push(&*item.expr),
            syn::Item::Macro(item) => match &item.ident {
                // The rules of a `macro_rules!` are read where it is called.
                Some(name) => {
                    let around = (self.names_in_scope(), self.loops.len());
                    self.macros.insert(name.span().byte_range().start, around);
                }
                None => calls.push((&item.mac, CallPosition::Module)),
            },
            syn::Item::ForeignMod(block) => {
                for item in &block.items {
                    if let syn::ForeignItem::Macro(item) = item {
                        calls.push((&item.mac, CallPosition::Extern));
                    }
                }
            }
            syn::Item::Impl(item) => {
                handler = item.trait_.as_ref().is_some_and(|(_, path, _)| {
                    let traits = self.expand(&names_of(path), Namespace::Type);
                    traits.iter().any(|found| {
                        let name = found.path.last();
                        name.is_some_and(|name| self.symbols.effects.contains_key(name))
                    })
                });
                let owner = Some(&*item.self_ty);
                for item in &item.items {
                    match item {
                        syn::ImplItem::Fn(item) => blocks.push((&item.sig, &item.block, owner)),
                        syn::ImplItem::Const(item) => values.push(&item.expr),
                        syn::ImplItem::Macro(item) => calls.push((&item.mac, CallPosition::Impl)),
                        _ => {}
                    }
                }
            }
            syn::Item::Trait(item) => {
                for item in &item.items {
                    match item {
                        syn::TraitItem::Fn(item) => {
                            let default = item.default.iter();
                            blocks.extend(default.map(|block| (&item.sig, block, None)));
                        }
                        syn::TraitItem::Macro(item) => calls.push((&item.mac, CallPosition::Trait)),
                        _ => {}
                    }
                }
            }
            syn::Item::Mod(item) => {
                if let Some((_, items)) = &item.content {
                    self.scopes.enter_module(items, self.state.vars.len());
                    for item in items {
                        self.inner_item(item);
                    }
                    self.scopes.leave();
                }
            }
            _ => {}
        }
        let was_unrestricted = self.unrestricted;
        self.unrestricted |= handler;
        let was_lowered = self.lowered;
        self.lowered &= !handler;
        // No macro that is defined around the item names a variable in it.
        let macros = std::mem::take(&mut self.macros);
        self.walk_detached(|walk| {
            for (sig, block, owner) in blocks {
                let inner = InnerFn {
                    base: walk.state.vars.len(),
                    frame: walk.frames.len(),
                    depth: walk.scopes.depth(),
                    params: walk.params_in(sig, owner),
                };
                walk.inner_fns.push(inner);
                walk.frames.push(Frame::Again);
                walk.block(block, false);
                walk.frames.pop();
                walk.inner_fns.pop();
            }
            for value in values {
                walk.frames.push(Frame::Bare);
                walk.value(value, false);
                walk.frames.pop();
            }
            for (call, position) in calls {
                // No variable is in scope there.
                let inner = InnerFn {
                    base: walk.state.vars.len(),
                    frame: walk.frames.len(),
                    depth: walk.scopes.depth(),
                    params: Vec::new(),
                };
                walk.inner_fns.push(inner);
                walk.frames.push(Frame::Bare);
                walk.macro_call(call, Some(position));
                walk.frames.pop();
                walk.inner_fns.pop();
            }
        });
        self.macros.extend(macros);
        self.unrestricted = was_unrestricted;
        self.lowered = was_lowered;
    }

    /// The names that the parameters of a function in the body bind, with their types where these
    /// are known. `owner` is the type its `impl` is for.
    fn params_in(
        &self,
        sig: &syn::Signature,
        owner: Option<&syn::Type>,
    ) -> Vec<(LocalName, Option<Ty>)> {
        let owner = owner.map(|ty| self.ty(ty).name);
        let written = |ty: &syn::Type| {
            let ty = match &owner {
                Some(owner) => self.ty(ty).replace_self(owner),
                None => self.ty(ty),
            };
            Some(ty).filter(Ty::is_known)
        };
        let mut all = Vec::new();
        for input in &sig.inputs {
            match input {
                syn::FnArg::Receiver(this) => {
                    let name = self.name_in(this.self_token.span, "self".to_string());
                    all.push((name, written(&this.ty)));
                }
                syn::FnArg::Typed(param) => match &*param.pat {
                    Pat::Ident(name) => all.push((self.name(&name.ident), written(&param.ty))),
                    pat => {
                        let mut bound = Vec::new();
                        self.bindings(pat, None, &mut bound);
                        let names = bound.iter().map(|one| self.name(&one.name.ident));
                        all.extend(names.map(|name| (name, None)));
                    }
                },
            }
        }
        all
    }

    fn local(&mut self, local: &syn::Local) {
        let start = local.let_token.span().byte_range().start;
        let line = self.line(local.let_token.span());
        let Some(init) = &local.init else {
            self.bind_pat(&local.pat, None, Place::Inside);
            return;
        };
        if let Some(using) = self.body.usings.get(&start).cloned() {
            self.value(&init.expr, false);
            let borrow = if using.is_mut { "&mut " } else { "&" };
            let effect = self.symbols.used_as(&using.name);
            let header = Spot::UpTo {
                start,
                next: init.expr.span().byte_range().start,
            };
            let text = format!("let {} = {borrow}(", effect.capability_param_name());
            self.edit(header, text, &effect, None);
            let semi = Spot::Before(local.semi_token.span().byte_range().start);
            self.edit(semi, ")".to_string(), &effect, None);
            return;
        }
        let base = self.state.vars.len();
        self.record_use(&init.expr, &Use::By(&local.pat));
        let (ty, place) = self.scrutinee(&init.expr);
        if let Some((_, otherwise)) = &init.diverge {
            let bound = self.state.clone();
            self.not_matched(&local.pat, ty.as_ref(), place, line);
            self.check_exhausted(&local.pat, &init.expr);
            self.value(otherwise, false);
            self.state = bound;
        }
        let keyword = local.let_token.span();
        let moved = (init.diverge.is_none() || self.cannot_fail(&local.pat))
            && self.move_out(keyword, &[&local.pat], &init.expr, ty.as_ref());
        let mut kept = Vec::new();
        if !moved {
            let semi = local.semi_token.span().byte_range();
            let end = self.code.map.written_range(&semi).map(|semi| semi.end);
            let end = end.filter(|_| self.can_write_moves(keyword, &[&local.pat], &init.expr));
            let can_write = end.is_some();
            let destructured =
                self.classify_destructures(&local.pat, &init.expr, ty.as_ref(), None, can_write);
            let (parts, left) = partition(destructured);
            if let Some(end) = end {
                self.destructure_in_let(&parts, local, end);
            }
            kept = left;
        }
        self.bind_pat_at(&local.pat, ty.as_ref(), place, line);
        self.keep(kept, place);
        if makes_empty(&init.expr) {
            for idx in base..self.state.vars.len() {
                if self.state.vars[idx].ty.as_ref().is_some_and(may_be_empty) {
                    self.take(Place::Var(idx));
                }
            }
        }
    }

    // ---- patterns ----

    fn bind_pat(&mut self, pat: &Pat, ty: Option<&Ty>, place: Place) {
        let line = self.line(pat.span());
        self.bind_pat_at(pat, ty, place, line);
    }

    fn is_unit_struct(&self, name: &syn::PatIdent) -> bool {
        let names = [name.ident.to_string()];
        is_plain(name)
            && self
                .symbols
                .is_unit_struct(&self.expand(&names, Namespace::Value))
    }

    /// Binds the names of a pattern that matched the value of type `ty` at `place`. A pattern that
    /// destructures a linear value consumes it; `_` moves nothing.
    fn bind_pat_at(&mut self, pat: &Pat, ty: Option<&Ty>, place: Place, line: Line) {
        let read = self.reading.pat(pat.span()).filter(|_| !self.behind_ref);
        let read = read.filter(|_| ty.is_none_or(|ty| !ty.by_ref));
        let ty = self.or_linear(ty.cloned(), read);
        let ty = ty.as_ref();
        match pat {
            Pat::Ident(ident) if ident.ident == "None" => self.take(place),
            Pat::Ident(ident)
                if ty.is_some_and(|ty| {
                    self.symbols.has_variant(&ty.name, &ident.ident.to_string())
                }) =>
            {
                self.take(place);
            }
            Pat::Ident(ident) if self.is_unit_struct(ident) => self.take(place),
            Pat::Ident(ident) => {
                if let Some((_, inner)) = &ident.subpat {
                    self.bind_pat_at(inner, None, Place::Inside, line);
                }
                let ty = ty.cloned();
                // The parameters are not in the text.
                let name = match line {
                    Line::Head => LocalName::plain(&ident.ident.to_string()),
                    Line::Of(_) => self.name(&ident.ident),
                };
                if ident.by_ref.is_some() {
                    self.discard_temporary(ty.as_ref(), place, line);
                    self.bind(name, ty.map(Ty::referenced), line);
                } else {
                    self.take(place);
                    self.bind(name, ty, line);
                }
            }
            Pat::Type(typed) => {
                let annotated = self.ty(&typed.ty);
                let ty = if annotated.is_known() {
                    Some(&annotated)
                } else {
                    ty
                };
                self.bind_pat_at(&typed.pat, ty, place, line);
            }
            Pat::Paren(inner) => self.bind_pat_at(&inner.pat, ty, place, line),
            Pat::Reference(inner) => {
                let was = std::mem::replace(&mut self.behind_ref, true);
                self.bind_pat_at(&inner.pat, None, Place::Inside, line);
                self.behind_ref = was;
            }
            Pat::Wild(_) => self.discard_temporary(ty, place, line),
            Pat::TupleStruct(parts) => {
                let name = parts.path.segments.last().map(|s| s.ident.to_string());
                if matches!(name.as_deref(), Some("Ok" | "Some"))
                    && let Some(payload) = ty.and_then(Ty::payload)
                    && let Some(inner) = parts.elems.first()
                {
                    self.bind_pat_at(inner, Some(&payload), place, line);
                    return;
                }
                self.take(place);
                let owner = self.owner_of(&parts.path, ty);
                let fields = self.symbols.fields_of(&owner);
                let count = parts.elems.len();
                let rest = parts
                    .elems
                    .iter()
                    .position(|part| matches!(part, Pat::Rest(_)));
                let mut named = BTreeSet::new();
                for (idx, part) in parts.elems.iter().enumerate() {
                    // The positions after `..` are counted from the end.
                    let at = match rest {
                        Some(rest) if idx == rest => continue,
                        Some(rest) if idx > rest => (fields.len() + idx).saturating_sub(count),
                        _ => idx,
                    };
                    named.insert(at.to_string());
                    self.bind_field(part, &owner, &at.to_string(), ty, line);
                }
                self.drop_unnamed_fields(&owner, &named, ty, line);
            }
            Pat::Struct(parts) => {
                self.take(place);
                let owner = self.owner_of(&parts.path, ty);
                let mut named = BTreeSet::new();
                for part in &parts.fields {
                    let member = member_name(&part.member);
                    self.bind_field(&part.pat, &owner, &member, ty, line);
                    named.insert(member);
                }
                self.drop_unnamed_fields(&owner, &named, ty, line);
            }
            Pat::Tuple(tuple) => {
                let whole = ty.filter(|ty| ty.is_tuple() && ty.args.len() == tuple.elems.len());
                if whole.is_some() {
                    self.take(place);
                }
                for (idx, part) in tuple.elems.iter().enumerate() {
                    let part_ty = whole.map(|ty| {
                        let mut part = ty.args[idx].clone();
                        part.by_ref |= ty.by_ref;
                        part
                    });
                    self.bind_pat_at(part, part_ty.as_ref(), Place::Temp, line);
                }
            }
            Pat::Or(cases) => {
                let base = self.state.vars.len();
                for (idx, case) in cases.cases.iter().enumerate() {
                    let bound = self.state.vars.len();
                    self.bind_pat_at(case, ty, place, line);
                    if idx > 0 && bound > base {
                        self.state.vars.truncate(bound);
                    }
                }
            }
            Pat::Slice(slice) if self.is_linear(ty) => {
                self.take(place);
                let part_ty = ty.and_then(|ty| ty.args.first());
                for part in &slice.elems {
                    match part {
                        Pat::Rest(_) => self.discard(ty, line),
                        // `rest @ ..`
                        Pat::Ident(name) if name.subpat.is_some() => {
                            self.bind(self.name(&name.ident), ty.cloned(), line);
                        }
                        _ => self.bind_pat_at(part, part_ty, Place::Temp, line),
                    }
                }
            }
            Pat::Slice(slice) => {
                for part in &slice.elems {
                    self.bind_pat_at(part, None, Place::Inside, line);
                }
            }
            Pat::Path(_) => self.take(place),
            _ => {}
        }
    }

    fn bind_field(&mut self, pat: &Pat, owner: &str, field: &str, whole: Option<&Ty>, line: Line) {
        let ty = self.symbols.field(owner, field, whole);
        self.bind_pat_at(
            pat,
            ty.as_ref().filter(|ty| ty.is_known()),
            Place::Temp,
            line,
        );
    }

    /// The fields that a pattern leaves to `..`: a linear value among them is dropped.
    fn drop_unnamed_fields(
        &mut self,
        owner: &str,
        named: &BTreeSet<String>,
        whole: Option<&Ty>,
        line: Line,
    ) {
        // A struct's own fields are not linear values: a `#[linear]` struct is destructured as a
        // whole.
        for field in self.symbols.fields_of(owner) {
            if !named.contains(field) {
                let ty = self.symbols.field(owner, field, whole);
                self.discard(ty.as_ref(), line);
            }
        }
    }

    /// The struct that a path names, or the variant (`Enum::Variant`), where a value of `whole` is
    /// destructured or constructed.
    fn owner_of(&self, path: &syn::Path, whole: Option<&Ty>) -> String {
        let names = names_of(path);
        let last = names.last().cloned().unwrap_or_default();
        if let Some(whole) = whole.filter(|whole| self.symbols.has_variant(&whole.name, &last)) {
            return format!("{}::{last}", whole.name);
        }
        if let Some(variant) = self.variant_named(&self.expand(&names, Namespace::Value)) {
            return variant;
        }
        match self.owner {
            Some(owner) if last == "Self" => owner.to_string(),
            _ => last,
        }
    }

    /// The variant a path names (`Enum::Variant`).
    fn variant_named(&self, found: &[Found]) -> Option<String> {
        let variant = self.symbols.variant_among(found, self.owner);
        variant.map(|variant| variant.to_string())
    }

    /// Whether `pat` is irrefutable for its type, including a pattern that destructures a struct,
    /// which [`is_irrefutable`] does not recognize.
    fn cannot_fail(&self, pat: &Pat) -> bool {
        let is_struct = |path: &syn::Path| self.struct_named(path, None).is_some();
        match pat {
            Pat::Ident(name) if self.is_unit_struct(name) => true,
            Pat::Path(path) => is_struct(&path.path),
            Pat::TupleStruct(parts) => {
                is_struct(&parts.path) && parts.elems.iter().all(|part| self.cannot_fail(part))
            }
            Pat::Struct(parts) => {
                let mut fields = parts.fields.iter();
                is_struct(&parts.path) && fields.all(|part| self.cannot_fail(&part.pat))
            }
            Pat::Paren(inner) => self.cannot_fail(&inner.pat),
            Pat::Type(inner) => self.cannot_fail(&inner.pat),
            Pat::Reference(inner) => self.cannot_fail(&inner.pat),
            Pat::Tuple(tuple) => tuple.elems.iter().all(|part| self.cannot_fail(part)),
            Pat::Or(cases) => cases.cases.iter().any(|case| self.cannot_fail(case)),
            _ => is_irrefutable(pat),
        }
    }

    /// Whether `pat` matches every value of this variant.
    fn covers_variant(&self, pat: &Pat, variant: &str) -> bool {
        let is_named = |path: &syn::Path| {
            path.segments
                .last()
                .is_some_and(|last| last.ident == variant)
        };
        match pat {
            Pat::TupleStruct(parts) => {
                is_named(&parts.path) && parts.elems.iter().all(|part| self.cannot_fail(part))
            }
            Pat::Struct(parts) => {
                is_named(&parts.path) && parts.fields.iter().all(|part| self.cannot_fail(&part.pat))
            }
            Pat::Paren(inner) => self.covers_variant(&inner.pat, variant),
            Pat::Or(cases) => cases
                .cases
                .iter()
                .any(|case| self.covers_variant(case, variant)),
            _ => false,
        }
    }

    /// Whether the values that do not match `pat` have no payload: after `Ok(x)` only `Err`
    /// values remain.
    fn matches_every_payload(&self, pat: &Pat) -> bool {
        match pat {
            Pat::TupleStruct(parts) => {
                parts
                    .path
                    .segments
                    .last()
                    .is_some_and(|last| last.ident == "Ok" || last.ident == "Some")
                    && parts.elems.iter().all(|part| self.cannot_fail(part))
            }
            Pat::Paren(inner) => self.matches_every_payload(&inner.pat),
            _ => self.cannot_fail(pat),
        }
    }

    /// Whether a value of `ty` that matched none of these patterns holds nothing linear.
    fn rest_holds_nothing_linear(&self, ty: Option<&Ty>, taken: &[&Pat]) -> bool {
        let Some(variants) = ty.and_then(|ty| self.symbols.variants_with_linearity(ty)) else {
            return false;
        };
        let mut linear = variants.iter().filter(|(_, is_linear)| *is_linear);
        linear.all(|(variant, _)| taken.iter().any(|pat| self.covers_variant(pat, variant)))
    }

    /// The path where `pat` did not match: a value that is an `Err` or a `None` there holds
    /// nothing linear any more.
    fn not_matched(&mut self, pat: &Pat, ty: Option<&Ty>, place: Place, line: Line) {
        if self.matches_every_payload(pat) || self.rest_holds_nothing_linear(ty, &[pat]) {
            self.take(place);
        } else {
            self.discard_temporary(ty, place, line);
        }
    }

    // ---- conditions ----

    /// The states where a condition is true and where it is false. `then` is the code of an `if`
    /// that runs where it is true.
    fn condition(&mut self, expr: &Expr, then: Option<Then<'_>>) -> (State, State) {
        let line = self.line(expr.span());
        match expr {
            Expr::Paren(inner) => self.condition(&inner.expr, then),
            Expr::Unary(syn::ExprUnary {
                op: syn::UnOp::Not(_),
                expr,
                ..
            }) => {
                let (held, not) = self.condition(expr, None);
                (not, held)
            }
            Expr::Lit(syn::ExprLit {
                lit: syn::Lit::Bool(lit),
                ..
            }) => {
                let mut never = self.state.clone();
                never.reachable = false;
                if lit.value {
                    (self.state.clone(), never)
                } else {
                    (never, self.state.clone())
                }
            }
            Expr::Let(guard) => {
                self.record_use(&guard.expr, &Use::By(&guard.pat));
                let (ty, place) = self.scrutinee(&guard.expr);
                let before = self.state.clone();
                let keyword = guard.let_token.span();
                let moved = self.cannot_fail(&guard.pat)
                    && self.move_out(keyword, &[&guard.pat], &guard.expr, ty.as_ref());
                // An inner pattern in the guard of an arm or the condition of a `while` moves
                // nothing: the destructured locations are recorded, as when there is no `then` to
                // write into.
                let mut kept = Vec::new();
                if !moved {
                    let map = &self.code.map;
                    let then = then.and_then(|then| {
                        let at = match then.more {
                            true => map.written_range(&guard.expr.span().byte_range())?.end,
                            false => self.written_start_of(then.body)?,
                        };
                        Some((at, then.more))
                    });
                    let then =
                        then.filter(|_| self.can_write_moves(keyword, &[&guard.pat], &guard.expr));
                    let destructured = self.classify_destructures(
                        &guard.pat,
                        &guard.expr,
                        ty.as_ref(),
                        None,
                        then.is_some(),
                    );
                    let (parts, left) = partition(destructured);
                    if let Some((at, has_more)) = then {
                        self.destructure_in_condition(&parts, at, has_more);
                    }
                    kept = left;
                }
                self.not_matched(&guard.pat, ty.as_ref(), place, line);
                self.check_exhausted(&guard.pat, &guard.expr);
                let not = std::mem::replace(&mut self.state, before);
                self.bind_pat(&guard.pat, ty.as_ref(), place);
                self.keep(kept, place);
                (self.state.clone(), not)
            }
            Expr::Binary(both) if matches!(both.op, syn::BinOp::And(_) | syn::BinOp::Or(_)) => {
                let is_and = matches!(both.op, syn::BinOp::And(_));
                let base = self.state.vars.len();
                // A `let` cannot occur under `||`.
                let then = then.filter(|_| is_and);
                let first = then.map(|then| Then { more: true, ..then });
                let (held, not) = self.condition(&both.left, first);
                let (goes_on, settled) = if is_and { (held, not) } else { (not, held) };
                self.state = goes_on;
                let (held, not) = self.condition(&both.right, then);
                let (other, same) = if is_and { (held, not) } else { (not, held) };
                self.state = same;
                self.leave_scope(base);
                let same = self.state.clone();
                let same = self.join(settled, same, line);
                if is_and { (other, same) } else { (same, other) }
            }
            _ => {
                self.place(expr);
                let (mut held, mut not) = (self.state.clone(), self.state.clone());
                if let Some((idx, is_empty)) = self.emptiness_test(expr) {
                    let empty = if is_empty { &mut held } else { &mut not };
                    empty.vars[idx].holds = Holds::Nothing;
                }
                (held, not)
            }
        }
    }

    /// The container that a condition tests, and whether it is empty where the condition is true.
    fn emptiness_test(&self, expr: &Expr) -> Option<(usize, bool)> {
        match expr {
            Expr::Paren(inner) => self.emptiness_test(&inner.expr),
            Expr::MethodCall(call) if call.method == "is_empty" => {
                self.container_var(&call.receiver).map(|idx| (idx, true))
            }
            Expr::Binary(both) => {
                let is_empty = match both.op {
                    syn::BinOp::Eq(_) => true,
                    syn::BinOp::Ne(_) | syn::BinOp::Gt(_) => false,
                    _ => return None,
                };
                let (Expr::MethodCall(call), Expr::Lit(right)) = (&*both.left, &*both.right) else {
                    return None;
                };
                let is_zero =
                    matches!(&right.lit, syn::Lit::Int(int) if int.base10_digits() == "0");
                let idx = self.container_var(&call.receiver)?;
                (is_zero && call.method == "len").then_some((idx, is_empty))
            }
            _ => None,
        }
    }

    /// The variable an expression names, if it is a container of linear values.
    fn container_var(&self, expr: &Expr) -> Option<usize> {
        let Expr::Path(path) = expr else { return None };
        let idx = self.var_at(path.path.get_ident()?)?;
        let ty = self.state.vars[idx].ty.as_ref()?;
        (is_container(&ty.name) && self.symbols.is_linear(ty)).then_some(idx)
    }

    /// If `pat` matches every `Some` and it did not match, the container that `expr` (`v.pop()`)
    /// takes from is empty.
    fn check_exhausted(&mut self, pat: &Pat, expr: &Expr) {
        if self.matches_every_payload(pat) {
            self.mark_empty(expr);
        }
    }

    /// `expr` (`v.pop()`) yielded `None`.
    fn mark_empty(&mut self, expr: &Expr) {
        let Expr::MethodCall(call) = expr else { return };
        let Some(idx) = self.container_var(&call.receiver) else {
            return;
        };
        let name = call.method.to_string();
        let ty = self.state.vars[idx].ty.as_ref();
        let signals_empty = match ty.is_some_and(|ty| is_iterator(&ty.name)) {
            true => matches!(name.as_str(), "next" | "next_back" | "peek"),
            false => matches!(
                name.as_str(),
                "pop"
                    | "pop_front"
                    | "pop_back"
                    | "pop_first"
                    | "pop_last"
                    | "first"
                    | "last"
                    | "front"
                    | "back"
                    | "peek"
            ),
        };
        if signals_empty {
            self.take(Place::Var(idx));
        }
    }

    // ---- expressions ----

    /// The value of an expression, moved to the consumer of the expression.
    fn value(&mut self, expr: &Expr, tail: bool) -> Option<Ty> {
        let ty = self.value_of(expr, tail);
        match expr {
            Expr::If(_) | Expr::Match(_) => self.or_linear(ty, self.reading.expr(expr.span())),
            _ => ty,
        }
    }

    fn value_of(&mut self, expr: &Expr, tail: bool) -> Option<Ty> {
        let ty = match expr {
            // One branch may return a value constructed here and another a value that was not.
            Expr::If(branch) => return self.branch(branch, tail).map(Ty::any),
            Expr::Match(choice) => return self.choice(choice, tail).map(Ty::any),
            Expr::Block(inner) if inner.label.is_none() => return self.block(&inner.block, tail),
            Expr::Unsafe(inner) => return self.block(&inner.block, tail),
            Expr::Paren(inner) => return self.value(&inner.expr, tail),
            _ => {
                let (ty, place) = self.place(expr);
                self.take(place);
                ty
            }
        };
        if tail {
            if is_error(expr) {
                self.release_proofs();
            }
            self.exit(is_error(expr));
        }
        ty
    }

    fn branch(&mut self, branch: &syn::ExprIf, tail: bool) -> Option<Ty> {
        let base = self.state.vars.len();
        let exits = self.exits.len();
        let line = self.line(branch.if_token.span);
        self.frames.push(Frame::Scope {
            base,
            in_body: false,
        });
        let then = Then {
            body: &branch.then_branch,
            more: false,
        };
        let (held, not) = self.condition(&branch.cond, Some(then));
        self.state = held;
        self.enter_body();
        let mut ty = self.block(&branch.then_branch, tail);
        self.frames.pop();
        self.leave_scope(base);
        let after_then = std::mem::replace(&mut self.state, not);
        match &branch.else_branch {
            Some((_, otherwise)) => ty = self.value(otherwise, tail).or(ty),
            None if tail => self.exit(false),
            None => {}
        }
        let after_else = self.state.clone();
        self.join_exits(vec![after_then, after_else], tail, exits, line);
        ty
    }

    fn choice(&mut self, choice: &syn::ExprMatch, tail: bool) -> Option<Ty> {
        let base = self.state.vars.len();
        let exits = self.exits.len();
        // An arm may bind the name of the variable, so determine the variable before the arms.
        let held_in = self.place_path(&choice.expr);
        let (scrutinee, place) = self.scrutinee(&choice.expr);
        // If an arm moves nothing (`_`), the value is still there.
        let arms: Vec<&Pat> = choice.arms.iter().map(|arm| &arm.pat).collect();
        let takes = |pat: &&Pat| self.destructures(pat) || binds_by_value(pat);
        let keyword = choice.match_token.span();
        let moved = arms.iter().all(takes)
            && self.move_out(keyword, &arms, &choice.expr, scrutinee.as_ref());
        let mut before = self.state.clone();
        let mut after = Vec::new();
        let mut ty = None;
        let mut taken = Vec::new();
        for arm in &choice.arms {
            let at = arm.pat.span();
            let line = self.line(at);
            self.state = before.clone();
            // The guard of an earlier arm may have consumed what this pattern accesses.
            if let Some((var, steps)) = &held_in {
                self.record_use_of_var(*var, steps, &Use::By(&arm.pat), at, at.byte_range().start);
            }
            let mut kept = Vec::new();
            if !moved {
                let guard = arm.guard.as_ref().map(|(_, guard)| &**guard);
                let body = self
                    .matched_in_arm(&arm.body)
                    .filter(|_| self.can_write_moves(keyword, &[&arm.pat], &choice.expr));
                let destructured = self.classify_destructures(
                    &arm.pat,
                    &choice.expr,
                    scrutinee.as_ref(),
                    guard,
                    body.is_some(),
                );
                let (parts, left) = partition(destructured);
                if let Some(body) = &body {
                    self.destructure_in_arm(&parts, body);
                }
                kept = left;
            }
            self.frames.push(Frame::Scope {
                base,
                in_body: false,
            });
            // What earlier arms matched cannot reach this arm.
            if is_irrefutable(&arm.pat)
                && self.rest_holds_nothing_linear(scrutinee.as_ref(), &taken)
            {
                self.take(place);
                let rest = scrutinee.clone().map(Ty::referenced);
                self.bind_pat(&arm.pat, rest.as_ref(), Place::Inside);
            } else {
                self.bind_pat(&arm.pat, scrutinee.as_ref(), place);
            }
            let is_none = matches!(&arm.pat, Pat::Ident(name) if name.ident == "None")
                || matches!(&arm.pat, Pat::Path(name) if name.path.is_ident("None"));
            let some_taken = taken
                .iter()
                .any(|pat| !is_irrefutable(pat) && self.matches_every_payload(pat));
            if is_none || (is_irrefutable(&arm.pat) && some_taken) {
                self.mark_empty(&choice.expr);
            }
            if arm.guard.is_none() {
                taken.push(&arm.pat);
            }
            if let Some((_, guard)) = &arm.guard {
                let bound = self.state.vars.clone();
                self.frames.push(Frame::Guard {
                    from: base,
                    to: bound.len(),
                });
                let (held, mut not) = self.condition(guard, None);
                self.frames.pop();
                // What the pattern binds is moved only if the guard is true; the effects of the
                // guard itself apply on both paths.
                not.vars.truncate(before.vars.len());
                if let Place::Var(idx) = place {
                    restore_unmoved(&mut not.vars[idx], &before.vars[idx], &bound[idx]);
                }
                before = self.join(before, not, line);
                self.state = held;
                // The pattern moves only now, and the guard may have consumed the same value.
                if let Some((var, steps)) = &held_in {
                    let end = guard.span().byte_range().end;
                    self.record_use_of_var(*var, steps, &Use::Bound(&arm.pat), at, end);
                }
            }
            self.keep(kept, place);
            if matches!(&*arm.body, Expr::Block(_)) {
                self.enter_body();
            }
            ty = self.value(&arm.body, tail).or(ty);
            self.frames.pop();
            self.leave_scope(base);
            after.push(self.state.clone());
        }
        self.join_exits(after, tail, exits, self.line(choice.match_token.span));
        ty
    }

    /// The branches of a tail expression are separate exits, checked one by one: their indices need
    /// not agree. `exits` is the number of exits before them. As where paths join, one does not
    /// count if another one is surer.
    fn join_exits(&mut self, mut states: Vec<State>, tail: bool, exits: usize, line: Line) {
        if tail && self.floor.is_none() {
            for exit in self.exits.split_off(exits) {
                let mut reached = states.iter().filter(|state| state.reachable);
                match reached.find(|state| state.is_surer_than(&exit.doubts)) {
                    Some(surer) => self.leave_uncounted(&exit.usage, &surer.usage),
                    None => self.exits.push(exit),
                }
            }
            for state in &mut states {
                state.index.clear();
            }
        }
        self.join_all(states, line);
    }

    fn values<'e>(&mut self, exprs: impl IntoIterator<Item = &'e Expr>) -> Vec<Option<Ty>> {
        exprs
            .into_iter()
            .map(|expr| self.value(expr, false))
            .collect()
    }

    fn borrow_value(&mut self, expr: &Expr) -> Option<Ty> {
        let (ty, place) = self.place(expr);
        self.discard_temporary(ty.as_ref(), place, self.line(expr.span()));
        ty
    }

    /// The type of an expression and where its value is, without moving it. A place of a variable
    /// counts as used as a whole, checked once for the outermost place.
    fn place(&mut self, expr: &Expr) -> (Option<Ty>, Place) {
        self.record_use(expr, &Use::Whole);
        self.place_unchecked(expr)
    }

    /// [`Self::borrow_value`] for part of a place; the whole place has already been checked.
    fn borrow_part(&mut self, expr: &Expr) -> Option<Ty> {
        let (ty, place) = self.place_unchecked(expr);
        self.discard_temporary(ty.as_ref(), place, self.line(expr.span()));
        ty
    }

    /// Like [`Self::place`], but without checking the use: it was checked already, or nothing is
    /// used.
    fn place_unchecked(&mut self, expr: &Expr) -> (Option<Ty>, Place) {
        // An argument of a macro that does not count ([`Counted::part_of`]) has no value, although
        // the reading has a type for it. A variable of the macro keeps its value.
        if let Expr::Verbatim(tokens) = expr {
            let mut tokens = tokens.clone().into_iter();
            let place = match (tokens.next(), tokens.next()) {
                (Some(TokenTree::Ident(name)), None)
                    if self.others.has_variable(name.span().byte_range().start) =>
                {
                    Place::Inside
                }
                _ => Place::Temp,
            };
            return (None, place);
        }
        let (ty, place) = self.place_of(expr);
        let read = self.reading.expr(expr.span());
        let ty = match place {
            Place::Temp => self.or_linear(ty, read),
            Place::Inside if ty.is_none() => self.or_linear(ty, read).map(Ty::referenced),
            _ => ty,
        };
        (ty, place)
    }

    fn place_of(&mut self, expr: &Expr) -> (Option<Ty>, Place) {
        let line = self.line(expr.span());
        let ty = match expr {
            Expr::Path(path) => return self.path(path),
            Expr::Paren(inner) => return self.place_unchecked(&inner.expr),
            Expr::Group(inner) => return self.place_unchecked(&inner.expr),
            Expr::Field(field) => {
                let base = self.borrow_part(&field.base);
                let member = member_name(&field.member);
                let ty = base.and_then(|base| self.field_of(&base, &member));
                return (ty, Place::Inside);
            }
            Expr::Index(index) => {
                self.borrow_value(&index.expr);
                self.borrow_value(&index.index);
                return (None, Place::Inside);
            }
            Expr::Reference(inner) => {
                if let Some(ty) = self.borrow_capability(inner) {
                    return (Some(ty), Place::Inside);
                }
                let ty = self.borrow_value(&inner.expr);
                if inner.mutability.is_some()
                    && let Some(idx) = self.container_var(&inner.expr)
                    && self.state.vars[idx].holds == Holds::Nothing
                {
                    // It is empty here; the borrower may insert something.
                    self.fill(idx, Holds::Maybe, line);
                }
                return (ty.map(Ty::referenced), Place::Inside);
            }
            Expr::Unary(unary) => {
                if matches!(unary.op, syn::UnOp::Deref(_))
                    && let Some(ty) = self.copied(unary)
                {
                    return (Some(ty), Place::Inside);
                }
                // `*` is not a step of a place; the operand of `!` or `-` is a separate place.
                let (ty, place) = if matches!(unary.op, syn::UnOp::Deref(_)) {
                    self.place_unchecked(&unary.expr)
                } else {
                    self.place(&unary.expr)
                };
                if matches!(unary.op, syn::UnOp::Deref(_))
                    && let Some(boxed) = ty
                        .as_ref()
                        .filter(|ty| ty.name == "Box" && self.symbols.is_linear(ty))
                {
                    return (boxed.args.first().cloned(), place);
                }
                self.discard_temporary(ty.as_ref(), place, line);
                if matches!(unary.op, syn::UnOp::Deref(_)) {
                    return (ty, Place::Inside);
                }
                None
            }
            Expr::Call(call) => self.call(call),
            Expr::MethodCall(call) => self.method_call(call),
            Expr::Macro(call) => self.macro_call(&call.mac, None),
            Expr::Try(inner) => {
                let ty = self.value(&inner.expr, false);
                self.early_exit(true);
                self.exit(true);
                ty.and_then(|ty| ty.payload())
            }
            Expr::Return(ret) => {
                if let Some(value) = &ret.expr {
                    self.value(value, false);
                }
                let is_error = ret.expr.as_deref().is_some_and(is_error);
                self.early_exit(is_error);
                self.exit(is_error);
                self.state.reachable = false;
                None
            }
            Expr::Break(leave) => {
                let ty = leave.expr.as_ref().and_then(|e| self.value(e, false));
                self.jump(leave.label.as_ref(), Some(ty));
                None
            }
            Expr::Continue(next) => {
                self.jump(next.label.as_ref(), None);
                None
            }
            Expr::If(_) | Expr::Match(_) | Expr::Unsafe(_) => self.value(expr, false),
            Expr::Block(block) => match &block.label {
                None => self.block(&block.block, false),
                Some(label) => {
                    self.enter_loop(Some(label), true);
                    let ty = self.block(&block.block, false);
                    let frame = self.loops.pop();
                    let mut states = vec![self.state.clone()];
                    let mut broke = None;
                    if let Some(frame) = frame {
                        states.extend(frame.breaks);
                        broke = frame.ty;
                    }
                    self.join_all(states, line);
                    ty.or(broke).map(Ty::any)
                }
            },
            Expr::Loop(l) => self.repeat(l.label.as_ref(), Head::Forever, &l.body, line),
            Expr::While(l) => self.repeat(l.label.as_ref(), Head::While(&l.cond), &l.body, line),
            Expr::ForLoop(l) => {
                let over = self.value(&l.expr, false);
                self.use_io_method(&l.expr, over.as_ref(), "into_iter", "for", line);
                let over = over.filter(|ty| self.symbols.is_linear(ty));
                self.repeat(
                    l.label.as_ref(),
                    Head::For(&l.pat, over.as_ref()),
                    &l.body,
                    line,
                )
            }
            Expr::Closure(closure) => {
                self.closure(closure, ClosureHint::default());
                None
            }
            Expr::Assign(assign) => {
                let ty = self.assigned(&assign.left, &assign.right);
                self.assign(&assign.left, ty, line);
                None
            }
            Expr::Binary(both) => {
                if matches!(both.op, syn::BinOp::And(_) | syn::BinOp::Or(_)) {
                    let (held, not) = self.condition(expr, None);
                    self.state = self.join(held, not, line);
                } else {
                    self.borrow_value(&both.left);
                    self.borrow_value(&both.right);
                }
                None
            }
            Expr::Let(_) => {
                self.condition(expr, None);
                None
            }
            Expr::Struct(literal) => {
                let owner = self.owner_of(&literal.path, None);
                let ty = if owner.contains("::") {
                    Some(Ty::named(&owner))
                } else {
                    self.type_named(&self.expand(&names_of(&literal.path), Namespace::Type))
                };
                let ty = ty.map(|ty| self.constructed(ty));
                let holds_ports = ty.as_ref().is_some_and(|ty| ty.is_constructed);
                let mut given = Vec::new();
                for field in &literal.fields {
                    let put = self.value(&field.expr, false);
                    let at = field.expr.span();
                    if holds_ports && !self.is_borrowed(at) {
                        self.pass_port(put.as_ref(), self.line(at));
                    }
                    given.push((member_name(&field.member), put));
                }
                if let Some(rest) = &literal.rest {
                    // The explicitly written fields are not moved from it.
                    let written: Vec<String> = literal
                        .fields
                        .iter()
                        .map(|field| member_name(&field.member))
                        .collect();
                    self.record_use(rest, &Use::Without(&written));
                    let from = self.borrow_part(rest);
                    if holds_ports {
                        self.pass_port(from.as_ref(), self.line(rest.span()));
                    }
                }
                ty.map(|ty| Ty {
                    is_constructed: ty.is_constructed,
                    ..self.symbols.constructed_type(&owner, &given)
                })
            }
            Expr::Tuple(tuple) => {
                let parts = self.values(&tuple.elems);
                Some(Ty::tuple(parts))
            }
            Expr::Array(array) => {
                self.values(&array.elems);
                None
            }
            Expr::Repeat(repeat) => {
                self.value(&repeat.expr, false);
                None
            }
            Expr::Cast(cast) => {
                self.borrow_value(&cast.expr);
                Some(self.ty(&cast.ty))
            }
            Expr::Range(range) => {
                self.values(range.start.iter().chain(&range.end).map(|e| &**e));
                None
            }
            Expr::Await(wait) => {
                self.value(&wait.base, false);
                if self.state.reachable {
                    let await_line = self.line(wait.await_token.span);
                    let held: Vec<(String, String)> = self
                        .state
                        .vars
                        .iter()
                        .filter(|var| var.holds != Holds::Nothing)
                        .map(|var| {
                            let ty = var.ty.as_ref().map(Ty::to_string).unwrap_or_default();
                            (var.name.text.clone(), ty)
                        })
                        .collect();
                    for (name, ty) in held {
                        self.report(
                            RsfxCode::E0203,
                            format!(
                                "linear value `{name}: {ty}` in function `{}` is held across an `.await` point",
                                self.func.name
                            ),
                            await_line,
                        );
                    }
                }
                None
            }
            Expr::Async(inner) => {
                let was_async = std::mem::replace(&mut self.in_async, true);
                self.walk_detached(|walk| {
                    walk.frames.push(Frame::Again);
                    walk.block(&inner.block, false);
                    walk.frames.pop();
                });
                self.in_async = was_async;
                None
            }
            Expr::Const(inner) => self.block(&inner.block, false),
            _ => None,
        };
        (ty, Place::Temp)
    }

    fn path(&mut self, path: &syn::ExprPath) -> (Option<Ty>, Place) {
        let names = names_of_expr(path);
        // In a function in the body, a parameter is neither the enclosing variable nor the function
        // of the same name.
        match path.path.get_ident().and_then(|name| self.root(name)) {
            Some(Root::Var(idx)) => {
                return (self.state.vars[idx].ty.clone(), Place::Var(idx));
            }
            Some(Root::Param(..)) => return (None, Place::Temp),
            None => {}
        }
        // The name of an item that a macro declares whose call stays: it is used only in the code
        // that the macro generates, which is read there.
        let mut calls = self.args_of.iter();
        if calls.any(|call| self.scopes.is_generated_by(&names, *call)) {
            return (None, Place::Temp);
        }
        let value = self.scopes.value(&names);
        let line = self.line(path.span());
        let callee = names.join("::");
        if value.is_state() {
            self.use_static(&callee, line);
            return (None, Place::Temp);
        }
        // A function passed as a value is called by the receiver: this function needs its effects.
        match value.callee(self.owner) {
            Callee::Known(sig) => {
                for spec in sig.effects.specs() {
                    self.require(&spec.effect, spec.is_mut, "function", &callee, line);
                    self.use_effect(&spec.effect, Count { min: 0, max: None });
                }
            }
            Callee::Std(effect) => {
                self.require(&effect, false, "function", &callee, line);
                self.use_effect(&effect, Count { min: 0, max: None });
            }
            Callee::Ambiguous => self.ambiguous(&callee, line),
            Callee::Unknown => {
                // A variant with fields is a function in value position.
                if let Some(variant) = self.variant_named(&value.found)
                    && self.symbols.fields_of(&variant).is_empty()
                {
                    return (
                        Some(self.symbols.constructed_type(&variant, &[])),
                        Place::Temp,
                    );
                }
                if names.len() == 1 {
                    return (self.type_named(&value.found), Place::Temp);
                }
            }
        }
        (None, Place::Temp)
    }

    /// The value assigned to `left`, moved there. Where `left` destructures a variable
    /// (`T { id: n } = t`), Rust moves no more than a pattern would, and the lowering writes no
    /// move: the destructured locations are recorded.
    fn assigned(&mut self, left: &Expr, value: &Expr) -> Option<Ty> {
        let pat = self.place_path(value).and_then(|_| pattern_assigned(left));
        let Some(pat) = pat else {
            return self.value(value, false);
        };
        self.record_use(value, &Use::By(&pat));
        let (ty, place) = self.scrutinee(value);
        let (_, kept) =
            partition(self.classify_destructures(&pat, value, ty.as_ref(), None, false));
        self.take(place);
        self.keep(kept, place);
        ty
    }

    /// Assigns a value of `ty` to `left`: for a destructuring assignment (`(x, _) = ..`), to each
    /// place separately.
    fn assign(&mut self, left: &Expr, ty: Option<Ty>, line: Line) {
        let parts = match left {
            Expr::Infer(_) => {
                self.discard(ty.as_ref(), line);
                return;
            }
            // `..`
            Expr::Range(range) if range.start.is_none() && range.end.is_none() => return,
            Expr::Paren(inner) => return self.assign(&inner.expr, ty, line),
            Expr::Group(inner) => return self.assign(&inner.expr, ty, line),
            _ => self.parts_assigned(left, ty.as_ref()),
        };
        match parts {
            Some(parts) => {
                for (part, ty) in parts {
                    self.assign(part, ty, line);
                }
            }
            None => self.assign_place(left, ty, line),
        }
    }

    /// The parts of the left side of a destructuring assignment of a value of `ty`, each with the
    /// type it receives, where `ty` tells it. `None` for a single place.
    fn parts_assigned<'e>(
        &self,
        left: &'e Expr,
        ty: Option<&Ty>,
    ) -> Option<Vec<(&'e Expr, Option<Ty>)>> {
        let whole = ty.filter(|ty| ty.is_known());
        let row = |parts: &'e Punctuated<Expr, syn::Token![,]>,
                   type_of: &dyn Fn(usize) -> Option<Ty>,
                   fields: usize| {
            let rest = parts.iter().position(|part| matches!(part, Expr::Range(_)));
            let count = parts.len();
            let all = parts.iter().enumerate();
            all.map(|(idx, part)| (part, type_of(field_at(idx, rest, count, fields))))
                .collect::<Vec<_>>()
        };
        let field = |owner: &str, field: &str| {
            let ty = self.symbols.field(owner, field, Some(whole?));
            ty.filter(Ty::is_known)
        };
        match left {
            Expr::Tuple(tuple) => {
                let whole = whole.filter(|ty| ty.is_tuple());
                let part = |at: usize| {
                    let ty = self.field_of(whole?, &at.to_string());
                    ty.filter(Ty::is_known)
                };
                let count = whole.map_or(0, |ty| ty.args.len());
                Some(row(&tuple.elems, &part, count))
            }
            Expr::Array(array) => {
                let whole = whole.filter(|ty| ty.name == ARRAY);
                let item = |_: usize| {
                    let whole = whole?;
                    let mut item = whole.args.first().filter(|ty| ty.is_known())?.clone();
                    item.by_ref |= whole.by_ref;
                    Some(item)
                };
                Some(row(&array.elems, &item, 0))
            }
            // A tuple struct, or the only variant of an `enum`: no other call can occur there.
            Expr::Call(call) => {
                let Expr::Path(path) = &*call.func else {
                    return None;
                };
                let owner = self.shape_named(&path.path, whole);
                let part = |at: usize| field(&owner, &at.to_string());
                let count = self.symbols.fields_of(&owner).len();
                Some(row(&call.args, &part, count))
            }
            Expr::Struct(literal) => {
                let owner = self.shape_named(&literal.path, whole);
                let fields = literal.fields.iter();
                let parts = fields.map(|part| {
                    let ty = field(&owner, &member_name(&part.member));
                    (&part.expr, ty)
                });
                Some(parts.collect())
            }
            _ => None,
        }
    }

    fn assign_place(&mut self, left: &Expr, ty: Option<Ty>, line: Line) {
        // A value constructed here has only the ports whose effects were required, and stays so.
        let into = match left {
            Expr::Field(field) => root_name(&field.base),
            _ => root_name(left),
        };
        let into = into.and_then(|name| self.var_at(name));
        let into = into.and_then(|idx| self.state.vars[idx].ty.as_ref());
        if into.is_some_and(Ty::holds_constructed) {
            self.pass_port(ty.as_ref(), line);
        }
        let (_, place) = self.place_unchecked(left);
        self.record_overwrite(left);
        let Place::Var(idx) = place else {
            return;
        };
        let overwritten = self.state.vars[idx].clone();
        if self.state.reachable {
            self.report_unconsumed(&overwritten, "is overwritten without being consumed");
        }
        let holds = if self.is_linear(ty.as_ref()) {
            Holds::Linear
        } else {
            Holds::Nothing
        };
        let id = self.next_var;
        self.next_var += 1;
        let var = &mut self.state.vars[idx];
        var.holds = holds;
        if holds == Holds::Linear {
            (var.id, var.line) = (id, line);
        }
        if ty.is_some() {
            var.ty = ty;
        }
    }

    fn call(&mut self, call: &syn::ExprCall) -> Option<Ty> {
        let line = self.line(call.func.span());
        let args = ArgsEnd::of(&call.args);
        let Expr::Path(path) = &*call.func else {
            self.value(&call.func, false);
            self.values(&call.args);
            return None;
        };
        let names = names_of_expr(path);
        let callee = names.join("::");
        let last = names.last().map(String::as_str).unwrap_or_default();

        if let Some(name) = path.path.get_ident()
            && self.root(name).is_some()
        {
            self.values(&call.args);
            // A parameter of a function in the body is not the closure of the same name around it.
            let var = self.var_at(name).map(|var| &self.state.vars[var].name);
            if var.is_some_and(|name| self.closure_params.contains(name)) {
                let own = self.symbols.capabilities(&self.func.effects, &self.open);
                let own = own.into_iter().map(|(effect, is_mut)| CapabilityArg {
                    effect,
                    is_mut,
                    is_open: false,
                });
                let given: Vec<CapabilityArg> = own.collect();
                self.pass_capabilities(&given, &callee, line, call.paren_token, args);
            }
            return None;
        }

        // `Effect::op(..)`: a call on the capability.
        let symbols = self.symbols;
        let value = self.scopes.value(&names);
        let found = &value.found;
        let effect = found
            .iter()
            .filter(|_| names.len() >= 2)
            .filter_map(|found| found.path.iter().rev().nth(1))
            .find_map(|name| self.effect_named(name))
            .cloned();
        let mut on_struct = None;
        let effect = effect.filter(|effect| {
            if !symbols.is_port_struct(effect) {
                return true;
            }
            on_struct = symbols.struct_op(effect, last);
            on_struct.is_some()
        });
        if let Some(effect) = effect {
            let mut traits =
                std::iter::once(&effect).chain(self.open.get(&effect).into_iter().flatten());
            let op = traits.find_map(|effect| self.symbols.op(effect, last));
            let op = on_struct.or_else(|| op.cloned());
            let sig = op.as_ref().map(|op| FnSig {
                module: String::new(),
                owner: None,
                name: last.to_string(),
                receiver: Receiver::Ref,
                effects: op.given.clone(),
                ret: None,
                full_ret: None,
                given: op.given.clone(),
                open: Open::new(),
                handler: true,
                trait_name: None,
                trait_home: symbols::Home::Unknown,
                is_provided: false,
            });
            self.args(&call.args, sig.as_ref());
            let needs_mut = op.as_ref().is_some_and(|op| op.takes_mut);
            self.require(&effect, needs_mut, OPERATION, &callee, line);
            self.use_effect(
                &effect,
                Count {
                    min: 1,
                    max: Some(1),
                },
            );
            if let Some(step) = op.as_ref().and_then(|op| op.transition.as_ref()) {
                self.transition_state(&effect, step, &callee, line);
            }
            if let Some(op_name) = path.path.segments.last() {
                let owner = Spot::UpTo {
                    start: path.path.span().byte_range().start,
                    next: op_name.ident.span().byte_range().start,
                };
                let text = format!("{}.", self.capability(&effect));
                self.edit(owner, text, &effect, Some(&callee));
            }
            if let Some(sig) = &sig {
                self.call_known(sig, &callee, line, call.paren_token, args);
            }
            return op.and_then(|op| op.ret);
        }

        if matches!(last, "Ok" | "Some") && call.args.len() == 1 {
            let inner = self.values(&call.args).remove(0)?;
            let wrapper = if last == "Ok" { "Result" } else { "Option" };
            return Some(Ty::with(wrapper, vec![inner]));
        }

        match value.callee(self.owner) {
            Callee::Std(effect) => {
                self.args(&call.args, None);
                self.call_std(&effect, &callee, line);
                None
            }
            Callee::Known(sig) => {
                self.args(&call.args, Some(sig));
                self.call_known(sig, &callee, line, call.paren_token, args);
                sig.ret.clone()
            }
            Callee::Ambiguous => {
                self.args(&call.args, None);
                self.ambiguous(&callee, line);
                None
            }
            Callee::Unknown => {
                let given = self.args(&call.args, None);
                let is_io_fn =
                    if let Some(method) = found.iter().find_map(|found| io_function(&found.path)) {
                        for (arg, ty) in call.args.iter().zip(&given) {
                            self.use_io_method(arg, ty.as_ref(), method, &callee, line);
                        }
                        true
                    } else {
                        false
                    };
                let is_mem_op = matches!(names.as_slice(), [.., of, _] if of == "mem")
                    || matches!(last, "drop" | "forget");
                let is_io_wrapper_ctor = matches!(
                    names.as_slice(),
                    [.., ty, ctor]
                        if matches!(ty.as_str(), "BufReader" | "BufWriter" | "LineWriter")
                            && matches!(ctor.as_str(), "new" | "with_capacity")
                );
                if let [.., of, name] = names.as_slice()
                    && of == "mem"
                    && let Some(Expr::Reference(from)) = call.args.first()
                    && let Some(idx) = self.container_var(&from.expr)
                {
                    let put = given.get(1).cloned().flatten();
                    let is_empty = name != "replace" || call.args.get(1).is_some_and(makes_empty);
                    if name == "take"
                        || (name == "replace" && (is_empty || !self.is_linear(put.as_ref())))
                    {
                        self.take(Place::Var(idx));
                    }
                }
                if matches!(last, "drop" | "forget") {
                    for ty in &given {
                        self.discard(ty.as_ref(), line);
                    }
                }
                let variant = self.variant_named(found);
                let tuple_ty = self.type_named(found);
                if !is_io_fn
                    && !is_mem_op
                    && !is_io_wrapper_ctor
                    && variant.is_none()
                    && tuple_ty.is_none()
                {
                    self.check_external_io_args(&call.args, &given, &callee, line);
                }
                let given = given
                    .into_iter()
                    .enumerate()
                    .map(|(idx, ty)| (idx.to_string(), ty));
                let given: Vec<(String, Option<Ty>)> = given.collect();
                if let Some(variant) = variant {
                    return Some(self.symbols.constructed_type(&variant, &given));
                }
                // `Name(..)` of a tuple struct.
                tuple_ty.map(|ty| self.constructed(ty))
            }
        }
    }

    /// The arguments of a call. A `with |..|` closure among them gets the callee's capabilities.
    fn args(
        &mut self,
        args: &Punctuated<Expr, syn::Token![,]>,
        callee: Option<&FnSig>,
    ) -> Vec<Option<Ty>> {
        let called = callee.map(|sig| self.as_called(sig));
        // The effects the callee takes are ambiguous: the call is reported.
        let is_ambiguous = called.as_ref().is_some_and(Result::is_err);
        let capabilities = called.and_then(Result::ok).map(|(_, given)| given);
        args.iter()
            .map(|arg| match arg {
                Expr::Closure(closure) => {
                    self.closure(
                        closure,
                        ClosureHint {
                            param: None,
                            capabilities: capabilities.clone(),
                            is_ambiguous,
                        },
                    );
                    None
                }
                _ => {
                    let ty = self.value(arg, false);
                    // The effect of a borrowed capability was required at the borrow.
                    if !self.is_borrowed(arg.span()) {
                        self.pass_port(ty.as_ref(), self.line(arg.span()));
                    }
                    ty
                }
            })
            .collect()
    }

    /// Whether a capability was borrowed at this span.
    fn is_borrowed(&self, span: Span) -> bool {
        self.edits.contains(Spot::tokens(span.byte_range()))
    }

    /// The type of a value constructed here, marked if it is a port struct.
    fn constructed(&self, mut ty: Ty) -> Ty {
        let effect = self.symbols.effects.get(&ty.name);
        ty.is_constructed = effect.is_some_and(|effect| self.symbols.is_port_struct(effect));
        ty
    }

    fn method_call(&mut self, call: &syn::ExprMethodCall) -> Option<Ty> {
        let line = self.line(call.method.span());
        let name = call.method.to_string();
        let (ty, place) = self.place(&call.receiver);
        if let Some(wrapped) = ty.as_ref().filter(|ty| ty.is_wrapper()) {
            return self.wrapper_call(call, &name, wrapped, place, line);
        }
        let symbols = self.symbols;
        let on = match &ty {
            Some(ty) => Some(ty.clone()),
            None => self
                .reading
                .expr(call.receiver.span())
                .filter(|on| self.determines_methods(on))
                .cloned(),
        };
        let container = on
            .as_ref()
            .filter(|on| is_container(&on.name) && !symbols.types.contains(&on.name));
        if let Some(on) = container
            && (symbols.is_linear(&on.clone().owned()) || is_inserting(&name))
            && matches!(symbols.method(Some(on), &name), Callee::Unknown)
        {
            return self.container_call(call, &name, on, place, line);
        }
        let local = on.as_ref().map(Ty::pointee).filter(|on| on.is_local());
        let of_body = local.map(|on| self.members().callee(symbols, on, &name));
        let callee = match of_body {
            Some(Method::OfBody) => Callee::Unknown,
            Some(Method::Provided(callee)) => callee,
            Some(Method::Of(target)) => method_behind(symbols, Some(&target), &name),
            None if ty.is_none() => method_behind(symbols, on.as_ref(), &name),
            None => symbols.method(on.as_ref(), &name),
        };
        match callee {
            Callee::Known(sig) => {
                if sig.receiver == Receiver::Value {
                    self.take(place);
                }
                let mut sig = Cow::Borrowed(sig);
                if let Some(ty) = ty.as_ref().filter(|ty| ty.pointee().is_constructed)
                    && let Some(own) = symbols.effects.get(&ty.pointee().name)
                {
                    sig.to_mut().effects.remove(own);
                }
                let sig = &*sig;
                self.args(&call.args, Some(sig));
                let args = ArgsEnd::of(&call.args);
                self.call_known(sig, &name, line, call.paren_token, args);
                if sig.receiver == Receiver::Ref {
                    self.discard_temporary(ty.as_ref(), place, line);
                }
                sig.ret.clone()
            }
            Callee::Ambiguous => {
                self.args(&call.args, None);
                self.ambiguous(&name, line);
                None
            }
            Callee::Std(effect) => {
                self.args(&call.args, None);
                self.call_std(&effect, &name, line);
                None
            }
            Callee::Unknown => {
                let given = self.args(&call.args, None);
                let is_known_std_receiver = on
                    .as_ref()
                    .is_some_and(|on| types::is_std(&on.pointee().name));
                if !is_known_std_receiver {
                    self.check_external_io_args(&call.args, &given, &name, line);
                }
                self.discard_temporary(ty.as_ref(), place, line);
                matches!(name.as_str(), "clone" | "to_owned")
                    .then(|| ty.map(Ty::owned))
                    .flatten()
            }
        }
    }

    /// The functions of the types that the body declares.
    fn members(&self) -> &Members {
        self.members.get_or_init(|| {
            let text = self.scopes.text().clone();
            let scopes = Scopes::new(self.symbols, self.module, text);
            Members::of_body(&self.body.block, scopes)
        })
    }

    /// Whether an inferred type determines the methods of a value: it is a type of the
    /// program, also one that a body declares, or a type of the standard library with known
    /// methods.
    fn determines_methods(&self, ty: &Ty) -> bool {
        let ty = ty.pointee();
        let is_own = |name: &String| {
            self.symbols.types.contains(name) || self.symbols.effects.contains_key(name)
        };
        std::iter::once(&ty.name).chain(&ty.also).any(is_own)
            || ty.is_local()
            || types::is_std(&ty.name)
            || ty.is_tuple()
            || outside(ty).is_some()
    }

    /// `v.push(..)` and the like: the variable is non-empty from here on.
    fn fill(&mut self, idx: usize, holds: Holds, line: Line) {
        let id = self.next_var;
        self.next_var += 1;
        let var = &mut self.state.vars[idx];
        if var.holds == Holds::Nothing {
            (var.id, var.line) = (id, line);
        }
        var.holds = holds;
    }

    /// A method of a container or an iterator that holds linear values, or receives one: what
    /// happens to the values inside. Type inference determines its return type.
    fn container_call(
        &mut self,
        call: &syn::ExprMethodCall,
        name: &str,
        on: &Ty,
        place: Place,
        line: Line,
    ) -> Option<Ty> {
        let given = self.args(&call.args, None);
        let by_ref = on.by_ref;
        let is_iterator = is_iterator(&on.name);
        // `into_iter().map(drop)`
        let drops = call.args.iter().any(|arg| {
            matches!(arg, Expr::Path(path) if path.path.segments.last().is_some_and(|last| last.ident == "drop"))
        });
        if is_inserting(name) && !is_iterator {
            if name == "append"
                && let Some(Expr::Reference(from)) = call.args.first()
                && let Some(idx) = self.container_var(&from.expr)
            {
                self.take(Place::Var(idx));
            }
            let now = inserted_type_args(name, on, &given).map(|args| Ty { args, ..on.clone() });
            if let (Some(now), Place::Var(idx)) = (now, place)
                && !by_ref
                && self.symbols.is_linear(&now)
            {
                if !self.is_linear(self.state.vars[idx].ty.as_ref()) {
                    self.state.vars[idx].ty = Some(now);
                }
                self.fill(idx, Holds::Linear, line);
            }
            return None;
        }
        let may_drop = if is_iterator {
            matches!(
                name,
                "filter"
                    | "take"
                    | "take_while"
                    | "skip"
                    | "skip_while"
                    | "step_by"
                    | "nth"
                    | "nth_back"
                    | "last"
                    | "count"
                    | "find"
                    | "find_map"
                    | "rfind"
                    | "any"
                    | "all"
                    | "position"
                    | "rposition"
                    | "map_while"
                    | "max"
                    | "min"
                    | "max_by"
                    | "min_by"
                    | "max_by_key"
                    | "min_by_key"
            ) || (matches!(name, "next" | "next_back") && matches!(place, Place::Temp))
        } else {
            matches!(
                name,
                "clear"
                    | "truncate"
                    | "retain"
                    | "retain_mut"
                    | "dedup"
                    | "dedup_by"
                    | "dedup_by_key"
            )
        };
        let is_empty = matches!(place, Place::Var(idx) if !by_ref && self.state.vars[idx].holds == Holds::Nothing);
        if (may_drop || drops) && !is_empty && !(by_ref && is_iterator) && self.state.reachable {
            self.report(
                RsfxCode::E0201,
                format!(
                    "function `{}` may drop linear values of `{}` with `{name}`",
                    self.func.name,
                    on.clone().owned()
                ),
                line,
            );
        }
        if by_ref {
            return None;
        }
        let takes = if is_iterator {
            !matches!(
                name,
                "next"
                    | "next_back"
                    | "nth"
                    | "nth_back"
                    | "peek"
                    | "peek_mut"
                    | "by_ref"
                    | "size_hint"
                    | "len"
                    | "find"
                    | "find_map"
                    | "any"
                    | "all"
                    | "position"
                    | "rposition"
            )
        } else {
            let is_whole = matches!(call.args.first(), Some(Expr::Range(range)) if range.start.is_none() && range.end.is_none());
            name == "clear"
                || name.starts_with("into")
                || (name == "drain" && (is_whole || call.args.is_empty()))
        };
        // For a temporary, what a method such as `any` leaves unread was reported above, so it is
        // taken here and not reported again.
        if takes || (may_drop && matches!(place, Place::Temp)) {
            self.take(place);
        } else {
            self.discard_temporary(Some(on), place, line);
        }
        (name == "by_ref").then(|| on.clone().referenced())
    }

    /// A method of `Result` or `Option`: what happens to the value inside.
    fn wrapper_call(
        &mut self,
        call: &syn::ExprMethodCall,
        name: &str,
        wrapped: &Ty,
        place: Place,
        line: Line,
    ) -> Option<Ty> {
        let payload = wrapped.payload();
        let takes_payload = matches!(
            name,
            "map" | "and_then" | "map_or" | "map_or_else" | "is_some_and" | "is_ok_and" | "inspect"
        );
        let borrows = matches!(
            name,
            "is_ok"
                | "is_err"
                | "is_some"
                | "is_none"
                | "as_ref"
                | "as_mut"
                | "as_deref"
                | "iter"
                | "clone"
                | "cloned"
                | "copied"
        );
        if !borrows {
            self.take(place);
        }
        let mut given = None;
        for arg in &call.args {
            given = match arg {
                Expr::Closure(closure) => self.closure(
                    closure,
                    ClosureHint {
                        param: payload.clone().filter(|_| takes_payload).map(|ty| {
                            if name == "inspect" {
                                ty.referenced()
                            } else {
                                ty
                            }
                        }),
                        capabilities: None,
                        is_ambiguous: false,
                    },
                ),
                _ => self.value(arg, false),
            };
        }
        if borrows {
            self.discard_temporary(Some(wrapped), place, line);
        }
        let again = |wrapper: &str, inner: Option<Ty>| Some(Ty::with(wrapper, vec![inner?]));
        match name {
            "unwrap" | "expect" | "unwrap_or" | "unwrap_or_else" | "unwrap_or_default" => payload,
            "map_err" | "or_else" | "or" | "inspect" | "take" | "filter" => Some(wrapped.clone()),
            "ok" => again("Option", payload),
            "ok_or" | "ok_or_else" => again("Result", payload),
            "map" => again(&wrapped.name, given),
            "and_then" | "map_or" | "map_or_else" => given,
            "as_ref" | "as_mut" => Some(wrapped.clone().referenced()),
            "clone" | "cloned" | "copied" => Some(Ty {
                args: wrapped.args.iter().cloned().map(Ty::owned).collect(),
                ..wrapped.clone().owned()
            }),
            _ => None,
        }
    }

    /// `position` is `None` for a call that is an expression.
    fn macro_call(&mut self, mac: &syn::Macro, position: Option<CallPosition>) -> Option<Ty> {
        let code = self.code;
        let at = start_of_path(None, &mac.path);
        let name = names_of(&mac.path).pop().unwrap_or_default();
        let line = self.line(mac.path.span());
        // Of a call that does not count, or takes no code, only what counts among its arguments is
        // walked: the code of the call around it may have them without this one.
        let takes_no_code = code.takes_no_code(mac);
        if takes_no_code || !self.counted.item(at) {
            let args = match takes_no_code {
                true => CallArgs::NotCode,
                false => CallArgs::AsWritten,
            };
            let counted = self.counted.within(at, args);
            return match &counted {
                Counted::Only(all) if all.is_empty() => None,
                _ => self.args_that_count(mac, &name, counted, false, line),
            };
        }
        if let Some(staying) = code.staying(mac) {
            return self.staying_call(mac, &name, staying, position, line);
        }
        if name == "include" {
            self.report(
                RsfxCode::E0107,
                format!(
                    "function `{}` includes Rust with `include!`, which rsfx cannot analyze; make it a `mod`",
                    self.func.name
                ),
                line,
            );
        } else if is_console_macro(&name) {
            self.require(&Effect::Console, false, "macro", &name, line);
            self.use_effect(
                &Effect::Console,
                Count {
                    min: 1,
                    max: Some(1),
                },
            );
        }
        let value = self.macro_args(mac, &name, true, line);
        self.exit_of_macro(mac);
        value
    }

    /// Walks the arguments of a macro call, of which this counts. `is_counted`: the call itself does.
    fn args_that_count(
        &mut self,
        mac: &syn::Macro,
        name: &str,
        counted: Counted,
        is_counted: bool,
        line: Line,
    ) -> Option<Ty> {
        let around = std::mem::replace(&mut self.counted, counted);
        self.args_of.push(bang_of(mac));
        let value = self.macro_args(mac, name, is_counted, line);
        self.args_of.pop();
        self.counted = around;
        value
    }

    /// A call of a macro of the body or of the program, or what may be one, whose code is not in the
    /// text.
    fn staying_call(
        &mut self,
        mac: &syn::Macro,
        name: &str,
        staying: Staying<'_>,
        position: Option<CallPosition>,
        line: Line,
    ) -> Option<Ty> {
        let types = Rc::clone(&self.reading);
        let counted = self.counted.clone();
        // What is found has no line of its own here.
        let (mut args, hidden) =
            self.read_code(|reader| reader.call(mac, counted, position, types, 0));
        if let CallArgs::Expanded(used) = &mut args {
            self.read_again(used.take_others());
        }
        self.hidden(name, hidden, line);
        let counted = self.counted.within(start_of_path(None, &mac.path), args);
        let value = self.args_that_count(mac, name, counted, true, line);
        // It may be a macro of another crate.
        if let Staying::Uncertain = staying {
            self.exit_of_macro(mac);
        }
        let may_leave = match staying {
            Staying::Large(expansion) => expansion_may_leave(expansion),
            Staying::Own | Staying::Uncertain => {
                rules_may_leave(&self.symbols.macros_of_call(self.code, mac, self.module))
            }
        };
        if may_leave || (macro_args(name, mac).is_none() && args_may_leave(mac)) {
            self.state.doubts.insert(self.next_doubt);
            self.next_doubt += 1;
        }
        value
    }

    /// Infers the types in the body again, if some of those among the arguments of a call are others
    /// in its code.
    fn read_again(&mut self, others: OtherNames) {
        if others.is_empty() {
            return;
        }
        let is_new = others.differs_from(self.reading.exprs());
        self.others.add(others);
        if is_new {
            let types = types::infer_expanded_with(
                self.code,
                self.placed,
                self.symbols,
                self.symbols,
                &self.others,
            );
            self.reading = Rc::new(self.reading.with_types_of(types));
        }
    }

    /// Walks what counts of the arguments of a macro call. `is_counted`: the call itself does.
    fn macro_args(
        &mut self,
        mac: &syn::Macro,
        name: &str,
        is_counted: bool,
        line: Line,
    ) -> Option<Ty> {
        let Some(args) = macro_args(name, mac) else {
            self.opaque_macro(name, mac, line);
            return None;
        };
        let read_only = read_only_macro(name);
        let only_reads = read_only.is_some();
        let args = args.into_iter().map(|arg| match arg {
            // `name = value` names an argument of a format.
            Expr::Assign(mut named) if only_reads => {
                *named.right = self.counted.part_of(*named.right);
                Expr::Assign(named)
            }
            _ => self.counted.part_of(arg),
        });
        let args: Vec<Expr> = args.collect();
        let mut value = None;
        if only_reads {
            for format in &args {
                for shown in text_of(format)
                    .iter()
                    .flat_map(|text| names_in_format(text))
                {
                    let name = self.name_in(format.span(), shown);
                    if self.root_of(&name).is_some() {
                        continue;
                    }
                    if self
                        .scopes
                        .value(std::slice::from_ref(&name.text))
                        .is_state()
                    {
                        self.use_static(&name.text, line);
                    }
                }
            }
        }
        let mut matched = None;
        match read_only {
            Some(ReadOnly::Format(at)) => {
                if let Some(format) = args.get(at) {
                    self.record_format_uses(format, &args);
                }
            }
            // The value is matched against its pattern, like the scrutinee of a `match`.
            Some(ReadOnly::Pattern) => matched = matches_args(mac),
            None => {}
        }
        for (at, arg) in args.iter().enumerate() {
            let arg = match arg {
                Expr::Assign(named) if only_reads => &named.right,
                _ => arg,
            };
            if only_reads {
                let ty = match &matched {
                    Some(matched) if at == 0 => {
                        self.record_use(arg, &Use::By(&matched.pat));
                        let (ty, place) = self.scrutinee(arg);
                        self.discard_temporary(ty.as_ref(), place, self.line(arg.span()));
                        ty
                    }
                    _ => self.borrow_value(arg),
                };
                if at == 0 && is_counted && matches!(name, "write" | "writeln") {
                    self.use_io_method(arg, ty.as_ref(), "write_fmt", &format!("{name}!"), line);
                }
            } else {
                value = self.value(arg, false);
            }
        }
        if is_counted
            && matches!(name, "assert" | "ensure")
            && let Some((idx, true)) = args.first().and_then(|arg| self.emptiness_test(arg))
        {
            self.take(Place::Var(idx));
        }
        value.filter(|_| name == "dbg")
    }

    /// The exit from the function that a macro of the standard library or of another crate has after
    /// its arguments.
    fn exit_of_macro(&mut self, mac: &syn::Macro) {
        // A panic is not an exit that is checked. An error is, so the linear values and the grades
        // are checked there.
        match macro_exit(mac) {
            MacroExit::Panics => self.state.reachable = false,
            MacroExit::ReturnsError => {
                self.early_exit(true);
                self.exit(true);
                self.state.reachable = false;
            }
            MacroExit::MayReturnError => {
                self.early_exit(true);
                self.exit(true);
            }
            MacroExit::Continues => {}
        }
    }

    /// Reads code at this position as tokens. Returns also the effects that it may have.
    fn read_code<T>(
        &mut self,
        read: impl FnOnce(&mut CodeReader<'_, HiddenEffects<'_>>) -> T,
    ) -> (T, Hidden) {
        let environment = Environment {
            symbols: self.symbols,
            module: self.module,
            returns: self.symbols,
            members: self.members(),
        };
        let effects = HiddenEffects {
            symbols: self.symbols,
            hidden: Hidden::default(),
        };
        let mut reader = CodeReader::new(
            environment,
            self.owner_type.clone(),
            self.bounds.clone(),
            self.scopes.clone(),
            effects,
        );
        let result = read(&mut reader);
        (result, reader.finish().hidden)
    }

    /// A macro whose arguments are not Rust expressions: what counts of them must contain nothing
    /// that the checks track.
    fn opaque_macro(&mut self, name: &str, mac: &syn::Macro, line: Line) {
        let mut blocks = Vec::new();
        take_blocks(mac.tokens.clone(), &mut blocks);
        let types = Rc::clone(&self.reading);
        let counted = self.counted.clone();
        let ((), mut hidden) =
            self.read_code(|reader| reader.args(mac, counted, &blocks, types, 0));
        let mut names = Vec::new();
        idents(mac.tokens.clone(), &mut names);
        let counts = |name: &&Ident| self.counted.variable(name.span().byte_range().start);
        let linear = names.iter().filter(counts).find(|name| {
            self.var_at(name)
                .is_some_and(|idx| self.state.vars[idx].holds != Holds::Nothing)
        });
        let linear = linear.map(ToString::to_string);
        hidden.needs_capability = hidden.needs_capability.or(linear);
        self.hidden(name, hidden, line);
    }

    /// Applies what a macro may do at this point.
    fn hidden(&mut self, name: &str, hidden: Hidden, line: Line) {
        for effect in &hidden.effects {
            self.require(effect, false, "macro", name, line);
            self.use_effect(effect, Count { min: 0, max: None });
        }
        if let Some(followed) = hidden.needs_capability {
            self.report(
                RsfxCode::E0107,
                format!(
                    "function `{}` uses `{followed}` inside `{name}!`, which rsfx cannot analyze; bind the value with `let` first",
                    self.func.name
                ),
                line,
            );
        }
    }

    // ---- closures and loops ----

    /// Walks code that has its own `return` and `?` and may run any number of times.
    fn walk_detached<T>(&mut self, walk: impl FnOnce(&mut Self) -> T) -> T {
        let base = self.state.vars.len();
        let before = self.state.clone();
        let floor = self.floor.replace(base);
        let loops = std::mem::take(&mut self.loops);
        let outer = std::mem::replace(&mut self.destructured_on_exit, vec![BTreeSet::new(); base]);
        let value = walk(self);
        self.leave_scope(base);
        // What was destructured on a path that exited through `return` or `?` still counts
        // afterwards, and so does what was destructured before: the assignment of a new value
        // inside may never run.
        let inner = std::mem::replace(&mut self.destructured_on_exit, outer);
        let pairs = inner.into_iter().zip(&before.vars);
        for (var, (exited, before)) in self.state.vars.iter_mut().zip(pairs) {
            var.destructured.extend(exited);
            var.destructured.extend(before.destructured.iter().cloned());
        }
        self.loops = loops;
        self.floor = floor;
        self.state.reachable = before.reachable;
        // What leaves this code does not leave the code around it.
        self.state.doubts = before.doubts;
        for (effect, count) in &mut self.state.usage {
            let was = used(&before.usage, effect);
            if *count != was {
                *count = was.unbounded();
            }
        }
        value
    }

    fn closure(&mut self, closure: &syn::ExprClosure, hint: ClosureHint) -> Option<Ty> {
        let outer = (self.available.clone(), self.withheld.clone());
        let line = self.line(closure.or1_token.span());
        let bar = closure.or1_token.span().byte_range().start;
        if let Some(&with) = self.body.with_closures.get(&bar) {
            match hint.capabilities.filter(|given| !given.is_empty()) {
                Some(given) => {
                    let effect = &given[0].effect;
                    let header = Spot::UpTo {
                        start: with,
                        next: bar,
                    };
                    self.edit(header, String::new(), effect, None);
                    let params: Vec<String> = given
                        .iter()
                        .map(|given| match given.is_open {
                            // The call determines its type.
                            true if given.is_mut => format!("{}: &mut _", self.capability(&given.effect)),
                            true => format!("{}: &_", self.capability(&given.effect)),
                            false => capability_param(&given.effect, given.is_mut, self.symbols),
                        })
                        .collect();
                    let comma = if closure.inputs.is_empty() || closure.inputs.trailing_punct() {
                        ""
                    } else {
                        ", "
                    };
                    let end = Spot::Before(closure.or2_token.span().byte_range().start);
                    self.edit(end, format!("{comma}{}", params.join(", ")), effect, None);
                    for one in given.iter().filter(|one| one.is_mut) {
                        // The enclosing capability is borrowed by the caller of the closure.
                        let whole = self.held(&one.effect).filter(|held| *held != one.effect);
                        if let Some(whole) = whole {
                            self.available.remove(&whole);
                            self.available.insert_mut(one.effect.clone(), true);
                            self.withheld.insert(whole, one.effect.clone());
                        }
                    }
                }
                None if hint.is_ambiguous => {}
                None => self.report(
                    RsfxCode::E0108,
                    format!(
                        "function `{}` has a `with |..|` closure that is not passed directly to a function with effects",
                        self.func.name
                    ),
                    line,
                ),
            }
        } else if let Some(given) = hint.capabilities.filter(|given| !given.is_empty()) {
            let params: Vec<String> = given
                .iter()
                .map(|given| match given.is_open {
                    true if given.is_mut => "_: &mut _".to_string(),
                    true => "_: &_".to_string(),
                    false => {
                        let ty = capability_param(&given.effect, given.is_mut, self.symbols);
                        let ty = ty.split_once(": ").map_or("_", |(_, ty)| ty);
                        format!("_: {ty}")
                    }
                })
                .collect();
            let comma = if closure.inputs.is_empty() || closure.inputs.trailing_punct() {
                ""
            } else {
                ", "
            };
            let end = Spot::Before(closure.or2_token.span().byte_range().start);
            let text = format!("{comma}{}", params.join(", "));
            self.edit(end, text, &given[0].effect, None);
        }
        let index = self.state.index.clone();
        let was_async = self.in_async;
        self.in_async |= closure.asyncness.is_some();
        let outer_frames = self.frames.len();
        self.frames.push(match &*closure.body {
            Expr::Block(_) => Frame::Again,
            _ => Frame::Bare,
        });
        let base = self.state.vars.len();
        self.frames.push(Frame::Scope {
            base,
            in_body: matches!(&*closure.body, Expr::Block(_)),
        });
        let value = self.walk_detached(|walk| {
            for (idx, param) in closure.inputs.iter().enumerate() {
                let ty = hint.param.as_ref().filter(|_| idx == 0);
                walk.bind_pat(param, ty, Place::Temp);
            }
            walk.value(&closure.body, false)
        });
        self.frames.truncate(outer_frames);
        self.in_async = was_async;
        (self.available, self.withheld) = outer;
        self.check_same_index(&index, "a closure", line);
        value
    }

    /// Code that may run any number of times must leave every indexed effect in the state it
    /// found it.
    fn check_same_index(&mut self, before: &BTreeMap<Effect, String>, within: &str, line: Line) {
        for (effect, state) in before {
            if self.state.index.get(effect).is_some_and(|now| now != state) {
                let shown = self.shown(effect);
                self.report_state_error(
                    effect,
                    format!("transitions `{shown}` out of state `{state}` inside {within}, which may run any number of times"),
                    line,
                );
            }
        }
    }

    fn enter_loop(&mut self, label: Option<&syn::Label>, is_block: bool) {
        self.loops.push(Loop {
            label: label.map(|label| self.name(&label.name.ident)),
            is_block,
            base: self.state.vars.len(),
            breaks: Vec::new(),
            continues: Vec::new(),
            ty: None,
            rest: None,
        });
    }

    /// The loop or the block that a label refers to.
    fn labeled(&self, name: &LocalName) -> Option<usize> {
        let is_it = |at: usize, origin: &Origin| {
            let label = self.loops[at].label.as_ref();
            label.is_some_and(|label| label.text == name.text && label.origin == *origin)
        };
        let around = |number| {
            let (_, loops) = self.macros.get(&self.code.map.defined_at(number)?)?;
            Some(*loops)
        };
        innermost_variable(self.loops.len(), &name.origin, is_it, around)
    }

    /// `break` (with the type of its value) or `continue` (`None`).
    fn jump(&mut self, label: Option<&syn::Lifetime>, breaks: Option<Option<Ty>>) {
        let target = match label {
            Some(label) => self.labeled(&self.name(&label.ident)),
            None => self.loops.iter().rposition(|frame| !frame.is_block),
        };
        let Some(target) = target else {
            self.state.reachable = false;
            return;
        };
        let whole = self.state.clone();
        if breaks.is_none()
            && let Some(rest) = self.loops[target].rest
        {
            self.take(Place::Var(rest));
        }
        self.leave_scope(self.loops[target].base);
        let at_target = std::mem::replace(&mut self.state, whole);
        self.state.reachable = false;
        let frame = &mut self.loops[target];
        match breaks {
            Some(ty) => {
                frame.breaks.push(at_target);
                frame.ty = ty.or(frame.ty.take());
            }
            None => frame.continues.push(at_target),
        }
    }

    /// A loop is walked twice: first with its diagnostics discarded, to see what an iteration does
    /// before the next one, and then from a state that allows for any number of such iterations.
    fn repeat(
        &mut self,
        label: Option<&syn::Label>,
        head: Head<'_>,
        body: &syn::Block,
        line: Line,
    ) -> Option<Ty> {
        let entry = self.state.clone();
        let diagnostic_count = self.diagnostics.len();
        let exits = self.exits.len();
        let reported_vars = self.reported_vars.clone();
        let reported_state_errors = self.reported_state_errors.clone();
        let reused_patterns = self.reused_patterns.clone();
        let (_, iterations, _) = self.walk_iteration(label, head, body);
        self.diagnostics.truncate(diagnostic_count);
        self.exits.truncate(exits);
        self.reported_vars = reported_vars;
        self.reported_state_errors = reported_state_errors;
        self.reused_patterns = reused_patterns;

        self.state = entry.clone();
        for iteration in iterations.iter().filter(|one| one.reachable) {
            // As where paths join, an iteration that may have left the loop does not count: if the
            // macro always leaves, there is no second one.
            if entry.is_surer_than(&iteration.doubts) {
                self.leave_uncounted(&iteration.usage, &entry.usage);
                continue;
            }
            for (var, after) in self.state.vars.iter_mut().zip(&iteration.vars) {
                // What an iteration destructured is still destructured where the next one starts.
                var.destructured.extend(after.destructured.iter().cloned());
                if var.holds == Holds::Nothing && after.holds != Holds::Nothing {
                    *var = Var {
                        holds: Holds::Maybe,
                        destructured: std::mem::take(&mut var.destructured),
                        ..after.clone()
                    };
                }
            }
            for (effect, count) in &iteration.usage {
                let was = used(&self.state.usage, effect);
                if *count != used(&entry.usage, effect) {
                    self.state.usage.insert(effect.clone(), was.unbounded());
                }
            }
            for (effect, state) in &entry.index {
                if iteration.index.get(effect).is_some_and(|now| now != state) {
                    let shown = self.shown(effect);
                    self.report_state_error(
                        effect,
                        format!("transitions `{shown}` out of state `{state}` inside a loop, which may run any number of times"),
                        line,
                    );
                }
            }
        }
        let start = self.state.vars.clone();
        let (not_entered, mut iterations, frame) = self.walk_iteration(label, head, body);
        if let Head::While(_) = head {
            // The loop exits through the condition: what the condition empties is empty on exit.
            for iteration in &mut iterations {
                for (idx, before) in start.iter().enumerate() {
                    if before.holds != Holds::Nothing
                        && not_entered.vars[idx].holds == Holds::Nothing
                    {
                        iteration.vars[idx].holds = Holds::Nothing;
                    }
                }
            }
        }
        let mut states = frame.breaks;
        if !matches!(head, Head::Forever) {
            states.push(not_entered);
            states.extend(iterations);
        }
        self.state = entry;
        self.join_all(states, line);
        frame.ty
    }

    /// One iteration: the state where the loop's head exits, the states that continue to the next
    /// iteration, and the loop's frame.
    fn walk_iteration(
        &mut self,
        label: Option<&syn::Label>,
        head: Head<'_>,
        body: &syn::Block,
    ) -> (State, Vec<State>, Loop) {
        let base = self.state.vars.len();
        self.enter_loop(label, false);
        let outer_frames = self.frames.len();
        self.frames.push(Frame::Again);
        self.frames.push(Frame::Scope {
            base,
            in_body: false,
        });
        let mut ended = self.state.clone();
        match head {
            Head::Forever => {}
            Head::While(condition) => {
                self.frames.push(Frame::WhileHead);
                let (held, not) = self.condition(condition, None);
                self.frames.pop();
                ended = not;
                self.state = held;
            }
            Head::For(pat, over) => {
                if let Some(over) = over {
                    let line = self.line(pat.span());
                    self.bind(LocalName::plain(REST), Some(over.clone()), line);
                    if let Some(frame) = self.loops.last_mut() {
                        frame.rest = Some(base);
                    }
                }
                self.bind_pat(pat, over.and_then(iteration_item).as_ref(), Place::Temp);
            }
        }
        self.enter_body();
        let ty = self.block(body, false);
        self.frames.truncate(outer_frames);
        self.discard(ty.as_ref(), self.line(body.span()));
        if self.loops.last().is_some_and(|frame| frame.rest.is_some()) {
            self.take(Place::Var(base));
        }
        self.leave_scope(base);
        let Some(mut frame) = self.loops.pop() else {
            unreachable!("the frame of this iteration");
        };
        let mut iterations = std::mem::take(&mut frame.continues);
        iterations.push(self.state.clone());
        (ended, iterations, frame)
    }
}

#[derive(Clone, Copy)]
enum Head<'e> {
    Forever,
    While(&'e Expr),
    /// With the type of the linear values it iterates over.
    For(&'e Pat, Option<&'e Ty>),
}

/// What precedes the closing parenthesis of a call.
#[derive(Clone, Copy)]
enum ArgsEnd {
    /// Nothing, or a comma.
    Open,
    Value,
}

impl ArgsEnd {
    fn of(args: &Punctuated<Expr, syn::Token![,]>) -> Self {
        if args.empty_or_trailing() {
            Self::Open
        } else {
            Self::Value
        }
    }
}

/// Whether an expression constructs an empty container (or `None`).
fn makes_empty(expr: &Expr) -> bool {
    match expr {
        Expr::Paren(inner) => makes_empty(&inner.expr),
        Expr::Path(path) => path.path.is_ident("None"),
        Expr::Array(array) => array.elems.is_empty(),
        Expr::Macro(call) => call.mac.path.is_ident("vec") && call.mac.tokens.is_empty(),
        Expr::Call(call) => matches!(
            &*call.func,
            Expr::Path(path) if path.path.segments.last().is_some_and(|last| {
                last.ident == "with_capacity" || (call.args.is_empty() && (last.ident == "new" || last.ident == "default"))
            })
        ),
        _ => false,
    }
}

fn may_be_empty(ty: &Ty) -> bool {
    !ty.by_ref && (ty.name == "Option" || (is_container(&ty.name) && ty.name != ARRAY))
}

/// `__eff_Store: &mut dyn Store`
pub fn capability_param(effect: &Effect, is_mut: bool, symbols: &Symbols) -> String {
    let name = symbols.capability_type(effect);
    let borrow = if is_mut { "&mut" } else { "&" };
    let space = if is_mut { " " } else { "" };
    format!("{}: {borrow}{space}{name}", effect.capability_param_name())
}

/// The root variable of a place: `a` of `a.b.c`.
fn root_name(expr: &Expr) -> Option<&Ident> {
    match expr {
        Expr::Path(path) => path.path.get_ident(),
        Expr::Field(field) => root_name(&field.base),
        Expr::Paren(inner) => root_name(&inner.expr),
        Expr::Unary(unary) => root_name(&unary.expr),
        Expr::Index(index) => root_name(&index.expr),
        _ => None,
    }
}

/// Whether a parameter's type is a closure bound (`impl FnMut(..)`, `&mut dyn FnMut(..)`,
/// or a generic type parameter `F` bounded by `Fn` / `FnMut` / `FnOnce`).
fn is_closure_type(ty: &syn::Type, closure_type_params: &BTreeSet<String>) -> bool {
    let bounds = match ty {
        syn::Type::ImplTrait(ty) => &ty.bounds,
        syn::Type::TraitObject(ty) => &ty.bounds,
        syn::Type::Path(path) => {
            return path
                .path
                .get_ident()
                .is_some_and(|ident| closure_type_params.contains(&ident.to_string()));
        }
        syn::Type::Reference(ty) => return is_closure_type(&ty.elem, closure_type_params),
        syn::Type::Paren(ty) => return is_closure_type(&ty.elem, closure_type_params),
        _ => return false,
    };
    bounds.iter().any(|bound| match bound {
        syn::TypeParamBound::Trait(bound) => bound.path.segments.last().is_some_and(|last| {
            matches!(last.ident.to_string().as_str(), "Fn" | "FnMut" | "FnOnce")
        }),
        _ => false,
    })
}

fn member_name(member: &syn::Member) -> String {
    match member {
        syn::Member::Named(name) => name.to_string(),
        syn::Member::Unnamed(idx) => idx.index.to_string(),
    }
}

/// `Err(..)`: an exit with an error.
fn is_error(expr: &Expr) -> bool {
    match expr {
        Expr::Paren(inner) => is_error(&inner.expr),
        Expr::Call(call) => matches!(
            &*call.func,
            Expr::Path(path) if path.path.segments.last().is_some_and(|last| last.ident == "Err")
        ),
        _ => false,
    }
}

/// The variable that holds a value that is destructured.
const TAKEN: &str = "__rsfx_taken";

/// The variable of a block that holds what an inner pattern moved into an enclosing one.
const HELD: &str = "__rsfx_held";

/// The statement in which `P` binds its names from `from`, which holds the moved value.
fn bound_from(part: &Part, from: &str) -> String {
    match &part.pattern {
        None => String::new(),
        // It matched this value before the names were moved out of it.
        Some(pattern) if part.can_fail => {
            format!("let {pattern} = {from} else {{ ::core::unreachable!() }}; ")
        }
        Some(pattern) => format!("let {pattern} = {from}; "),
    }
}

/// A pattern printed from its tokens, on one line.
fn written(pat: &Pat) -> String {
    pat.to_token_stream().to_string()
}

/// Where a statement can be inserted at the start of a block.
fn start_of(block: &syn::Block) -> usize {
    match block.stmts.first() {
        Some(first) => first.span().byte_range().start,
        None => block.brace_token.span.close().byte_range().start,
    }
}

/// Prepends to the path of each site a step into the field or variant `name`; `arity` is as in
/// [`Step`].
fn prepend_step<'p>(mut all: Vec<Outer<'p>>, name: &str, arity: usize) -> Vec<Outer<'p>> {
    for site in all.iter_mut().flat_map(|one| &mut one.sites) {
        let name = name.to_string();
        site.at.insert(0, Step { name, arity });
    }
    all
}

/// The parts that are bound by move, and the locations to record.
fn partition(all: Vec<Destructure>) -> (Vec<Part>, Vec<Destructured>) {
    let mut parts = Vec::new();
    let mut kept = Vec::new();
    for one in all {
        match one {
            Destructure::Moved(part) => parts.push(part),
            Destructure::Kept(record) => kept.push(record),
        }
    }
    (parts, kept)
}

/// Restores the scrutinee variable for the path where the guard of an arm is false: `after` is its
/// state after the guard, `bound` after the arm's pattern, and `before` before both. What the
/// pattern moved is present again; the effects of the guard remain. (The locations that the walk
/// records for the pattern apply only where the guard is true, so `after` has none of them.)
fn restore_unmoved(after: &mut Var, before: &Var, bound: &Var) {
    if after.holds == bound.holds {
        *after = Var {
            destructured: std::mem::take(&mut after.destructured),
            ..before.clone()
        };
    }
}

/// Which arguments a macro that only borrows its arguments reads.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ReadOnly {
    /// Values, and the names captured by the format string at this argument index.
    Format(usize),
    /// A value that is matched against a pattern.
    Pattern,
}

/// The macros of the standard library and of `anyhow` that only borrow their arguments
/// (`None`: it is none of them, and moves what it is given).
fn read_only_macro(name: &str) -> Option<ReadOnly> {
    match name {
        "bail" | "anyhow" => return Some(ReadOnly::Format(0)),
        "ensure" => return Some(ReadOnly::Format(1)),
        _ => {}
    }
    let known = std_macro(name)?;
    match known.args {
        // Without a format string, the macro moves its arguments: `vec!`, `dbg!`.
        MacroArgs::Values => known.format.map(ReadOnly::Format),
        MacroArgs::Pattern => Some(ReadOnly::Pattern),
    }
}

/// Whether a value may be a variant among these that is not one of the `named` ones (`None`:
/// unknown).
fn has_unnamed_variant(variants: &[(String, Option<bool>)], named: &[String]) -> Option<bool> {
    let others = variants
        .iter()
        .filter(|(variant, _)| !named.contains(variant));
    any_of(others.map(|(_, has)| *has))
}

/// The type argument at `at` of a type as written (`Option<T>`).
fn type_argument(ty: Option<&syn::Type>, at: usize) -> Option<syn::Type> {
    let syn::Type::Path(path) = ty? else {
        return None;
    };
    let syn::PathArguments::AngleBracketed(args) = &path.path.segments.last()?.arguments else {
        return None;
    };
    let mut types = args.args.iter().filter_map(|arg| match arg {
        syn::GenericArgument::Type(ty) => Some(ty),
        _ => None,
    });
    types.nth(at).cloned()
}

/// A pointer or a guard of the standard library that no value can be moved out of.
fn is_pointer(name: &str) -> bool {
    matches!(
        name,
        "Rc" | "Arc"
            | "Ref"
            | "RefMut"
            | "MutexGuard"
            | "RwLockReadGuard"
            | "RwLockWriteGuard"
            | "Cow"
            | "Pin"
            | "ManuallyDrop"
            | "LazyCell"
            | "LazyLock"
    )
}

/// The names an expression may use; including too many is harmless.
fn names_used(expr: &Expr) -> BTreeSet<String> {
    fn of(tokens: TokenStream, out: &mut BTreeSet<String>) {
        // A name after a single `.` is a field or a method.
        let mut dots = 0;
        for token in tokens {
            match token {
                TokenTree::Punct(punct) if punct.as_char() == '.' => {
                    dots += 1;
                    continue;
                }
                TokenTree::Ident(name) if dots != 1 => {
                    out.insert(name.to_string());
                }
                TokenTree::Group(group) => of(group.stream(), out),
                TokenTree::Literal(text) => {
                    if let Ok(text) = syn::parse_str::<syn::LitStr>(&text.to_string()) {
                        out.extend(names_in_format(&text.value()));
                    }
                }
                _ => {}
            }
            dots = 0;
        }
    }
    let mut all = BTreeSet::new();
    of(expr.to_token_stream(), &mut all);
    all
}

/// The expression that a statement destructures, if it evaluates it before anything else: it can
/// be moved into a variable before the statement.
fn first_scrutinee(stmt: &Stmt) -> Option<&Expr> {
    fn of_expr(expr: &Expr) -> Option<&Expr> {
        match expr {
            Expr::Match(choice) => Some(&choice.expr),
            Expr::If(branch) => match &*branch.cond {
                Expr::Let(guard) => Some(&guard.expr),
                _ => None,
            },
            _ => None,
        }
    }
    match stmt {
        Stmt::Local(local) => {
            let value = &*local.init.as_ref()?.expr;
            of_expr(value).or(Some(value))
        }
        Stmt::Expr(expr, _) => of_expr(expr),
        _ => None,
    }
}

/// Whether a pattern has a `ref mut` binding.
fn binds_ref_mut(pat: &Pat) -> bool {
    match pat {
        Pat::Ident(name) => name.by_ref.is_some() && name.mutability.is_some(),
        Pat::Paren(inner) => binds_ref_mut(&inner.pat),
        Pat::Type(inner) => binds_ref_mut(&inner.pat),
        Pat::Or(cases) => cases.cases.iter().any(binds_ref_mut),
        Pat::Tuple(tuple) => tuple.elems.iter().any(binds_ref_mut),
        Pat::TupleStruct(parts) => parts.elems.iter().any(binds_ref_mut),
        Pat::Struct(parts) => parts.fields.iter().any(|part| binds_ref_mut(&part.pat)),
        _ => false,
    }
}

/// The left side of a destructuring assignment as a pattern, in which each assigned place (`x.a`,
/// `*x`) is a name. `None` for a single place.
fn pattern_assigned(left: &Expr) -> Option<Pat> {
    fn name_places(left: &mut Expr) {
        match left {
            Expr::Tuple(tuple) => tuple.elems.iter_mut().for_each(name_places),
            Expr::Array(array) => array.elems.iter_mut().for_each(name_places),
            Expr::Call(call) => call.args.iter_mut().for_each(name_places),
            Expr::Struct(literal) => {
                let fields = literal.fields.iter_mut();
                fields.for_each(|field| name_places(&mut field.expr));
            }
            Expr::Paren(inner) => name_places(&mut inner.expr),
            Expr::Path(_) | Expr::Infer(_) | Expr::Range(_) => {}
            place => *place = syn::parse_quote_spanned!(place.span()=> place),
        }
    }
    match left {
        Expr::Paren(inner) => pattern_assigned(&inner.expr),
        Expr::Tuple(_) | Expr::Array(_) | Expr::Call(_) | Expr::Struct(_) => {
            let mut left = left.clone();
            name_places(&mut left);
            Pat::parse_single.parse2(left.to_token_stream()).ok()
        }
        _ => None,
    }
}

/// Whether a pattern is a binding of the whole value by value.
fn binds_by_value(pat: &Pat) -> bool {
    match pat {
        Pat::Ident(name) => name.by_ref.is_none(),
        Pat::Paren(inner) => binds_by_value(&inner.pat),
        _ => false,
    }
}

fn text_of(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Lit(syn::ExprLit {
            lit: syn::Lit::Str(text),
            ..
        }) => Some(text.value()),
        _ => None,
    }
}

/// The names that a format string captures from the enclosing scope: `"{COUNT:?}"`.
pub fn names_in_format(text: &str) -> Vec<String> {
    let text = text.replace("{{", "");
    let parts = text.split('{').skip(1);
    let names = parts.filter_map(|part| part.split(['}', ':']).next());
    names
        .filter(|name| syn::parse_str::<syn::Ident>(name).is_ok())
        .map(str::to_string)
        .collect()
}

fn idents(tokens: TokenStream, out: &mut Vec<Ident>) {
    for token in tokens {
        match token {
            TokenTree::Group(group) => idents(group.stream(), out),
            TokenTree::Ident(ident) => out.push(ident),
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{ReadOnly, read_only_macro};
    use crate::domain::code::RsfxCode;
    use crate::domain::effect_check::check_effects;
    use crate::domain::macro_args::STD_MACROS;
    use crate::domain::parser::parse_program;
    use crate::domain::seal_fields::takes_values;

    #[test]
    fn the_known_macros_take_values_and_borrow_as_listed() {
        let format = |at| Some(ReadOnly::Format(at));
        let of_std = [
            ("print", true, format(0)),
            ("println", true, format(0)),
            ("eprint", true, format(0)),
            ("eprintln", true, format(0)),
            ("format", true, format(0)),
            ("format_args", true, format(0)),
            ("panic", true, format(0)),
            ("todo", true, format(0)),
            ("unimplemented", true, format(0)),
            ("unreachable", true, format(0)),
            ("write", true, format(1)),
            ("writeln", true, format(1)),
            ("assert", true, format(1)),
            ("debug_assert", true, format(1)),
            ("assert_eq", true, format(2)),
            ("assert_ne", true, format(2)),
            ("debug_assert_eq", true, format(2)),
            ("debug_assert_ne", true, format(2)),
            ("dbg", true, None),
            ("vec", true, None),
            ("pin", true, None),
            ("addr_of", true, None),
            ("addr_of_mut", true, None),
            ("ready", true, None),
            ("matches", false, Some(ReadOnly::Pattern)),
        ];
        let others = [
            ("bail", false, format(0)),
            ("anyhow", false, format(0)),
            ("ensure", false, format(1)),
            ("stringify", false, None),
        ];
        let names: Vec<_> = STD_MACROS.iter().map(|known| known.name).collect();
        assert_eq!(names, of_std.map(|(name, ..)| name));
        for (name, values, read_only) in of_std.into_iter().chain(others) {
            assert_eq!(takes_values(name), values, "{name}");
            assert_eq!(read_only_macro(name), read_only, "{name}");
        }
    }

    /// The diagnostic codes reported for `fn f` with this header and body.
    fn codes(header: &str, body: &str) -> Vec<String> {
        let src = format!(
            r#"
#[linear]
struct Pass {{ h: u64 }}
#[effect]
trait Gate {{
    fn pass(&mut self, h: u64) -> Result<Pass, String>;
    fn raw(&mut self) -> Pass;
}}
#[effect]
trait Log {{ fn add(&mut self, p: Pass) -> u64; }}
#[effect]
trait Tick {{ fn t(&mut self); }}
#[effect]
trait Conn {{
    #[transition(Off -> On)]
    fn on(&mut self);
    #[transition(On -> Off)]
    fn off(&mut self);
}}
impl Pass {{
    fn spend(self) -> u64 {{ let Pass {{ h }} = self; h }}
    fn peek(&self) -> u64 {{ self.h }}
}}
fn spend(p: Pass) -> u64 {{ p.spend() }}
fn once() with {{ mut Tick[1] }} {{ Tick::t(); }}
fn some() with {{ mut Tick }} {{ Tick::t(); }}
fn f(k: bool, n: u8, p: Pass) {header}
{{
{body}
}}
"#
        );
        let diags = check_effects(&parse_program(&src).unwrap());
        diags.into_iter().map(|d| d.code.to_string()).collect()
    }

    /// On the default stack of a thread. The macro calls itself up to the maximum depth of an expanded
    /// body, each time in the code `step`, and the innermost code is found.
    #[test]
    fn code_of_macros_that_is_nested_to_the_maximum_does_not_overflow_the_stack() {
        for step in [
            "if k { X } else { 0u64 }",
            "match n { 0 => X, _ => 0u64 }",
            "{ let m = X; m }",
            "Some(X).map_or(0, |m| m)",
            "(|| X)()",
            "1u64.max(X)",
        ] {
            let mut largest = 0;
            for levels in 1..=60 {
                let step = step.replace('X', "deep!($($t)*)");
                let src = format!(
                    "macro_rules! deep {{ () => {{ {{ let _ = std::time::Instant::now(); 1u64 }} }}; (a $($t:tt)*) => {{ {step} }}; }}\n\
                     fn f(k: bool, n: u8) -> u64 with {{}} {{ deep!({}) }}\n",
                    "a ".repeat(levels)
                );
                let check = move || {
                    let found = check_effects(&parse_program(&src).unwrap());
                    found.into_iter().map(|one| one.message).collect::<String>()
                };
                let thread = std::thread::Builder::new().stack_size(2 << 20);
                let message = thread.spawn(check).unwrap().join().unwrap();
                assert!(message.contains("`Clock`"), "{step}: {message}");
                // The message names the function that the walk finds, and the macro if the call stays.
                if message.contains("calls function `std::time::Instant::now`") {
                    largest = levels;
                }
            }
            assert!((10..60).contains(&largest), "{step}: {largest}");
        }
    }

    fn all(header: &str, cases: &[(&str, &[&str])]) {
        for (body, expected) in cases {
            assert_eq!(codes(header, body), *expected, "{header}\n{body}");
        }
    }

    #[test]
    fn a_tuple_pattern_of_names_moves_the_whole_payload() {
        all(
            "-> u64",
            &[
                (
                    "let o = if k { Some((p, 1)) } else { spend(p); None }; \
                     match o { Some((q, m)) => spend(q) + m, _ => 0 }",
                    &[],
                ),
                (
                    "let o = if k { Some((p, 1)) } else { spend(p); None }; \
                     if let Some((q, m)) = o { spend(q) + m } else { 0 }",
                    &[],
                ),
                (
                    "let o = if k { Some((p, 1)) } else { spend(p); None }; \
                     match o { Some((q, m @ _)) => spend(q) + m, _ => 0 }",
                    &[],
                ),
                (
                    "let o = if k { Some((p, 1)) } else { spend(p); None }; \
                     match o { Some((q, 0 | _)) => spend(q), _ => 0 }",
                    &[],
                ),
                (
                    "let o = if k { Some((p, &n)) } else { spend(p); None }; \
                     match o { Some((q, &m)) => spend(q) + m, _ => 0 }",
                    &[],
                ),
                (
                    "let o = if k { Some((p, 1)) } else { spend(p); None }; \
                     match o { Some((q, 0)) => spend(q), _ => 0 }",
                    &["E0201"],
                ),
            ],
        );
    }

    #[test]
    fn a_linear_value_is_consumed_once_on_every_path() {
        all(
            "-> Result<u64, String> with { mut Gate, mut Log }",
            &[
                ("Ok(spend(p))", &[]),
                ("Ok(p.spend())", &[]),
                ("Ok(Log::add(p))", &[]),
                ("let q = p; Ok(spend(q))", &[]),
                ("let Pass { h } = p; Ok(h)", &[]),
                ("match n { 0 => Ok(spend(p)), _ => Ok(p.spend()) }", &[]),
                ("if k { return Ok(spend(p)); } Ok(p.spend())", &[]),
                ("let r = (p, 1); let (q, m) = r; Ok(spend(q) + m)", &[]),
                (
                    "let q = if k { p } else { spend(p); Gate::raw() }; Ok(spend(q))",
                    &[],
                ),
                ("let n = loop { break spend(p); }; Ok(n)", &[]),
                ("assert!(p.peek() > 0); panic!(\"no\")", &[]),
                // Borrowing it, dropping it and discarding it do not consume it.
                ("Ok(p.h)", &["E0201"]),
                ("Ok(p.peek())", &["E0201"]),
                ("let _ = p; Ok(1)", &["E0201"]),
                ("let q = &p; Ok(q.h)", &["E0201"]),
                ("drop(p); Ok(1)", &["E0201"]),
                ("println_free(\"p\"); /* p */ Ok(1)", &["E0201"]),
                ("let q = p; Ok(1)", &["E0201"]),
                (
                    "let p = spend(p); let q = Gate::raw(); { let q = 1; } Ok(p)",
                    &["E0201"],
                ),
                ("match n { 0 => Ok(spend(p)), _ => Ok(1) }", &["E0201"]),
                ("if k && n > 1 { spend(p); } Ok(1)", &["E0201"]),
                ("if k { return Ok(1); } Ok(spend(p))", &["E0201"]),
                ("let r = (p, 1); Ok(r.1)", &["E0201"]),
                (
                    "for _ in 0..n { let q = Gate::raw(); if k { continue; } spend(q); } Ok(spend(p))",
                    &["E0201"],
                ),
            ],
        );
    }

    #[test]
    fn a_linear_value_is_tracked_through_result_and_option() {
        all(
            "-> Result<u64, String> with { mut Gate, mut Log }",
            &[
                ("spend(p); let q = Gate::pass(1)?; Ok(spend(q))", &[]),
                (
                    "spend(p); match Gate::pass(1) { Ok(q) => Ok(spend(q)), Err(e) => Err(e) }",
                    &[],
                ),
                (
                    "spend(p); let r = Gate::pass(1); if let Ok(q) = r { spend(q); } Ok(1)",
                    &[],
                ),
                ("spend(p); Gate::pass(1).map(|q| spend(q))", &[]),
                (
                    "spend(p); let q = Gate::pass(1).map(|q| q)?; Ok(spend(q))",
                    &[],
                ),
                (
                    "spend(p); let q = Gate::pass(1).ok().ok_or_else(|| String::new())?; Ok(spend(q))",
                    &[],
                ),
                ("let r: Result<Pass, String> = Ok(p); Ok(spend(r?))", &[]),
                (
                    "spend(p); if let Err(e) = Gate::pass(1) { return Err(e); } Ok(1)",
                    &["E0201"],
                ),
                (
                    "spend(p); match Gate::pass(1) { Ok(_) => Ok(1), Err(e) => Err(e) }",
                    &["E0201"],
                ),
                ("spend(p); let r = Gate::pass(1); Ok(1)", &["E0201"]),
                ("spend(p); Gate::pass(1).map(|q| q.h)", &["E0201"]),
                ("spend(p); Ok(Gate::pass(1).is_ok() as u64)", &["E0201"]),
                (
                    "spend(p); while let Ok(q) = Gate::pass(1) { q.peek(); } Ok(1)",
                    &["E0201"],
                ),
            ],
        );
    }

    /// For bodies over the containers of the standard library, whether each drops a linear value.
    fn losses(mark: &str, bodies: &[&str]) -> Vec<bool> {
        let prelude = r#"
struct Green { n: u64 }
impl Green {
    fn spend(self) -> u64 { let Green { n } = self; n }
    fn peek(&self) -> u64 { self.n }
}
fn make(n: u64) -> Green { Green { n } }
fn gate(n: u64) -> Result<Green, String> { if n > 0 { Ok(Green { n }) } else { Err(String::new()) } }
fn write(g: Green) -> u64 { g.spend() }
fn write_all(all: Vec<Green>) -> u64 { let mut sum = 0; for g in all { sum += g.spend(); } sum }
fn refill(all: &mut Vec<Green>) { all.push(make(3)); }
fn peek_all(all: &[Green]) -> u64 { all.iter().map(|g| g.peek()).sum() }
enum Grounds { Green { green: Green, on: u64 }, Plain }
fn settle(g: Grounds) -> u64 {
    match g { Grounds::Green { green, .. } => green.spend(), Grounds::Plain => 0 }
}
fn settle_all(all: Vec<(Grounds, u64)>) -> u64 {
    let mut sum = 0;
    for (g, n) in all { sum += settle(g) + n; }
    sum
}
struct Bag { all: Vec<Green> }
"#;
        let of = |body: &&str| {
            let src = format!("{mark}{prelude}fn f(n: u64) -> Result<u64, String> {{ {body} }}");
            let diags = check_effects(&parse_program(&src).unwrap());
            assert!(
                diags
                    .iter()
                    .all(|diagnostic| diagnostic.code == RsfxCode::E0201),
                "{body}: {diags:?}"
            );
            !diags.is_empty()
        };
        bodies.iter().map(of).collect()
    }

    #[test]
    fn a_linear_value_is_not_dropped_in_a_container() {
        let bodies = [
            "let v = vec![make(1), make(2)]; Ok(1)",
            "let mut v = Vec::new(); v.push(make(1)); Ok(1)",
            "let mut v: Vec<Green> = Vec::new(); v.push(make(1)); Ok(v.len() as u64)",
            "let mut v = vec![make(1)]; v.pop(); Ok(write_all(v))",
            "let mut v = vec![make(1)]; if let Some(g) = v.pop() { g.peek(); } Ok(write_all(v))",
            "let mut v = vec![make(1)]; if let Some(g) = v.pop() { g.spend(); } Ok(1)",
            "let v = vec![make(1)]; for g in v { } Ok(1)",
            "let v = vec![make(1)]; for g in v { g.peek(); } Ok(1)",
            "let v = vec![make(1)]; for _ in v { } Ok(1)",
            "let v = vec![make(1)]; for g in v { g.spend(); if n > 1 { break; } } Ok(1)",
            "let v = vec![make(1)]; for g in v { g.spend(); if n > 1 { return Ok(2); } } Ok(1)",
            "let mut v = vec![make(1)]; v.clear(); Ok(1)",
            "let mut v = vec![make(1)]; v.truncate(1); Ok(write_all(v))",
            "let mut v = vec![make(1)]; v.retain(|g| g.peek() > 1); Ok(write_all(v))",
            "let a = [make(1), make(2)]; Ok(1)",
            "let a = [make(1), make(2)]; let [x, y] = a; Ok(x.spend())",
            "let b = Bag { all: vec![make(1)] }; Ok(1)",
            "let v = vec![make(1)]; let n = v.into_iter().map(|g| 1).sum::<u64>(); Ok(n)",
            "let v = vec![make(1)]; let n = v.into_iter().map(|g| g.peek()).sum::<u64>(); Ok(n)",
            "let v = vec![make(1)]; let v: Vec<_> = v.into_iter().filter(|g| g.peek() > 1).collect(); Ok(write_all(v))",
            "let v = vec![make(1)]; Ok(v.into_iter().take(1).map(|g| g.spend()).sum())",
            "let v = vec![make(1)]; v.into_iter().for_each(drop); Ok(1)",
            "let v = vec![make(1)]; let g = v.into_iter().next(); Ok(g.map(|g| g.spend()).unwrap_or(0))",
            "let v = vec![make(1)]; Ok(v.into_iter().count() as u64)",
            "let v: Vec<Green> = (0..n).map(|n| make(n)).collect(); Ok(1)",
            "let v = (0..n).map(|n| make(n)).collect::<Vec<_>>(); Ok(1)",
            "let v = (0..n).map(|n| gate(n)).collect::<Result<Vec<_>, _>>()?; Ok(1)",
            "let mut m = HashMap::new(); m.insert(1u64, make(1)).map(|g| g.spend()); Ok(1)",
            "let mut m: BTreeMap<u64, Green> = BTreeMap::new(); m.insert(1, make(1)); Ok(m.into_values().map(|g| g.spend()).sum())",
            "let mut q = VecDeque::new(); q.push_back(make(1)); q.pop_front(); Ok(1)",
            "let v = Some(vec![make(1)]); Ok(1)",
            "let mut v = Vec::new(); for k in 0..n { if k > 5 { return Ok(1); } v.push(make(k)); } Ok(write_all(v))",
            "let mut v: Vec<Green> = Vec::new(); refill(&mut v); Ok(1)",
            "let v = vec![make(1)]; drop(v); Ok(1)",
            "let v = vec![make(1)]; let _ = v; Ok(1)",
            "let (k, g) = match n { 0 => (1, None), _ => (2, Some(make(1))) }; Ok(k)",
            "let (k, g) = match n { 0 => (1, Some(make(1))), _ => (2, None) }; Ok(k)",
            "let v = vec![Some(make(1)), None]; for g in v { if n > 3 { if let Some(g) = g { g.spend(); } } } Ok(1)",
            "let gs = vec![Some(make(1))]; let s = gs.into_iter().map(|g| match g { Some(_) => (Grounds::Plain, 1), None => (Grounds::Plain, 2) }).collect(); Ok(settle_all(s))",
            "let gs = vec![make(1)]; let s: Vec<_> = gs.into_iter().zip([1u64, 2]).map(|(g, on)| (Grounds::Green { green: g, on }, on)).collect(); Ok(1)",
            "let mut v = vec![make(1)]; v = Vec::new(); Ok(1)",
            "let v = vec![make(1)]; let w = v.into_iter().rev().enumerate(); Ok(1)",
            "let mut last: Option<Green> = None; for k in 0..n { last = Some(make(k)); } Ok(last.map(|g| g.spend()).unwrap_or(0))",
            "let mut v = vec![make(1)]; let w = std::mem::take(&mut v); Ok(1)",
            "let mut v = vec![make(1)]; let mut w = vec![make(2)]; v.append(&mut w); Ok(1)",
            "let mut v = vec![make(1)]; for g in v.drain(..) { } Ok(1)",
            "let mut v = vec![make(1)]; if v.is_empty() { return Ok(1); } Ok(2)",
        ];
        for (body, lost) in bodies.iter().zip(losses("#[linear(or_error)]", &bodies)) {
            assert!(lost, "not reported: {body}");
        }
    }

    #[test]
    fn a_container_whose_linear_values_are_all_used_is_fine() {
        let bodies = [
            "Ok(write_all(vec![make(1), make(2)]))",
            "let mut v = Vec::new(); v.push(make(1)); Ok(write_all(v))",
            "let v: Vec<Green> = Vec::new(); Ok(1)",
            "let mut v = vec![make(1)]; while let Some(g) = v.pop() { g.spend(); } Ok(1)",
            "let mut v = vec![make(1)]; loop { match v.pop() { Some(g) => { g.spend(); } None => break } } Ok(1)",
            "let mut v = vec![make(1)]; loop { let Some(g) = v.pop() else { break; }; g.spend(); } Ok(1)",
            "let v = vec![make(1)]; let mut it = v.into_iter(); while let Some(g) = it.next() { g.spend(); } Ok(1)",
            "let v = vec![make(1)]; for g in v { g.spend(); } Ok(1)",
            "let v = vec![make(1)]; for g in v { if g.peek() > 1 { g.spend(); continue; } g.spend(); } Ok(1)",
            "let v = vec![make(1)]; for g in v { g.spend(); gate(n)?.spend(); } Ok(1)",
            "let v = vec![make(1)]; Ok(v.into_iter().map(|g| g.spend()).sum())",
            "let v = vec![make(1)]; Ok(v.into_iter().map(write).sum())",
            "let v = vec![make(1)]; v.into_iter().for_each(|g| { g.spend(); }); Ok(1)",
            "let v = vec![make(1)]; let s = peek_all(&v); Ok(write_all(v) + s)",
            "let v = vec![make(1)]; for g in &v { g.peek(); } for g in v.iter() { g.peek(); } Ok(write_all(v))",
            "let v = vec![make(1)]; let k = v.iter().filter(|g| g.peek() > 1).count(); Ok(write_all(v) + k as u64)",
            "let v = vec![make(1)]; let k = v.first().map(|g| g.peek()).unwrap_or(0); Ok(write_all(v) + k)",
            "let a = [make(1), make(2)]; let [x, y] = a; Ok(x.spend() + y.spend())",
            "let b = Bag { all: vec![make(1)] }; let Bag { all } = b; Ok(write_all(all))",
            "let v = (0..n).map(|n| gate(n)).collect::<Result<Vec<_>, _>>()?; Ok(write_all(v))",
            "let v: Result<Vec<Green>, String> = (0..n).map(gate).collect(); Ok(write_all(v?))",
            "let v: Vec<Green> = (0..n).map(|n| make(n)).collect(); Ok(write_all(v))",
            "let v = vec![make(1), make(2)]; let (a, b): (Vec<_>, Vec<_>) = v.into_iter().partition(|g| g.peek() > 1); Ok(write_all(a) + write_all(b))",
            "let mut v: Vec<Green> = Vec::new(); for k in 0..n { v.push(make(k)); } if v.is_empty() { return Ok(0); } Ok(write_all(v))",
            "let mut v: Vec<Green> = Vec::new(); for k in 0..n { v.push(make(k)); } if v.len() == 0 { return Ok(0); } Ok(write_all(v))",
            "let mut v: Vec<Green> = Vec::new(); for k in 0..n { v.push(gate(k)?); } if !v.is_empty() { return Ok(write_all(v)); } Ok(0)",
            "let mut m: BTreeMap<u64, Green> = BTreeMap::new(); if let Some(old) = m.insert(1, make(1)) { old.spend(); } Ok(m.into_values().map(|g| g.spend()).sum())",
            "let mut m: HashMap<u64, Green> = HashMap::new(); for (_, g) in m { g.spend(); } Ok(1)",
            "let mut q = VecDeque::new(); q.push_back(make(1)); while let Some(g) = q.pop_front() { g.spend(); } Ok(1)",
            "let gs = vec![Some(make(1)), None]; let s = gs.into_iter().zip([1u64, 2]).map(|(g, on)| { let g = match g { Some(green) => Grounds::Green { green, on }, None => Grounds::Plain }; (g, on) }).collect(); Ok(settle_all(s))",
            "let a = [Grounds::Green { green: make(1), on: 1 }, Grounds::Plain]; let s: Vec<_> = a.into_iter().zip([1u64, 2]).collect(); Ok(settle_all(s))",
            "let mut v = vec![make(1)]; let w = std::mem::take(&mut v); Ok(write_all(w))",
            "let mut v = vec![make(1)]; let mut w = vec![make(2)]; v.append(&mut w); Ok(write_all(v))",
            "let mut v = vec![make(1)]; let mut s = 0; for g in v.drain(..) { s += g.spend(); } Ok(s)",
            "let mut v = vec![make(1)]; v.sort_by_key(|g| g.peek()); v.reverse(); let g = v.remove(0); Ok(g.spend() + write_all(v))",
            "let mut v = vec![make(1)]; v.extend((0..n).map(make)); Ok(write_all(v))",
            "let v = vec![make(1)]; let w = vec![make(2)]; Ok(v.into_iter().chain(w).map(|g| g.spend()).sum())",
            "let v = vec![Some(make(1)), None]; Ok(v.into_iter().flatten().map(|g| g.spend()).sum())",
            "let v = vec![make(1)]; Ok(v.into_iter().fold(0, |s, g| s + g.spend()))",
            "let v = vec![make(1)]; let w: Vec<(usize, Green)> = v.into_iter().enumerate().collect(); let mut s = 0; for (i, g) in w { s += g.spend() + i as u64; } Ok(s)",
            "let v = vec![make(1)]; v.into_iter().try_for_each(|g| { let n = g.spend(); if n > 5 { Err(\"much\".to_string()) } else { Ok(()) } })?; Ok(1)",
            "let mut last: Option<Green> = None; if n > 1 { last = Some(make(1)); } if let Some(g) = last { g.spend(); } Ok(1)",
            "let mut v = Vec::new(); refill(&mut v); Ok(write_all(v))",
            "let b = Box::new(make(1)); let g = *b; Ok(g.spend())",
            "let v = vec![make(1)]; let v = Some(v); match v { Some(v) => Ok(write_all(v)), None => Ok(0) }",
            "let v = vec![make(1)]; let mut it = v.into_iter().peekable(); let mut s = 0; while let Some(g) = it.next() { if it.peek().is_some() { s += 1; } s += g.spend(); } Ok(s)",
            "let ns = vec![1u64, 2]; for k in ns { if k > 1 { break; } } let t: Vec<u64> = (0..n).filter(|k| *k > 1).take(2).collect(); Ok(t.len() as u64)",
            "let v = vec![(1u64, make(1))]; let m: BTreeMap<u64, Green> = v.into_iter().collect(); let mut s = 0; for (k, g) in m { s += k + g.spend(); } Ok(s)",
            "let v = vec![make(1)]; let g = &v[0]; let k = g.peek() + v[0].peek(); Ok(k + write_all(v))",
        ];
        for (body, lost) in bodies.iter().zip(losses("#[linear(or_error)]", &bodies)) {
            assert!(!lost, "reported: {body}");
        }
    }

    #[test]
    fn an_error_does_not_excuse_what_a_container_of_strict_linear_values_drops() {
        let bodies = [
            "let v = vec![make(1)]; for g in v { g.spend(); gate(n)?.spend(); } Ok(1)",
            "let v = vec![make(1)]; for g in v { g.spend(); } Ok(1)",
        ];
        assert_eq!(losses("#[linear]", &bodies), [true, false]);
        assert_eq!(losses("#[linear(or_error)]", &bodies), [false, false]);
    }

    #[test]
    fn a_grade_counts_executed_calls_not_written_ones() {
        all(
            "-> Result<u64, String> with { mut Tick[1] }",
            &[
                (
                    "spend(p); if k { Tick::t(); } else { Tick::t(); } Ok(1)",
                    &[],
                ),
                (
                    "spend(p); if k { return Err(String::new()); } once(); Ok(1)",
                    &[],
                ),
                (
                    "spend(p); if k { Tick::t(); Ok(1) } else { Err(String::new()) }",
                    &[],
                ),
                ("spend(p); loop { Tick::t(); break; } Ok(1)", &[]),
                ("spend(p); Ok(1)", &["E0301"]),
                ("spend(p); if k { Tick::t(); } Ok(1)", &["E0301"]),
                (
                    "spend(p); if k { return Ok(0); } Tick::t(); Ok(1)",
                    &["E0301"],
                ),
                ("spend(p); for _ in 0..n { Tick::t(); } Ok(1)", &["E0301"]),
                (
                    "spend(p); loop { once(); if k { break; } } Ok(1)",
                    &["E0301"],
                ),
                (
                    "spend(p); loop { if k { return Err(String::new()); } Tick::t(); }",
                    &["E0301"],
                ),
                ("spend(p); some(); Ok(1)", &["E0301"]),
                (
                    "spend(p); let go = || Tick::t(); go(); go(); Ok(1)",
                    &["E0301"],
                ),
            ],
        );
    }

    #[test]
    fn a_macro_that_returns_an_error_is_an_error_exit() {
        all(
            "-> Result<u64, String> with { mut Gate }",
            &[
                ("bail!(\"no\");", &["E0201"]),
                ("ensure!(k, \"no\"); Ok(spend(p))", &["E0201"]),
                ("panic!(\"no\");", &[]),
                // Code after `bail!` is unreachable; code after `ensure!` runs.
                ("spend(p); bail!(\"no\"); let q = Gate::raw(); Ok(1)", &[]),
                (
                    "spend(p); ensure!(k, \"no\"); let q = Gate::raw(); Ok(1)",
                    &["E0201"],
                ),
            ],
        );
        all(
            "-> Result<u64, String> with { mut Tick[1] }",
            &[
                ("spend(p); bail!(\"no\");", &[]),
                ("spend(p); panic!(\"no\");", &[]),
                ("spend(p); Tick::t(); Tick::t(); bail!(\"no\");", &["E0301"]),
                ("spend(p); Tick::t(); Tick::t(); panic!(\"no\");", &[]),
                (
                    "spend(p); Tick::t(); Tick::t(); ensure!(k, \"no\"); panic!(\"no\");",
                    &["E0301"],
                ),
            ],
        );
    }

    #[test]
    fn an_indexed_effect_agrees_where_paths_join() {
        all(
            "-> Result<u64, String> with { mut Conn(Off -> On) }",
            &[
                (
                    "spend(p); match n { 0 => Conn::on(), _ => Conn::on() } Ok(1)",
                    &[],
                ),
                (
                    "spend(p); if k { return Err(String::new()); } Conn::on(); Ok(1)",
                    &[],
                ),
                (
                    "spend(p); for _ in 0..n { Conn::on(); Conn::off(); } Conn::on(); Ok(1)",
                    &[],
                ),
                (
                    "spend(p); match n { 0 => Conn::on(), _ => {} } Ok(1)",
                    &["E0302"],
                ),
                (
                    "spend(p); if k { return Ok(0); } Conn::on(); Ok(1)",
                    &["E0302"],
                ),
                ("spend(p); for _ in 0..n { Conn::on(); } Ok(1)", &["E0302"]),
                ("spend(p); Conn::on(); Conn::on(); Ok(1)", &["E0302"]),
            ],
        );
    }

    #[test]
    fn effects_hidden_in_a_macro_are_reported() {
        all(
            "-> Result<u64, String> with { mut Tick }",
            &[
                ("spend(p); assert_eq!({ Tick::t(); 1 }, 1); Ok(1)", &[]),
                (
                    "spend(p); assert!(matches!(n, 1 | 2 if k)); Ok(vec![0; 3].len() as u64)",
                    &[],
                ),
                ("spend(p); custom!(a => Tick::t()); Ok(1)", &["E0107"]),
                ("custom!(a => p); Ok(spend(p))", &["E0107"]),
            ],
        );
    }

    #[test]
    fn a_name_is_ambiguous_when_effects_differ() {
        let src = |receiver: &str| {
            format!(
                r#"
#[effect]
trait Clock {{ fn now(&self) -> u64; }}
struct A;
struct B;
impl A {{ fn step(&self) -> u64 with {{ Clock }} {{ Clock::now() }} }}
impl B {{ fn step(&self) -> u64 {{ 1 }} }}
fn pure(b: &B, all: &[B]) -> u64 with {{}} {{ {receiver}.step() }}
"#
            )
        };
        let codes = |receiver: &str| -> Vec<String> {
            check_effects(&parse_program(&src(receiver)).unwrap())
                .into_iter()
                .map(|d| d.code.to_string())
                .collect()
        };
        assert!(codes("b").is_empty());
        assert!(codes("all[0]").is_empty());
        assert_eq!(codes("made_elsewhere()"), ["E0105"]);
    }

    /// Whether a violation of `with {}` is reported for a body with these parameters.
    fn uses_the_log(params: &str, body: &str) -> bool {
        let src = format!(
            r#"
#[effect]
trait Log {{ fn record(&self, n: u64) -> u64; fn len(&self) -> usize; }}
struct Disk {{ n: u64 }}
impl Log for Disk {{ fn record(&self, n: u64) -> u64 {{ self.n + n }} fn len(&self) -> usize {{ 1 }} }}
struct Plain {{ n: u64 }}
impl Plain {{
    fn record(&self, n: u64) -> u64 {{ self.n + n }}
    fn len(&self) -> usize {{ 2 }}
    fn all(&self) -> Vec<u64> {{ vec![self.n] }}
}}
struct Holder {{ disks: Vec<Disk>, by: BTreeMap<u64, Disk>, one: Disk, plains: Vec<Plain> }}
fn disks() -> Vec<Disk> {{ vec![Disk {{ n: 1 }}] }}
fn f({params}) -> u64 with {{}} {{ {body} }}
"#
        );
        let diags = check_effects(&parse_program(&src).unwrap());
        assert!(
            diags
                .iter()
                .all(|diagnostic| diagnostic.code == RsfxCode::E0101),
            "{body}: {diags:?}"
        );
        !diags.is_empty()
    }

    #[test]
    fn a_handler_is_found_inside_another_expression() {
        let cases = [
            (r#"disks: &[Disk]"#, r#"disks[0].record(1)"#),
            (r#"disks: &Vec<Disk>"#, r#"disks[0].record(1)"#),
            (
                r#"disks: Vec<Disk>"#,
                r#"let mut s = 0; for d in &disks { s += d.record(1); } s"#,
            ),
            (
                r#"disks: Vec<Disk>"#,
                r#"disks.iter().map(|d| d.record(1)).sum()"#,
            ),
            (
                r#"disks: Vec<Disk>"#,
                r#"disks.first().map(|d| d.record(1)).unwrap_or(0)"#,
            ),
            (
                r#"disks: Vec<Disk>"#,
                r#"if let Some(d) = disks.get(0) { d.record(1) } else { 0 }"#,
            ),
            (
                r#"disks: [Disk; 2]"#,
                r#"let [a, b] = disks; a.record(1) + b.record(2)"#,
            ),
            (r#"h: &Holder"#, r#"h.disks[0].record(1)"#),
            (r#"h: &Holder"#, r#"h.one.record(1)"#),
            (
                r#"h: &Holder"#,
                r#"h.by.values().map(|d| d.record(1)).sum()"#,
            ),
            (
                r#"h: &Holder"#,
                r#"h.by.get(&1).map(|d| d.record(1)).unwrap_or(0)"#,
            ),
            (
                r#"n: u64"#,
                r#"let all = vec![Disk { n }]; all[0].record(1)"#,
            ),
            (r#"n: u64"#, r#"disks()[0].record(n)"#),
            (
                r#"n: u64"#,
                r#"let mut v = Vec::new(); v.push(Disk { n }); v[0].record(1)"#,
            ),
            (
                r#"n: u64"#,
                r#"let d = disks().into_iter().next().unwrap(); d.record(n)"#,
            ),
            (
                r#"n: u64"#,
                r#"disks().iter().map(|d| d.len() as u64).sum()"#,
            ),
            (r#"all: &[Box<dyn Log>]"#, r#"all[0].record(1)"#),
            (
                r#"all: &[&dyn Log]"#,
                r#"all.iter().map(|l| l.record(1)).sum()"#,
            ),
            (r#"all: &[Rc<Disk>]"#, r#"all[0].record(1)"#),
            (
                r#"all: &[Arc<dyn Log>]"#,
                r#"for l in all { l.record(1); } 1"#,
            ),
            (r#"d: Rc<Disk>"#, r#"d.record(1)"#),
            (r#"d: &(u64, Disk)"#, r#"d.1.record(1)"#),
            (
                r#"all: &[(u64, Disk)]"#,
                r#"all.iter().map(|(n, d)| d.record(*n)).sum()"#,
            ),
            (
                r#"all: &[Option<Disk>]"#,
                r#"all.iter().flatten().map(|d| d.record(1)).sum()"#,
            ),
            (
                r#"n: u64"#,
                r#"let d = if n > 1 { &Disk { n } } else { &Disk { n: 2 } }; d.record(n)"#,
            ),
            (
                r#"all: impl Iterator<Item = Disk>"#,
                r#"let mut s = 0; for d in all { s += d.record(1); } s"#,
            ),
            (r#"c: &RefCell<Disk>"#, r#"c.borrow().record(1)"#),
            ("m: &Mutex<Disk>", "m.lock().unwrap().record(1)"),
        ];
        for (params, body) in cases {
            assert!(
                uses_the_log(params, body),
                "not reported: ({params}) {body}"
            );
        }
    }

    #[test]
    fn a_method_of_the_same_name_on_a_non_handler_is_fine() {
        let cases = [
            (r#"all: &[Plain]"#, r#"all[0].record(1)"#),
            (
                r#"all: &[Plain]"#,
                r#"all.iter().map(|p| p.record(1)).sum()"#,
            ),
            (r#"all: &[Plain]"#, r#"all[0].len() as u64"#),
            (r#"all: &[Disk]"#, r#"all.len() as u64"#),
            (r#"all: &[Disk]"#, r#"all.iter().map(|d| d.n).sum()"#),
            (
                r#"h: &Holder"#,
                r#"h.disks.len() as u64 + h.by.len() as u64"#,
            ),
            (
                r#"h: &Holder"#,
                r#"h.plains.iter().map(|p| p.len() as u64).sum()"#,
            ),
            (r#"h: &Holder"#, r#"h.plains[0].all().len() as u64"#),
            (
                r#"s: &[String]"#,
                r#"s[0].len() as u64 + s.iter().map(|s| s.len() as u64).sum::<u64>()"#,
            ),
            (
                r#"s: &str"#,
                r#"s.split(',').map(|s| s.len() as u64).sum()"#,
            ),
            (
                r#"all: &[Vec<Disk>]"#,
                r#"all.iter().map(|v| v.len() as u64).sum()"#,
            ),
            (
                r#"all: &[Option<Disk>]"#,
                r#"all.iter().filter(|d| d.is_some()).count() as u64"#,
            ),
            (
                r#"m: &HashMap<String, Vec<u64>>"#,
                r#"m.values().map(|v| v.len() as u64).sum()"#,
            ),
        ];
        for (params, body) in cases {
            assert!(!uses_the_log(params, body), "reported: ({params}) {body}");
        }
    }

    #[test]
    fn a_method_behind_a_deref_is_still_found_by_its_name() {
        let src = r#"
struct Inner;
impl Inner { fn read_it(&self) -> String with { FS } { std::fs::read_to_string("x").unwrap() } }
struct Outer { inner: Inner }
impl std::ops::Deref for Outer { type Target = Inner; fn deref(&self) -> &Inner { &self.inner } }
fn f(all: &[Outer]) -> String with {} { all[0].read_it() }
"#;
        let diags = check_effects(&parse_program(src).unwrap());
        assert_eq!(
            diags
                .into_iter()
                .map(|d| d.code.to_string())
                .collect::<Vec<_>>(),
            ["E0101"]
        );
    }

    #[test]
    fn a_misplaced_using_or_with_closure_is_reported() {
        let header = "-> u64 with { mut Tick }";
        all(
            header,
            &[
                ("let go = with || Tick::t(); spend(p)", &["E0108"]),
                ("using Tack = 1; spend(p)", &["E0106"]),
            ],
        );
    }

    #[test]
    fn passing_std_io_resource_to_external_function_requires_effect() {
        let refused_fn = r#"
use std::fs::File;
fn dump(file: &mut File) with {} { serde_json::to_writer(file, &1); }
"#;
        let diags = check_effects(&parse_program(refused_fn).unwrap());
        assert_eq!(
            diags
                .into_iter()
                .map(|d| d.code.to_string())
                .collect::<Vec<_>>(),
            ["E0101"]
        );

        let allowed_fn = r#"
use std::fs::File;
fn dump(file: &mut File) with { FS } { serde_json::to_writer(file, &1); }
"#;
        let diags = check_effects(&parse_program(allowed_fn).unwrap());
        assert!(diags.is_empty(), "{diags:?}");

        let refused_method = r#"
use std::fs::File;
fn dump(w: &ext::Writer, file: &mut File) with {} { w.write_to(file); }
"#;
        let diags = check_effects(&parse_program(refused_method).unwrap());
        assert_eq!(
            diags
                .into_iter()
                .map(|d| d.code.to_string())
                .collect::<Vec<_>>(),
            ["E0101"]
        );

        let wrapper_ctor = r#"
use std::fs::File;
use std::io::BufWriter;
fn wrap(file: File) -> BufWriter<File> with {} { BufWriter::new(file) }
"#;
        let diags = check_effects(&parse_program(wrapper_ctor).unwrap());
        assert!(diags.is_empty(), "{diags:?}");
    }
}
