//! One walk over a function body along its control flow. It says how often each effect is used,
//! which state an indexed effect is in, what became of every linear value, and what each call
//! means; the lowering edits the source by the last of these.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::ops::Range;

use anyhow::Result;
use proc_macro2::{Span, TokenStream, TokenTree};
use quote::ToTokens;
use syn::parse::{ParseStream, Parser};
use syn::punctuated::Punctuated;
use syn::spanned::Spanned;
use syn::{Expr, Pat, Stmt};

use crate::domain::ast::{
    About, Diagnostic, Effect, EffectGrade, EffectSet, EffectSpec, FnDecl, StateTransition,
};
use crate::domain::body::{Body, parse_body};
use crate::domain::cfg;
use crate::domain::code::RsfxCode;
use crate::domain::leaving::{Leaves, leaves};
use crate::domain::pattern::{field_at, is_plain, is_rest, takes_any};
use crate::domain::spent::{Spent, Step, Use};
use crate::domain::std_effects::{io_function, outside, outside_effect, static_effect};
use crate::domain::symbols::{
    ARRAY, Callee, FnSig, Found, Hidden, Imports, Open, Placed, Receiver, Symbols, Taker, Ty,
    any_of, is_console_macro, names_of, names_of_expr, params_of, static_type, thread_locals,
};
use crate::domain::types::{
    self, Copies, Reading, added, copies, is_container, is_filling, is_iterator, round,
};

/// A piece of the body's text and what it becomes in Rust. The key is the range of the piece and
/// the byte the edit is about (`0`: about none, as of a capability): the same edit, made again in
/// the second walk of a loop, replaces itself, and different ones at one place stand in the order
/// of the source.
pub type Edits = BTreeMap<(usize, usize, usize), String>;

pub struct Analysis {
    pub diagnostics: Vec<Diagnostic>,
    pub edits: Edits,
    /// What moves a linear struct out where it is taken apart: for Rust, a pattern that binds only
    /// what is `Copy` moves nothing, and the value could be used again. The value is held up to
    /// the end of the block, so that its `Drop` does not run at once:
    ///
    /// ```text
    /// let T { id } = t;       let __rsfx_taken = t; let T { id } = __rsfx_taken;
    /// go(match t { .. })      go(match { t } { .. })      no statement to stand before
    /// ```
    ///
    /// Inside of another pattern, only the way on which that one matched may move anything, so
    /// the pattern of the struct receives the value itself, and the body takes it apart. The
    /// number is the byte where that pattern starts:
    ///
    /// ```text
    /// let n = match t { Some(T { id }) => id, None => 0 };
    /// let __rsfx_held24; let n = match t { Some(__rsfx_taken24 @ T { id: _ }) => { __rsfx_held24 = __rsfx_taken24; let T { id } = __rsfx_held24; id }, None => 0 };
    /// ```
    ///
    /// These hold for the Rust that is passed on, too.
    pub moves: Edits,
}

pub fn analyze(placed: &Placed<'_>, symbols: &Symbols) -> Result<Analysis> {
    let func = &*placed.func;
    let body = parse_body(&func.body, func.body_span.line)?;
    let mut available = func.effects.clone();
    for using in body.usings.values() {
        available.insert_mut(symbols.used_as(&using.name), using.is_mut);
    }
    let mut walk = Walk {
        func,
        module: &placed.module,
        owner: placed.owner.as_deref(),
        symbols,
        body: &body,
        available,
        handed: symbols.handed(placed),
        open: symbols.open_effects(func, &placed.module),
        less: BTreeMap::new(),
        closure_params: BTreeSet::new(),
        bounds: placed.bounds.clone(),
        free: placed.handles.is_some(),
        in_async: false,
        lowered: placed.lowered,
        local_uses: Vec::new(),
        local_statics: Vec::new(),
        local_macros: BTreeMap::new(),
        state: State::start(func),
        loops: Vec::new(),
        floor: None,
        exits: Vec::new(),
        next_var: 0,
        settled: BTreeSet::new(),
        said_spent: BTreeSet::new(),
        left: Vec::new(),
        diverged: BTreeSet::new(),
        diagnostics: Vec::new(),
        lacks: Vec::new(),
        edits: Edits::new(),
        moves: Edits::new(),
        statements_of: BTreeMap::new(),
        cfgs: BTreeMap::new(),
        reading: read(placed, symbols),
        behind_ref: false,
        frames: Vec::new(),
        is_value: placed.nameless,
        inner_fns: Vec::new(),
    };
    walk.function();
    let covers = |held: &Effect, effect: &Effect| held != effect && walk.covers(held, effect);
    let diagnostics = said_once(walk.diagnostics.clone(), &walk.lacks, covers);
    Ok(Analysis {
        diagnostics,
        edits: walk.edits,
        moves: walk.moves,
    })
}

/// One missing word in a `with` is one mistake, however many lines need it: it is said where it
/// is needed first, and only for the effect that brings the others with it. `lacks` has the
/// effect each such diagnostic is about.
fn said_once(
    said: Vec<Diagnostic>,
    lacks: &[(Diagnostic, Effect)],
    covers: impl Fn(&Effect, &Effect) -> bool,
) -> Vec<Diagnostic> {
    let about = |one: &Diagnostic| {
        lacks
            .iter()
            .find(|(said, _)| said == one)
            .map(|(_, effect)| effect.clone())
    };
    let about: Vec<Option<Effect>> = said.iter().map(about).collect();
    // The first that says it, for each.
    let first = |at: usize| {
        let effect = about[at].as_ref()?;
        let same = |other: &usize| said[*other].code == said[at].code;
        let mut all = (0..said.len())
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
    let mut kept: Vec<Option<Diagnostic>> = said.iter().cloned().map(Some).collect();
    for at in 0..said.len() {
        if let Some(first) = first(at) {
            lines.entry(first).or_default().insert(said[at].line);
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

/// The types in the body, for what the walk does not know: it stops where a container begins.
pub fn read(placed: &Placed<'_>, symbols: &Symbols) -> Reading {
    types::read_placed(placed, &types::uses_in(&placed.func), symbols, symbols)
}

/// How often an effect was used: at least `min`, at most `max` times (`None`: no bound).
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

    fn say(self) -> String {
        match self.max {
            Some(max) if max == self.min => format!("{max} time(s)"),
            Some(max) => format!("{} to {max} time(s)", self.min),
            None => "an unbounded number of times".to_string(),
        }
    }
}

/// How `require` says that a capability is lent, and not called.
const LOAN: &str = "lends";
/// That an operation is called on its capability.
const OPERATION: &str = "effect operation";
/// That a function is called that is handed the capability.
const GIVEN: &str = "given";
/// And that a port it holds as a value is given to someone else.
const HAND_ON: &str = "passes on";

/// That a `static` is used that may change.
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
    /// On some ways here it does, on others it was consumed.
    Maybe,
}

#[derive(Debug, Clone)]
struct Var {
    id: usize,
    name: String,
    ty: Option<Ty>,
    line: usize,
    holds: Holds,
    /// What patterns took apart of it on some way here, where Rust was not told: rustc lets it
    /// be used again, so the walk refuses that.
    spent: BTreeSet<Spent>,
}

#[derive(Debug, Clone)]
struct State {
    reachable: bool,
    vars: Vec<Var>,
    usage: Usage,
    index: BTreeMap<Effect, String>,
}

impl State {
    fn start(func: &FnDecl) -> Self {
        Self {
            reachable: true,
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
    label: Option<String>,
    is_block: bool,
    base: usize,
    breaks: Vec<State>,
    continues: Vec<State>,
    ty: Option<Ty>,
    /// The variable that stands for the linear values a `for` has not come to yet.
    rest: Option<usize>,
}

/// The name of that variable.
const REST: &str = "{rest}";

/// A way out of the function.
struct Exit {
    usage: Usage,
    index: BTreeMap<Effect, String>,
    is_error: bool,
}

/// Where the value of an expression is.
#[derive(Debug, Clone, Copy)]
enum Place {
    Var(usize),
    /// In something else (a field, behind a reference): reading it takes nothing.
    Inside,
    /// Nowhere yet: it is dropped if nothing takes it.
    Temp,
}

/// What a closure is called with, as far as its caller tells.
#[derive(Default, Clone)]
struct ClosureHint {
    param: Option<Ty>,
    /// The capabilities a `with |..|` closure gets.
    capabilities: Option<Vec<Given>>,
    is_unclear: bool,
}

/// A capability a call hands on, as it is called here.
#[derive(Debug, Clone)]
struct Given {
    effect: Effect,
    is_mut: bool,
    /// The callee takes it as a type parameter: it gets it as it is.
    is_open: bool,
}

struct Walk<'a> {
    func: &'a FnDecl,
    module: &'a str,
    owner: Option<&'a str>,
    symbols: &'a Symbols,
    body: &'a Body,
    available: EffectSet,
    /// The effects of the ports it is handed as ordinary arguments (it has no `with`).
    handed: BTreeSet<Effect>,
    /// Its own type parameters that are effects.
    open: Open,
    /// In a `with |..|` closure: the capabilities it does not have there, since whoever calls it
    /// holds them, with what it is given in place of each.
    less: BTreeMap<Effect, Effect>,
    /// The parameters that are closures: they are called with the function's capabilities.
    closure_params: BTreeSet<String>,
    /// The trait each type parameter is bound by.
    bounds: HashMap<String, Ty>,
    /// In a handler: any effect may happen here.
    free: bool,
    /// In an `async` block or closure: a thread that waits here holds up other tasks.
    in_async: bool,
    /// Whether rsfx lowers it: a capability it uses is a parameter, which it must have.
    lowered: bool,
    /// The `use`s of the blocks around, the innermost last.
    local_uses: Vec<Imports>,
    /// The `static`s and `const`s of the blocks around, the innermost last, with whether they
    /// are state that changes.
    local_statics: Vec<HashMap<String, bool>>,
    /// What the `macro_rules!` of the body may do.
    local_macros: BTreeMap<String, TokenStream>,
    state: State,
    loops: Vec<Loop>,
    /// Inside a closure: the first of its variables. `return` and `?` leave only the closure.
    floor: Option<usize>,
    exits: Vec<Exit>,
    next_var: usize,
    /// The variables something was said about already.
    settled: BTreeSet<usize>,
    /// The indexed effects something was said about already.
    diverged: BTreeSet<Effect>,
    /// The patterns that a second use was said of, by the byte they start at.
    said_spent: BTreeSet<usize>,
    /// Inside a closure or an `async` block: what was kept of the variables around it on the
    /// ways that `return` or `?` leave it on, by their place in [`State::vars`].
    left: Vec<BTreeSet<Spent>>,
    diagnostics: Vec<Diagnostic>,
    lacks: Vec<(Diagnostic, Effect)>,
    edits: Edits,
    /// See [`Analysis::moves`].
    moves: Edits,
    /// The start of the statement a value is the first thing of ([`taken_first`]), by the start of
    /// the value.
    statements_of: BTreeMap<usize, usize>,
    /// The `#[cfg(..)]`s of a statement that has some, by its start: what is put in front of it is
    /// there when it is.
    cfgs: BTreeMap<usize, String>,
    reading: Reading,
    /// In a pattern that starts with `&`: nothing is moved there.
    behind_ref: bool,
    /// What is around the place the walk is at, the innermost last.
    frames: Vec<Frame>,
    /// The body is the value of a `const` or a `static`, and its braces are not in the text.
    is_value: bool,
    /// The functions in the body that are around, the innermost last.
    inner_fns: Vec<InnerFn>,
}

/// A function in the body: the walk binds none of its parameters.
struct InnerFn {
    /// Its own variables are those from here on: it sees none of those around.
    base: usize,
    /// Where its frame is in [`Walk::frames`].
    frame: usize,
    /// Its parameters, with their types where these are known.
    params: Vec<(String, Option<Ty>)>,
}

/// What the name of a place stands for.
enum Root<'w> {
    /// A variable of the walk.
    Var(usize),
    /// A parameter of a function in the body.
    Param(&'w InnerFn, Option<&'w Ty>),
}

/// Whether Rust lets a value be moved out of a place. The least of its steps says it of the whole.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Moves {
    Refused,
    /// The type of a step on the way is not known: it may be a reference or another pointer.
    Unknown,
    Taken,
}

/// What is around a place, as far as it says where a value can be held.
#[derive(Debug, Clone, Copy)]
enum Frame {
    /// The statements of a block: the variables it declares are those from `base` on, and
    /// `statement` is where the statement that the walk is in starts.
    Block { base: usize, statement: usize },
    /// The names of an arm, a condition, a loop's head or a closure's parameters, from `base` on.
    /// `in_body`: the walk is in the block they hold for, and no longer in front of it. Of an arm
    /// or a closure whose body is no block, there is none.
    Scope { base: usize, in_body: bool },
    /// The body of a loop, a closure or an `async` block: it may run more often than what is
    /// around.
    Again,
    /// No statement to stand in front of: a closure without a block, the value of a `const` or a
    /// `static`.
    Bare,
    /// The condition of a `while`: what an inner pattern moved there would be dropped with the
    /// round, and not at the end of the block, so none moves anything.
    WhileHead,
    /// The guard of an arm: Rust moves nothing there out of what the arm binds, and what it looks
    /// at is still there where the guard does not hold. The variables that the arm binds are
    /// those from `from` up to `to`: Rust shows them there by reference.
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

/// Where a value that an inner pattern moved is held.
#[derive(Debug, Clone, Copy)]
enum Home {
    /// In a variable that is declared in front of the statement that starts here.
    Before(usize),
    /// In what received it, in the body or behind the condition.
    InBody,
    /// Nowhere as long as in the variable it was in, and that could be seen: it stays there.
    Stays,
}

/// What runs where the condition of an `if` holds.
#[derive(Clone, Copy)]
struct Then<'e> {
    body: &'e syn::Block,
    /// Whether more conditions follow the one at hand.
    more: bool,
}

/// The pattern of a linear struct in another pattern.
struct Site<'p> {
    pat: &'p Pat,
    /// The path of the struct, as it is written.
    path: String,
    /// The struct it names.
    of: String,
    /// The type of the value it is held against.
    ty: Ty,
    /// The steps to it from the value the whole pattern is held against.
    at: Vec<Step>,
}

/// Which structs that a pattern takes apart count as linear.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Linear {
    /// Also one that only holds something linear.
    Held,
    /// One that is marked `#[linear]` itself.
    Marked,
}

/// An outermost linear struct of a pattern.
struct Outer<'p> {
    /// The places it stands in: one in each case of an or-pattern.
    sites: Vec<Site<'p>>,
    /// Whether Rust can be told to move it from where it is.
    can_move: bool,
}

/// What is done about a linear struct that a pattern takes apart.
enum Taking {
    /// It receives the struct by a move, and rustc refuses a second use.
    Moved(Part),
    /// Rust cannot be told: where the struct stood is kept, and the walk refuses the use.
    Kept(Spent),
}

/// A struct pattern that receives its value by a move: see [`Walk::takings`].
struct Part {
    /// Where it starts: in one place, or in each case of an or-pattern.
    at: Vec<usize>,
    /// The byte its two names are numbered by.
    number: usize,
    /// What becomes `_` in it, or loses its `name @`.
    blanks: Vec<(Range<usize>, String)>,
    /// What binds its names again from what received the value, if it has any.
    pattern: Option<String>,
    /// Whether that one can fail, for Rust.
    can_fail: bool,
    home: Home,
}

/// What a name in a pattern does.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Meaning {
    Binds,
    /// It is that of a unit struct, a unit variant or a constant.
    Value,
    /// It has a capital, as those have, and rsfx knows of none of its name.
    Unknown,
}

/// A name that a pattern binds, or may bind.
struct Binding<'p> {
    name: &'p syn::PatIdent,
    /// The field it is the shorthand of (`T { id }`).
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
            self.bind("self", ty, func.span.line);
        }
        for param in &params.typed {
            let is_closure = is_closure_type(&param.ty, &params.closure_type_params);
            if is_closure && let Pat::Ident(name) = &*param.pat {
                self.closure_params.insert(name.ident.to_string());
            }
            let ty = self.ty(&param.ty);
            self.bind_pat_at(&param.pat, Some(&ty), Place::Temp, func.span.line);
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
                func.span.line,
            );
        }
        let body = self.body;
        let symbols = self.symbols;
        for using in body.usings.values() {
            let effect = symbols.used_as(&using.name);
            if !symbols.effects.values().any(|e| *e == effect) {
                let line =
                    func.body_span.line + func.body[..using.header.start].matches('\n').count();
                let message = format!(
                    "`using {}` names no `#[effect]` trait or struct",
                    using.name
                );
                self.diagnostics
                    .push(Diagnostic::new(RsfxCode::E0106, message, line).about(About::Name));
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
                    func.span.line,
                );
            }
        }
        self.block(&body.block, true);
        self.leave_scope(0);
        self.check_exits();
    }

    /// Every way out keeps to the grades; every one but an error uses an effect exactly as often
    /// as its grade says, and leaves an indexed effect in its last state.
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
                    let effect = self.shown(effect);
                    self.report(
                        RsfxCode::E0301,
                        format!(
                            "function `{}` declares `{effect}[{n}]`, but invoked `{effect}` {}",
                            func.name,
                            count.say()
                        ),
                        func.span.line,
                    );
                }
            }
            if let Some(StateTransition { to, .. }) = &spec.transition
                && !self.diverged.contains(effect)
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
                    func.span.line,
                );
            }
        }
    }

    // ---- places in the source ----

    fn line(&self, span: Span) -> usize {
        self.func.body_span.line + span.start().line - 1
    }

    /// The name of an effect as it is said in this function.
    fn shown(&self, effect: &Effect) -> String {
        self.symbols.shown(effect, &self.open)
    }

    /// An effect the function uses and does not have, or not to change.
    fn lack(&mut self, code: RsfxCode, effect: &Effect, message: String, line: usize) {
        self.lacks
            .push((Diagnostic::new(code, message.clone(), line), effect.clone()));
        self.report(code, message, line);
    }

    fn report(&mut self, code: RsfxCode, message: String, line: usize) {
        self.diagnostics.push(Diagnostic::new(code, message, line));
    }

    fn edit(&mut self, range: Range<usize>, text: String) {
        self.edits.insert((range.start, range.end, 0), text);
    }

    /// The value of `expr` is taken apart by `pat`, which cannot fail: it is moved out, if it is
    /// a linear struct that stands where Rust can move it from. Whether it was.
    fn move_out(&mut self, pats: &[&Pat], expr: &Expr, ty: Option<&Ty>) -> bool {
        let read = self.reading.expr(expr.span());
        let read = read.filter(|_| ty.is_none_or(|ty| !ty.by_ref));
        let ty = self.or_linear(ty.cloned(), read);
        // Of a value whose type is not known, the pattern says it. (It may be behind a reference
        // then, which is moved as well as looked through.)
        let ty = ty.filter(Ty::is_known);
        let ty = ty.or_else(|| pats.iter().find_map(|pat| self.struct_of(pat)));
        let is_struct = ty.is_some_and(|ty| {
            self.symbols.is_linear(&ty) && !ty.by_ref && self.symbols.is_struct(&ty.name)
        });
        if !is_struct
            || self.can_move_from(expr) == Moves::Refused
            || !pats.iter().any(|pat| self.takes_apart(pat))
        {
            return false;
        }
        let at = expr.span().byte_range();
        let value = &self.func.body[at.clone()];
        let (held, taken) = match self.statements_of.get(&at.start) {
            Some(&start) => {
                let is_mut = pats.iter().any(|pat| lends_to_change(pat));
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

    // ---- what an inner pattern takes apart ----

    /// What is done about each linear struct that `pat` takes apart of the value of `expr`, on
    /// the way on which `pat` matches, and on no other: the outermost ones. Each receives its
    /// value by a move, unless there is nowhere to write that in (`can_write`, the condition of a
    /// `while`, the guard of an arm), Rust would refuse it or rsfx does not know that it would
    /// not, or [`Self::part`] gives none: then the place it stands in is kept, or, of one that only
    /// holds linear structs, the places of those that the pattern takes apart in it. Empty where
    /// `pat` takes no linear struct apart, and of what may be behind a reference.
    fn takings(
        &self,
        pat: &Pat,
        expr: &Expr,
        ty: Option<&Ty>,
        guard: Option<&Expr>,
        can_write: bool,
    ) -> Vec<Taking> {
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
        let line = self.line(pat.span());
        let mut all = Vec::new();
        for one in self.outermost(pat, ty, Linear::Held) {
            let part = if can_move && one.can_move {
                self.part(&one.sites, &used, expr)
            } else {
                None
            };
            match part {
                Some(part) => all.push(Taking::Moved(part)),
                None => {
                    let places = one.sites.iter().flat_map(|site| self.marked_in(site));
                    all.extend(places.map(|at| Taking::Kept(Spent { at, by, line })));
                }
            }
        }
        all
    }

    /// The steps to the outermost structs that are marked `#[linear]` in what a pattern takes apart
    /// at `site`: to the struct there, or to those in it, where it only holds them and its other
    /// fields are used as those of any struct.
    fn marked_in(&self, site: &Site<'_>) -> Vec<Vec<Step>> {
        let inner = self.outermost(site.pat, Some(&site.ty), Linear::Marked);
        let inner = inner.into_iter().flat_map(|one| one.sites);
        inner
            .map(|one| site.at.iter().cloned().chain(one.at).collect())
            .collect()
    }

    /// The outermost patterns of a struct in `pat` that is `linear`, where `pat` is held against a
    /// value of `ty`. None of a value whose type is not known, which may be a reference.
    fn outermost<'p>(&self, pat: &'p Pat, ty: Option<&Ty>, linear: Linear) -> Vec<Outer<'p>> {
        let ty = ty.filter(|ty| ty.is_known()).cloned();
        let read = self.reading.pat(pat.span());
        let read = read.filter(|_| ty.as_ref().is_none_or(|ty| !ty.by_ref));
        let ty = self.or_linear(ty, read).or_else(|| read.cloned());
        let ty = ty.as_ref();
        // What is behind a reference stays there.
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
                under(
                    self.outermost(part, type_of(at).as_ref(), linear),
                    &at.to_string(),
                    fields,
                )
            })
            .collect::<Vec<_>>()
        };
        // The linear struct a path names, and the pattern of it.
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
                let said = self.ty(&inner.ty);
                let ty = if said.is_known() { Some(&said) } else { ty };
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
                        under(self.outermost(&part.pat, of.as_ref(), linear), &member, 0)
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
                // With a `..`, where the parts stand is open: then it is the whole array.
                let is_open = slice.elems.iter().any(is_rest);
                let parts = slice.elems.iter().enumerate();
                parts
                    .flat_map(|(idx, part)| {
                        let all = self.outermost(part, item, linear);
                        if is_open {
                            all
                        } else {
                            under(all, &idx.to_string(), count)
                        }
                    })
                    .collect()
            }
            // Every case has to receive the same, to be taken apart in one body: where they do
            // not, each is kept by itself.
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
                            .all(|(one, two)| self.takes_the_same(&one.sites[0], &two.sites[0]))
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
            // A name (also with what is inside of `name @ ..`), and what is behind `&`.
            _ => Vec::new(),
        }
    }

    /// What the parts of a struct or of a variant that `path` names hold, as of the whole.
    fn in_shape<'p>(
        &self,
        mut all: Vec<Outer<'p>>,
        path: &syn::Path,
        ty: Option<&Ty>,
    ) -> Vec<Outer<'p>> {
        // Nothing is moved out of what has an `impl Drop`.
        if self.is_of_drop(&self.shape_named(path, ty)) {
            all.iter_mut().for_each(|one| one.can_move = false);
        }
        // A variant is a step of its own; a struct is none.
        match self.struct_named(path, ty) {
            Some(_) => all,
            None => under(all, &self.way_named(path, ty), 0),
        }
    }

    /// Whether what two cases of an or-pattern receive is of one type, and binds the same names from
    /// it.
    fn takes_the_same(&self, one: &Site<'_>, other: &Site<'_>) -> bool {
        let again = |site: &Site<'_>| match self.bound_again(site.pat, Some(&site.ty)) {
            Some((again, _)) => written(&again),
            None => written(site.pat),
        };
        one.path == other.path
            && self.symbols.is_one_type(&one.ty, &other.ty)
            && again(one) == again(other)
    }

    /// How many parts a tuple struct or a variant has, and the type of each, in a value of `whole`.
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

    /// The struct a path of a pattern names, or what [`Self::owner_of`] says.
    fn shape_named(&self, path: &syn::Path, whole: Option<&Ty>) -> String {
        self.struct_named(path, whole)
            .unwrap_or_else(|| self.owner_of(path, whole))
    }

    /// The struct a path of a pattern names (`None`: it names none, or a variant).
    fn struct_named(&self, path: &syn::Path, whole: Option<&Ty>) -> Option<String> {
        let owner = self.owner_of(path, whole);
        if owner.contains("::") {
            return None;
        }
        if self.symbols.is_struct(&owner) {
            return Some(owner);
        }
        // By another name (`use m::Q as R`).
        let named = self.type_named(&self.expand(&names_of(path)))?;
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

    /// What is done with the struct pattern that stands at these places. `None`: it is left as it
    /// is, as Rust would not take it with the guard, a `ref mut` needs the variable itself, a
    /// literal in it has a line break (an edit adds no line), a name in it may bind something or
    /// not, [`Self::bound_again`] gives none, or [`Self::home_of`] says so.
    fn part(&self, sites: &[Site<'_>], used: &BTreeSet<String>, expr: &Expr) -> Option<Part> {
        let first = sites.first()?;
        let number = first.pat.span().byte_range().start;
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
        // The names have to be there before the body, beside the name of the whole value: Rust
        // takes that only where none is a reference and all are copied.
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
            bound.iter().map(|one| self.blank(one)).collect()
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
                .map(|site| site.pat.span().byte_range().start)
                .collect(),
            number,
            blanks,
            pattern,
            can_fail,
            home,
        })
    }

    /// `pat` as it binds its names from a value of `ty` that matched it already, where what binds
    /// nothing is `_`, and whether Rust says that this can fail: it warns of an `else` that is
    /// never taken, and refuses to go without one that may be. `None`: rsfx does not know.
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
                let mut can_fail = self.is_one_of_more(&parts.path, ty)?;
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
                let is_one_of_more = self.is_one_of_more(&parts.path, ty)?;
                let owner = self.shape_named(&parts.path, ty);
                let (count, part) = self.parts_of(&owner, ty);
                let mut again = parts.clone();
                let can_fail = all(&mut again.elems, &part, count)? || is_one_of_more;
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
            // Of an array, the length is known: only what is in it can fail.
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
                // The type stays that of the reference: see `ways_beside`.
                let mut again = inner.clone();
                let (pat, can_fail) = self.bound_again(&inner.pat, ty)?;
                *again.pat = pat;
                Some((Pat::Reference(again), can_fail))
            }
            // What tells the cases apart stays: with a `_` in it, another one could match.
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
        let mut ways = Vec::new();
        for case in cases {
            let path = match case {
                Pat::Struct(parts) => &parts.path,
                Pat::TupleStruct(parts) => &parts.path,
                _ => return None,
            };
            ways = self.ways_beside(path, ty)?;
            named.push(self.way_named(path, ty));
        }
        // Of a struct, there is no other way to tell of.
        if ways.is_empty() {
            return None;
        }
        if has_another(&ways, &named)? {
            return Some(true);
        }
        let is_taken = |way: &String| cases.iter().any(|case| self.takes_way(case, way));
        named.iter().all(is_taken).then_some(false)
    }

    /// Whether a value of `ty` may be of another variant than the one a path of a pattern names
    /// (`None`: rsfx does not know). Of a struct, there is none.
    fn is_one_of_more(&self, path: &syn::Path, ty: Option<&Ty>) -> Option<bool> {
        has_another(&self.ways_beside(path, ty)?, &[self.way_named(path, ty)])
    }

    /// The variant a path of a pattern names, by its own name alone.
    fn way_named(&self, path: &syn::Path, ty: Option<&Ty>) -> String {
        let owner = self.owner_of(path, ty);
        match owner.split_once("::") {
            Some((_, way)) => way.to_string(),
            None => owner,
        }
    }

    /// The variants of the enum a path of a pattern names one of, each with whether a value of `ty`
    /// can be it (`None`: rsfx does not know); none, if the path names a struct of the program.
    /// `None`: rsfx does not know what it names.
    fn ways_beside(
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
            self.symbols.has_values(whole.args.get(at)?)
        };
        let mut ways = match owner.split_once("::") {
            Some((of, _)) => {
                let whole = whole.as_ref().filter(|ty| ty.name == of);
                let has_values = |way: &String| {
                    let has = self.symbols.way_has_values(of, way, whole);
                    (way.clone(), has)
                };
                let all = self.symbols.variants_of(of)?;
                all.iter().map(has_values).collect::<Vec<_>>()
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
            for (_, has) in &mut ways {
                *has = has.filter(|has| *has);
            }
        }
        Some(ways)
    }

    /// Whether a name in a pattern binds a value, or is that of one.
    fn meaning(&self, name: &syn::PatIdent) -> Meaning {
        if !is_plain(name) {
            return Meaning::Binds;
        }
        let text = name.ident.to_string();
        let found = self.expand(std::slice::from_ref(&text));
        let is_value = text == "None"
            || self.is_unit_struct(name)
            || self.symbols.is_constant(&found)
            || self.local_statics.iter().any(|all| all.contains_key(&text))
            || self.variant_named(&found).is_some();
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
        // A pattern that goes through a reference binds by reference.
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

    /// What takes a name out of a pattern.
    fn blank(&self, binding: &Binding<'_>) -> (Range<usize>, String) {
        let name = binding.name.span().byte_range();
        let (end, text) = match (&binding.name.subpat, &binding.field) {
            // `name @ sub` is `sub`.
            (Some((_, inner)), _) => (inner.span().byte_range().start, String::new()),
            (None, Some(field)) => (name.end, format!("{field}: _")),
            (None, None) => (name.end, "_".to_string()),
        };
        // An edit adds no line, and takes none away.
        let lines = "\n".repeat(self.func.body[name.start..end].matches('\n').count());
        (name.start..end, text + &lines)
    }

    /// Whether Rust lets a value be moved out of the place `expr` names: not out of a `static`,
    /// from behind a pointer other than a `Box`, out of what has an `impl Drop`, nor, in the guard
    /// of an arm, out of what the arm binds. (A `const` is a new value each time.) That the value
    /// itself is a reference, its type says.
    fn can_move_from(&self, expr: &Expr) -> Moves {
        match expr {
            Expr::Path(path) => {
                let name = path.path.get_ident().map(ToString::to_string);
                match name.and_then(|name| self.root(&name)) {
                    None => return Moves::Refused,
                    Some(Root::Var(var)) if self.is_guarded(var) => return Moves::Refused,
                    Some(_) => {}
                }
                match self.type_in_place(expr) {
                    Some(ty) if self.is_what_it_says(&ty) => Moves::Taken,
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
                    Some(ty) if self.is_what_it_says(&ty) || is_pointer(&ty.name) => Moves::Refused,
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

    /// Whether a type is surely the one its name says, and stands for no other, as a type
    /// parameter, a trait or a type of another crate may.
    fn is_what_it_says(&self, ty: &Ty) -> bool {
        ty.by_ref
            || ty.is_tuple()
            || ty.is_wrapper()
            || matches!(ty.name.as_str(), "Box" | ARRAY)
            || self.symbols.types.contains(&ty.name)
    }

    /// What a name stands for where the walk is (`None`: for no variable).
    fn root(&self, name: &str) -> Option<Root<'_>> {
        let var = self.var(name);
        let Some(inner) = self.inner_fns.last() else {
            return var.map(Root::Var);
        };
        if let Some(var) = var.filter(|var| *var >= inner.base) {
            return Some(Root::Var(var));
        }
        let (_, ty) = inner.params.iter().rev().find(|(one, _)| one == name)?;
        Some(Root::Param(inner, ty.as_ref()))
    }

    /// The variable a name stands for where the walk is (`None`: for none, as for a parameter of
    /// a function in the body).
    fn var_at(&self, name: &str) -> Option<usize> {
        match self.root(name) {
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

    // ---- what a pattern took and Rust was not told of ----

    /// The variable a place is in, and the steps that lead to the place from it. `*` and
    /// parentheses are none. `None` of an indexed place, which uses what is indexed as a whole.
    fn place_path(&self, expr: &Expr) -> Option<(usize, Vec<String>)> {
        match expr {
            Expr::Path(path) => {
                let var = self.var_at(&path.path.get_ident()?.to_string())?;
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

    /// `expr` is used as `how` says: see [`Self::touch_var`]. Nothing, where it is no place of a
    /// variable.
    fn touch(&mut self, expr: &Expr, how: &Use<'_>) {
        if let Some((var, place)) = self.place_path(expr) {
            let at = match how {
                Use::By(pat) | Use::Bound(pat) => pat.span(),
                Use::Whole | Use::Without(_) => expr.span(),
            };
            self.touch_var(var, &place, how, at, at.byte_range().start);
        }
    }

    /// `place` in the variable `var` is used at `at` as `how` says, when the walk has come to the
    /// byte `when`. [`E0206`](crate::domain::code::RsfxCode::E0206), once for each pattern, where
    /// that touches what the pattern took apart.
    fn touch_var(&mut self, var: usize, place: &[String], how: &Use<'_>, at: Span, when: usize) {
        if !self.state.reachable {
            return;
        }
        let one_of_more = |path: &syn::Path| self.is_one_of_more(path, None);
        let touched: Vec<(usize, usize)> = self.state.vars[var]
            .spent
            .iter()
            .filter(|spent| spent.is_touched(place, how, &one_of_more))
            .map(|spent| (spent.by, spent.line))
            .collect();
        for (by, taken_on) in touched {
            if !self.said_spent.insert(by) {
                continue;
            }
            // The use stands in front of the pattern, or is that pattern again.
            let round = if when <= by {
                " in the next round of the loop"
            } else {
                ""
            };
            let message = format!(
                "linear value `{}` in function `{}` is used again{round}, but the pattern on line {taken_on} took it apart",
                self.state.vars[var].name, self.func.name
            );
            self.report(RsfxCode::E0206, message, self.line(at));
        }
    }

    /// The names that `format`, among the arguments `args` of a macro, takes from around it
    /// (`"{t:?}"`) use their variables as a whole. A name that another argument gives (`t = n`) is
    /// not one of them.
    fn touch_shown(&mut self, format: &Expr, args: &[Expr]) {
        let Some(text) = text_of(format) else {
            return;
        };
        let given: Vec<String> = args
            .iter()
            .filter_map(|arg| match arg {
                Expr::Assign(named) => root_name(&named.left),
                _ => None,
            })
            .collect();
        for shown in names_shown(&text) {
            if given.contains(&shown) {
                continue;
            }
            if let Some(var) = self.var_at(&shown) {
                let at = format.span();
                self.touch_var(var, &[], &Use::Whole, at, at.byte_range().start);
            }
        }
    }

    /// The place `left` gets a new value: what was taken from there is there again. To put
    /// something inside of what was taken is a use of it.
    fn written_anew(&mut self, left: &Expr) {
        let Some((var, place)) = self.place_path(left) else {
            return;
        };
        self.state.vars[var]
            .spent
            .retain(|spent| !spent.is_replaced_by(&place));
        self.touch(left, &Use::Whole);
    }

    /// Keeps in the variable at `place` what a pattern took from it without Rust being told.
    fn keep(&mut self, kept: Vec<Spent>, place: Place) {
        if let Place::Var(var) = place {
            self.state.vars[var].spent.extend(kept);
        }
    }

    /// A value that patterns are held against, without moving it. What of it they use is asked
    /// where each of them is come to ([`Use::By`]). What an arm binds is only looked at in its
    /// guard.
    fn scrutinee(&mut self, expr: &Expr) -> (Option<Ty>, Place) {
        match self.place_quietly(expr) {
            (ty, Place::Var(var)) if self.is_guarded(var) => (ty, Place::Inside),
            answer => answer,
        }
    }

    /// The type of what stands at a place, without walking it again.
    fn type_in_place(&self, expr: &Expr) -> Option<Ty> {
        let told = match expr {
            Expr::Paren(inner) => return self.type_in_place(&inner.expr),
            Expr::Path(path) => {
                path.path
                    .get_ident()
                    .and_then(|name| match self.root(&name.to_string())? {
                        Root::Var(idx) => self.state.vars[idx].ty.clone(),
                        Root::Param(_, ty) => ty.cloned(),
                    })
            }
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

    /// Where the values that `sites` take out of `expr` are held: in front of a statement of the
    /// block that declares the variable they are in, so that they are dropped where they were
    /// before. Where none can be held that long, they are moved only if nobody can tell.
    fn home_of(&self, expr: &Expr, sites: &[Site<'_>]) -> Home {
        // Where that variable lives. A parameter of the function has no scope but its body.
        let scope = match root_name(expr).and_then(|name| self.root(&name)) {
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
        // Declared around what may run more than once: held for one run of that.
        let beyond = barrier.filter(|barrier| scope.is_none_or(|at| at < *barrier));
        let from = beyond.or(scope).unwrap_or(0);
        let mut inside = self.frames.iter().skip(from);
        // The names of a pattern are in no block: the one they hold for, behind them, does it.
        let block = inside.find_map(|frame| match frame {
            Frame::Block { statement, .. } => Some(*statement),
            _ => None,
        });
        let around = self.frames.get(from);
        let home = match block {
            Some(statement) if !matches!(around, Some(Frame::Bare)) => Home::Before(statement),
            _ => Home::InBody,
        };
        let is_as_long = beyond.is_none()
            && matches!(home, Home::Before(_))
            && !matches!(around, Some(Frame::Scope { in_body: false, .. }));
        if is_as_long || sites.iter().all(|site| self.is_free_to_go(site)) {
            home
        } else {
            Home::Stays
        }
    }

    /// Whether nobody can tell when the value is let go that a pattern of a struct takes: no name
    /// refers to it, and nothing in it is dropped.
    fn is_free_to_go(&self, site: &Site<'_>) -> bool {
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

    /// Writes what receives each part by a move.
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

    /// Declares the variable that holds a part, in front of the statement that starts at `at`.
    fn hold(&mut self, part: &Part, at: usize) {
        let number = part.number;
        let held = format!("{}let {HELD}{number}; ", self.cfg_at(at));
        self.moves.insert((at, at, number), held);
    }

    /// The `#[cfg(..)]`s of the statement that starts at `at`.
    fn cfg_at(&self, at: usize) -> &str {
        self.cfgs.get(&at).map_or("", String::as_str)
    }

    /// What takes a part apart again, as statements, behind what received it.
    fn taken_apart(&mut self, part: &Part, home: Home) -> String {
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

    /// The same for all parts, at the start of what runs where their pattern matched.
    fn at_start(&mut self, parts: &[Part]) -> String {
        let all = parts.iter().map(|part| self.taken_apart(part, part.home));
        all.collect()
    }

    /// The parts of the pattern of an arm, whose body is `body`.
    fn take_in_arm(&mut self, parts: &[Part], body: &Expr) {
        let Some(number) = parts.first().map(|part| part.number) else {
            return;
        };
        self.receive(parts);
        let text = self.at_start(parts);
        if text.is_empty() {
            return;
        }
        match body {
            Expr::Block(inner) => {
                let at = start_of(&inner.block);
                self.moves.insert((at, at, number), text);
            }
            _ => {
                let at = body.span().byte_range();
                self.moves
                    .insert((at.start, at.start, number), format!("{{ {text}"));
                self.moves
                    .insert((at.end, at.end, number), " }".to_string());
            }
        }
    }

    /// The parts of the pattern of a condition (`let P = scrutinee`).
    fn take_in_condition(&mut self, parts: &[Part], scrutinee: &Expr, then: Then<'_>) {
        let Some(number) = parts.first().map(|part| part.number) else {
            return;
        };
        self.receive(parts);
        if !then.more {
            let text = self.at_start(parts);
            if !text.is_empty() {
                let at = start_of(then.body);
                self.moves.insert((at, at, number), text);
            }
            return;
        }
        // The conditions that follow may use the names: they are bound behind this one.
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
        let at = scrutinee.span().byte_range().end;
        self.moves.insert((at, at, number), behind);
    }

    /// The parts of the pattern of a `let`.
    fn take_in_let(&mut self, parts: &[Part], local: &syn::Local) {
        self.receive(parts);
        let own = local.span().byte_range().start;
        let at = local.semi_token.span().byte_range().end;
        for part in parts {
            let number = part.number;
            let home = match part.home {
                // What receives it is a variable of that block itself.
                Home::Before(statement) if statement == own => Home::InBody,
                home => home,
            };
            let text = self.taken_apart(part, home);
            if !text.is_empty() {
                self.moves
                    .insert((at, at, number), format!(" {}", text.trim_end()));
            }
        }
    }

    /// The struct a pattern takes apart, by its name there.
    fn struct_of(&self, pat: &Pat) -> Option<Ty> {
        let path = match pat {
            Pat::Struct(parts) => &parts.path,
            Pat::TupleStruct(parts) => &parts.path,
            Pat::Path(path) => &path.path,
            Pat::Paren(inner) => return self.struct_of(&inner.pat),
            Pat::Or(cases) => return cases.cases.iter().find_map(|case| self.struct_of(case)),
            _ => return None,
        };
        self.type_named(&self.expand(&names_of(path)))
    }

    /// Whether a pattern of a struct names the struct, and not only the value or nothing.
    fn takes_apart(&self, pat: &Pat) -> bool {
        match pat {
            Pat::Struct(_) | Pat::TupleStruct(_) | Pat::Path(_) => true,
            Pat::Ident(name) => self.is_unit_struct(name),
            Pat::Paren(inner) => self.takes_apart(&inner.pat),
            Pat::Type(inner) => self.takes_apart(&inner.pat),
            Pat::Or(cases) => cases.cases.iter().any(|case| self.takes_apart(case)),
            _ => false,
        }
    }

    // ---- names ----

    /// Where a path may lead, through the `use`s of the blocks around and of the module.
    fn expand(&self, names: &[String]) -> Vec<Found> {
        let mut names = names.to_vec();
        for uses in self.local_uses.iter().rev() {
            if let Some(target) = names.first().and_then(|first| uses.names.get(first)) {
                names.splice(..1, target.iter().cloned());
            }
        }
        let mut found = self.symbols.expand(&names, self.module);
        for glob in self.local_uses.iter().flat_map(|uses| &uses.globs) {
            found.extend(self.symbols.expand_glob(glob, &names, self.module));
        }
        found
    }

    /// Whether a path names a `static` that is state that changes.
    fn names_state(&self, names: &[String], found: &[Found]) -> bool {
        let local = match names {
            [name] => self
                .local_statics
                .iter()
                .rev()
                .find_map(|all| all.get(name)),
            _ => None,
        };
        local
            .copied()
            .unwrap_or_else(|| self.symbols.names_state(found))
    }

    /// The `static`s and `const`s of a block: they hold in all of it.
    fn statics_of(&self, block: &syn::Block) -> HashMap<String, bool> {
        let mut all = HashMap::new();
        let mut add = |item: &syn::ItemStatic| {
            let changes = self.symbols.is_state(static_type(item), self.module);
            all.insert(item.ident.to_string(), changes);
        };
        let mut consts = Vec::new();
        for stmt in &block.stmts {
            match stmt {
                Stmt::Item(syn::Item::Static(item)) => add(item),
                Stmt::Item(syn::Item::Const(item)) => consts.push(item.ident.to_string()),
                Stmt::Item(syn::Item::Macro(item)) => {
                    thread_locals(&item.mac).iter().for_each(&mut add)
                }
                Stmt::Macro(stmt) => thread_locals(&stmt.mac).iter().for_each(&mut add),
                _ => {}
            }
        }
        all.extend(consts.into_iter().map(|name| (name, false)));
        all
    }

    fn ty(&self, ty: &syn::Type) -> Ty {
        let settled = |ty: Ty| self.bounded(self.symbols.settle(ty, self.module));
        let full = settled(Ty::full(ty));
        if self.symbols.is_linear(&full) {
            full
        } else {
            settled(Ty::of(ty))
        }
    }

    /// Of a type parameter, what is known is its bound.
    fn bounded(&self, mut ty: Ty) -> Ty {
        if let Some(bound) = self.bounds.get(&ty.name) {
            let bound = self.symbols.settle(bound.clone(), self.module);
            (ty.name, ty.also) = (bound.name, bound.also);
        }
        ty.args = ty.args.into_iter().map(|arg| self.bounded(arg)).collect();
        ty
    }

    /// The type of the program a path names.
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

    /// `ty`, or what the reading of the types says where only that knows of something linear.
    fn or_linear(&self, ty: Option<Ty>, read: Option<&Ty>) -> Option<Ty> {
        match read {
            Some(read) if !self.is_linear(ty.as_ref()) && self.symbols.is_linear(read) => {
                Some(read.clone())
            }
            _ => ty,
        }
    }

    fn bind(&mut self, name: &str, ty: Option<Ty>, line: usize) {
        let holds = if self.is_linear(ty.as_ref()) {
            Holds::Linear
        } else {
            Holds::Nothing
        };
        self.state.vars.push(Var {
            id: self.next_var,
            name: name.to_string(),
            ty,
            line,
            holds,
            spent: BTreeSet::new(),
        });
        self.next_var += 1;
    }

    /// The last variable of a name, also one that a function in the body does not see: what the name
    /// stands for says [`Self::root`], and nobody else asks here.
    fn var(&self, name: &str) -> Option<usize> {
        self.state.vars.iter().rposition(|var| var.name == name)
    }

    fn take(&mut self, place: Place) {
        if let Place::Var(idx) = place {
            self.state.vars[idx].holds = Holds::Nothing;
        }
    }

    /// A value nothing takes.
    fn discard(&mut self, ty: Option<&Ty>, line: usize) {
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

    /// The value at `place` was only looked at.
    fn looked_at(&mut self, ty: Option<&Ty>, place: Place, line: usize) {
        if matches!(place, Place::Temp) {
            self.discard(ty, line);
        }
    }

    fn lost(&mut self, var: &Var, how: &str) {
        if var.holds == Holds::Nothing || !self.settled.insert(var.id) {
            return;
        }
        let ty = var.ty.as_ref().map(Ty::to_string).unwrap_or_default();
        let message = if var.name == REST {
            format!(
                "function `{}` may leave a `for` over linear values (`{ty}`) before it came to all of them; the rest is dropped",
                self.func.name
            )
        } else {
            format!(
                "linear value `{}: {ty}` in function `{}` {how}",
                var.name, self.func.name
            )
        };
        self.report(RsfxCode::E0201, message, var.line);
    }

    /// Drop the variables from `base` on.
    fn leave_scope(&mut self, base: usize) {
        let dropped = self.state.vars.split_off(base.min(self.state.vars.len()));
        if self.state.reachable {
            for var in &dropped {
                self.lost(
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

    /// The function ends here with an error: the proofs it holds say nothing to anyone any more.
    fn let_go(&mut self) {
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
    fn leave_early(&mut self, is_error: bool) {
        if !self.state.reachable {
            return;
        }
        // What a closure leaves behind it on this way is there where it ends.
        for (left, var) in self.left.iter_mut().zip(&self.state.vars) {
            left.extend(var.spent.iter().cloned());
        }
        // After `?` the function goes on with what it holds.
        let vars = self.state.vars.clone();
        if is_error {
            self.let_go();
        }
        self.drop_early();
        self.state.vars = vars;
    }

    fn drop_early(&mut self) {
        let floor = self.floor.unwrap_or(0);
        for i in floor..self.state.vars.len() {
            let var = self.state.vars[i].clone();
            self.lost(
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
            });
        }
    }

    // ---- effects ----

    fn require(&mut self, effect: &Effect, needs_mut: bool, kind: &str, callee: &str, line: usize) {
        let needs_param = self.lowered && matches!(kind, OPERATION | LOAN | GIVEN);
        if self.free && !needs_param {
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
            LOAN | HAND_ON => (kind, String::new()),
            GIVEN => ("calls", "function ".to_string()),
            STATIC => ("uses", "static ".to_string()),
            _ => ("calls", format!("{kind} ")),
        };
        // A port that came out of a struct at hand: a value, and no capability.
        let within = if needs_param {
            None
        } else {
            self.port_within(effect)
        };
        let instead = self.less.iter().find(|(held, _)| self.covers(held, effect));
        match self.held(effect).and_then(|held| self.available.get(&held)) {
            None if within == Some(true) || (within.is_some() && !needs_mut) => {}
            None if let Some((held, given)) = instead => {
                let (held, given) = (self.shown(held), self.shown(given));
                self.report(
                    RsfxCode::E0111,
                    format!(
                        "function `{func}` uses `{callee}` in a closure that is given only `{given}` of its `{held}`; let the function that takes the closure take a type parameter (`S: {given}`, `with {{ mut S }}`)"
                    ),
                    line,
                );
            }
            None if within.is_none() => {
                let (shown, lacking) = (self.shown(effect), self.lacking(effect));
                self.lack(
                    RsfxCode::E0101,
                    effect,
                    format!(
                        "function `{func}` {does} {kind}`{callee}` requiring effect `{shown}`, {lacking}"
                    ),
                    line,
                );
            }
            Some(spec) if !needs_mut || spec.is_mut || within == Some(true) => {}
            _ => {
                let shown = self.shown(effect);
                self.lack(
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

    /// The end of [`E0101`](crate::domain::code::RsfxCode::E0101): what would give the effect, or
    /// why what has its name does not.
    fn lacking(&self, effect: &Effect) -> String {
        let (name, what) = match self.symbols.taker(effect, &self.open) {
            None => {
                return format!(
                    "which is neither declared in `with {{ ... }}` nor provided by `using {effect} = ...`"
                );
            }
            Some(Taker::Declared(name)) => (name, "an `#[effect]` of the program"),
            Some(Taker::TypeParam(name)) => (name, "a type parameter of the function"),
        };
        format!(
            "which is not declared in `with {{ ... }}`; `{name}` is {what}, and does not stand for it"
        )
    }

    /// Whether a struct at hand holds a port for `effect`, and if so, whether to change it.
    fn port_within(&self, effect: &Effect) -> Option<bool> {
        let held = self.available.iter();
        let within = held
            .filter_map(|held| self.symbols.port_within(held, effect))
            .max();
        // A struct that holds ports is, as a value, what its ports are.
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

    /// The effect at hand that gives `effect`: itself, or one it is a supertrait of.
    fn held(&self, effect: &Effect) -> Option<Effect> {
        if self.available.get(effect).is_some() {
            return Some(effect.clone());
        }
        let mut specs = self.available.specs();
        specs
            .find(|spec| self.covers(&spec.effect, effect))
            .map(|spec| spec.effect.clone())
    }

    /// Whether who holds `held` holds `effect`: a type parameter holds what it is bound by.
    fn covers(&self, held: &Effect, effect: &Effect) -> bool {
        self.symbols.covers(held, effect)
            || self.open.get(held).is_some_and(|bounds| {
                bounds
                    .iter()
                    .any(|bound| self.symbols.covers(bound, effect))
            })
    }

    /// The effect a name stands for: a type parameter of the function, or one of the program.
    fn effect_called(&self, name: &str) -> Option<&Effect> {
        let mut open = self.open.keys();
        open.find(|effect| effect.to_string() == name)
            .or_else(|| self.symbols.effects.get(name))
    }

    /// The function as it is called here: each of its type parameters is the effect at hand
    /// that covers its bounds. The capabilities stand in the order the function takes them.
    fn as_called(&self, sig: &FnSig) -> Result<(FnSig, Vec<Given>), String> {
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
                given.push(Given {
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
        // Nothing bounds it (said where it is declared), or nothing here covers it: said as the
        // want of its bound.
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
                    "function `{}` calls `{callee}`, whose `{param}` may be `{one}` or `{other}` here",
                    self.func.name
                ))
            }
        }
    }

    /// Whether a port with `effect` is among the arguments the function was handed.
    fn is_handed(&self, effect: &Effect) -> bool {
        let is_among = |effect: &Effect| {
            self.handed.iter().any(|port| {
                self.symbols.covers(port, effect)
                    || self.symbols.port_within(port, effect).is_some()
            })
        };
        let ports = self.symbols.held_in(effect);
        is_among(effect) || (!ports.is_empty() && ports.iter().all(is_among))
    }

    /// A port given on as a value: whoever takes it may use it, so its effect is needed here.
    fn hand_on(&mut self, ty: Option<&Ty>, line: usize) {
        let ports = ty.map_or_else(Vec::new, |ty| self.symbols.ports(ty));
        for effect in ports {
            if !self.is_handed(&effect) {
                let port = self.symbols.capability_type(&effect);
                self.require(&effect, false, HAND_ON, &port, line);
            }
        }
    }

    /// `&Effect` or `&mut Effect`: the capability itself, lent as a value.
    fn lend(&mut self, loan: &syn::ExprReference) -> Option<Ty> {
        let Expr::Path(path) = &*loan.expr else {
            return None;
        };
        let (name, effect) = self.capability_named(path)?;
        let is_mut = loan.mutability.is_some();
        let borrow = if is_mut { "&mut " } else { "&" };
        let line = self.line(loan.span());
        self.require(&effect, is_mut, LOAN, &format!("{borrow}{name}"), line);
        // Whoever has it uses it as often as they like.
        self.use_effect(&effect, Count { min: 0, max: None });
        let at = loan.and_token.span().byte_range().start..path.span().byte_range().end;
        self.edit(at, format!("{borrow}*{}", self.capability(&effect)));
        Some(Ty::named(&name).referenced())
    }

    /// `*Struct`: the value a capability for an `#[effect] struct` is, copied.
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
        self.edit(
            unary.span().byte_range(),
            format!("*{}", self.capability(&effect)),
        );
        Some(Ty::named(&name))
    }

    /// The effect a path names where a value stands.
    fn capability_named(&self, path: &syn::ExprPath) -> Option<(String, Effect)> {
        let names = names_of_expr(path);
        if names.len() == 1 && self.root(&names[0]).is_some() {
            return None;
        }
        self.expand(&names).iter().find_map(|found| {
            let name = found.path.last()?;
            let effect = self.effect_called(name)?;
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

    fn move_index(&mut self, effect: &Effect, step: &StateTransition, callee: &str, line: usize) {
        let Some(current) = self.state.index.get(effect).cloned() else {
            return;
        };
        if !self.state.reachable {
            return;
        }
        if current != step.from {
            let shown = self.shown(effect);
            self.diverge(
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

    /// The state of an indexed effect is not known from here on; said once.
    fn diverge(&mut self, effect: &Effect, what: String, line: usize) {
        self.state.index.remove(effect);
        if self.diverged.insert(effect.clone()) {
            self.report(
                RsfxCode::E0302,
                format!("function `{}` {what}", self.func.name),
                line,
            );
        }
    }

    /// A call of a function of the program: what it needs, and the capabilities it is given.
    fn call_known(
        &mut self,
        sig: &FnSig,
        callee: &str,
        paren: syn::token::Paren,
        has_args: ArgsEnd,
    ) {
        let line = self.line(paren.span.open());
        match self.as_called(sig) {
            Ok((sig, given)) => {
                self.need(&sig.effects, &sig, callee, line);
                self.give(&given, paren, has_args);
            }
            Err(message) => self.report(RsfxCode::E0111, message, line),
        }
    }

    /// What a call needs: each effect is asked for, counted and moved on.
    fn need(&mut self, effects: &EffectSet, sig: &FnSig, callee: &str, line: usize) {
        for spec in effects.specs() {
            let is_given = sig.given.contains(&spec.effect)
                && self.symbols.is_capability(&spec.effect, &self.open);
            // A method called on a port that came as an argument: the signature says so.
            if is_given || !(sig.handler && self.is_handed(&spec.effect)) {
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
                self.move_index(&spec.effect, step, callee, line);
            }
        }
    }

    fn give(&mut self, capabilities: &[Given], paren: syn::token::Paren, args: ArgsEnd) {
        if capabilities.is_empty() {
            return;
        }
        self.one_holder_each(capabilities, self.line(paren.span.open()));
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
        let close = paren.span.close().byte_range().start;
        self.edit(close..close, format!("{comma}{}", given.join(", ")));
    }

    /// Two capabilities of one call may come from one that covers both; not if one is changed.
    fn one_holder_each(&mut self, capabilities: &[Given], line: usize) {
        let mut from: BTreeMap<Effect, (Effect, bool)> = BTreeMap::new();
        for Given { effect, is_mut, .. } in capabilities {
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
                        "function `{}` calls what takes both `{other}` and `{effect}`, but here both are the one `{held}`, and one of them is `mut`; let the callee take one effect that covers both",
                        self.func.name
                    ),
                    line,
                );
                return;
            }
        }
    }

    fn call_std(&mut self, effect: &Effect, callee: &str, line: usize) {
        self.require(effect, false, "function", callee, line);
        self.use_effect(
            effect,
            Count {
                min: 1,
                max: Some(1),
            },
        );
    }

    fn use_static(&mut self, name: &str, line: usize) {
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

    /// Something that reads from or writes to a value: what that is outside, if it is.
    fn use_outside(
        &mut self,
        value: &Expr,
        ty: Option<&Ty>,
        method: &str,
        callee: &str,
        line: usize,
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
        line: usize,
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

    fn ambiguous(&mut self, callee: &str, line: usize) {
        self.report(
            RsfxCode::E0105,
            format!(
                "function `{}` calls `{callee}`, and more than one function of that name has other effects; name its module, or give the receiver a type",
                self.func.name
            ),
            line,
        );
    }

    // ---- joining ways ----

    fn join(&mut self, a: State, b: State, line: usize) -> State {
        if !a.reachable {
            return b;
        }
        if !b.reachable {
            return a;
        }
        let mut joined = a;
        for (var, other) in joined.vars.iter_mut().zip(&b.vars) {
            let was_free = var.holds == Holds::Nothing;
            if var.holds != other.holds {
                var.holds = Holds::Maybe;
            }
            if was_free && other.holds != Holds::Nothing {
                (var.id, var.line, var.ty) = (other.id, other.line, other.ty.clone());
            }
            if var.ty.is_none() {
                var.ty = other.ty.clone();
            }
            // Taken apart on one way, it is not to be used behind both.
            var.spent.extend(other.spent.iter().cloned());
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
                    let what = format!(
                        "has divergent `{shown}` states across branches (`{state}` vs `{other}`)"
                    );
                    self.diverge(&effect, what, line);
                }
                None => {}
            }
        }
        joined
    }

    fn join_all(&mut self, states: Vec<State>, line: usize) {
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

    /// `tail`: the block's value is what the function gives back.
    fn block(&mut self, block: &syn::Block, tail: bool) -> Option<Ty> {
        let mut uses = Imports::default();
        for stmt in &block.stmts {
            if let Stmt::Item(syn::Item::Use(item)) = stmt {
                uses.add(&item.tree, &mut Vec::new());
            }
        }
        self.local_uses.push(uses);
        let value = self.statements(block, tail);
        self.local_uses.pop();
        value
    }

    /// What is walked next is the block that the names around it hold for.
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
            false => Frame::Block { base, statement: 0 },
        });
        self.local_statics.push(self.statics_of(block));
        let mut value = None;
        let mut gave = false;
        for (idx, stmt) in block.stmts.iter().enumerate() {
            let start = stmt.span().byte_range().start;
            if let Some(Frame::Block { statement, .. }) = self.frames.last_mut() {
                *statement = start;
            }
            let cfg = cfg::text_of(&cfg::attrs_of(stmt));
            if !cfg.is_empty() {
                self.cfgs.insert(start, cfg);
            }
            if let Some(value) = taken_first(stmt) {
                self.statements_of
                    .insert(value.span().byte_range().start, start);
            }
            let is_last = idx + 1 == block.stmts.len();
            match stmt {
                Stmt::Local(local) => self.local(local),
                Stmt::Expr(expr, None) if is_last => {
                    value = self.value(expr, tail);
                    gave = true;
                }
                Stmt::Expr(expr, _) => {
                    let ty = self.value(expr, false);
                    self.discard(ty.as_ref(), self.line(expr.span()));
                }
                Stmt::Macro(stmt) => {
                    let ty = self.macro_call(&stmt.mac);
                    self.discard(ty.as_ref(), self.line(stmt.mac.span()));
                }
                Stmt::Item(item) => self.inner_item(item),
            }
        }
        self.local_statics.pop();
        self.frames.pop();
        if tail && !gave {
            self.exit(false);
        }
        self.leave_scope(base);
        value
    }

    /// An item in a body: its code is checked with the function's, and has no effect but in a
    /// handler.
    fn inner_item(&mut self, item: &syn::Item) {
        let mut blocks = Vec::new();
        let mut values = Vec::new();
        let mut handler = false;
        match item {
            syn::Item::Fn(item) => blocks.push((&item.sig, &*item.block, None)),
            syn::Item::Const(item) => values.push(&*item.expr),
            syn::Item::Static(item) => values.push(&*item.expr),
            syn::Item::Macro(item) => {
                if let Some(name) = &item.ident {
                    self.local_macros
                        .insert(name.to_string(), item.mac.tokens.clone());
                }
            }
            syn::Item::Impl(item) => {
                handler = item.trait_.as_ref().is_some_and(|(_, path, _)| {
                    self.expand(&names_of(path)).iter().any(|found| {
                        let name = found.path.last();
                        name.is_some_and(|name| self.symbols.effects.contains_key(name))
                    })
                });
                let owner = Some(&*item.self_ty);
                for item in &item.items {
                    match item {
                        syn::ImplItem::Fn(item) => blocks.push((&item.sig, &item.block, owner)),
                        syn::ImplItem::Const(item) => values.push(&item.expr),
                        _ => {}
                    }
                }
            }
            syn::Item::Trait(item) => {
                for item in &item.items {
                    if let syn::TraitItem::Fn(item) = item {
                        blocks.extend(item.default.iter().map(|block| (&item.sig, block, None)));
                    }
                }
            }
            _ => {}
        }
        let was_free = self.free;
        self.free |= handler;
        let was_lowered = self.lowered;
        self.lowered &= !handler;
        self.apart(|walk| {
            for (sig, block, owner) in blocks {
                let inner = InnerFn {
                    base: walk.state.vars.len(),
                    frame: walk.frames.len(),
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
        });
        self.free = was_free;
        self.lowered = was_lowered;
    }

    /// The names the parameters of a function in the body bind, with their types where these are
    /// known. `owner` is the type its `impl` is for.
    fn params_in(
        &self,
        sig: &syn::Signature,
        owner: Option<&syn::Type>,
    ) -> Vec<(String, Option<Ty>)> {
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
                syn::FnArg::Receiver(this) => all.push(("self".to_string(), written(&this.ty))),
                syn::FnArg::Typed(param) => match &*param.pat {
                    Pat::Ident(name) => all.push((name.ident.to_string(), written(&param.ty))),
                    pat => {
                        let mut bound = Vec::new();
                        self.bindings(pat, None, &mut bound);
                        let names = bound.iter().map(|one| one.name.ident.to_string());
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
            let name = self.symbols.used_as(&using.name).capability_param_name();
            let value = init.expr.span().byte_range().start;
            self.edit(start..value, format!("let {name} = {borrow}("));
            let semi = local.semi_token.span().byte_range().start;
            self.edit(semi..semi, ")".to_string());
            return;
        }
        let base = self.state.vars.len();
        self.touch(&init.expr, &Use::By(&local.pat));
        let (ty, place) = self.scrutinee(&init.expr);
        if let Some((_, otherwise)) = &init.diverge {
            let bound = self.state.clone();
            self.not_matched(&local.pat, ty.as_ref(), place, line);
            self.none_left(&local.pat, &init.expr);
            self.value(otherwise, false);
            self.state = bound;
        }
        let moved = (init.diverge.is_none() || self.cannot_fail(&local.pat))
            && self.move_out(&[&local.pat], &init.expr, ty.as_ref());
        let mut kept = Vec::new();
        if !moved {
            let takings = self.takings(&local.pat, &init.expr, ty.as_ref(), None, true);
            let (parts, left) = sorted(takings);
            self.take_in_let(&parts, local);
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
        is_plain(name) && self.symbols.is_unit_struct(&self.expand(&names))
    }

    /// The names of a pattern that matched the value of type `ty` at `place`. A pattern that
    /// takes a linear value apart consumes it; `_` takes nothing.
    fn bind_pat_at(&mut self, pat: &Pat, ty: Option<&Ty>, place: Place, line: usize) {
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
                if ident.by_ref.is_some() {
                    self.looked_at(ty.as_ref(), place, line);
                    self.bind(&ident.ident.to_string(), ty.map(Ty::referenced), line);
                } else {
                    self.take(place);
                    self.bind(&ident.ident.to_string(), ty, line);
                }
            }
            Pat::Type(typed) => {
                let said = self.ty(&typed.ty);
                let ty = if said.is_known() { Some(&said) } else { ty };
                self.bind_pat_at(&typed.pat, ty, place, line);
            }
            Pat::Paren(inner) => self.bind_pat_at(&inner.pat, ty, place, line),
            Pat::Reference(inner) => {
                let was = std::mem::replace(&mut self.behind_ref, true);
                self.bind_pat_at(&inner.pat, None, Place::Inside, line);
                self.behind_ref = was;
            }
            Pat::Wild(_) => self.looked_at(ty, place, line),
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
                    // What stands behind `..` is counted from the end.
                    let at = match rest {
                        Some(rest) if idx == rest => continue,
                        Some(rest) if idx > rest => (fields.len() + idx).saturating_sub(count),
                        _ => idx,
                    };
                    named.insert(at.to_string());
                    self.bind_field(part, &owner, &at.to_string(), ty, line);
                }
                self.not_named(&owner, &named, ty, line);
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
                self.not_named(&owner, &named, ty, line);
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
                            self.bind(&name.ident.to_string(), ty.cloned(), line);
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

    fn bind_field(&mut self, pat: &Pat, owner: &str, field: &str, whole: Option<&Ty>, line: usize) {
        let ty = self.symbols.field(owner, field, whole);
        self.bind_pat_at(
            pat,
            ty.as_ref().filter(|ty| ty.is_known()),
            Place::Temp,
            line,
        );
    }

    /// The fields a pattern leaves to `..`: a linear value among them is dropped.
    fn not_named(
        &mut self,
        owner: &str,
        named: &BTreeSet<String>,
        whole: Option<&Ty>,
        line: usize,
    ) {
        // Its own fields are no linear values: a `#[linear]` struct is taken apart as one.
        for field in self.symbols.fields_of(owner) {
            if !named.contains(field) {
                let ty = self.symbols.field(owner, field, whole);
                self.discard(ty.as_ref(), line);
            }
        }
    }

    /// The struct a path names, or the variant (`Enum::Variant`), where a value of `whole` is
    /// taken apart or put together.
    fn owner_of(&self, path: &syn::Path, whole: Option<&Ty>) -> String {
        let names = names_of(path);
        let last = names.last().cloned().unwrap_or_default();
        if let Some(whole) = whole.filter(|whole| self.symbols.has_variant(&whole.name, &last)) {
            return format!("{}::{last}", whole.name);
        }
        if let Some(variant) = self.variant_named(&self.expand(&names)) {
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

    /// Whether every value of its type matches `pat`: also one that takes a struct apart, which
    /// [`takes_any`] does not know of.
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
            _ => takes_any(pat),
        }
    }

    /// Whether every value that is this variant matches `pat`.
    fn takes_way(&self, pat: &Pat, way: &str) -> bool {
        let is_way = |path: &syn::Path| path.segments.last().is_some_and(|last| last.ident == way);
        match pat {
            Pat::TupleStruct(parts) => {
                is_way(&parts.path) && parts.elems.iter().all(|part| self.cannot_fail(part))
            }
            Pat::Struct(parts) => {
                is_way(&parts.path) && parts.fields.iter().all(|part| self.cannot_fail(&part.pat))
            }
            Pat::Paren(inner) => self.takes_way(&inner.pat, way),
            Pat::Or(cases) => cases.cases.iter().any(|case| self.takes_way(case, way)),
            _ => false,
        }
    }

    /// Whether what does not match `pat` holds no payload: `Ok(x)` leaves only the `Err`s.
    fn takes_all_payload(&self, pat: &Pat) -> bool {
        match pat {
            Pat::TupleStruct(parts) => {
                parts
                    .path
                    .segments
                    .last()
                    .is_some_and(|last| last.ident == "Ok" || last.ident == "Some")
                    && parts.elems.iter().all(|part| self.cannot_fail(part))
            }
            Pat::Paren(inner) => self.takes_all_payload(&inner.pat),
            _ => self.cannot_fail(pat),
        }
    }

    /// Whether a value of `ty` that none of these patterns took holds nothing linear.
    fn rest_is_free(&self, ty: Option<&Ty>, taken: &[&Pat]) -> bool {
        let Some(ways) = ty.and_then(|ty| self.symbols.ways(ty)) else {
            return false;
        };
        let mut linear = ways.iter().filter(|(_, is_linear)| *is_linear);
        linear.all(|(way, _)| taken.iter().any(|pat| self.takes_way(pat, way)))
    }

    /// The way on which `pat` did not match: a value that is an `Err` or a `None` there holds
    /// nothing linear any more.
    fn not_matched(&mut self, pat: &Pat, ty: Option<&Ty>, place: Place, line: usize) {
        if self.takes_all_payload(pat) || self.rest_is_free(ty, &[pat]) {
            self.take(place);
        } else {
            self.looked_at(ty, place, line);
        }
    }

    // ---- conditions ----

    /// The states after a condition held, and after it did not. `then` is what runs where it
    /// holds, of an `if`.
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
                self.touch(&guard.expr, &Use::By(&guard.pat));
                let (ty, place) = self.scrutinee(&guard.expr);
                let before = self.state.clone();
                let moved = self.cannot_fail(&guard.pat)
                    && self.move_out(&[&guard.pat], &guard.expr, ty.as_ref());
                // An inner pattern in the guard of an arm or the condition of a `while` moves
                // nothing: what it takes is kept, as where there is no `then` to write in.
                let mut kept = Vec::new();
                if !moved {
                    let takings =
                        self.takings(&guard.pat, &guard.expr, ty.as_ref(), None, then.is_some());
                    let (parts, left) = sorted(takings);
                    if let Some(then) = then {
                        self.take_in_condition(&parts, &guard.expr, then);
                    }
                    kept = left;
                }
                self.not_matched(&guard.pat, ty.as_ref(), place, line);
                self.none_left(&guard.pat, &guard.expr);
                let not = std::mem::replace(&mut self.state, before);
                self.bind_pat(&guard.pat, ty.as_ref(), place);
                self.keep(kept, place);
                (self.state.clone(), not)
            }
            Expr::Binary(both) if matches!(both.op, syn::BinOp::And(_) | syn::BinOp::Or(_)) => {
                let is_and = matches!(both.op, syn::BinOp::And(_));
                let base = self.state.vars.len();
                // A `let` stands in no `||`.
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
                if let Some((idx, is_empty)) = self.asks_if_empty(expr) {
                    let empty = if is_empty { &mut held } else { &mut not };
                    empty.vars[idx].holds = Holds::Nothing;
                }
                (held, not)
            }
        }
    }

    /// The container that a condition asks about, and whether it is empty where it holds.
    fn asks_if_empty(&self, expr: &Expr) -> Option<(usize, bool)> {
        match expr {
            Expr::Paren(inner) => self.asks_if_empty(&inner.expr),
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
        let idx = self.var_at(&path.path.get_ident()?.to_string())?;
        let ty = self.state.vars[idx].ty.as_ref()?;
        (is_container(&ty.name) && self.symbols.is_linear(ty)).then_some(idx)
    }

    /// `pat` took every `Some` and did not match: what `expr` (`v.pop()`) took from is empty.
    fn none_left(&mut self, pat: &Pat, expr: &Expr) {
        if self.takes_all_payload(pat) {
            self.nothing_in(expr);
        }
    }

    /// `expr` (`v.pop()`) gave `None`.
    fn nothing_in(&mut self, expr: &Expr) {
        let Expr::MethodCall(call) = expr else { return };
        let Some(idx) = self.container_var(&call.receiver) else {
            return;
        };
        let name = call.method.to_string();
        let ty = self.state.vars[idx].ty.as_ref();
        let tells = match ty.is_some_and(|ty| is_iterator(&ty.name)) {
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
        if tells {
            self.take(Place::Var(idx));
        }
    }

    // ---- expressions ----

    /// The value of an expression, moved to whoever asked for it.
    fn value(&mut self, expr: &Expr, tail: bool) -> Option<Ty> {
        let ty = self.value_of(expr, tail);
        match expr {
            Expr::If(_) | Expr::Match(_) => self.or_linear(ty, self.reading.expr(expr.span())),
            _ => ty,
        }
    }

    fn value_of(&mut self, expr: &Expr, tail: bool) -> Option<Ty> {
        let ty = match expr {
            // One way may give what was made here, and another what was not.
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
                self.let_go();
            }
            self.exit(is_error(expr));
        }
        ty
    }

    fn branch(&mut self, branch: &syn::ExprIf, tail: bool) -> Option<Ty> {
        let base = self.state.vars.len();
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
        self.join_exits(vec![after_then, after_else], tail, line);
        ty
    }

    fn choice(&mut self, choice: &syn::ExprMatch, tail: bool) -> Option<Ty> {
        let base = self.state.vars.len();
        // An arm may bind a name like that of the variable: which one it is, is told in front.
        let held_in = self.place_path(&choice.expr);
        let (scrutinee, place) = self.scrutinee(&choice.expr);
        // Where an arm takes nothing (`_`), the value is still there.
        let arms: Vec<&Pat> = choice.arms.iter().map(|arm| &arm.pat).collect();
        let takes = |pat: &&Pat| self.takes_apart(pat) || binds_by_value(pat);
        let moved =
            arms.iter().all(takes) && self.move_out(&arms, &choice.expr, scrutinee.as_ref());
        let mut before = self.state.clone();
        let mut after = Vec::new();
        let mut ty = None;
        let mut taken = Vec::new();
        for arm in &choice.arms {
            let at = arm.pat.span();
            let line = self.line(at);
            self.state = before.clone();
            // The guard of an arm before may have taken what the pattern looks at.
            if let Some((var, steps)) = &held_in {
                self.touch_var(*var, steps, &Use::By(&arm.pat), at, at.byte_range().start);
            }
            let mut kept = Vec::new();
            if !moved {
                let guard = arm.guard.as_ref().map(|(_, guard)| &**guard);
                let takings = self.takings(&arm.pat, &choice.expr, scrutinee.as_ref(), guard, true);
                let (parts, left) = sorted(takings);
                self.take_in_arm(&parts, &arm.body);
                kept = left;
            }
            self.frames.push(Frame::Scope {
                base,
                in_body: false,
            });
            // What the arms before took is not what comes here.
            if takes_any(&arm.pat) && self.rest_is_free(scrutinee.as_ref(), &taken) {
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
                .any(|pat| !takes_any(pat) && self.takes_all_payload(pat));
            if is_none || (takes_any(&arm.pat) && some_taken) {
                self.nothing_in(&choice.expr);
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
                // What the pattern took is taken only where the guard holds; what the guard
                // itself did is done on both ways.
                not.vars.truncate(before.vars.len());
                if let Place::Var(idx) = place {
                    not_taken(&mut not.vars[idx], &before.vars[idx], &bound[idx]);
                }
                before = self.join(before, not, line);
                self.state = held;
                // The pattern takes only now, and the guard may have taken the same.
                if let Some((var, steps)) = &held_in {
                    let end = guard.span().byte_range().end;
                    self.touch_var(*var, steps, &Use::Bound(&arm.pat), at, end);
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
        self.join_exits(after, tail, self.line(choice.match_token.span));
        ty
    }

    /// The ways of a tail are ways out, each judged by itself: they need not agree on an index.
    fn join_exits(&mut self, mut states: Vec<State>, tail: bool, line: usize) {
        if tail && self.floor.is_none() {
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

    fn look(&mut self, expr: &Expr) -> Option<Ty> {
        let (ty, place) = self.place(expr);
        self.looked_at(ty.as_ref(), place, self.line(expr.span()));
        ty
    }

    /// The type of an expression and where its value is, without moving it. A place of a
    /// variable is used here as a whole, asked once for the outermost one.
    fn place(&mut self, expr: &Expr) -> (Option<Ty>, Place) {
        self.touch(expr, &Use::Whole);
        self.place_quietly(expr)
    }

    /// [`Self::look`] at what a place is a part of, which was asked about with the whole place.
    fn look_quietly(&mut self, expr: &Expr) -> Option<Ty> {
        let (ty, place) = self.place_quietly(expr);
        self.looked_at(ty.as_ref(), place, self.line(expr.span()));
        ty
    }

    /// The same without asking about the use: of what was asked about already, or is not used.
    fn place_quietly(&mut self, expr: &Expr) -> (Option<Ty>, Place) {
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
            Expr::Paren(inner) => return self.place_quietly(&inner.expr),
            Expr::Group(inner) => return self.place_quietly(&inner.expr),
            Expr::Field(field) => {
                let base = self.look_quietly(&field.base);
                let member = member_name(&field.member);
                let ty = base.and_then(|base| self.field_of(&base, &member));
                return (ty, Place::Inside);
            }
            Expr::Index(index) => {
                self.look(&index.expr);
                self.look(&index.index);
                return (None, Place::Inside);
            }
            Expr::Reference(inner) => {
                if let Some(ty) = self.lend(inner) {
                    return (Some(ty), Place::Inside);
                }
                let ty = self.look(&inner.expr);
                if inner.mutability.is_some()
                    && let Some(idx) = self.container_var(&inner.expr)
                    && self.state.vars[idx].holds == Holds::Nothing
                {
                    // It is empty here; who it is lent to may put something in.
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
                // `*` is no step of a place; the operand of `!` or `-` is a place of its own.
                let (ty, place) = if matches!(unary.op, syn::UnOp::Deref(_)) {
                    self.place_quietly(&unary.expr)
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
                self.looked_at(ty.as_ref(), place, line);
                if matches!(unary.op, syn::UnOp::Deref(_)) {
                    return (ty, Place::Inside);
                }
                None
            }
            Expr::Call(call) => self.call(call),
            Expr::MethodCall(call) => self.method_call(call),
            Expr::Macro(call) => self.macro_call(&call.mac),
            Expr::Try(inner) => {
                let ty = self.value(&inner.expr, false);
                self.leave_early(true);
                self.exit(true);
                ty.and_then(|ty| ty.payload())
            }
            Expr::Return(ret) => {
                if let Some(value) = &ret.expr {
                    self.value(value, false);
                }
                let is_error = ret.expr.as_deref().is_some_and(is_error);
                self.leave_early(is_error);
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
                    let mut ways = vec![self.state.clone()];
                    let mut broke = None;
                    if let Some(frame) = frame {
                        ways.extend(frame.breaks);
                        broke = frame.ty;
                    }
                    self.join_all(ways, line);
                    ty.or(broke).map(Ty::any)
                }
            },
            Expr::Loop(l) => self.repeat(l.label.as_ref(), Head::Forever, &l.body, line),
            Expr::While(l) => self.repeat(l.label.as_ref(), Head::While(&l.cond), &l.body, line),
            Expr::ForLoop(l) => {
                let over = self.value(&l.expr, false);
                self.use_outside(&l.expr, over.as_ref(), "into_iter", "for", line);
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
                    self.look(&both.left);
                    self.look(&both.right);
                }
                None
            }
            Expr::Let(_) => {
                self.condition(expr, None);
                None
            }
            Expr::Struct(made) => {
                let owner = self.owner_of(&made.path, None);
                let ty = if owner.contains("::") {
                    Some(Ty::named(&owner))
                } else {
                    self.type_named(&self.expand(&names_of(&made.path)))
                };
                let ty = ty.map(|ty| self.made(ty));
                let holds_ports = ty.as_ref().is_some_and(|ty| ty.is_made);
                let mut given = Vec::new();
                for field in &made.fields {
                    let put = self.value(&field.expr, false);
                    let at = field.expr.span();
                    if holds_ports && !self.is_lent(at) {
                        self.hand_on(put.as_ref(), self.line(at));
                    }
                    given.push((member_name(&field.member), put));
                }
                if let Some(rest) = &made.rest {
                    // The fields that are written are not taken from it.
                    let written: Vec<String> = made
                        .fields
                        .iter()
                        .map(|field| member_name(&field.member))
                        .collect();
                    self.touch(rest, &Use::Without(&written));
                    let from = self.look_quietly(rest);
                    if holds_ports {
                        self.hand_on(from.as_ref(), self.line(rest.span()));
                    }
                }
                ty.map(|ty| Ty {
                    is_made: ty.is_made,
                    ..self.symbols.built(&owner, &given)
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
                self.look(&cast.expr);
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
                            (var.name.clone(), ty)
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
                self.apart(|walk| {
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
        // In a function in the body, a parameter is not the variable of its name around it.
        if let [name] = names.as_slice()
            && let Some(idx) = self.var_at(name)
        {
            return (self.state.vars[idx].ty.clone(), Place::Var(idx));
        }
        let found = self.expand(&names);
        let line = self.line(path.span());
        let callee = names.join("::");
        if self.names_state(&names, &found) {
            self.use_static(&callee, line);
            return (None, Place::Temp);
        }
        // A function given as a value is called by whoever takes it: its effects are needed here.
        let symbols = self.symbols;
        match symbols.function(&found, self.owner) {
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
                // A variant with fields is a function here.
                if let Some(variant) = self.variant_named(&found)
                    && self.symbols.fields_of(&variant).is_empty()
                {
                    return (Some(self.symbols.built(&variant, &[])), Place::Temp);
                }
                if names.len() == 1 {
                    return (self.type_named(&found), Place::Temp);
                }
            }
        }
        (None, Place::Temp)
    }

    /// The value that `left` gets, moved to it. Where `left` takes a variable apart
    /// (`T { id: n } = t`), Rust moves no more than a pattern would, and is not told to: what it
    /// takes is kept.
    fn assigned(&mut self, left: &Expr, value: &Expr) -> Option<Ty> {
        let pat = self.place_path(value).and_then(|_| pattern_assigned(left));
        let Some(pat) = pat else {
            return self.value(value, false);
        };
        self.touch(value, &Use::By(&pat));
        let (ty, place) = self.scrutinee(value);
        let (_, kept) = sorted(self.takings(&pat, value, ty.as_ref(), None, false));
        self.take(place);
        self.keep(kept, place);
        ty
    }

    /// `left` gets a value of `ty`: where it takes that apart (`(x, _) = ..`), each place in it by
    /// itself.
    fn assign(&mut self, left: &Expr, ty: Option<Ty>, line: usize) {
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

    /// The parts of what stands on the left of a `=` that takes a value of `ty` apart, each with the
    /// type of what it gets, where `ty` tells. `None` of one place.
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
            // A tuple struct, or the one variant of an `enum`: no other call stands there.
            Expr::Call(call) => {
                let Expr::Path(path) = &*call.func else {
                    return None;
                };
                let owner = self.shape_named(&path.path, whole);
                let part = |at: usize| field(&owner, &at.to_string());
                let count = self.symbols.fields_of(&owner).len();
                Some(row(&call.args, &part, count))
            }
            Expr::Struct(made) => {
                let owner = self.shape_named(&made.path, whole);
                let fields = made.fields.iter();
                let parts = fields.map(|part| {
                    let ty = field(&owner, &member_name(&part.member));
                    (&part.expr, ty)
                });
                Some(parts.collect())
            }
            _ => None,
        }
    }

    fn assign_place(&mut self, left: &Expr, ty: Option<Ty>, line: usize) {
        // What was made here has no ports but those asked for, and stays so.
        let into = match left {
            Expr::Field(field) => root_name(&field.base),
            _ => root_name(left),
        };
        let into = into.and_then(|name| self.var_at(&name));
        let into = into.and_then(|idx| self.state.vars[idx].ty.as_ref());
        if into.is_some_and(Ty::holds_made) {
            self.hand_on(ty.as_ref(), line);
        }
        let (_, place) = self.place_quietly(left);
        self.written_anew(left);
        let Place::Var(idx) = place else {
            return;
        };
        let overwritten = self.state.vars[idx].clone();
        if self.state.reachable {
            self.lost(&overwritten, "is overwritten without being consumed");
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

        if let [name] = names.as_slice()
            && self.root(name).is_some()
        {
            self.values(&call.args);
            // A parameter of a function in the body is not the closure of its name around it.
            if self.var_at(name).is_some() && self.closure_params.contains(name) {
                let own = self.symbols.capabilities(&self.func.effects, &self.open);
                let own = own.into_iter().map(|(effect, is_mut)| Given {
                    effect,
                    is_mut,
                    is_open: false,
                });
                let given: Vec<Given> = own.collect();
                self.give(&given, call.paren_token, args);
            }
            return None;
        }

        // `Effect::op(..)`: a call on the capability.
        let symbols = self.symbols;
        let found = self.expand(&names);
        let effect = found
            .iter()
            .filter(|_| names.len() >= 2)
            .filter_map(|found| found.path.iter().rev().nth(1))
            .find_map(|name| self.effect_called(name))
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
                self.move_index(&effect, step, &callee, line);
            }
            if let Some(op_name) = path.path.segments.last() {
                let start = path.path.span().byte_range().start;
                let end = op_name.ident.span().byte_range().start;
                self.edit(start..end, format!("{}.", self.capability(&effect)));
            }
            if let Some(sig) = &sig {
                self.call_known(sig, &callee, call.paren_token, args);
            }
            return op.and_then(|op| op.ret);
        }

        if matches!(last, "Ok" | "Some") && call.args.len() == 1 {
            let inner = self.values(&call.args).remove(0)?;
            let wrapper = if last == "Ok" { "Result" } else { "Option" };
            return Some(Ty::with(wrapper, vec![inner]));
        }

        match symbols.function(&found, self.owner) {
            Callee::Std(effect) => {
                self.args(&call.args, None);
                self.call_std(&effect, &callee, line);
                None
            }
            Callee::Known(sig) => {
                self.args(&call.args, Some(sig));
                self.call_known(sig, &callee, call.paren_token, args);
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
                            self.use_outside(arg, ty.as_ref(), method, &callee, line);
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
                let variant = self.variant_named(&found);
                let tuple_ty = self.type_named(&found);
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
                    return Some(self.symbols.built(&variant, &given));
                }
                // `Name(..)` of a tuple struct.
                tuple_ty.map(|ty| self.made(ty))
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
        // Which effects it takes is not clear: the call says so.
        let is_unclear = called.as_ref().is_some_and(Result::is_err);
        let capabilities = called.and_then(Result::ok).map(|(_, given)| given);
        args.iter()
            .map(|arg| match arg {
                Expr::Closure(closure) => {
                    self.closure(
                        closure,
                        ClosureHint {
                            param: None,
                            capabilities: capabilities.clone(),
                            is_unclear,
                        },
                    );
                    None
                }
                _ => {
                    let ty = self.value(arg, false);
                    // What is lent was asked for where it was lent.
                    if !self.is_lent(arg.span()) {
                        self.hand_on(ty.as_ref(), self.line(arg.span()));
                    }
                    ty
                }
            })
            .collect()
    }

    /// Whether a capability was lent there.
    fn is_lent(&self, span: Span) -> bool {
        let at = span.byte_range();
        self.edits.contains_key(&(at.start, at.end, 0))
    }

    /// The type of what is put together here.
    fn made(&self, mut ty: Ty) -> Ty {
        let effect = self.symbols.effects.get(&ty.name);
        ty.is_made = effect.is_some_and(|effect| self.symbols.is_port_struct(effect));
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
                .filter(|on| self.is_told(on))
                .cloned(),
        };
        let container = on
            .as_ref()
            .filter(|on| is_container(&on.name) && !symbols.types.contains(&on.name));
        if let Some(on) = container
            && (symbols.is_linear(&on.clone().owned()) || is_filling(&name))
            && matches!(symbols.method(Some(on), &name), Callee::Unknown)
        {
            return self.container_call(call, &name, on, place, line);
        }
        let callee = match symbols.method(on.as_ref(), &name) {
            // It may be a method of what the type is a `Deref` to.
            Callee::Unknown
                if ty.is_none()
                    && !on
                        .as_ref()
                        .is_some_and(|on| types::is_std(&on.pointee().name)) =>
            {
                symbols.method(None, &name)
            }
            callee => callee,
        };
        match callee {
            Callee::Known(sig) => {
                if sig.receiver == Receiver::Value {
                    self.take(place);
                }
                let mut sig = Cow::Borrowed(sig);
                if let Some(ty) = ty.as_ref().filter(|ty| ty.pointee().is_made)
                    && let Some(own) = symbols.effects.get(&ty.pointee().name)
                {
                    sig.to_mut().effects.remove(own);
                }
                let sig = &*sig;
                self.args(&call.args, Some(sig));
                self.call_known(sig, &name, call.paren_token, ArgsEnd::of(&call.args));
                if sig.receiver == Receiver::Ref {
                    self.looked_at(ty.as_ref(), place, line);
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
                self.looked_at(ty.as_ref(), place, line);
                matches!(name.as_str(), "clone" | "to_owned")
                    .then(|| ty.map(Ty::owned))
                    .flatten()
            }
        }
    }

    /// Whether a type that was read says which methods a value has: it is one of the program, or
    /// one of the standard library whose methods are known.
    fn is_told(&self, ty: &Ty) -> bool {
        let ty = ty.pointee();
        let is_own = |name: &String| {
            self.symbols.types.contains(name) || self.symbols.effects.contains_key(name)
        };
        std::iter::once(&ty.name).chain(&ty.also).any(is_own)
            || types::is_std(&ty.name)
            || ty.is_tuple()
            || outside(ty).is_some()
    }

    /// `v.push(..)` and the like: the variable holds something from here on.
    fn fill(&mut self, idx: usize, holds: Holds, line: usize) {
        let id = self.next_var;
        self.next_var += 1;
        let var = &mut self.state.vars[idx];
        if var.holds == Holds::Nothing {
            (var.id, var.line) = (id, line);
        }
        var.holds = holds;
    }

    /// A method of a container or an iterator that holds linear values, or is given one: what
    /// becomes of the values inside. What it gives back is said by the reading of the types.
    fn container_call(
        &mut self,
        call: &syn::ExprMethodCall,
        name: &str,
        on: &Ty,
        place: Place,
        line: usize,
    ) -> Option<Ty> {
        let given = self.args(&call.args, None);
        let is_lent = on.by_ref;
        let is_iterator = is_iterator(&on.name);
        // `into_iter().map(drop)`
        let drops = call.args.iter().any(|arg| {
            matches!(arg, Expr::Path(path) if path.path.segments.last().is_some_and(|last| last.ident == "drop"))
        });
        if is_filling(name) && !is_iterator {
            if name == "append"
                && let Some(Expr::Reference(from)) = call.args.first()
                && let Some(idx) = self.container_var(&from.expr)
            {
                self.take(Place::Var(idx));
            }
            let now = added(name, on, &given).map(|args| Ty { args, ..on.clone() });
            if let (Some(now), Place::Var(idx)) = (now, place)
                && !is_lent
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
        let is_empty = matches!(place, Place::Var(idx) if !is_lent && self.state.vars[idx].holds == Holds::Nothing);
        if (may_drop || drops) && !is_empty && !(is_lent && is_iterator) && self.state.reachable {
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
        if is_lent {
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
        // What a stopped iterator leaves was said, or was asked for by `any` and the like.
        if takes || (may_drop && matches!(place, Place::Temp)) {
            self.take(place);
        } else {
            self.looked_at(Some(on), place, line);
        }
        (name == "by_ref").then(|| on.clone().referenced())
    }

    /// A method of `Result` or `Option`: what becomes of the value inside.
    fn wrapper_call(
        &mut self,
        call: &syn::ExprMethodCall,
        name: &str,
        wrapped: &Ty,
        place: Place,
        line: usize,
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
                        is_unclear: false,
                    },
                ),
                _ => self.value(arg, false),
            };
        }
        if borrows {
            self.looked_at(Some(wrapped), place, line);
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

    fn macro_call(&mut self, mac: &syn::Macro) -> Option<Ty> {
        let path = names_of(&mac.path);
        let name = path.last().cloned().unwrap_or_default();
        let line = self.line(mac.path.span());
        // A longer path leads to a module, and not to a macro of the body.
        let local = self.local_macros.get(&name).filter(|_| path.len() == 1);
        let own = match local {
            Some(tokens) => Some(self.symbols.hidden_in(tokens.clone(), self.module)),
            None => self.symbols.hidden_in_macro(&path, self.module),
        };
        if let Some(hidden) = own {
            self.hidden(&name, hidden, line);
        } else if name == "include" {
            self.report(
                RsfxCode::E0107,
                format!(
                    "function `{}` takes in Rust with `include!`, which rsfx cannot follow; make it a `mod`",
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
        let Some(args) = macro_args(&name, mac) else {
            self.opaque_macro(&name, mac, line);
            return None;
        };
        let looks = looks_of(&name);
        let only_looks = looks.is_some();
        let mut value = None;
        if only_looks {
            for text in args.iter().filter_map(text_of) {
                for shown in names_shown(&text) {
                    let names = [shown];
                    if self.root(&names[0]).is_none()
                        && self.names_state(&names, &self.expand(&names))
                    {
                        self.use_static(&names[0], line);
                    }
                }
            }
        }
        let mut matched = None;
        match looks {
            Some(Looks::Format(at)) => {
                if let Some(format) = args.get(at) {
                    self.touch_shown(format, &args);
                }
            }
            // The value is held against its pattern, as that of a `match` is.
            Some(Looks::Pattern) => matched = matches_args(mac),
            None => {}
        }
        for (at, arg) in args.iter().enumerate() {
            // `name = value` names an argument of a format.
            let arg = match arg {
                Expr::Assign(named) if only_looks => &named.right,
                _ => arg,
            };
            if only_looks {
                let ty = match &matched {
                    Some(matched) if at == 0 => {
                        self.touch(arg, &Use::By(&matched.pat));
                        let (ty, place) = self.scrutinee(arg);
                        self.looked_at(ty.as_ref(), place, self.line(arg.span()));
                        ty
                    }
                    _ => self.look(arg),
                };
                if at == 0 && matches!(name.as_str(), "write" | "writeln") {
                    self.use_outside(arg, ty.as_ref(), "write_fmt", &format!("{name}!"), line);
                }
            } else {
                value = self.value(arg, false);
            }
        }
        // A panic is no way out that anything is asked of; an error is one, so the linear values
        // and the grades are looked at there.
        match leaves(mac) {
            Leaves::Panics => self.state.reachable = false,
            Leaves::ReturnsError => {
                self.leave_early(true);
                self.exit(true);
                self.state.reachable = false;
            }
            Leaves::MayReturnError => {
                self.leave_early(true);
                self.exit(true);
            }
            Leaves::GoesOn => {}
        }
        if matches!(name.as_str(), "assert" | "ensure")
            && let Some((idx, true)) = args.first().and_then(|arg| self.asks_if_empty(arg))
        {
            self.take(Place::Var(idx));
        }
        value.filter(|_| name == "dbg")
    }

    /// A macro whose arguments are not Rust expressions: nothing the checks follow may be in it.
    fn opaque_macro(&mut self, name: &str, mac: &syn::Macro, line: usize) {
        let mut hidden = self.symbols.hidden_in(mac.tokens.clone(), self.module);
        let mut names = Vec::new();
        idents(mac.tokens.clone(), &mut names);
        let linear = names.into_iter().find(|name| {
            self.var_at(name)
                .is_some_and(|idx| self.state.vars[idx].holds != Holds::Nothing)
        });
        hidden.needs_capability = hidden.needs_capability.or(linear);
        let mut declared = HashMap::new();
        for item in thread_locals(mac) {
            declared.insert(item.ident.to_string(), false);
        }
        self.local_statics.push(declared);
        let mut names = Vec::new();
        idents(mac.tokens.clone(), &mut names);
        for name in names {
            if self
                .local_statics
                .iter()
                .rev()
                .find_map(|all| all.get(&name))
                == Some(&true)
            {
                hidden.effects.insert(static_effect());
            }
        }
        self.local_statics.pop();
        self.hidden(name, hidden, line);
    }

    /// What a macro may do is done here.
    fn hidden(&mut self, name: &str, hidden: Hidden, line: usize) {
        for effect in &hidden.effects {
            self.require(effect, false, "macro", name, line);
            self.use_effect(effect, Count { min: 0, max: None });
        }
        if let Some(followed) = hidden.needs_capability {
            self.report(
                RsfxCode::E0107,
                format!(
                    "function `{}` uses `{followed}` inside `{name}!`, which rsfx cannot follow; bind the value with `let` first",
                    self.func.name
                ),
                line,
            );
        }
    }

    // ---- closures and loops ----

    /// Walk something that has its own `return` and `?`, and may run any number of times.
    fn apart<T>(&mut self, walk: impl FnOnce(&mut Self) -> T) -> T {
        let base = self.state.vars.len();
        let before = self.state.clone();
        let floor = self.floor.replace(base);
        let loops = std::mem::take(&mut self.loops);
        let left = std::mem::replace(&mut self.left, vec![BTreeSet::new(); base]);
        let value = walk(self);
        self.leave_scope(base);
        // What was taken on a way that left by `return` or `?` is taken behind it, too, and so is
        // what was taken in front of it: that a new value is given in it may never happen.
        let left = std::mem::replace(&mut self.left, left);
        let ways = left.into_iter().zip(&before.vars);
        for (var, (left, before)) in self.state.vars.iter_mut().zip(ways) {
            var.spent.extend(left);
            var.spent.extend(before.spent.iter().cloned());
        }
        self.loops = loops;
        self.floor = floor;
        self.state.reachable = before.reachable;
        for (effect, count) in &mut self.state.usage {
            let was = used(&before.usage, effect);
            if *count != was {
                *count = was.unbounded();
            }
        }
        value
    }

    fn closure(&mut self, closure: &syn::ExprClosure, hint: ClosureHint) -> Option<Ty> {
        let around = (self.available.clone(), self.less.clone());
        let line = self.line(closure.or1_token.span());
        let bar = closure.or1_token.span().byte_range().start;
        if let Some(&with) = self.body.with_closures.get(&bar) {
            match hint.capabilities.filter(|given| !given.is_empty()) {
                Some(given) => {
                    self.edit(with..bar, String::new());
                    let params: Vec<String> = given
                        .iter()
                        .map(|given| match given.is_open {
                            // Its type is what the call gives.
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
                    let end = closure.or2_token.span().byte_range().start;
                    self.edit(end..end, format!("{comma}{}", params.join(", ")));
                    for one in given.iter().filter(|one| one.is_mut) {
                        // What it is part of is lent to whoever calls the closure.
                        let whole = self.held(&one.effect).filter(|held| *held != one.effect);
                        if let Some(whole) = whole {
                            self.available.remove(&whole);
                            self.available.insert_mut(one.effect.clone(), true);
                            self.less.insert(whole, one.effect.clone());
                        }
                    }
                }
                None if hint.is_unclear => {}
                None => self.report(
                    RsfxCode::E0108,
                    format!(
                        "function `{}` has a `with |..|` closure that is not given straight to a function with effects",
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
            let end = closure.or2_token.span().byte_range().start;
            self.edit(end..end, format!("{comma}{}", params.join(", ")));
        }
        let index = self.state.index.clone();
        let was_async = self.in_async;
        self.in_async |= closure.asyncness.is_some();
        let around_body = self.frames.len();
        self.frames.push(match &*closure.body {
            Expr::Block(_) => Frame::Again,
            _ => Frame::Bare,
        });
        let base = self.state.vars.len();
        self.frames.push(Frame::Scope {
            base,
            in_body: matches!(&*closure.body, Expr::Block(_)),
        });
        let value = self.apart(|walk| {
            for (idx, param) in closure.inputs.iter().enumerate() {
                let ty = hint.param.as_ref().filter(|_| idx == 0);
                walk.bind_pat(param, ty, Place::Temp);
            }
            walk.value(&closure.body, false)
        });
        self.frames.truncate(around_body);
        self.in_async = was_async;
        (self.available, self.less) = around;
        self.same_index(&index, "a closure", line);
        value
    }

    /// What may run any number of times must leave every indexed effect as it found it.
    fn same_index(&mut self, before: &BTreeMap<Effect, String>, within: &str, line: usize) {
        for (effect, state) in before {
            if self.state.index.get(effect).is_some_and(|now| now != state) {
                let shown = self.shown(effect);
                self.diverge(
                    effect,
                    format!("moves `{shown}` on from `{state}` inside {within}, which may run any number of times"),
                    line,
                );
            }
        }
    }

    fn enter_loop(&mut self, label: Option<&syn::Label>, is_block: bool) {
        self.loops.push(Loop {
            label: label.map(|label| label.name.ident.to_string()),
            is_block,
            base: self.state.vars.len(),
            breaks: Vec::new(),
            continues: Vec::new(),
            ty: None,
            rest: None,
        });
    }

    /// `break` (with the type of its value) or `continue` (`None`).
    fn jump(&mut self, label: Option<&syn::Lifetime>, breaks: Option<Option<Ty>>) {
        let target = self.loops.iter().rposition(|frame| match label {
            Some(label) => frame.label.as_deref() == Some(&label.ident.to_string()),
            None => !frame.is_block,
        });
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

    /// A loop is walked twice: once unheard, to see what a round does before it goes round
    /// again, and once from a state that allows for any number of such rounds.
    fn repeat(
        &mut self,
        label: Option<&syn::Label>,
        head: Head<'_>,
        body: &syn::Block,
        line: usize,
    ) -> Option<Ty> {
        let entry = self.state.clone();
        let said = self.diagnostics.len();
        let exits = self.exits.len();
        let settled = self.settled.clone();
        let diverged = self.diverged.clone();
        let said_spent = self.said_spent.clone();
        let (_, rounds, _) = self.round(label, head, body);
        self.diagnostics.truncate(said);
        self.exits.truncate(exits);
        self.settled = settled;
        self.diverged = diverged;
        self.said_spent = said_spent;

        self.state = entry.clone();
        for round in rounds.iter().filter(|round| round.reachable) {
            for (var, after) in self.state.vars.iter_mut().zip(&round.vars) {
                // What a round took is taken where the next one starts.
                var.spent.extend(after.spent.iter().cloned());
                if var.holds == Holds::Nothing && after.holds != Holds::Nothing {
                    *var = Var {
                        holds: Holds::Maybe,
                        spent: std::mem::take(&mut var.spent),
                        ..after.clone()
                    };
                }
            }
            for (effect, count) in &round.usage {
                let was = used(&self.state.usage, effect);
                if *count != used(&entry.usage, effect) {
                    self.state.usage.insert(effect.clone(), was.unbounded());
                }
            }
            for (effect, state) in &entry.index {
                if round.index.get(effect).is_some_and(|now| now != state) {
                    let shown = self.shown(effect);
                    self.diverge(
                        effect,
                        format!("moves `{shown}` on from `{state}` inside a loop, which may run any number of times"),
                        line,
                    );
                }
            }
        }
        let start = self.state.vars.clone();
        let (not_entered, mut rounds, frame) = self.round(label, head, body);
        if let Head::While(_) = head {
            // A round is left through the condition: what that empties, it empties then too.
            for round in &mut rounds {
                for (idx, before) in start.iter().enumerate() {
                    if before.holds != Holds::Nothing
                        && not_entered.vars[idx].holds == Holds::Nothing
                    {
                        round.vars[idx].holds = Holds::Nothing;
                    }
                }
            }
        }
        let mut ways = frame.breaks;
        if !matches!(head, Head::Forever) {
            ways.push(not_entered);
            ways.extend(rounds);
        }
        self.state = entry;
        self.join_all(ways, line);
        frame.ty
    }

    /// One round: the state where the loop's head ends it, those that go round again, and the
    /// loop's frame.
    fn round(
        &mut self,
        label: Option<&syn::Label>,
        head: Head<'_>,
        body: &syn::Block,
    ) -> (State, Vec<State>, Loop) {
        let base = self.state.vars.len();
        self.enter_loop(label, false);
        let around_round = self.frames.len();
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
                    self.bind(REST, Some(over.clone()), line);
                    if let Some(frame) = self.loops.last_mut() {
                        frame.rest = Some(base);
                    }
                }
                self.bind_pat(pat, over.and_then(round).as_ref(), Place::Temp);
            }
        }
        self.enter_body();
        let ty = self.block(body, false);
        self.frames.truncate(around_round);
        self.discard(ty.as_ref(), self.line(body.span()));
        if self.loops.last().is_some_and(|frame| frame.rest.is_some()) {
            self.take(Place::Var(base));
        }
        self.leave_scope(base);
        let Some(mut frame) = self.loops.pop() else {
            unreachable!("this round's frame");
        };
        let mut rounds = std::mem::take(&mut frame.continues);
        rounds.push(self.state.clone());
        (ended, rounds, frame)
    }
}

#[derive(Clone, Copy)]
enum Head<'e> {
    Forever,
    While(&'e Expr),
    /// With the type of the linear values it goes over.
    For(&'e Pat, Option<&'e Ty>),
}

/// What stands before the closing parenthesis of a call.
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

/// Whether an expression makes a container (or an `Option`) with nothing in it.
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

/// The variable a place is in: `a` of `a.b.c`.
fn root_name(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Path(path) => path.path.get_ident().map(ToString::to_string),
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

/// `Err(..)`: a way out that is an error.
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

/// The variable that holds a value which is taken apart.
const TAKEN: &str = "__rsfx_taken";

/// The variable of a block that holds what an inner pattern moved into the one above.
const HELD: &str = "__rsfx_held";

/// `P` binds its names from `from`, which holds the value it took.
fn bound_from(part: &Part, from: &str) -> String {
    match &part.pattern {
        None => String::new(),
        // It matched this value before the names were taken out of it.
        Some(pattern) if part.can_fail => {
            format!("let {pattern} = {from} else {{ unreachable!() }}; ")
        }
        Some(pattern) => format!("let {pattern} = {from}; "),
    }
}

/// A pattern as it is written from its tokens, on one line.
fn written(pat: &Pat) -> String {
    pat.to_token_stream().to_string()
}

/// Where a statement can be put at the start of a block.
fn start_of(block: &syn::Block) -> usize {
    match block.stmts.first() {
        Some(first) => first.span().byte_range().start,
        None => block.brace_token.span.close().byte_range().start,
    }
}

/// The same structs, one step further in: at the field or variant `name`, `among` as [`Step`] has
/// it.
fn under<'p>(mut all: Vec<Outer<'p>>, name: &str, among: usize) -> Vec<Outer<'p>> {
    for site in all.iter_mut().flat_map(|one| &mut one.sites) {
        let name = name.to_string();
        site.at.insert(0, Step { name, among });
    }
    all
}

/// The parts that are received by a move, and the places that are to be kept.
fn sorted(all: Vec<Taking>) -> (Vec<Part>, Vec<Spent>) {
    let mut parts = Vec::new();
    let mut kept = Vec::new();
    for one in all {
        match one {
            Taking::Moved(part) => parts.push(part),
            Taking::Kept(spent) => kept.push(spent),
        }
    }
    (parts, kept)
}

/// Makes the variable of a scrutinee what it is where the guard of an arm does not hold: `after`
/// is it behind the guard, `bound` behind the pattern of the arm, and `before` in front of both.
/// What the pattern took is there again; what the guard did stays. (What the pattern leaves for the
/// walk to refuse is kept only where the guard holds, so that `after` has none of it.)
fn not_taken(after: &mut Var, before: &Var, bound: &Var) {
    if after.holds == bound.holds {
        *after = Var {
            spent: std::mem::take(&mut after.spent),
            ..before.clone()
        };
    }
}

/// What a macro that only looks at its arguments looks at.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Looks {
    /// Values, and what the format shows that stands at this place among the arguments.
    Format(usize),
    /// A value that is held against a pattern.
    Pattern,
}

/// The macros of the standard library, and those of `anyhow`, that only look at their arguments
/// (`None`: it is none of them, and takes what it is given).
fn looks_of(name: &str) -> Option<Looks> {
    match name {
        "println" | "print" | "eprintln" | "eprint" | "format" | "format_args" | "panic"
        | "unreachable" | "todo" | "unimplemented" | "bail" | "anyhow" => Some(Looks::Format(0)),
        "write" | "writeln" | "assert" | "debug_assert" | "ensure" => Some(Looks::Format(1)),
        "assert_eq" | "assert_ne" | "debug_assert_eq" | "debug_assert_ne" => Some(Looks::Format(2)),
        "matches" => Some(Looks::Pattern),
        _ => None,
    }
}

/// Whether a value may be one of these variants that is not among the `named` ones (`None`: not
/// known).
fn has_another(ways: &[(String, Option<bool>)], named: &[String]) -> Option<bool> {
    let others = ways.iter().filter(|(way, _)| !named.contains(way));
    any_of(others.map(|(_, has)| *has))
}

/// The type argument at `at` of a type as it is written (`Option<T>`).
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

/// The names an expression may use: a few too many do no harm.
fn names_used(expr: &Expr) -> BTreeSet<String> {
    fn of(tokens: TokenStream, out: &mut BTreeSet<String>) {
        // A name behind a single `.` is a field or a method.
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
                        out.extend(names_shown(&text.value()));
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

/// What a statement takes apart, if it does so before all else: it can be moved to a variable in
/// front of the statement.
fn taken_first(stmt: &Stmt) -> Option<&Expr> {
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

/// Whether a pattern has a `ref mut` in it.
fn lends_to_change(pat: &Pat) -> bool {
    match pat {
        Pat::Ident(name) => name.by_ref.is_some() && name.mutability.is_some(),
        Pat::Paren(inner) => lends_to_change(&inner.pat),
        Pat::Type(inner) => lends_to_change(&inner.pat),
        Pat::Or(cases) => cases.cases.iter().any(lends_to_change),
        Pat::Tuple(tuple) => tuple.elems.iter().any(lends_to_change),
        Pat::TupleStruct(parts) => parts.elems.iter().any(lends_to_change),
        Pat::Struct(parts) => parts.fields.iter().any(|part| lends_to_change(&part.pat)),
        _ => false,
    }
}

/// What stands on the left of a `=` that takes a value apart, as the pattern it is, in which each
/// place that gets something (`x.a`, `*x`) is a name. `None` of one place.
fn pattern_assigned(left: &Expr) -> Option<Pat> {
    fn name_places(left: &mut Expr) {
        match left {
            Expr::Tuple(tuple) => tuple.elems.iter_mut().for_each(name_places),
            Expr::Array(array) => array.elems.iter_mut().for_each(name_places),
            Expr::Call(call) => call.args.iter_mut().for_each(name_places),
            Expr::Struct(made) => {
                let fields = made.fields.iter_mut();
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

/// Whether a pattern is a name for the whole value, which is moved to it.
fn binds_by_value(pat: &Pat) -> bool {
    match pat {
        Pat::Ident(name) => name.by_ref.is_none(),
        Pat::Paren(inner) => binds_by_value(&inner.pat),
        _ => false,
    }
}

/// `matches!(value, pattern if guard)`
pub struct Matches {
    pub value: Expr,
    pub pat: Pat,
    pub guard: Option<Expr>,
}

pub fn matches_args(mac: &syn::Macro) -> Option<Matches> {
    let parser = |input: ParseStream<'_>| {
        let value = input.parse()?;
        input.parse::<syn::Token![,]>()?;
        let pat = Pat::parse_multi_with_leading_vert(input)?;
        let guard = match input.parse::<Option<syn::Token![if]>>()? {
            Some(_) => Some(input.parse()?),
            None => None,
        };
        input.parse::<Option<syn::Token![,]>>()?;
        Ok(Matches { value, pat, guard })
    };
    parser.parse2(mac.tokens.clone()).ok()
}

/// The expressions among a macro's arguments (`None`: they cannot be read as such).
pub fn macro_args(name: &str, mac: &syn::Macro) -> Option<Vec<Expr>> {
    if name == "matches" {
        let Matches { value, guard, .. } = matches_args(mac)?;
        return Some(std::iter::once(value).chain(guard).collect());
    }
    if let Ok(args) = mac.parse_body_with(Punctuated::<Expr, syn::Token![,]>::parse_terminated) {
        return Some(args.into_iter().collect());
    }
    // `vec![value; count]`
    let parser = |input: ParseStream<'_>| {
        let value = input.parse::<Expr>()?;
        input.parse::<syn::Token![;]>()?;
        Ok(vec![value, input.parse()?])
    };
    parser.parse2(mac.tokens.clone()).ok()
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

/// The names a format takes from around it: `"{COUNT:?}"`.
pub fn names_shown(text: &str) -> Vec<String> {
    let text = text.replace("{{", "");
    let parts = text.split('{').skip(1);
    let names = parts.filter_map(|part| part.split(['}', ':']).next());
    names
        .filter(|name| syn::parse_str::<syn::Ident>(name).is_ok())
        .map(str::to_string)
        .collect()
}

fn idents(tokens: TokenStream, out: &mut Vec<String>) {
    for token in tokens {
        match token {
            TokenTree::Group(group) => idents(group.stream(), out),
            TokenTree::Ident(ident) => out.push(ident.to_string()),
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::domain::code::RsfxCode;
    use crate::domain::effect_check::check_effects;
    use crate::domain::parser::parse_program;

    /// The codes said about `fn f` with this header and body.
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

    fn all(header: &str, cases: &[(&str, &[&str])]) {
        for (body, expected) in cases {
            assert_eq!(codes(header, body), *expected, "{header}\n{body}");
        }
    }

    #[test]
    fn a_tuple_of_names_takes_the_whole_payload() {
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
    fn a_linear_value_is_consumed_once_on_every_way() {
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
                // Looking at it, dropping it and putting it nowhere do not consume it.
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
    fn a_linear_value_is_followed_through_result_and_option() {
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

    /// Bodies over the containers of the standard library, and whether they lose a linear value.
    fn losses(mark: &str, bodies: &[&str]) -> Vec<bool> {
        let around = r#"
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
            let src = format!("{mark}{around}fn f(n: u64) -> Result<u64, String> {{ {body} }}");
            let diags = check_effects(&parse_program(&src).unwrap());
            assert!(
                diags.iter().all(|said| said.code == RsfxCode::E0201),
                "{body}: {diags:?}"
            );
            !diags.is_empty()
        };
        bodies.iter().map(of).collect()
    }

    #[test]
    fn a_linear_value_is_not_lost_in_a_container() {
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
            assert!(lost, "not said: {body}");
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
            assert!(!lost, "said of: {body}");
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
    fn a_grade_counts_what_runs_and_not_what_is_written() {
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
    fn a_macro_that_gives_back_an_error_leaves_by_an_error() {
        all(
            "-> Result<u64, String> with { mut Gate }",
            &[
                ("bail!(\"no\");", &["E0201"]),
                ("ensure!(k, \"no\"); Ok(spend(p))", &["E0201"]),
                ("panic!(\"no\");", &[]),
                // Nothing comes behind `bail!`; what stands behind `ensure!` does run.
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
    fn an_indexed_effect_agrees_where_ways_meet() {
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
    fn what_a_macro_hides_is_said() {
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
    fn a_name_is_not_enough_when_effects_differ() {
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

    /// Whether `with {}` is said to be broken by a body that is given these parameters.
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
            diags.iter().all(|said| said.code == RsfxCode::E0101),
            "{body}: {diags:?}"
        );
        !diags.is_empty()
    }

    #[test]
    fn a_handler_is_found_where_it_stands_in_something() {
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
            assert!(uses_the_log(params, body), "not said: ({params}) {body}");
        }
    }

    #[test]
    fn a_method_of_the_same_name_on_what_is_no_handler_is_fine() {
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
            assert!(!uses_the_log(params, body), "said of: ({params}) {body}");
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
    fn a_misplaced_using_or_with_closure_is_said() {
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
