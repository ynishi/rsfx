//! A single traversal of a function body along its control flow. It determines how often each
//! effect is used, the current state of each indexed effect, whether each linear value was
//! consumed, and what each call means. The lowering edits the source according to the call
//! meanings.
//!
//! The walk reads the [`ExpandedBody`]: the code of the macros stands in the place of their calls and
//! is walked like written code. A position is one of this text, or of that of a call that stays.
//!
//! ```text
//! ExpandedBody --> Walk --> diagnostics: the line, the macro and the place of a token
//!     |              ^ |                 (CodeOfFn::location), each place once
//!     |              | +--> TextEdits of each text --> Edits of the body as written
//!     |              | |                           \-> E0107: rsfx cannot write the edit
//!     |              | +--> moves: written at once, or the destructuring is recorded (spent)
//!     |              |
//!     \--> a call that stays --> call_code --> its text, walked in the place of the call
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
//!                             its arguments                   its code
//! cannot be expanded          as they are written             the rules are searched for effects
//! which macro is not certain  as they are written             its code is searched for effects
//! is too large                where its code has them         is walked
//!   beyond a limit            only for what they need         is searched for effects
//! ```
//!
//! The code of a call that is too large is in texts of its own. While the walk is in one of them,
//! [`Walk::text`] is that text. Everything else goes on as before: a value is that of the call, and the
//! statements are those of the block around it. Each call in such a text leads to the next one. The
//! number of nodes around one ([`MAX_WALKED_NESTING`]) and the number of tokens ([`MAX_WALKED`]) have
//! a limit. Beyond it the linear values that the code names count as used, because what becomes of them
//! is not known ([`Walk::unwalked_call`]).
//!
//! The code of a call that is not walked may leave the function or a loop
//! ([`leaving`](crate::domain::leaving)). The state after it then counts only as long as no other path
//! is certain ([`State::doubts`]): without knowing what the call does, the walk does not report a
//! linear value that it might consume.

mod binding;
mod branches;
mod calls;
mod containers;
mod destructure;
mod effects;
mod exits;
mod loops;
mod macro_calls;
mod moves;
mod needs;
mod patterns;
mod places;
mod report;
mod statements;
mod values;
mod variables;

use crate::domain::ast::{Diagnostic, Effect, EffectSet, FnDecl};
use crate::domain::body::parse_body;
use crate::domain::call_code::CallCode;
use crate::domain::code::RsfxCode;
use crate::domain::edits::{WalkedText, into_written};
use crate::domain::expanded_body::{CodeOfFn, ExpandedBody, SourcePlace, TextKind};
use crate::domain::linear_parts::Gone;
use crate::domain::macros::{Origin, Written};
use crate::domain::members::{Brace, Members};
use crate::domain::scopes::Scopes;
use crate::domain::spent::{Destructured, Step};
use crate::domain::symbols::{Open, Placed, Receiver, Symbols, Ty, TypeRef, params_of};
#[cfg(doc)]
use crate::domain::types::innermost_variable;
use crate::domain::types::{AroundMacros, Binding, BodyTypes};
use crate::domain::word::Word;
use crate::domain::{linear_parts, types};
use anyhow::{Result, anyhow};
pub use effects::capability_param;
use loops::is_closure_type;
pub use macro_calls::names_in_format;
#[cfg(doc)]
use macro_calls::{MAX_WALKED, MAX_WALKED_NESTING};
#[cfg(test)]
use macro_calls::{ReadOnly, read_only_macro};
#[cfg(doc)]
use statements::first_scrutinee;
use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::ops::Range;
use std::rc::Rc;
use syn::{Expr, Pat};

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
        return Err(anyhow!(
            "rsfx cannot read the body of `{}`",
            func.name.written()
        ));
    };
    let mut available = func.effects.clone();
    for using in code.usings() {
        available.insert_mut(symbols.used_as(&using.name), using.is_mut);
    }
    let place = Rc::new(CodeOfFn::new(placed, Rc::clone(&code), TextKind::Body));
    let types = Rc::new(reading_of(placed, &code, symbols));
    let scopes = Scopes::new(symbols, &placed.module, code.text());
    let body = InText::new(0, place, types, scopes);
    let mut walk = Walk {
        placed,
        func,
        module: &placed.module,
        owner_type: placed.owner_type(),
        symbols,
        body_types: Rc::clone(&body.types),
        texts: vec![WalkedText::new(&body.place)],
        text: body,
        texts_of_calls: BTreeMap::new(),
        walked: 0,
        calls: BTreeMap::new(),
        macros: BTreeMap::new(),
        defined: AroundMacros::new(),
        available,
        port_effects: symbols.parameter_effects(placed),
        open: Rc::new(symbols.open_effects(func, &placed.module)),
        withheld: BTreeMap::new(),
        closure_params: BTreeSet::new(),
        bounds: placed.bounds.clone(),
        unrestricted: placed.handles.is_some(),
        in_async: false,
        lowered: placed.lowered,
        state: State::start(func),
        next_doubt: 0,
        uncounted: BTreeSet::new(),
        loops: Vec::new(),
        floor: None,
        exits: Vec::new(),
        next_var: 0,
        parts: Vec::new(),
        reported_vars: BTreeSet::new(),
        reused_patterns: BTreeSet::new(),
        destructured_on_exit: Vec::new(),
        reported_state_errors: BTreeSet::new(),
        diagnostics: Vec::new(),
        missing: Vec::new(),
        moves: Edits::new(),
        cfgs: BTreeMap::new(),
        behind_ref: false,
        frames: Vec::new(),
        is_value: placed.nameless,
        inner_fns: Vec::new(),
        owner_of_item: None,
    };
    walk.function();
    let (edits, unwritable) = into_written(&mut walk.texts);
    for (text, one) in &unwritable {
        walk.report_unwritable(*text, one);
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
        reading.calls = with_args.calls;
        // As in the contract itself, nothing is known of their types.
        let of_calls = reading.calls.values_mut();
        for variable in of_calls.flat_map(|around| around.variables.values_mut()) {
            if let Some(Binding::Param(_)) = variable.binding {
                variable.ty = None;
            }
        }
    }
    reading
}

/// What a diagnostic has the line of.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Line {
    /// The function, or its parameters.
    Head,
    /// The token at this position of the text of this number.
    Of { text: usize, at: usize },
}

/// The name of a variable or of a label. Only a name of the same origin refers to it
/// ([`innermost_variable`]).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct LocalName {
    text: Word,
    origin: Origin,
    /// Where the token is written ([`Written::at`]). The names of the function's head have none.
    at: usize,
}

impl LocalName {
    /// A name that no macro generates.
    fn plain(text: &str) -> Self {
        Self {
            text: Word::from_source(text),
            origin: Origin::default(),
            at: 0,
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

/// The verb when an operation is called on its capability.
const OPERATION: &str = "effect operation";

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
    /// The places in its value that hold no value.
    gone: Gone,
    /// The linear structs that patterns destructured on some control-flow path to here, where the
    /// generated Rust moves nothing: rustc lets them be used again, so the walk reports that.
    destructured: BTreeSet<Destructured>,
}

#[derive(Debug, Clone)]
struct State {
    reachable: bool,
    vars: Vec<Var>,
    usage: Usage,
    index: BTreeMap<Effect, Word>,
    /// The calls on the way to here that may have left the function or a loop instead, each with a
    /// number of its own. Where two paths join, one that has more of them than the other does not
    /// count ([`Self::is_surer_than`]).
    doubts: BTreeSet<usize>,
}

impl State {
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
    index: BTreeMap<Effect, Word>,
    is_error: bool,
    /// [`State::doubts`]
    doubts: BTreeSet<usize>,
}

/// Where the value of an expression is.
#[derive(Debug, Clone, Copy)]
enum Place {
    Var(usize),
    /// A field that can be moved out of a variable on its own: its number in [`Walk::parts`].
    Part(usize),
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
    /// The same type, with its home.
    owner_type: Option<Ty>,
    symbols: &'a Symbols,
    /// The text that is walked now: that of the body, or one with the code of a call.
    text: InText<'a>,
    /// The types in the body.
    body_types: Rc<BodyTypes>,
    /// Every text that was walked so far, by its number. The first one is the body. The code of a
    /// call is one text for each place that leads to it.
    texts: Vec<WalkedText>,
    /// The numbers of the texts with the code of a call, by the number of the text with the call and
    /// the position of its `!`. The second traversal of a loop walks the same texts again.
    texts_of_calls: BTreeMap<(usize, usize), usize>,
    /// The number of tokens in the texts that were walked for the current call in the body, again for
    /// each time. It is 0 outside of such a call.
    walked: usize,
    /// The calls that stay whose code was read, by the same.
    calls: BTreeMap<(usize, usize), Rc<StayingCall>>,
    /// How many variables and loops are around each `macro_rules!`, by where the tokens of its rules
    /// are written. As long as the macro is in scope, they are the first ones.
    macros: BTreeMap<Written, (usize, usize)>,
    /// The macros that the texts of these calls define.
    defined: AroundMacros,
    available: EffectSet,
    /// The effects of the ports the function receives as ordinary arguments (it has no `with`).
    port_effects: BTreeSet<Effect>,
    /// The effects that are type parameters of the function.
    open: Rc<Open>,
    /// Inside a `with |..|` closure: each capability the closure does not have, since its caller
    /// holds it, mapped to the capability the closure receives instead.
    withheld: BTreeMap<Effect, Effect>,
    /// The parameters that are closures: they run with the function's capabilities.
    closure_params: BTreeSet<LocalName>,
    /// The trait that bounds each type parameter.
    bounds: HashMap<Word, Ty>,
    /// In a handler: any effect is allowed here.
    unrestricted: bool,
    /// In an `async` block or closure: blocking the thread here delays other tasks.
    in_async: bool,
    /// Whether rsfx lowers the function: then each capability it uses must be a parameter.
    lowered: bool,
    state: State,
    /// The number of the next one of [`State::doubts`].
    next_doubt: usize,
    /// The effects with a use on a path that does not count because of its [`State::doubts`].
    uncounted: BTreeSet<Effect>,
    loops: Vec<Loop>,
    /// Inside a closure: the index of its first variable. `return` and `?` exit only the closure.
    floor: Option<usize>,
    exits: Vec<Exit>,
    next_var: usize,
    /// The places of [`Place::Part`]: the index of the variable and the path in it.
    parts: Vec<(usize, linear_parts::Path)>,
    /// The variables already reported on.
    reported_vars: BTreeSet<usize>,
    /// The indexed effects for which a state error (E0302) was already reported.
    reported_state_errors: BTreeSet<Effect>,
    /// The patterns already reported for a second use, by the number of their text and the byte they
    /// start at.
    reused_patterns: BTreeSet<(usize, usize)>,
    /// Inside a closure or an `async` block: the destructured fields of the enclosing variables on
    /// the paths that exit it through `return` or `?`, by their index in [`State::vars`].
    destructured_on_exit: Vec<BTreeSet<Destructured>>,
    /// Each with the place that it is about.
    diagnostics: Vec<(Diagnostic, (TextKind, SourcePlace))>,
    missing: Vec<(Diagnostic, Effect)>,
    /// See [`Analysis::moves`]. Their positions are those of the body as written: a move has edits
    /// at several places, and is written only if it can be at all of them
    /// ([`Walk::can_write_moves`]).
    moves: Edits,
    /// The `#[cfg(..)]`s of each statement of the body as written that has any, by its start. Code
    /// inserted before the statement gets the same `#[cfg(..)]`s.
    cfgs: BTreeMap<usize, String>,
    /// In a pattern that starts with `&`: nothing is moved.
    behind_ref: bool,
    /// The constructs that enclose the current position, the innermost last.
    frames: Vec<Frame>,
    /// The body is the value of a `const` or a `static`, so the text has no braces around it.
    is_value: bool,
    /// The enclosing functions defined in the body, the innermost last.
    inner_fns: Vec<InnerFn>,
    /// The name of the type that the innermost enclosing `impl` in the body is for.
    owner_of_item: Option<Ty>,
}

/// The text that is walked, with what depends on the positions in it.
struct InText<'a> {
    /// Its number in [`Walk::texts`].
    number: usize,
    place: Rc<CodeOfFn>,
    types: Rc<BodyTypes>,
    /// The items and `use`s of the enclosing blocks and `mod`s.
    scopes: Scopes<'a>,
    /// [`Walk::declared`], once it was asked for.
    declared: OnceCell<Rc<Declared>>,
    /// Maps the start of a value to where the statement in which it is the first expression
    /// ([`first_scrutinee`]) starts in the body as written, if that has the statement.
    statements_of: BTreeMap<usize, usize>,
    /// The calls whose arguments the walk is in, by the position of their `!`.
    args_of: Vec<usize>,
    /// For the code of a call: that call, and the number of the text among those of the call.
    own: Option<(Rc<StayingCall>, usize)>,
    /// The depth of the syntax tree around the code, in the texts around it.
    depth: usize,
}

impl<'a> InText<'a> {
    fn new(number: usize, place: Rc<CodeOfFn>, types: Rc<BodyTypes>, scopes: Scopes<'a>) -> Self {
        Self {
            number,
            place,
            types,
            scopes,
            declared: OnceCell::new(),
            statements_of: BTreeMap::new(),
            args_of: Vec::new(),
            own: None,
            depth: 0,
        }
    }

    fn code(&self) -> &Rc<ExpandedBody> {
        self.place.code()
    }
}

/// What the types of a text declare, and what its `{`s mean for names, by their position.
struct Declared {
    members: Rc<Members>,
    braces: Rc<HashMap<usize, Brace>>,
}

/// A call that stays in a text of which not only the arguments as written count.
struct StayingCall {
    code: CallCode,
    /// What the texts declare, each by its number among those of the call.
    declared: Vec<Rc<Declared>>,
}

/// What becomes of the value of a call whose code is walked.
#[derive(Clone, Copy)]
enum Wanted {
    /// The value is moved to where the call is. `tail` as for [`Walk::value`].
    Value { tail: bool },
    /// Where the value is, as [`Walk::place_unchecked`] has it.
    Place,
    /// Nothing: the call is a statement or an item.
    Nothing,
}

/// What some code of a macro needs that the walk does not see.
#[derive(Default)]
struct Needs {
    /// The effects that need no capability.
    effects: BTreeSet<Effect>,
    /// The first name that needs one: a capability cannot be passed inside a macro.
    capability: Option<String>,
}

/// What the names in the code of a call need.
#[derive(Default)]
struct NeedsInCode {
    /// What each place in the arguments needs that the walk sees.
    walked: BTreeMap<(TextKind, SourcePlace), Needs>,
    others: Vec<OtherName>,
}

/// A name that the walk does not see.
struct OtherName {
    place: (TextKind, SourcePlace),
    /// Whether it is no method of a receiver of unknown type.
    is_known: bool,
    needs: Needs,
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

/// The code in an item of a body.
#[derive(Default)]
struct Inside<'i> {
    blocks: Vec<(&'i syn::Signature, &'i syn::Block)>,
    values: Vec<&'i Expr>,
    calls: Vec<&'i syn::Macro>,
    /// The type that it is an `impl` for.
    owner: Option<Ty>,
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

/// The pattern of a linear struct nested in another pattern.
struct Site<'p> {
    pat: &'p Pat,
    /// The path of the struct, as written.
    path: String,
    /// The struct the path resolves to.
    of: TypeRef,
    /// The type of the value it is matched against.
    ty: Ty,
    /// The steps to it from the value the whole pattern is matched against.
    at: Vec<Step>,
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
struct BoundName<'p> {
    name: &'p syn::PatIdent,
    /// The field it is the shorthand for (`T { id }`).
    field: Option<Word>,
    is_sure: bool,
}

impl<'a> Walk<'a> {
    fn function(&mut self) {
        let func = self.func;
        let params = params_of(func);
        let receiver = params.receiver;
        self.bounds.extend(params.bounds);
        if receiver != Receiver::None {
            let owner = self.owner_type.clone();
            let ty = owner.map(|ty| match receiver {
                Receiver::Ref => ty.referenced(),
                _ => ty,
            });
            self.bind(LocalName::plain("self"), ty, Line::Head);
        }
        for param in &params.typed {
            let is_closure = is_closure_type(&param.ty, &params.closure_type_params);
            if is_closure && let Pat::Ident(name) = &*param.pat {
                let name = LocalName::plain(Word::of(&name.ident).written());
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
                    func.name.written()
                ),
                Line::Head,
            );
        }
        let code = Rc::clone(self.text.code());
        let symbols = self.symbols;
        self.check_usings(&code);
        let used = code.usings();
        let used = used.map(|using| symbols.used_as(&using.name));
        for effect in func.effects.iter().cloned().chain(used) {
            let known = symbols.port_structs().get(&effect);
            if known.is_some_and(|known| known.is_generic) {
                let effect = self.shown(&effect);
                self.report(
                    RsfxCode::E0112,
                    format!(
                        "function `{}` takes `{effect}` as a capability, but that struct has type parameters; let it hold a `&dyn` of the trait, or take it as an argument",
                        func.name.written()
                    ),
                    Line::Head,
                );
            }
        }
        self.block(&code.body.block, true);
        self.leave_scope(0);
        self.check_exits();
    }
}

/// What precedes the closing parenthesis of a call.
#[derive(Clone, Copy)]
enum ArgsEnd {
    /// Nothing, or a comma.
    Open,
    Value,
}

/// The variable that holds a value that is destructured.
const TAKEN: &str = "__rsfx_taken";

#[cfg(test)]
mod tests {
    use super::{Diagnostic, ReadOnly, read_only_macro};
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
            "id(X)",
        ] {
            let mut largest = 0;
            for levels in (10..=120).step_by(10) {
                let step = step.replace('X', "deep!($($t)*)");
                let src = format!(
                    "macro_rules! deep {{ () => {{ {{ let _ = std::time::Instant::now(); 1u64 }} }}; (a $($t:tt)*) => {{ {step} }}; }}\n\
                     fn f(k: bool, n: u8) -> u64 with {{}} {{ deep!({}) }}\n\
                     fn id(n: u64) -> u64 {{ n }}\n",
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
            assert!((10..120).contains(&largest), "{step}: {largest}");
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

    /// A position tells a variable only together with its text: for one of these bodies, the `t` of
    /// the function, which is lost, and that of the macro are at the same one.
    #[test]
    fn a_variable_of_a_macro_is_told_by_its_text() {
        let long = " + 1".repeat(70);
        for pad in 0..40 {
            let pad = " ".repeat(pad);
            let src = format!(
                "#[linear]
struct T {{ id: u32 }}
fn mk() -> T {{ T {{ id: 1 }} }}
macro_rules! deep {{ ($n:ident, $e:expr) => {{{{ let $n = 1u32; $e{long} }}}}; }}
fn f() -> u32 {{{pad}let t = mk(); deep!(t, {{ let x = t; x }}) }}
"
            );
            let found = check_effects(&parse_program(&src).unwrap());
            let is_lost = |one: &Diagnostic| one.code == RsfxCode::E0201;
            assert!(
                found.len() == 1 && found.iter().all(is_lost),
                "{src}\n{found:?}"
            );
        }
    }
}
