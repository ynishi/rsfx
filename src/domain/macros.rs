//! Expansion of the program's own `macro_rules!` into items: `id!(Key);` may expand to a type and
//! its `impl`s.
//!
//! [`Configured::of`] returns the program in one configuration, both as written and with each call
//! replaced by its expansion, and the [`Macros`] of the program. It is the only place where a
//! program is expanded:
//!
//! ```text
//! Configured --> written    `#[deps(..)]`, which reads a macro where it is defined, and
//!            |              `#[seal_fields(..)]`, which reads it where a body calls it
//!            --> expanded   the names of the program (`Symbols::of`), every other rule, the proofs
//!            |              (`verus_lower`), the value generators of `rsfx test` (`own_types`)
//!            --> unexpanded the warning W0408
//! ```
//!
//! A call is expanded in item position in a module, and in member position in an `impl`, a `trait`
//! or an `extern` block.
//!
//! A call in a function body or in a contract stays in the program. [`Macros::calls_of_body`] tells
//! which macro each of them is a call of, and the code that it generates
//! ([`Macros::code_of_call`]). The rules read that code in the place of the call
//! ([`expanded_body`](crate::domain::expanded_body)), or as a text of its own if it does not fit
//! there ([`call_code`](crate::domain::call_code)). If the call cannot be expanded, all the rules of
//! its macro are read as tokens ([`name_tokens`](crate::domain::name_tokens)). The check of effects
//! and linear values reads the code that does not fit with
//! [`macro_code`](crate::domain::macro_code). The items in the code are in scope around the call
//! ([`generated_items`](crate::domain::generated_items)). [`Macros::cfgs_in_call`] finds the
//! predicates in it.
//!
//! ## `#[cfg(..)]`
//!
//! A `#[cfg(..)]` in an expansion is evaluated as in written code. The predicates may be assembled
//! from the arguments of a call (`#[cfg(feature = $f)]`), so they are known only after the
//! expansion:
//!
//! ```text
//! no configuration given --> nothing is removed, and a call is expanded once for each definition
//!                            of the macro that a `#[cfg(..)]` may select. This is the program of
//!                            which `cfg_ways` enumerates the configurations
//! a configuration        --> each expansion is stripped before it is processed further
//! ```
//!
//! An option that the enumeration did not find is unknown, and code that depends on it is kept
//! ([`KnownCfg`]).
//!
//! ## Name resolution
//!
//! ```text
//! the items, in order --> `macro_rules! m` --> `m` enters textual scope
//!                     --> `mod { .. }` ----> its macros leave scope at its `}`,
//!                     |                      except those of a `#[macro_use] mod`
//!                     --> `m!(..);` -------> the last `m` in scope; the items of the
//!                                            expansion are processed in the same way
//!                     --> `a::m!(..);` ----> the last `m` that the module `a` defines
//! ```
//!
//! The module of a path is resolved from the module of the call. If that module defines no `m` and
//! the path starts with none of `crate`, `self` and `super`, a `use` may have imported the module:
//! the result is the last `m` of the modules whose paths end with the path.
//!
//! If none of these finds a macro (`#[macro_export]`, a `use` of the macro), the result is the last
//! `m` defined anywhere. All of this also applies to a macro that another macro expands to: the
//! program is expanded again as long as that finds more macros (at most `MAX_ROUNDS` times), so a
//! call may precede the call that defines its macro.
//!
//! A call in a function body is resolved with the names in scope at the end of its module. A call
//! inside a macro is resolved with the names in scope where that macro is called, as in rustc.
//!
//! ## What is not expanded
//!
//! A call nested deeper than `MAX_DEPTH`, as in a recursive macro, stays unexpanded. If one call
//! written in the program leads to more than `MAX_CALLS` calls, none of it is expanded. The others
//! are listed in [`NotExpanded`].
//!
//! [`W0408`](crate::domain::code::RsfxCode::W0408) reports such a call, once for each call written
//! in the program: write out what it generates, or simplify the macro. It is reported only if the
//! scope or the path of the call determines the macro. A name that only equals that of a macro
//! elsewhere in the program may be a macro of another crate. A call in a function body has limits
//! of its own (`MAX_BODY_DEPTH`, `MAX_BODY_CALLS`), and is reported if it is in the place of an
//! item and may generate one.
//!
//! ## Fragments
//!
//! The rules of a macro are applied as in rustc:
//!
//! ```text
//! an operator (`==`), a lifetime (`'a`) --> one token, for `$x:tt` as for the tokens of a rule
//! `$x:ident`, `$x:lifetime`, `$x:tt` -----> the tokens passed in
//! any other `$x:kind` --------------------> one opaque unit, a group without delimiters. If it is
//!                                           passed on to another macro, no token of a rule matches
//!                                           it, `$y:tt` does, and any other `$y:kind` may
//! ```
//!
//! The delimiters of such a unit are not in the text of an expansion. Parentheses are added to its
//! code where the tokens around it would change what it means: `$e.len()`, with `*r` for `$e`, is
//! `(*r).len()`.
//!
//! Whether some rule matches may not be certain, as syntax that rustc accepts may be unknown here.
//! Then the call is not expanded ([`NotExpanded::Uncertain`]), rather than by the next rule.
//!
//! ## Differences from rustc
//!
//! * A macro that a `use` renames (`use a::say as shout;`) is not found by the new name.
//! * If a module redefines a macro after a function, a call in the body of that function resolves
//!   to the later definition.
//! * In the expansion of a call in a module, macro hygiene is not implemented: a local of the rule
//!   and an identifier passed in by the call are the same name here if they are spelled alike
//!   (`h!(t)` for a rule that has a `let t`). A correct program may be rejected for it. Rename the
//!   local in the rule. In the expansion of a call in a body, the two are told apart by their
//!   [`Origin`].
//! * The variables that a call in a body binds with names from its arguments, in a `let`
//!   (`d!(n); n`) or as a pattern (`p!(n) => n`), are in scope only in its expansion for a check
//!   that reads each expansion as a text of its own: after it, or in the arm of the `match`, such a
//!   name counts as a function or a `static` of the same name, if there is one, and a correct
//!   program may be rejected for it. Use another name. In an
//!   [`ExpandedBody`](crate::domain::expanded_body::ExpandedBody), they are in scope as in rustc.

use std::borrow::Cow;
use std::cell::{LazyCell, OnceCell, RefCell};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt;
use std::ops::Range;
use std::rc::Rc;

use proc_macro2::{Delimiter, Group, Ident, Literal, Punct, Spacing, TokenStream, TokenTree};
use quote::{ToTokens, quote};
use syn::parse::{Parse, ParseStream, Parser};
use syn::spanned::Spanned;
use syn::visit::{self, Visit};

use crate::domain::ast::{
    EffectTraitDecl, Item, MemberExpansion, ModuleContract, Program, RawMember, Span, Visibility,
};
use crate::domain::body::{parse_body, take_blocks};
use crate::domain::cfg::{KnownCfg, Pred, attrs_of, text_of};
use crate::domain::cfg_args::strip_expanded;
use crate::domain::cfg_strip::{
    in_part, nested, of_item, of_module, strip_statements, strip_tokens,
};
use crate::domain::changes::in_impl;
use crate::domain::macro_args::{std_macro, takes_no_code};
use crate::domain::parser::KEYWORDS;
use crate::domain::scopes::TextId;
use crate::domain::symbols::{Imports, bare, idents_of, is_std, module_at, names_of, submodule};

/// The maximum depth of nested macro expansion.
const MAX_DEPTH: usize = 8;

/// The maximum number of calls expanded for one call written in the program, that one included: a
/// macro that calls itself more than once multiplies the calls at each level of recursion.
const MAX_CALLS: usize = 10_000;

/// The maximum number of times a program is expanded to find the macros that macros define.
const MAX_ROUNDS: usize = 8;

/// The maximum depth of the calls that a call in a function body leads to: the default
/// `recursion_limit` of rustc.
const MAX_BODY_DEPTH: usize = 128;

/// The maximum number of different calls expanded for one call in a function body. Equal calls are
/// expanded once.
const MAX_BODY_CALLS: usize = 1_000;

/// The first of the numbers that take the place of the [level](Origin) in one text with several
/// expansions. Every level is below it: each of the calls around an expansion adds at most one.
pub const FIRST_NUMBER: usize = MAX_BODY_DEPTH + 2;

/// Whether the macro quotes its input tokens: they are not code of this program.
pub fn is_quote(name: &str) -> bool {
    takes_no_code(name)
        || matches!(
            name,
            "quote" | "quote_spanned" | "parse_quote" | "parse_quote_spanned"
        )
}

/// A program in one configuration, as written and with its macro calls expanded.
pub struct Configured<'a> {
    /// The program, with its macro calls as written.
    pub written: &'a Program,
    /// The program with each macro call replaced by the items it expands to. A call that cannot be
    /// expanded stays. Expanded code is attributed to the line of the call.
    pub expanded: Cow<'a, Program>,
    /// The macros of the program, to resolve a call in a function body.
    pub macros: Macros,
    /// The calls of macros of the program that are not expanded, at most one for each call written
    /// in the program.
    pub unexpanded: Vec<Unexpanded>,
    /// The code of the expansions that has a `#[cfg(..)]`. Collected only if no configuration was
    /// given.
    pub gated: Vec<GatedCode>,
}

/// A macro call that is not expanded.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Unexpanded {
    pub name: String,
    /// The macro of the call written in the program, if this call is in its expansion.
    pub expanded_from: Option<String>,
    pub why: NotExpanded,
    pub file: Option<String>,
    /// The line of the call written in the program.
    pub span: Span,
}

/// Why a macro call is not expanded.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NotExpanded {
    /// It is nested deeper than this limit: `MAX_DEPTH`, or `MAX_BODY_DEPTH` in a function body.
    Depth(usize),
    /// It leads to more calls than this limit: `MAX_CALLS`, or `MAX_BODY_CALLS` in a function body.
    Calls(usize),
    /// In a function body: a `#[cfg(..)]` is in the expansion, and no configuration was given.
    Configuration,
    /// None of the rules of the macro matches it.
    NoRule,
    /// Which of the rules of the macro matches it, or how, is not certain.
    Uncertain,
    /// The macro, or its expansion, has syntax that cannot be parsed here.
    Syntax,
    /// Its macro was found only in the last of `MAX_ROUNDS` passes.
    Rounds,
    /// In the code of an [`ExpandedBody`](crate::domain::expanded_body::ExpandedBody): it may be a
    /// call of another macro of that name, or it is in the arguments of such a call.
    OtherMacro,
}

impl fmt::Display for NotExpanded {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Depth(limit) => write!(f, "macro calls are nested more than {limit} deep"),
            Self::Calls(limit) => write!(f, "it leads to more than {limit} macro calls"),
            Self::Configuration => {
                f.write_str("the code that it generates depends on the configuration")
            }
            Self::NoRule => f.write_str("no rule of the macro matches it"),
            Self::Uncertain => {
                f.write_str("rsfx cannot determine which rule of the macro matches it")
            }
            Self::Syntax => f.write_str("the macro uses syntax that rsfx does not support"),
            Self::Rounds => write!(
                f,
                "its macro is defined through more than {MAX_ROUNDS} levels of macros that define macros"
            ),
            Self::OtherMacro => f.write_str("it is not certain which macro is called"),
        }
    }
}

/// Code of an expansion that has a `#[cfg(..)]` of its own.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GatedCode {
    /// The predicate of the call, combined with the enclosing ones.
    pub enclosing: Pred,
    /// The predicate of the code inside the expansion.
    pub pred: Pred,
    /// The macro of the call written in the program, and the file and line of that call.
    pub expanded_from: String,
    pub file: Option<String>,
    pub line: usize,
}

type Expanded = Result<Rc<Expansion>, NotExpanded>;

/// The `macro_rules!` of a program, and the one each name resolves to in each module.
#[derive(Default, Clone)]
pub struct Macros {
    /// The macro of each name in scope at the end of each module.
    at_end: HashMap<String, BTreeMap<String, MacroDef>>,
    /// Every definition of each name, in program order.
    all: BTreeMap<String, Vec<MacroDef>>,
    /// For [`Self::kind_of`].
    uses: ProgramUses,
    /// The configuration of the program, if one was given.
    cfg: Option<KnownCfg>,
    /// The expansions of the calls in bodies, by the module and the call, for the next check that
    /// reads the same body.
    expanded: RefCell<BTreeMap<(String, SameCalls), Expanded>>,
}

/// The `use`s of a program.
#[derive(Default, Clone)]
struct ProgramUses {
    /// Those of each module itself.
    of_modules: HashMap<String, Uses>,
    /// Those in the bodies of each module, and in the arguments of its macro calls.
    in_bodies: HashMap<String, Uses>,
    /// Those in the rules of the macros of all modules.
    in_rules: Uses,
}

#[derive(Default, Clone)]
struct Uses {
    /// The paths that are imported by each name.
    names: BTreeMap<String, BTreeSet<Vec<String>>>,
    /// Whether there is one that cannot be parsed: it may import any name.
    has_unknown: bool,
}

impl Uses {
    fn add(&mut self, item: &syn::ItemUse) {
        let mut imports = Imports::default();
        imports.add(&item.tree, &mut Vec::new());
        for (name, path) in imports.names {
            self.names.entry(name).or_default().insert(path);
        }
    }

    /// Adds the `use` that consists of these tokens.
    fn add_tokens(&mut self, tokens: &[TokenTree]) {
        // `$crate` is not Rust syntax outside of the rules of a macro.
        let is_crate =
            |at: usize| matches!(tokens.get(at), Some(TokenTree::Ident(name)) if name == "crate");
        let kept = tokens.iter().enumerate();
        let kept = kept.filter(|(at, token)| !(is_punct(Some(token), '$') && is_crate(at + 1)));
        match syn::parse2(kept.map(|(_, token)| token.clone()).collect()) {
            Ok(item) => self.add(&item),
            Err(_) => self.has_unknown = true,
        }
    }
}

/// What a macro call in a function body, or in the code of a macro, is a call of.
pub enum MacroKind {
    /// A macro of the standard library whose arguments are known ([`std_macro`]): they are in its
    /// expansion as they are written.
    Standard,
    /// A `macro_rules!` of the body or of the program.
    Own(Rc<Definition>),
    /// A macro whose arguments are not code: `stringify!`.
    NotCode,
    /// Any other: what it does with its arguments is unknown.
    Unknown,
}

impl MacroKind {
    /// The first of the definitions that a [`Lookup`] lists.
    fn own(found: &[&MacroDef]) -> Self {
        let used = found.first();
        used.map_or(Self::Unknown, |one| Self::Own(Rc::clone(&one.definition)))
    }

    /// Whether both are known to be the same macro, for calls of one name.
    fn is_same(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Standard, Self::Standard) | (Self::NotCode, Self::NotCode) => true,
            (Self::Own(one), Self::Own(other)) => one.id == other.id,
            _ => false,
        }
    }
}

/// A `macro_rules!`, from the source or from an expansion, with its module.
#[derive(Clone)]
struct MacroDef {
    module: String,
    name: String,
    definition: Rc<Definition>,
    /// Its `#[cfg(..)]`s, with the enclosing ones. Trivially true if a configuration was given.
    cfg: Pred,
}

/// Identifies a `macro_rules!`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum MacroId {
    /// One of a module: by its number in the program.
    Program(usize),
    /// One of a function body: by the positions of its name and of the tokens of its rules there,
    /// its name and its rules. One of another body that is equal in all of these has the same
    /// expansions.
    Body(Rc<(Vec<usize>, String, String)>),
    /// One that a macro called in a body generates: by its name and its rules, and by where each
    /// of their tokens is written.
    Generated(Rc<(String, String, Vec<Written>)>),
}

/// Where a token in the code of a macro is written: in the function body (or the contract) with the
/// call, or in the rules of a macro. As in the hygiene of rustc, a name refers to a variable only
/// if a token of the same origin binds it.
///
/// Expansions of one macro are told apart by their level: 0, or if the arguments of the call have
/// tokens from the rules of the same macro, one more than the highest level of these. Only the
/// tokens in the arguments may meet those that the expansion adds, so the variables of a macro that
/// calls itself are kept apart, and equal calls still have equal expansions:
///
/// ```text
/// m!(1)          --> let bad = 1; m!(@ bad)     `bad` of level 0
///   m!(@ bad)    --> bad + bad()                the argument of level 0, `bad()` of level 1
/// ```
///
/// Two calls side by side have expansions of the same level. That tells them apart only as long as
/// each is a text of its own: where both are in one text, each has a number of its own instead of
/// the level ([`FIRST_NUMBER`]).
#[derive(Debug, Clone, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Origin(Option<Rc<RulesOrigin>>);

/// The origin of a token in the rules of a macro.
#[derive(Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct RulesOrigin {
    id: MacroId,
    level: usize,
    /// Its origin where the macro is defined: the rules of a macro that another one generates may
    /// have tokens of several origins.
    outer: Origin,
}

impl Origin {
    /// Whether it is the code with the call, and not the rules of a macro.
    pub fn is_call_site(&self) -> bool {
        self.0.is_none()
    }

    /// The level or the number of the expansion that the token is from, and its origin where the
    /// macro is defined (`None`: it is not from the rules of a macro).
    pub fn expansion(&self) -> Option<(usize, &Self)> {
        let rules = self.0.as_deref()?;
        Some((rules.level, &rules.outer))
    }

    /// The level of the expansion of this macro that the token is from, if it is from its rules.
    fn level_of(&self, id: &MacroId) -> Option<usize> {
        let rules = self.0.as_deref()?;
        let own = (rules.id == *id).then_some(rules.level);
        own.max(rules.outer.level_of(id))
    }

    /// The number of the macro of the program whose rules have the token in their text (`None`: it
    /// is in the text of the body with the call, also in the rules of a macro that is defined
    /// there).
    fn program_macro(&self) -> Option<usize> {
        let rules = self.0.as_deref()?;
        match rules.id {
            MacroId::Program(number) => Some(number),
            MacroId::Body(_) | MacroId::Generated(_) => rules.outer.program_macro(),
        }
    }
}

/// The place of a token in the text of the program, whichever expansion has it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Source {
    /// This position of the body with the call.
    Body(usize),
    /// This position in the rules of a macro of the program.
    Rules { number: usize, at: usize },
}

/// Where a token is written.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Written {
    pub origin: Origin,
    /// Its position in the text of the body, or in the rules of a macro of the program.
    pub at: usize,
}

impl Written {
    /// At this position of the body with the call.
    pub fn at_call_site(at: usize) -> Self {
        Self {
            origin: Origin::default(),
            at,
        }
    }

    pub fn source(&self) -> Source {
        match self.origin.program_macro() {
            None => Source::Body(self.at),
            Some(number) => Source::Rules {
                number,
                at: self.at,
            },
        }
    }
}

/// The rules of a `macro_rules!`, as a text of their own.
pub struct Definition {
    id: MacroId,
    name: String,
    /// With the units of [`opaque`]: the rules of a macro in an expansion may have some.
    rules: TokenStream,
    /// The same tokens without the units.
    pub plain: TokenStream,
    /// The position of its name where it is defined (`None`: in a module).
    pub name_at: Option<usize>,
    /// The module that defines it (`None`: a function body does).
    pub module: Option<String>,
    /// The tokens of the rules, by their position. Those that an expansion adds are not in it.
    tokens: BTreeMap<usize, RuleToken>,
    /// The other positions in the rules, each with that in the text in which the macro is defined:
    /// if generated code defines it, those of the delimiters that the rules of a macro write.
    others: BTreeMap<usize, usize>,
}

struct RuleToken {
    /// The position in the text in which the macro is defined.
    defined_at: usize,
    /// Where the token is written, as seen in that text.
    written: Written,
}

impl Definition {
    /// `written` returns where the token at a position of the defining text is written.
    fn new(
        id: MacroId,
        name: String,
        rules: &TokenStream,
        name_at: Option<usize>,
        written: impl Fn(usize) -> Option<Written>,
    ) -> Self {
        let (rules, moved) =
            relabeled(rules.clone()).unwrap_or_else(|| (rules.clone(), Vec::new()));
        let mut tokens = BTreeMap::new();
        let mut others = BTreeMap::new();
        for (at, before) in moved {
            let defined_at = before.byte_range().start;
            match written(defined_at) {
                Some(written) => {
                    let token = RuleToken {
                        defined_at,
                        written,
                    };
                    tokens.insert(at, token);
                }
                None => {
                    others.insert(at, defined_at);
                }
            }
        }
        Self {
            id,
            name,
            tokens,
            others,
            plain: plain(rules.clone()),
            rules,
            name_at,
            module: None,
        }
    }

    /// A macro of this module, the one of this number in the program.
    fn of_program(number: usize, name: String, rules: &TokenStream, module: &str) -> Self {
        // The rules are the text in which their tokens are written.
        let mut one = Self::new(MacroId::Program(number), name, rules, None, |at| {
            Some(Written::at_call_site(at))
        });
        for (at, token) in &mut one.tokens {
            token.written.at = *at;
        }
        one.module = Some(module.to_string());
        one
    }

    /// A macro that is written in a function body.
    pub fn in_body(name: &Ident, rules: &TokenStream) -> Self {
        let at = name.span().byte_range().start;
        let mut spans = vec![name.span()];
        token_spans(rules, &mut spans);
        let positions = spans.iter().map(|span| span.byte_range().start);
        let text = with_kinds(rules.clone()).to_string();
        let id = MacroId::Body(Rc::new((positions.collect(), name.to_string(), text)));
        let written = |at| Some(Written::at_call_site(at));
        Self::new(id, name.to_string(), rules, Some(at), written)
    }

    /// A macro that the expansion of a call defines. `tokens` are those of the expansion.
    fn generated(name: &Ident, rules: &TokenStream, tokens: &BTreeMap<usize, Token>) -> Self {
        let written = |at: usize| Some(tokens.get(&at)?.written.clone());
        let mut spans = Vec::new();
        token_spans(rules, &mut spans);
        let all = spans
            .iter()
            .filter_map(|span| written(span.byte_range().start));
        let text = with_kinds(rules.clone()).to_string();
        let id = MacroId::Generated(Rc::new((name.to_string(), text, all.collect())));
        let at = name.span().byte_range().start;
        Self::new(id, name.to_string(), rules, Some(at), written)
    }

    /// A macro without rules that shadows the others of its name.
    pub fn without_rules(name: String) -> Self {
        let id = MacroId::Generated(Rc::new((name.clone(), String::new(), Vec::new())));
        Self::new(id, name, &TokenStream::new(), None, |_| None)
    }

    pub fn id(&self) -> &MacroId {
        &self.id
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    /// Where the token at this position of the rules is written, as seen in an expansion of this
    /// [level](Origin).
    pub fn written(&self, at: usize, level: usize) -> Option<Written> {
        let RuleToken { written, .. } = self.tokens.get(&at)?;
        Some(self.in_expansion(written, level))
    }

    /// Where a token of the rules is written, as seen in an expansion of this [level](Origin), if
    /// it is `written` as seen where the macro is defined.
    pub fn in_expansion(&self, written: &Written, level: usize) -> Written {
        let origin = RulesOrigin {
            id: self.id.clone(),
            level,
            outer: written.origin.clone(),
        };
        Written {
            origin: Origin(Some(Rc::new(origin))),
            at: written.at,
        }
    }

    /// The [level](Origin) of the expansion of a call of this macro.
    fn level(&self, args: &Args) -> usize {
        let written = args.written.iter().flatten();
        let levels = written.filter_map(|token| token.origin.level_of(&self.id));
        levels.max().map_or(0, |highest| highest + 1)
    }

    /// Where the token at this position of the rules is written, as seen where the macro is defined.
    pub fn written_at_definition(&self, at: usize) -> Option<&Written> {
        self.tokens.get(&at).map(|token| &token.written)
    }

    /// The position of this token of the rules in the text in which the macro is defined.
    pub fn defined_at(&self, at: usize) -> Option<usize> {
        self.tokens.get(&at).map(|token| token.defined_at)
    }

    /// The positions of the tokens of the rules, each with that in the defining text.
    pub fn positions(&self) -> impl Iterator<Item = (usize, usize)> {
        let tokens = self.tokens.iter();
        tokens.map(|(at, token)| (*at, token.defined_at))
    }

    /// The same for the positions that [`Self::written`] does not know.
    pub fn other_positions(&self) -> impl Iterator<Item = (usize, usize)> {
        self.others
            .iter()
            .map(|(at, defined_at)| (*at, *defined_at))
    }
}

/// What the path of a macro call resolves to. The definitions are listed from the last to the
/// first: the last one is used, unless a `#[cfg(..)]` removes it.
enum Lookup<'a> {
    /// The scope or the path of the call determines the macro.
    Found(Vec<&'a MacroDef>),
    /// Only the name is the same: the call may be of a macro of another crate.
    Guess(Vec<&'a MacroDef>),
    Missing,
}

impl Macros {
    fn new(
        at_end: HashMap<String, BTreeMap<String, MacroDef>>,
        found: Vec<MacroDef>,
        uses: ProgramUses,
        cfg: Option<&KnownCfg>,
    ) -> Self {
        let mut all: BTreeMap<String, Vec<MacroDef>> = BTreeMap::new();
        for one in found {
            all.entry(one.name.clone()).or_default().push(one);
        }
        Self {
            at_end,
            all,
            uses,
            cfg: cfg.cloned(),
            expanded: RefCell::default(),
        }
    }

    /// The number of different calls in bodies that were expanded, or tried to be.
    #[cfg(test)]
    pub fn expanded_in_bodies(&self) -> usize {
        self.expanded.borrow().len()
    }

    /// Returns the rules of the macro that `path` resolves to in a function body of `module`
    /// (`None`: the program defines no macro of its last name). `$crate` is written as `crate`.
    pub fn rules(&self, path: &[String], module: &str) -> Option<&TokenStream> {
        self.definition(path, module)
            .map(|one| &one.definition.plain)
    }

    /// Returns the macro that `path` resolves to in a module, as [`Self::rules`].
    fn definition(&self, path: &[String], module: &str) -> Option<&MacroDef> {
        match self.look_up_in_body(path, module) {
            Lookup::Found(all) | Lookup::Guess(all) => all.into_iter().next(),
            Lookup::Missing => None,
        }
    }

    /// Resolves the path of a call in a function body of `module`.
    fn look_up_in_body(&self, path: &[String], module: &str) -> Lookup<'_> {
        let at_end = |name: &str| self.at_end.get(module).and_then(|names| names.get(name));
        self.look_up(path, module, |name| at_end(name).into_iter().collect())
    }

    /// What a call in a function body, or in the code of a macro that is called there, is a call
    /// of. In this order:
    ///
    /// ```text
    /// one of the names `hidden`, or one that also occurs as `r#name` --> Unknown
    /// a macro of the body                                   --> Own
    /// any name, if it is unknown what a `use` imports       --> Unknown
    /// a name that a `use` imports --> from `std`, by its own name --> the last line
    ///                             --> certainly a macro of the program, by its own name --> Own
    ///                             --> anything else --> Unknown
    /// a macro of the program, or one word that is the name of one --> Own
    /// a path that only ends with the name of one            --> Unknown
    /// a macro of the standard library                       --> Standard, NotCode
    /// ```
    ///
    /// A `use` in a body of the module, or in the arguments of a macro call there, applies only to a
    /// part of the module. One in the rules of a macro applies where that macro is called, which may
    /// be in any module. A name that one of these imports is Unknown, unless it means the same
    /// without that `use`. What a `use` imports is unknown if it cannot be parsed, as with
    /// `use $p as $n;`.
    ///
    /// `hidden` are the macros defined in the code around the call whose scope the caller does not
    /// determine: each may shadow another macro of its name.
    ///
    /// A glob `use` and a `#[macro_use] extern crate` are not taken into account: a macro that they
    /// import by the name of one of the standard library counts as that one.
    pub fn kind_of(&self, call: &BodyCall<'_>, hidden: &BTreeSet<String>) -> MacroKind {
        let Some((name, modules)) = call.path.split_last() else {
            return MacroKind::Unknown;
        };
        if !modules.is_empty() {
            return self.kind_by_path(call);
        }
        if hidden.contains(name) || self.may_be_raw(name, call, hidden) {
            return MacroKind::Unknown;
        }
        if let Some(local) = local_macro(call) {
            return MacroKind::Own(local);
        }
        let uses = &self.uses;
        let maybe = [uses.in_bodies.get(call.module), Some(&uses.in_rules)];
        let maybe = maybe.into_iter().flatten();
        if maybe.clone().any(|uses| uses.has_unknown) {
            return MacroKind::Unknown;
        }
        let by_use = |uses: &Uses| {
            let paths = uses.names.get(name)?;
            Some(self.kind_by_use(name, paths, call.module))
        };
        let of_module = uses.of_modules.get(call.module).and_then(by_use);
        let kind = of_module.unwrap_or_else(|| self.kind_by_path(call));
        match maybe.filter_map(by_use).all(|other| kind.is_same(&other)) {
            true => kind,
            false => MacroKind::Unknown,
        }
    }

    /// Whether the arguments of a call are not code, where `call.local` are all the macros around it.
    fn is_not_code(&self, call: &BodyCall<'_>) -> bool {
        matches!(self.kind_of(call, &BTreeSet::new()), MacroKind::NotCode)
    }

    /// Whether a call is known to be one of the macro that [`Self::resolved`] returned for it,
    /// where `call.local` are all the macros around it. Another one of the name may do anything
    /// with its arguments.
    fn is_known_as(&self, definition: &Definition, call: &BodyCall<'_>) -> bool {
        matches!(self.kind_of(call, &BTreeSet::new()), MacroKind::Own(own) if own.id == definition.id)
    }

    /// Whether a macro is defined or imported as `r#name`, which is the same name.
    fn may_be_raw(&self, name: &str, call: &BodyCall<'_>, hidden: &BTreeSet<String>) -> bool {
        let raw = format!("r#{name}");
        let uses = &self.uses;
        let in_module = [&uses.of_modules, &uses.in_bodies].map(|all| all.get(call.module));
        let mut all = in_module.into_iter().flatten().chain([&uses.in_rules]);
        hidden.contains(&raw)
            || call.local.iter().any(|one| one.name == raw)
            || self.all.contains_key(&raw)
            || all.any(|uses| uses.names.contains_key(&raw))
    }

    /// The kind of a macro that `use`s of these paths import into `module` by this name.
    fn kind_by_use(&self, name: &str, paths: &BTreeSet<Vec<String>>, module: &str) -> MacroKind {
        if paths.iter().all(|path| is_std_path(path, name)) {
            return standard_kind(name);
        }
        let mut paths = paths.iter();
        match (paths.next(), paths.next()) {
            (Some(path), None) if path.last().is_some_and(|last| last == name) => {
                match self.look_up_in_body(path, module) {
                    Lookup::Found(found) => MacroKind::own(&found),
                    Lookup::Guess(_) | Lookup::Missing => MacroKind::Unknown,
                }
            }
            _ => MacroKind::Unknown,
        }
    }

    /// Whether a call by this path in a body of `module` is one of the macro of the standard library
    /// with that name, if there is one, where neither the body nor the program defines a macro of
    /// the name. Unlike for [`Self::kind_of`], a `use` that cannot be parsed counts as none of the
    /// name: it is rarely one of a macro.
    pub fn is_of_std(&self, path: &[String], module: &str) -> bool {
        let Some((name, modules)) = path.split_last() else {
            return false;
        };
        if let Some(first) = modules.first() {
            return is_std(first);
        }
        let uses = &self.uses;
        let in_module = [&uses.of_modules, &uses.in_bodies].map(|all| all.get(module));
        let all = in_module.into_iter().flatten().chain([&uses.in_rules]);
        let mut paths = all.filter_map(|uses| uses.names.get(name)).flatten();
        paths.all(|path| is_std_path(path, name))
    }

    /// The kind of the macro of a call, without the `use`s and the macros of the body.
    fn kind_by_path(&self, call: &BodyCall<'_>) -> MacroKind {
        let Some((name, modules)) = call.path.split_last() else {
            return MacroKind::Unknown;
        };
        match self.look_up_in_body(call.path, call.module) {
            Lookup::Found(found) => MacroKind::own(&found),
            Lookup::Guess(found) if modules.is_empty() => MacroKind::own(&found),
            Lookup::Guess(_) => MacroKind::Unknown,
            Lookup::Missing if modules.first().is_none_or(|first| is_std(first)) => {
                standard_kind(name)
            }
            Lookup::Missing => MacroKind::Unknown,
        }
    }

    /// Resolves the path of a call in `module`, where `in_scope` looks up a name in the textual
    /// scope of the call.
    fn look_up<'a>(
        &'a self,
        path: &[String],
        module: &str,
        in_scope: impl FnOnce(&str) -> Vec<&'a MacroDef>,
    ) -> Lookup<'a> {
        let Some((name, modules)) = path.split_last() else {
            return Lookup::Missing;
        };
        let found = match modules.first() {
            None => in_scope(name),
            Some(first) => {
                let target = module_at(modules, module);
                let in_target = self.defined(name, |of| of == target);
                let is_exact = matches!(first.as_str(), "crate" | "self" | "super");
                if is_exact || !in_target.is_empty() {
                    in_target
                } else {
                    let suffix = format!("::{}", modules.join("::"));
                    self.defined(name, |of| format!("::{of}").ends_with(&suffix))
                }
            }
        };
        if !found.is_empty() {
            return Lookup::Found(found);
        }
        let guess = self.defined(name, |_| true);
        match guess.is_empty() {
            true => Lookup::Missing,
            false => Lookup::Guess(guess),
        }
    }

    /// Returns the macros named `name` of the modules that `accepts` accepts, the last one first.
    fn defined(&self, name: &str, accepts: impl Fn(&str) -> bool) -> Vec<&MacroDef> {
        let all = self.all.get(name).into_iter().flatten().rev();
        all.filter(|one| accepts(&one.module)).collect()
    }

    /// Returns the macro of a call in a function body, or in the code of a macro that is called there
    /// (`None`: neither the body nor the program defines one of its name). A macro of the body
    /// shadows one of the program.
    pub fn definition_of(&self, call: &BodyCall<'_>) -> Option<Rc<Definition>> {
        self.resolved(call).map(|(definition, _)| definition)
    }

    /// The same, with whether the scope or the path of the call determines the macro.
    fn resolved(&self, call: &BodyCall<'_>) -> Option<(Rc<Definition>, bool)> {
        if let Some(local) = local_macro(call) {
            return Some((local, true));
        }
        let (found, is_certain) = match self.look_up_in_body(call.path, call.module) {
            Lookup::Found(found) => (found, true),
            Lookup::Guess(found) => (found, false),
            Lookup::Missing => return None,
        };
        Some((Rc::clone(&found.first()?.definition), is_certain))
    }

    /// The calls of macros of the body or of the program among the tokens of a function body or of
    /// a contract of `module`, also in the arguments of other calls. The call whose `!` is at
    /// `unexpanded` is one in the place of an item, which is not to be expanded.
    pub fn calls_of_body(
        &self,
        tokens: TokenStream,
        module: &str,
        unexpanded: Option<usize>,
    ) -> BodyCalls {
        self.calls_of_expanded_body(tokens, module, unexpanded, &StayingCalls::default())
    }

    /// The same for a body in which the code of some calls stands in their place. `staying` are the
    /// calls in that code that are not to be expanded.
    pub fn calls_of_expanded_body(
        &self,
        tokens: TokenStream,
        module: &str,
        unexpanded: Option<usize>,
        staying: &StayingCalls,
    ) -> BodyCalls {
        let mut reader = CallsOfBody {
            macros: self,
            module,
            unexpanded,
            staying,
            local: Vec::new(),
            defined: BTreeMap::new(),
            calls: BodyCalls::default(),
        };
        reader.read(tokens);
        reader.calls
    }

    /// The macros whose rules the code of a call with these arguments may be from: that of the call,
    /// and those that its arguments and these rules call. Of a call for which it is not certain which
    /// macro it is one of, that is every macro of the name.
    pub fn macros_behind(
        &self,
        called: &CallInBody,
        args: &TokenStream,
        module: &str,
    ) -> Vec<Rc<Definition>> {
        let may_be = |path: &[String], resolved: Option<(Rc<Definition>, bool)>| match resolved {
            Some((definition, true)) => vec![definition],
            Some((_, false)) => {
                let all = self.definitions_named(path, &called.local);
                all.into_iter().cloned().collect()
            }
            None => Vec::new(),
        };
        let own = (Rc::clone(&called.definition), called.is_certain);
        let mut found = may_be(std::slice::from_ref(&called.definition.name), Some(own));
        let mut followed: BTreeSet<MacroId> = found.iter().map(|one| one.id.clone()).collect();
        let mut paths = NamedPaths::default();
        paths.collect(args.clone());
        let mut at = 0;
        while let Some(one) = found.get(at) {
            paths.collect(one.plain.clone());
            at += 1;
            for path in paths.may_be_called() {
                let call = BodyCall {
                    path,
                    args,
                    module,
                    local: &called.local,
                };
                for inner in may_be(path, self.resolved(&call)) {
                    if followed.insert(inner.id.clone()) {
                        found.push(inner);
                    }
                }
            }
        }
        found
    }

    /// The macros of a module with this name and with rules whose tokens are at the same positions as
    /// these, in the text of the item: one, unless a `#[cfg(..)]` selects one of several.
    pub fn definitions_at(
        &self,
        module: &str,
        name: &str,
        rules: &TokenStream,
    ) -> Vec<Rc<Definition>> {
        let mut spans = Vec::new();
        token_spans(rules, &mut spans);
        let written: BTreeSet<usize> = spans.iter().map(|span| span.byte_range().start).collect();
        let is_same = |one: &&MacroDef| {
            let defined_at = one.definition.positions().map(|(_, at)| at);
            one.module == module && defined_at.collect::<BTreeSet<_>>() == written
        };
        let all = self.all.get(name).into_iter().flatten().filter(is_same);
        all.map(|one| Rc::clone(&one.definition)).collect()
    }

    /// The names that an item may have in the code that a call of this macro generates, as far as
    /// the arguments of the call and the rules of the macro, and of those that these call, show
    /// them.
    fn names_declared(&self, definition: &Definition, call: &BodyCall<'_>) -> BTreeSet<String> {
        let mut called = NamedPaths::default();
        let mut followed = BTreeSet::from([definition.id.clone()]);
        let mut texts = vec![call.args.clone(), definition.plain.clone()];
        let mut at = 0;
        while let Some(text) = texts.get(at) {
            called.collect(text.clone());
            at += 1;
            for path in called.may_be_called() {
                let inner = self.definition_of(&BodyCall { path, ..*call });
                if let Some(inner) = inner
                    && followed.insert(inner.id.clone())
                {
                    texts.push(inner.plain.clone());
                }
            }
        }
        // What a metavariable may stand for.
        let mut given = Vec::new();
        idents_of(call.args.clone(), &mut given);
        for text in &texts {
            collect_passed(text.clone(), &mut given);
        }
        let mut names = BTreeSet::new();
        for text in texts {
            collect_declared(text, &given, &mut names);
        }
        names
    }

    /// Whether two expansions of calls in a body of `module` have the same code, wherever it is in
    /// them: the same tokens, each written in the same place. The arguments of a call in them count
    /// only as far as they are code:
    ///
    /// ```text
    /// Own, expanded     --> its expansion instead of its arguments
    /// NotCode           --> nothing
    /// Unknown, or a macro that cannot be expanded --> its arguments
    /// ```
    pub fn have_same_code(&self, one: &Expansion, other: &Expansion, module: &str) -> bool {
        let mut compared = BTreeSet::new();
        // A macro that calls itself leads back to a pair that was compared.
        let mut left = vec![(0, 0)];
        while let Some(pair) = left.pop() {
            if !compared.insert(pair) {
                continue;
            }
            let mut comparison = Comparison {
                macros: self,
                module,
                pieces: [one.piece(pair.0), other.piece(pair.1)],
                expansion: one,
                called: Vec::new(),
            };
            let [first, second] = comparison.pieces.map(|piece| piece.code.clone());
            if !comparison.are_same(first, second) {
                return false;
            }
            left.append(&mut comparison.called);
        }
        true
    }

    /// Every macro that a call may refer to, whatever the scopes and the configuration: those of
    /// its name.
    fn definitions_named<'a>(
        &'a self,
        path: &[String],
        local: LocalMacros<'a>,
    ) -> Vec<&'a Rc<Definition>> {
        let local = local.iter().rev();
        let local = local.filter(|one| matches!(path, [only] if *only == one.name));
        let program = path.last().and_then(|name| self.all.get(name));
        let program = program.into_iter().flatten().map(|one| &one.definition);
        local.chain(program).collect()
    }

    /// The code that a call of this macro in a function body generates, without what its
    /// `#[cfg(..)]`s remove. If it cannot be expanded, all the rules of the macro are to be read
    /// instead. That is so if no rule matches, or if which one does is not certain, and if
    ///
    /// - no configuration was given, and the code depends on it, or
    /// - the call leads to more than `MAX_BODY_CALLS` calls, or deeper than `MAX_BODY_DEPTH`.
    pub fn code_of_call(
        &self,
        definition: &Rc<Definition>,
        call: &BodyCall<'_>,
    ) -> Result<Rc<Expansion>, NotExpanded> {
        let args = Args::of(call.args, |at| Some(Written::at_call_site(at)));
        let key = (
            call.module.to_string(),
            same_calls(definition, &args, call.local, Purpose::Code),
        );
        if let Some(known) = self.expanded.borrow().get(&key) {
            return known.clone();
        }
        let code = self.expansion(definition, &args, call).map(Rc::new);
        self.expanded.borrow_mut().insert(key, code.clone());
        code
    }

    fn expansion(
        &self,
        definition: &Rc<Definition>,
        args: &Args,
        call: &BodyCall<'_>,
    ) -> Result<Expansion, NotExpanded> {
        let mut expander = Expander::new(self, call.module, Purpose::Code);
        let mut visible = call.local.to_vec();
        expander.expand(definition, args, &mut visible, 0)?;
        Ok(Expansion {
            args: args.positions(),
            pieces: expander.pieces,
        })
    }

    /// The predicates that [`Self::code_of_call`] may evaluate for a call in a function body and
    /// for the calls in its arguments. `local` are the macros defined in the body so far, by it or
    /// by the calls in it. Every macro of the name counts: a predicate too many only adds a
    /// configuration.
    pub fn cfgs_in_call(&self, call: &syn::Macro, local: LocalMacros<'_>) -> CallCfgs {
        if self.all.is_empty() && local.is_empty()
            || !self.may_lead_to_cfg(&names_of(&call.path), &call.tokens, local)
        {
            return CallCfgs::default();
        }
        let mut expander = Expander::new(self, "", Purpose::Cfgs);
        let code = call.to_token_stream();
        expander.pieces.push(Piece::of_body(code.clone()));
        let mut visible = local.to_vec();
        // No error ends the expansion for this purpose.
        let _ = expander.expand_calls(code, 0, &mut visible, 0);
        CallCfgs {
            preds: expander.preds,
            defines: visible.split_off(local.len()),
        }
    }

    /// Whether a `cfg` is in a call, or in the rules of a macro that it may lead to, or whether
    /// these define a macro, which a later call may lead to.
    fn may_lead_to_cfg(&self, path: &[String], args: &TokenStream, local: LocalMacros<'_>) -> bool {
        let definitions = |path: &[String]| {
            let all = self.definitions_named(path, local).into_iter();
            all.map(|one| &one.rules).collect::<Vec<_>>()
        };
        let mut named = NamedPaths::default();
        let mut followed = BTreeSet::from([path.to_vec()]);
        let mut left = definitions(path);
        left.push(args);
        while !left.is_empty() {
            if left.iter().any(|tokens| mentions_cfg_or_macro(tokens)) {
                return true;
            }
            for tokens in left.drain(..) {
                named.collect(plain(tokens.clone()));
            }
            let next: Vec<Vec<String>> = named
                .may_be_called()
                .filter(|path| !followed.contains(*path))
                .cloned()
                .collect();
            for path in next {
                left.extend(definitions(&path));
                followed.insert(path);
            }
        }
        false
    }
}

/// Finds the calls for [`Macros::calls_of_body`].
struct CallsOfBody<'a> {
    macros: &'a Macros,
    module: &'a str,
    unexpanded: Option<usize>,
    staying: &'a StayingCalls,
    /// The macros in scope that are none of the program.
    local: Vec<Rc<Definition>>,
    /// Every macro that the text defines so far, by the position of its name.
    defined: BTreeMap<usize, Rc<Definition>>,
    calls: BodyCalls,
}

impl CallsOfBody<'_> {
    fn read(&mut self, tokens: TokenStream) {
        let tokens: Vec<TokenTree> = tokens.into_iter().collect();
        let mut at = 0;
        while let Some(token) = tokens.get(at) {
            if let Some((name, rules)) = local_definition(&tokens[at..]) {
                let definition = Rc::new(Definition::in_body(name, &rules));
                let name = name.span().byte_range().start;
                self.calls.defined.insert(definition.id.clone());
                self.defined.insert(name, Rc::clone(&definition));
                self.local.push(definition);
                at += DEFINITION_LEN;
                continue;
            }
            at = match token {
                TokenTree::Group(group) => {
                    let before = self.local.len();
                    self.read(group.stream());
                    if ends_definitions(&tokens, at) {
                        self.local.truncate(before);
                    }
                    at + 1
                }
                TokenTree::Ident(_) => {
                    let (path, end) = path_at(&tokens, at);
                    if let (Some(bang), Some(args)) = (tokens.get(end), args_at(&tokens, end)) {
                        self.call(&path, &args, bang.span().byte_range().start);
                    }
                    // The arguments are read next, with the macros that the call defines.
                    end
                }
                _ => at + 1,
            };
        }
    }

    fn call(&mut self, path: &[String], args: &TokenStream, bang: usize) {
        if let Some(known) = self.staying.expanded.get(&bang) {
            let definition = &known.expansion.piece(known.number).definition;
            let call = CallInBody {
                definition: Rc::clone(definition),
                local: self.local.clone(),
                is_certain: known.is_certain,
                is_known: known.is_known,
                code: CodeOfCall::Expanded {
                    expansion: Rc::clone(&known.expansion),
                    number: known.number,
                },
            };
            self.calls.own.insert(bang, call);
            return;
        }
        if let Some(known) = self.staying.missing.get(&bang) {
            // As this text defines it: elsewhere, its tokens have other positions.
            let here = |one: &Rc<Definition>| {
                let name = known.defined_at.get(one.id());
                let defined = name.and_then(|name| self.defined.get(name));
                Rc::clone(defined.unwrap_or(one))
            };
            let definition = here(&known.definition);
            let local: Vec<Rc<Definition>> = known.local.iter().map(here).collect();
            let call = BodyCall {
                path,
                args,
                module: self.module,
                local: &local,
            };
            let is_known = self.macros.is_known_as(&definition, &call);
            let call = CallInBody {
                definition,
                local,
                is_certain: known.missing.is_certain,
                is_known,
                code: CodeOfCall::Rules(known.missing.clone()),
            };
            self.calls.own.insert(bang, call);
            return;
        }
        let local = self.local.clone();
        let call = BodyCall {
            path,
            args,
            module: self.module,
            local: &local,
        };
        let Some((definition, is_certain)) = self.macros.resolved(&call) else {
            if self.macros.is_not_code(&call) {
                self.calls.not_code.insert(bang);
            }
            return;
        };
        let code = if self.unexpanded == Some(bang) {
            CodeOfCall::Left
        } else {
            let expanded = match self.staying.others.contains(&bang) {
                true => Err(NotExpanded::OtherMacro),
                false => self.macros.code_of_call(&definition, &call),
            };
            match expanded {
                Ok(expansion) => {
                    self.local.extend(expansion.defines().iter().cloned());
                    let (number, _) = expansion.outermost();
                    CodeOfCall::Expanded { expansion, number }
                }
                Err(why) => CodeOfCall::Rules(Missing {
                    why,
                    is_certain,
                    names: self.macros.names_declared(&definition, &call),
                }),
            }
        };
        let is_known = self.macros.is_known_as(&definition, &call);
        let call = CallInBody {
            definition,
            local,
            is_certain,
            is_known,
            code,
        };
        self.calls.own.insert(bang, call);
    }
}

/// Collects the identifiers in the arguments of the macro calls among some tokens.
fn collect_passed(tokens: TokenStream, names: &mut Vec<String>) {
    let tokens: Vec<TokenTree> = tokens.into_iter().collect();
    for (at, token) in tokens.iter().enumerate() {
        let TokenTree::Group(group) = token else {
            continue;
        };
        if is_punct(at.checked_sub(1).and_then(|at| tokens.get(at)), '!') {
            idents_of(group.stream(), names);
        } else {
            collect_passed(group.stream(), names);
        }
    }
}

/// Collects the names that an item among some tokens may have: what follows the word that declares
/// it, and what a `use` imports. A metavariable may stand for any of the names in `given`.
fn collect_declared(tokens: TokenStream, given: &[String], names: &mut BTreeSet<String>) {
    let tokens: Vec<TokenTree> = tokens.into_iter().collect();
    for (at, token) in tokens.iter().enumerate() {
        let word = match token {
            TokenTree::Group(group) => {
                collect_declared(group.stream(), given, names);
                continue;
            }
            TokenTree::Ident(word) => word.to_string(),
            _ => continue,
        };
        if word == "use" {
            let rest = tokens[at + 1..].iter();
            let tree = rest.take_while(|token| !is_punct(Some(token), ';'));
            collect_imported(&tree.cloned().collect::<Vec<_>>(), given, names);
            continue;
        }
        // `*const T`, `'static` and `<const N: usize>` declare no item.
        let is_in_type = matches!(at.checked_sub(1).map(|at| &tokens[at]),
            Some(TokenTree::Punct(p)) if matches!(p.as_char(), '*' | '\'' | '<'));
        if is_in_type || !DECLARING.contains(&word.as_str()) {
            continue;
        }
        let is_mut = matches!(tokens.get(at + 1), Some(TokenTree::Ident(word)) if word == "mut");
        match tokens.get(at + 1 + usize::from(is_mut)) {
            Some(TokenTree::Ident(name)) => add_name(&name.to_string(), names),
            Some(TokenTree::Punct(p)) if p.as_char() == '$' => {
                given.iter().for_each(|name| add_name(name, names));
            }
            _ => {}
        }
    }
}

/// The words that the name of an item follows.
const DECLARING: [&str; 9] = [
    "fn", "static", "const", "struct", "enum", "union", "trait", "type", "mod",
];

/// Collects the names that the tree of a `use` imports, as [`collect_declared`].
fn collect_imported(tree: &[TokenTree], given: &[String], names: &mut BTreeSet<String>) {
    let is_word =
        |at: usize, word: &str| matches!(tree.get(at), Some(TokenTree::Ident(one)) if one == word);
    for (at, token) in tree.iter().enumerate() {
        match token {
            TokenTree::Group(group) => {
                let inside: Vec<TokenTree> = group.stream().into_iter().collect();
                collect_imported(&inside, given, names);
            }
            TokenTree::Punct(p) if p.as_char() == '$' && !is_word(at + 1, "crate") => {
                given.iter().for_each(|name| add_name(name, names));
            }
            TokenTree::Ident(name) => {
                let is_module = is_punct(tree.get(at + 1), ':');
                // `use a::b::{self}` imports `b`.
                let is_itself = matches!(tree.get(at + 3), Some(TokenTree::Group(group))
                    if group.stream().into_iter().any(|one| matches!(one, TokenTree::Ident(one) if one == "self")));
                if (!is_module || is_itself) && !is_word(at + 1, "as") {
                    add_name(&name.to_string(), names);
                }
            }
            _ => {}
        }
    }
}

/// Adds the name of an item, without `r#`, unless it is a keyword (`const fn`).
fn add_name(name: &str, names: &mut BTreeSet<String>) {
    if !is_reserved(name) {
        names.insert(bare(name).to_string());
    }
}

/// The last macro in scope of the name of the call that is none of the program.
fn local_macro(call: &BodyCall<'_>) -> Option<Rc<Definition>> {
    let mut local = call.local.iter().rev();
    let local = local.find(|one| matches!(call.path, [only] if *only == one.name));
    local.cloned()
}

/// Whether a path that a `use` imports is one of the standard library with this name.
fn is_std_path(path: &[String], name: &str) -> bool {
    matches!(path, [first, .., last] if is_std(first) && last == name)
}

/// What a name is that only the standard library may define.
fn standard_kind(name: &str) -> MacroKind {
    if takes_no_code(name) {
        MacroKind::NotCode
    } else if std_macro(name).is_some() {
        MacroKind::Standard
    } else {
        MacroKind::Unknown
    }
}

/// The comparison of two pieces for [`Macros::have_same_code`].
struct Comparison<'a> {
    macros: &'a Macros,
    module: &'a str,
    pieces: [&'a Piece; 2],
    /// The expansion with the first of them.
    expansion: &'a Expansion,
    /// The numbers of the pieces that the calls in them lead to, to be compared as well.
    called: Vec<(usize, usize)>,
}

impl Comparison<'_> {
    fn are_same(&mut self, one: TokenStream, other: TokenStream) -> bool {
        let [one, other]: [Vec<TokenTree>; 2] = [one, other].map(|all| all.into_iter().collect());
        if one.len() != other.len() {
            return false;
        }
        let mut at = 0;
        while at < one.len() {
            if !self.is_same(&one[at], &other[at]) {
                return false;
            }
            at += 1;
            let is_bang = is_punct(one.get(at), '!');
            let Some((path, args)) = call_before(&one, at).filter(|_| is_bang) else {
                continue;
            };
            // The path is the same up to here.
            if !self.is_same(&one[at], &other[at]) {
                return false;
            }
            match self.are_args_code(&path, &args, [&one[at], &other[at]]) {
                Some(true) => at += 1,
                Some(false) => at += 2,
                None => return false,
            }
        }
        true
    }

    /// Whether two tokens are the same, with those in them.
    fn is_same(&mut self, one: &TokenTree, other: &TokenTree) -> bool {
        let tokens = self.pieces.map(|piece| &piece.tokens);
        let written = |number: usize, token: &TokenTree| {
            let at = token.span().byte_range().start;
            tokens[number].get(&at).map(|token| &token.written)
        };
        if written(0, one) != written(1, other) {
            return false;
        }
        match (one, other) {
            (TokenTree::Group(one), TokenTree::Group(other)) => {
                one.delimiter() == other.delimiter() && self.are_same(one.stream(), other.stream())
            }
            (TokenTree::Group(_), _) | (_, TokenTree::Group(_)) => false,
            _ => one.to_string() == other.to_string(),
        }
    }

    /// Whether the arguments of two calls of this path, with their `!`s, are to be compared
    /// (`None`: they do not lead to the same macro).
    fn are_args_code(
        &mut self,
        path: &[String],
        args: &TokenStream,
        bangs: [&TokenTree; 2],
    ) -> Option<bool> {
        let bangs = bangs.map(|bang| bang.span().byte_range().start);
        let called = (
            self.pieces[0].called(bangs[0]),
            self.pieces[1].called(bangs[1]),
        );
        let kind = |local: LocalMacros<'_>| {
            let call = BodyCall {
                path,
                args,
                module: self.module,
                local,
            };
            // A call of a macro that the code defines is in `called`.
            self.macros.kind_of(&call, &BTreeSet::new())
        };
        match called {
            (
                Some(Called::Piece { number: one, .. }),
                Some(Called::Piece { number: other, .. }),
            ) => {
                let definition = &self.expansion.piece(*one).definition;
                let is_of_program = matches!(definition.id, MacroId::Program(_));
                let local = std::slice::from_ref(definition);
                let kind = kind(if is_of_program { &[] } else { local });
                if matches!(kind, MacroKind::Own(own) if own.id == definition.id) {
                    self.called.push((*one, *other));
                    return Some(false);
                }
                // It was expanded by a macro that only has the same name.
                Some(true)
            }
            // The path is the same, and so is the code before the calls that may define a macro. So
            // both are calls of the same one.
            (Some(Called::Rules { .. }), Some(Called::Rules { .. })) | (None, None) => Some(true),
            (Some(Called::NotCode), Some(Called::NotCode)) => Some(false),
            _ => None,
        }
    }
}

/// The path and the arguments of the macro call whose `!` is at this index (`None`: it is none of a
/// call).
pub fn call_before(tokens: &[TokenTree], bang: usize) -> Option<(Vec<String>, TokenStream)> {
    let args = args_at(tokens, bang)?;
    let mut start = bang.checked_sub(1)?;
    while let [
        ..,
        TokenTree::Ident(_),
        TokenTree::Punct(one),
        TokenTree::Punct(two),
    ] = &tokens[..start]
        && one.as_char() == ':'
        && two.as_char() == ':'
    {
        start -= 3;
    }
    let (path, end) = path_at(tokens, start);
    (!path.is_empty() && end == bang).then_some((path, args))
}

/// The names of the `macro_rules!`s among some tokens, at any depth.
pub fn macro_names(tokens: TokenStream) -> BTreeSet<String> {
    let tokens: Vec<TokenTree> = tokens.into_iter().collect();
    let mut names = BTreeSet::new();
    for (at, token) in tokens.iter().enumerate() {
        if let Some((name, _)) = local_definition(&tokens[at..]) {
            names.insert(name.to_string());
        }
        if let TokenTree::Group(group) = token {
            names.append(&mut macro_names(group.stream()));
        }
    }
    names
}

/// What [`Macros::cfgs_in_call`] finds.
#[derive(Default)]
pub struct CallCfgs {
    pub preds: Vec<Pred>,
    /// The macros that may be in scope after the call because of it.
    pub defines: Vec<Rc<Definition>>,
}

/// The macros in scope at a call in a function body that the body defines, or that a call in it
/// generates, in order: the last one of a name shadows the others.
pub type LocalMacros<'a> = &'a [Rc<Definition>];

/// A macro call in a function body, or in a contract.
#[derive(Clone, Copy)]
pub struct BodyCall<'a> {
    pub path: &'a [String],
    pub args: &'a TokenStream,
    pub module: &'a str,
    pub local: LocalMacros<'a>,
}

/// The code that a call in a function body generates: a [`Piece`] for the call, and one for each
/// different call that it leads to.
///
/// ```text
/// top!(x) --> Piece { a + low!(x) }
///                         | Called::Piece, by the position of the `!`
///                         +--> Piece { x * 2 }
/// ```
///
/// Calls of one macro with the same arguments, written in the same place, share a piece. A macro
/// that calls itself without end leads back to a piece that encloses it.
pub struct Expansion {
    /// The first one is that of the call itself.
    pieces: Vec<Piece>,
    /// The positions of the tokens in the arguments of the call.
    args: Vec<usize>,
}

impl Expansion {
    pub fn piece(&self, number: usize) -> &Piece {
        &self.pieces[number]
    }

    /// The call itself, as [`Piece::called`] has the calls in the expansion.
    pub fn outermost(&self) -> (usize, &[usize]) {
        (0, &self.args)
    }

    /// Whether every call in it is expanded.
    pub fn is_complete(&self) -> bool {
        let mut called = self.pieces.iter().flat_map(|piece| piece.calls.values());
        called.all(|called| !matches!(called, Called::Rules { .. }))
    }

    /// The macros that are in scope after the call because of it.
    pub fn defines(&self) -> &[Rc<Definition>] {
        &self.pieces[0].defines
    }

    /// The names that an item in the code of this piece, and of those that it leads to, may have.
    pub fn names_declared(&self, number: usize) -> BTreeSet<String> {
        let mut names = BTreeSet::new();
        let mut followed = BTreeSet::from([number]);
        let mut left = vec![number];
        while let Some(piece) = left.pop().map(|number| self.piece(number)) {
            collect_declared(piece.code.clone(), &[], &mut names);
            for called in piece.calls.values() {
                match called {
                    Called::Piece { number, .. } if followed.insert(*number) => left.push(*number),
                    Called::Piece { .. } | Called::NotCode => {}
                    Called::Rules { missing, .. } => names.extend(missing.names.iter().cloned()),
                }
            }
        }
        names
    }
}

/// The expansion of one call, as a text of its own in which each token has another position.
pub struct Piece {
    /// The macro of the call.
    pub definition: Rc<Definition>,
    /// The code in a `{ .. }`. The calls in it are as written.
    pub code: TokenStream,
    /// The tokens of the code, by their position. Those that are neither in the rules nor in the
    /// arguments are not in it, nor are the delimiters that the rules of a macro write.
    pub tokens: BTreeMap<usize, Token>,
    /// Where the expansion has each delimiter from, by the position of the opening one.
    pub delimiters: BTreeMap<usize, TokenFrom>,
    /// The calls of macros of the body or of the program, and of those whose arguments are not code,
    /// by the position of their `!`.
    calls: BTreeMap<usize, Called>,
    /// The macros that the code defines, by the position of their name.
    definitions: BTreeMap<usize, Rc<Definition>>,
    /// Those of them, and of the calls in the code, that are in scope after the call.
    defines: Vec<Rc<Definition>>,
    blocks: OnceCell<Vec<syn::Block>>,
}

impl Piece {
    fn new(definition: Rc<Definition>, code: TokenStream, tokens: BTreeMap<usize, Token>) -> Self {
        Self {
            definition,
            code,
            tokens,
            delimiters: BTreeMap::new(),
            calls: BTreeMap::new(),
            definitions: BTreeMap::new(),
            defines: Vec::new(),
            blocks: OnceCell::new(),
        }
    }

    /// Code of a function body, which no macro generates.
    fn of_body(code: TokenStream) -> Self {
        let mut spans = Vec::new();
        token_spans(&code, &mut spans);
        let tokens = spans.iter().enumerate().map(|(number, span)| {
            let at = span.byte_range().start;
            let token = Token {
                written: Written::at_call_site(at),
                from: TokenFrom::Args(number),
            };
            (at, token)
        });
        let tokens = tokens.collect();
        Self::new(
            Rc::new(Definition::without_rules(String::new())),
            code,
            tokens,
        )
    }

    /// The code as one block, or the blocks in it if it cannot be parsed.
    pub fn blocks(&self) -> &[syn::Block] {
        self.blocks.get_or_init(|| {
            let mut blocks = Vec::new();
            take_blocks(self.code.clone(), &mut blocks);
            blocks
        })
    }

    /// The code as one block (`None`: it cannot be parsed).
    pub fn block(&self) -> Option<&syn::Block> {
        let first = self.code.clone().into_iter().next()?;
        let start = first.span().byte_range().start;
        let block = self.blocks().first()?;
        (block.brace_token.span.open().byte_range().start == start).then_some(block)
    }

    /// What the call whose `!` is at this position leads to (`None`: neither the body nor the
    /// program defines its macro, and its arguments may be code).
    pub fn called(&self, bang: usize) -> Option<&Called> {
        self.calls.get(&bang)
    }

    /// The numbers of the pieces that the calls in the code lead to.
    pub fn pieces_called(&self) -> impl Iterator<Item = usize> {
        self.calls.values().filter_map(|called| match called {
            Called::Piece { number, .. } => Some(*number),
            Called::Rules { .. } | Called::NotCode => None,
        })
    }

    /// The macro that is defined with its name at this position.
    pub fn defined(&self, name: usize) -> Option<&Rc<Definition>> {
        self.definitions.get(&name)
    }
}

/// A token of a [`Piece`].
pub struct Token {
    pub written: Written,
    pub from: TokenFrom,
}

/// Where the expansion of a call has a token from.
#[derive(Debug, Clone, Copy)]
pub enum TokenFrom {
    /// From the arguments: the number of the token among them.
    Args(usize),
    /// From the rules of the macro: the position in them.
    Rules(usize),
}

/// What a call in the code of a macro leads to.
pub enum Called {
    /// The piece of this number, and the positions of the tokens in the arguments of the call.
    /// `is_known` and `is_certain` as in [`CallInBody`].
    Piece {
        number: usize,
        args: Vec<usize>,
        is_known: bool,
        is_certain: bool,
    },
    /// It cannot be expanded: all the rules of its macro are to be read, and its arguments.
    /// `local` are the macros in scope at the call.
    Rules {
        definition: Rc<Definition>,
        local: Vec<Rc<Definition>>,
        missing: Missing,
    },
    /// Its arguments are not code ([`MacroKind::NotCode`]).
    NotCode,
}

/// What is known of the code that a call generates, if it cannot be expanded.
#[derive(Debug, Clone)]
pub struct Missing {
    pub why: NotExpanded,
    /// Whether the scope or the path of the call determines the macro.
    pub is_certain: bool,
    /// The names that an item in the code may have.
    pub names: BTreeSet<String>,
}

/// A call in the code of a macro that cannot be expanded, as [`Called::Rules`] has it.
pub struct MissingCall {
    pub definition: Rc<Definition>,
    pub local: Vec<Rc<Definition>>,
    pub missing: Missing,
    /// The position of the name of each of these macros that the text defines.
    pub defined_at: BTreeMap<MacroId, usize>,
}

/// A call in the code of a macro whose code is known, as [`Called::Piece`] has it.
pub struct KnownCall {
    pub expansion: Rc<Expansion>,
    /// The number of its piece.
    pub number: usize,
    pub is_known: bool,
    pub is_certain: bool,
}

/// The calls in generated code that stay where that code is put in the place of a call. They are not
/// expanded from the text: a rule could match a token inside a fragment that is no unit there.
#[derive(Default)]
pub struct StayingCalls {
    /// Those that cannot be expanded, by the position of their `!`.
    pub missing: BTreeMap<usize, MissingCall>,
    /// Those with code that is not in the text, in the text of a call
    /// ([`ExpandedBody::of_call`](crate::domain::expanded_body::ExpandedBody::of_call)).
    pub expanded: BTreeMap<usize, KnownCall>,
    /// The `!`s of the others: of those that are not [certain](is_certainly_of), and those in the
    /// arguments that stay as they are.
    pub others: BTreeSet<usize>,
}

impl StayingCalls {
    pub fn contains(&self, bang: usize) -> bool {
        self.missing.contains_key(&bang)
            || self.expanded.contains_key(&bang)
            || self.others.contains(&bang)
    }
}

/// Whether a call is certainly one of its macro, by `is_known` and `is_certain` as [`CallInBody`] and
/// [`Called::Piece`] have them. Only then may the code that the macro generates be put in the place
/// of the call.
pub fn is_certainly_of(is_known: bool, is_certain: bool) -> bool {
    is_known && is_certain
}

/// Every call of a macro of the body or of the program among the tokens of a function body or of a
/// contract, by the position of its `!`: which macro each is a call of is decided once, here.
#[derive(Default)]
pub struct BodyCalls {
    own: BTreeMap<usize, CallInBody>,
    /// The calls whose arguments are not code ([`MacroKind::NotCode`]).
    not_code: BTreeSet<usize>,
    /// The macros that the tokens define.
    defined: BTreeSet<MacroId>,
    /// The text of the tokens.
    text: TextId,
}

impl BodyCalls {
    /// The same calls, where the tokens are this text.
    pub fn in_text(self, text: TextId) -> Self {
        Self { text, ..self }
    }

    pub fn text(&self) -> &TextId {
        &self.text
    }

    /// Whether the tokens define this macro. The positions in it are those of the tokens then.
    pub fn defines(&self, id: &MacroId) -> bool {
        self.defined.contains(id)
    }

    /// The call whose `!` is at this position (`None`: neither the body nor the program defines its
    /// macro).
    pub fn at(&self, bang: usize) -> Option<&CallInBody> {
        self.own.get(&bang)
    }

    /// The positions of the `!` of these calls.
    pub fn positions(&self) -> impl Iterator<Item = usize> {
        self.own.keys().copied()
    }

    /// Whether the arguments of the call whose `!` is at this position are not code.
    pub fn takes_no_code(&self, bang: usize) -> bool {
        self.not_code.contains(&bang)
    }

    /// Whether no call is one of a macro of the body or of the program.
    pub fn is_empty(&self) -> bool {
        self.own.is_empty()
    }
}

/// A call that is written in a function body, or in a contract.
pub struct CallInBody {
    pub definition: Rc<Definition>,
    /// The macros in scope at the call that are none of the program.
    pub local: Vec<Rc<Definition>>,
    /// Whether the scope or the path of the call determines the macro.
    pub is_certain: bool,
    /// Whether [`Macros::kind_of`] tells that it is a call of this macro. If not, it is not known
    /// what becomes of its arguments.
    pub is_known: bool,
    pub code: CodeOfCall,
}

/// The code that a call in a body generates.
pub enum CodeOfCall {
    /// The piece `number`, with those that it leads to. It is the first one, except for a call that
    /// stays in the text of another call ([`StayingCalls::expanded`]).
    Expanded {
        expansion: Rc<Expansion>,
        number: usize,
    },
    /// It cannot be expanded: all the rules of its macro are to be read.
    Rules(Missing),
    /// The same for a call in the place of an item, which the expansion of the program left as it
    /// is, with a warning.
    Left,
}

/// The arguments of a call, with where each token is written.
struct Args {
    tokens: TokenStream,
    /// Of each token, in the text with the call.
    spans: Vec<proc_macro2::Span>,
    written: Vec<Option<Written>>,
}

impl Args {
    fn of(tokens: &TokenStream, written: impl Fn(usize) -> Option<Written>) -> Self {
        let mut spans = Vec::new();
        token_spans(tokens, &mut spans);
        let written = spans.iter().map(|span| written(span.byte_range().start));
        Self {
            tokens: tokens.clone(),
            written: written.collect(),
            spans,
        }
    }

    fn positions(&self) -> Vec<usize> {
        let spans = self.spans.iter();
        spans.map(|span| span.byte_range().start).collect()
    }
}

/// Calls that have the same expansion: the macro, the arguments, where their tokens are written, and
/// the macros that each name may refer to at the call.
type SameCalls = (
    MacroId,
    String,
    Vec<Option<Written>>,
    BTreeMap<String, Vec<MacroId>>,
);

/// `visible` are the macros in scope at the call that are none of the program.
fn same_calls(
    definition: &Definition,
    args: &Args,
    visible: &[Rc<Definition>],
    purpose: Purpose,
) -> SameCalls {
    let mut in_scope: BTreeMap<String, Vec<MacroId>> = BTreeMap::new();
    for one in visible {
        let all = in_scope.entry(one.name.clone()).or_default();
        if purpose == Purpose::Code {
            all.clear();
        }
        if !all.contains(&one.id) {
            all.push(one.id.clone());
        }
    }
    (
        definition.id.clone(),
        with_kinds(args.tokens.clone()).to_string(),
        args.written.clone(),
        in_scope,
    )
}

/// What a call in a function body is expanded for.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Purpose {
    /// To read the code. A call refers to the macro in scope, and the whole expansion fails if it
    /// exceeds a limit or depends on an unknown configuration.
    Code,
    /// To find the predicates that decide which code this is. A call may refer to every macro of
    /// its name, and only a part that cannot be expanded is left out.
    Cfgs,
}

/// Expands a call in a function body, and the calls in its expansion.
struct Expander<'a> {
    macros: &'a Macros,
    module: &'a str,
    purpose: Purpose,
    pieces: Vec<Piece>,
    /// The number of the piece of each call expanded so far.
    seen: BTreeMap<SameCalls, usize>,
    /// The number of calls expanded for the current call in the body.
    calls: usize,
    /// For [`Purpose::Cfgs`]: the predicates in the expansions.
    preds: Vec<Pred>,
}

impl<'a> Expander<'a> {
    fn new(macros: &'a Macros, module: &'a str, purpose: Purpose) -> Self {
        Self {
            macros,
            module,
            purpose,
            pieces: Vec::new(),
            seen: BTreeMap::new(),
            calls: 0,
            preds: Vec::new(),
        }
    }

    /// Expands one call, unless an equal one was expanded before, and returns the number of its
    /// piece. Adds the macros that are in scope after the call to `visible`, those before it.
    fn expand(
        &mut self,
        definition: &Rc<Definition>,
        args: &Args,
        visible: &mut Vec<Rc<Definition>>,
        depth: usize,
    ) -> Result<usize, NotExpanded> {
        let call = same_calls(definition, args, visible, self.purpose);
        if let Some(&number) = self.seen.get(&call) {
            visible.extend(self.pieces[number].defines.iter().cloned());
            return Ok(number);
        }
        if depth > MAX_BODY_DEPTH {
            return Err(NotExpanded::Depth(MAX_BODY_DEPTH));
        }
        if self.calls >= MAX_BODY_CALLS {
            return Err(NotExpanded::Calls(MAX_BODY_CALLS));
        }
        let expanded = expand(definition.rules.clone(), args.tokens.clone())?;
        let code = self.configured(expanded, visible)?;
        let code = TokenStream::from(TokenTree::Group(Group::new(Delimiter::Brace, code)));
        let (code, moved) = relabeled(code).ok_or(NotExpanded::Syntax)?;
        let number = self.pieces.len();
        let (tokens, delimiters) =
            tokens_from(moved, &delimiters_in(code.clone()), definition, args);
        let mut piece = Piece::new(Rc::clone(definition), plain(code.clone()), tokens);
        piece.delimiters = delimiters;
        self.pieces.push(piece);
        self.calls += 1;
        self.seen.insert(call, number);
        let before = visible.len();
        for token in code {
            // The braces around the code are not in the expansion.
            if let TokenTree::Group(code) = token {
                self.expand_calls(code.stream(), number, visible, depth + 1)?;
            }
        }
        self.pieces[number].defines = visible[before..].to_vec();
        Ok(number)
    }

    /// Returns the expansion of a call without the code that the configuration excludes. `visible`
    /// are the macros in scope at the call that are none of the program.
    fn configured(
        &mut self,
        tokens: TokenStream,
        visible: LocalMacros<'_>,
    ) -> Result<TokenStream, NotExpanded> {
        let cfg = self.macros.cfg.as_ref();
        let defined = LazyCell::new(|| macro_names(tokens.clone()));
        let is_standard = |mac: &syn::Macro| match self.purpose {
            Purpose::Code => {
                let call = BodyCall {
                    path: &names_of(&mac.path),
                    args: &mac.tokens,
                    module: self.module,
                    local: visible,
                };
                matches!(self.macros.kind_of(&call, &defined), MacroKind::Standard)
            }
            // A predicate too many only adds a configuration.
            Purpose::Cfgs => true,
        };
        let Ok(mut statements) = strip_statements(&tokens, cfg, &is_standard) else {
            // Which of the code is excluded is unknown, so all of it is kept.
            return Ok(tokens);
        };
        match self.purpose {
            Purpose::Code if cfg.is_none() && !statements.preds.iter().all(Pred::is_none) => {
                return Err(NotExpanded::Configuration);
            }
            Purpose::Code => {}
            Purpose::Cfgs => self.preds.append(&mut statements.preds),
        }
        Ok(statements.code)
    }

    /// Expands the calls among some tokens of a piece, which are calls of this depth. `visible` are
    /// the macros in scope that are none of the program.
    fn expand_calls(
        &mut self,
        tokens: TokenStream,
        number: usize,
        visible: &mut Vec<Rc<Definition>>,
        depth: usize,
    ) -> Result<(), NotExpanded> {
        let tokens: Vec<TokenTree> = tokens.into_iter().collect();
        let mut at = 0;
        while let Some(token) = tokens.get(at) {
            if let Some((name, rules)) = local_definition(&tokens[at..]) {
                let piece = &mut self.pieces[number];
                let one = Rc::new(Definition::generated(name, &rules, &piece.tokens));
                let name = name.span().byte_range().start;
                piece.definitions.insert(name, Rc::clone(&one));
                visible.push(one);
                at += DEFINITION_LEN;
                continue;
            }
            let (path, end) = match token {
                // `$m!(..)`, where `$m` is a path.
                TokenTree::Group(group) => match passed_path(group) {
                    Some(path) => (path, at + 1),
                    None => {
                        let before = visible.len();
                        self.expand_calls(group.stream(), number, visible, depth)?;
                        if ends_definitions(&tokens, at) {
                            visible.truncate(before);
                        }
                        at += 1;
                        continue;
                    }
                },
                TokenTree::Ident(_) => path_at(&tokens, at),
                _ => {
                    at += 1;
                    continue;
                }
            };
            at = match (tokens.get(end), args_at(&tokens, end)) {
                (Some(bang), Some(args)) => {
                    let bang = bang.span().byte_range().start;
                    let place = (number, bang);
                    let is_expanded = self.expand_call(&path, &args, place, visible, depth)?;
                    // The arguments are in the expansion, as far as the macro uses them. Those of a
                    // call in the body are read there as well.
                    let is_in_body = self.purpose == Purpose::Cfgs && number == 0;
                    end + if is_expanded && !is_in_body { 2 } else { 1 }
                }
                _ => end,
            };
        }
        Ok(())
    }

    /// Expands the call in a piece whose `!` is at a position: `place` has both. Returns whether its
    /// arguments are not to be read here: it is a call of a macro of the body or of the program that
    /// can be expanded, or its arguments are not code. An error is one that concerns the whole
    /// expansion.
    fn expand_call(
        &mut self,
        path: &[String],
        args: &TokenStream,
        place: (usize, usize),
        visible: &mut Vec<Rc<Definition>>,
        depth: usize,
    ) -> Result<bool, NotExpanded> {
        let (piece, bang) = place;
        let tokens = &self.pieces[piece].tokens;
        let written = |at: usize| Some(tokens.get(&at)?.written.clone());
        if self.purpose == Purpose::Cfgs {
            let all = self.macros.definitions_named(path, visible);
            let all: Vec<Rc<Definition>> = all.into_iter().cloned().collect();
            let args = Args::of(args, written);
            if depth == 0 {
                self.calls = 0;
            }
            let mut is_expanded = !all.is_empty();
            for definition in &all {
                is_expanded &= self.expand(definition, &args, visible, depth).is_ok();
            }
            return Ok(is_expanded);
        }
        let call = BodyCall {
            path,
            args,
            module: self.module,
            local: visible,
        };
        let Some((definition, is_certain)) = self.macros.resolved(&call) else {
            let is_not_code = self.macros.is_not_code(&call);
            if is_not_code {
                self.pieces[piece].calls.insert(bang, Called::NotCode);
            }
            // No call among such arguments is one.
            return Ok(is_not_code);
        };
        let is_known = self.macros.is_known_as(&definition, &call);
        let tokens = args;
        let args = Args::of(args, written);
        let local = visible.len();
        let called = match self.expand(&definition, &args, visible, depth) {
            Ok(number) => Called::Piece {
                number,
                args: args.positions(),
                is_known,
                is_certain,
            },
            Err(
                why @ (NotExpanded::Depth(_) | NotExpanded::Calls(_) | NotExpanded::Configuration),
            ) => {
                return Err(why);
            }
            Err(why) => {
                let local = visible[..local].to_vec();
                let call = BodyCall {
                    path,
                    args: tokens,
                    module: self.module,
                    local: &local,
                };
                let missing = Missing {
                    why,
                    is_certain,
                    names: self.macros.names_declared(&definition, &call),
                };
                Called::Rules {
                    definition,
                    local,
                    missing,
                }
            }
        };
        let is_expanded = matches!(called, Called::Piece { .. });
        self.pieces[piece].calls.insert(bang, called);
        Ok(is_expanded)
    }
}

/// The positions of the opening delimiters in some code.
fn delimiters_in(code: TokenStream) -> BTreeSet<usize> {
    let mut found = BTreeSet::new();
    let mut left = vec![code];
    while let Some(code) = left.pop() {
        for token in code {
            if let TokenTree::Group(group) = token {
                if group.delimiter() != Delimiter::None {
                    found.insert(group.span().byte_range().start);
                }
                left.push(group.stream());
            }
        }
    }
    found
}

/// Whether the `macro_rules!`s in the group at this index are in scope only up to its end: those in
/// a `{ .. }`, unless these are the braces of a macro call, which are none around the code that it
/// generates.
pub fn ends_definitions(tokens: &[TokenTree], at: usize) -> bool {
    let is_call = is_punct(at.checked_sub(1).and_then(|at| tokens.get(at)), '!');
    matches!(&tokens[at], TokenTree::Group(group) if group.delimiter() == Delimiter::Brace)
        && !is_call
}

/// The tokens of an expansion, by their new position. `moved` has each with its span before.
///
/// Returns the delimiters among them, which are at `delimiters`, also on their own: one that the
/// rules write is not among the tokens, so where it is written is read as for the token after it.
fn tokens_from(
    moved: Vec<(usize, proc_macro2::Span)>,
    delimiters: &BTreeSet<usize>,
    definition: &Definition,
    args: &Args,
) -> (BTreeMap<usize, Token>, BTreeMap<usize, TokenFrom>) {
    let numbers = args.spans.iter().enumerate();
    let numbers: HashMap<usize, usize> = numbers
        .map(|(number, span)| (span.byte_range().start, number))
        .collect();
    let of_rules = definition.rules.clone().into_iter().next();
    let of_rules = of_rules.map(|token| token.span());
    // The rules and the text with the call are different texts, whose spans cannot be joined.
    let is_in = |first: Option<proc_macro2::Span>, span: proc_macro2::Span| {
        first.is_some_and(|first| first.join(span).is_some())
    };
    let level = definition.level(args);
    let mut tokens = BTreeMap::new();
    let mut delimiters_from = BTreeMap::new();
    for (at, before) in moved {
        let start = before.byte_range().start;
        let from = if is_in(args.spans.first().copied(), before) {
            numbers.get(&start).map(|number| TokenFrom::Args(*number))
        } else {
            is_in(of_rules, before).then_some(TokenFrom::Rules(start))
        };
        let Some(from) = from else { continue };
        let is_delimiter = delimiters.contains(&at);
        if is_delimiter {
            delimiters_from.insert(at, from);
        }
        let written = match from {
            TokenFrom::Args(number) => args.written.get(number).cloned().flatten(),
            TokenFrom::Rules(_) if is_delimiter => None,
            TokenFrom::Rules(at) => definition.written(at, level),
        };
        if let Some(written) = written {
            tokens.insert(at, Token { written, from });
        }
    }
    (tokens, delimiters_from)
}

/// Collects the span of each token, that of a group before those in it. A unit of [`opaque`] counts
/// as the tokens in it.
fn token_spans(tokens: &TokenStream, spans: &mut Vec<proc_macro2::Span>) {
    for token in tokens.clone() {
        let group = match &token {
            TokenTree::Group(group) => Some(group),
            _ => None,
        };
        if group.is_none_or(|group| group.delimiter() != Delimiter::None) {
            spans.push(token.span());
        }
        if let Some(group) = group {
            token_spans(&group.stream(), spans);
        }
    }
}

/// The positions of the tokens in the arguments of a call, in the order in which
/// [`TokenFrom::Args`] numbers them.
pub fn positions_of_args(args: &TokenStream) -> Vec<usize> {
    let mut spans = Vec::new();
    token_spans(args, &mut spans);
    let positions = spans.iter().map(|span| span.byte_range().start);
    positions.collect()
}

/// The tokens as a text of its own, with the units of [`opaque`]. Tokens of the rules or of the
/// arguments may be in an expansion more than once: here, each has a position of its own. Returned
/// with each position is the span that the token had before.
///
/// `None`, if the text cannot be read, is not expected. Written as text, tokens that were read from
/// a text are separated as they were there. Only the expansion of a macro puts others next to one
/// another, and [`separated`] keeps them apart.
fn relabeled(tokens: TokenStream) -> Option<(TokenStream, Vec<(usize, proc_macro2::Span)>)> {
    fn relabel(
        tokens: TokenStream,
        read: &mut proc_macro2::token_stream::IntoIter,
        moved: &mut Vec<(usize, proc_macro2::Span)>,
    ) -> Option<TokenStream> {
        let mut all = TokenStream::new();
        for mut token in tokens {
            if let TokenTree::Group(unit) = &token
                && unit.delimiter() == Delimiter::None
            {
                let mut own = Group::new(Delimiter::None, relabel(unit.stream(), read, moved)?);
                own.set_span(unit.span());
                all.extend([TokenTree::Group(own)]);
                continue;
            }
            let new = read.next()?;
            moved.push((new.span().byte_range().start, token.span()));
            token = match (token, &new) {
                (TokenTree::Group(group), TokenTree::Group(new)) => {
                    let mut inside = new.stream().into_iter();
                    let own = relabel(group.stream(), &mut inside, moved)?;
                    if inside.next().is_some() {
                        return None;
                    }
                    TokenTree::Group(Group::new(group.delimiter(), own))
                }
                (TokenTree::Group(_), _) | (_, TokenTree::Group(_)) => return None,
                (token, _) => token,
            };
            token.set_span(new.span());
            all.extend([token]);
        }
        Some(all)
    }
    let text = plain(tokens.clone()).to_string();
    let mut read = text.parse::<TokenStream>().ok()?.into_iter();
    let mut moved = Vec::new();
    let all = relabel(tokens, &mut read, &mut moved)?;
    read.next().is_none().then_some((all, moved))
}

/// The paths among some tokens, by whether they are those of macro calls.
#[derive(Default)]
struct NamedPaths {
    called: BTreeSet<Vec<String>>,
    others: BTreeSet<Vec<String>>,
    /// Whether a metavariable is called (`$m!(..)`): any of the other paths may be its value.
    calls_variable: bool,
}

impl NamedPaths {
    fn collect(&mut self, tokens: TokenStream) {
        let tokens: Vec<TokenTree> = tokens.into_iter().collect();
        let mut at = 0;
        while let Some(token) = tokens.get(at) {
            match token {
                TokenTree::Group(group) => {
                    self.collect(group.stream());
                    at += 1;
                }
                TokenTree::Ident(_) => {
                    let (path, end) = path_at(&tokens, at);
                    if args_at(&tokens, end).is_some() {
                        let before = at.checked_sub(1).and_then(|before| tokens.get(before));
                        let is_crate = path.first().is_some_and(|first| first == "crate");
                        self.calls_variable |= is_punct(before, '$') && !is_crate;
                        self.called.insert(path);
                    } else {
                        self.others.insert(path);
                    }
                    at = end;
                }
                _ => at += 1,
            }
        }
    }

    fn may_be_called(&self) -> impl Iterator<Item = &Vec<String>> {
        let others = self.others.iter().filter(|_| self.calls_variable);
        self.called.iter().chain(others)
    }
}

/// The path of names that starts at the identifier `at`, and the index after it.
fn path_at(tokens: &[TokenTree], at: usize) -> (Vec<String>, usize) {
    let mut path = Vec::new();
    let mut end = at;
    while let Some(TokenTree::Ident(name)) = tokens.get(end) {
        path.push(name.to_string());
        end += 1;
        let is_longer = is_punct(tokens.get(end), ':')
            && is_punct(tokens.get(end + 1), ':')
            && matches!(tokens.get(end + 2), Some(TokenTree::Ident(_)));
        if !is_longer {
            break;
        }
        end += 2;
    }
    (path, end)
}

/// The path that a unit of [`opaque`] consists of (`None`: it is another group).
fn passed_path(group: &Group) -> Option<Vec<String>> {
    if group.delimiter() != Delimiter::None {
        return None;
    }
    let tokens: Vec<TokenTree> = group.stream().into_iter().collect();
    let (path, end) = path_at(&tokens, 0);
    (!path.is_empty() && end == tokens.len()).then_some(path)
}

/// The arguments of the macro call whose path ends before the index `end` (`None`: it is not the
/// path of a call).
fn args_at(tokens: &[TokenTree], end: usize) -> Option<TokenStream> {
    match (is_punct(tokens.get(end), '!'), tokens.get(end + 1)) {
        (true, Some(TokenTree::Group(args))) => Some(args.stream()),
        _ => None,
    }
}

/// The number of tokens of a `macro_rules! name { .. }`.
pub const DEFINITION_LEN: usize = 4;

/// The name and the rules of the `macro_rules!` that these tokens start with.
pub fn local_definition(tokens: &[TokenTree]) -> Option<(&Ident, TokenStream)> {
    match tokens {
        [
            TokenTree::Ident(word),
            TokenTree::Punct(mark),
            TokenTree::Ident(name),
            TokenTree::Group(rules),
            ..,
        ] if word == "macro_rules" && mark.as_char() == '!' => Some((name, rules.stream())),
        _ => None,
    }
}

/// Whether a `cfg` or a `macro_rules` is among the tokens.
fn mentions_cfg_or_macro(tokens: &TokenStream) -> bool {
    tokens.clone().into_iter().any(|token| match token {
        TokenTree::Group(group) => mentions_cfg_or_macro(&group.stream()),
        TokenTree::Ident(name) => name == "cfg" || name == "macro_rules",
        _ => false,
    })
}

/// Collects the macros defined in the source, before any call is expanded. `enclosing` is the
/// predicate of the module (`None`: a configuration was given).
fn collect_source_macros(
    program: &Program,
    module: &str,
    enclosing: Option<&Pred>,
    found: &mut Vec<MacroDef>,
) {
    let enclosing = enclosing.map(|outer| outer.and(&of_module(program)));
    for item in &program.items {
        match item {
            Item::ModInline { name, program, .. } => {
                let own = enclosing.as_ref().map(|outer| outer.and(&of_item(item)));
                collect_source_macros(program, &submodule(module, name), own.as_ref(), found);
            }
            Item::RawRust { text, .. } => {
                for item in &items_in(text) {
                    found.extend(macro_def(item, module, enclosing.as_ref(), found.len()));
                }
            }
            _ => {}
        }
    }
}

/// The `use`s of a program, for the program with the macro calls expanded.
fn uses_of(program: &Program) -> ProgramUses {
    /// Calls `visit` with each text that may have a `use`, its module, and whether it is a function
    /// body.
    fn for_each_text(program: &Program, module: &str, visit: &mut dyn FnMut(&str, &str, bool)) {
        for item in &program.items {
            match item {
                Item::ModInline { name, program, .. } => {
                    for_each_text(program, &submodule(module, name), visit);
                }
                Item::Function(func) => visit(&func.body, module, true),
                Item::RawRust { text, .. } => visit(text, module, false),
                Item::EffectTrait(decl) => visit(&decl.raw_trait, module, false),
                Item::ImplBlock(block) => {
                    for method in &block.methods {
                        visit(&method.body, module, true);
                    }
                    for member in &block.raw_items {
                        visit(&in_impl(&member.text), module, false);
                    }
                }
                Item::LinearStruct(..)
                | Item::EffectStruct(_)
                | Item::EffectAlias(_)
                | Item::ModDecl { .. } => {}
            }
        }
    }

    struct UseVisitor<'a> {
        of_module: &'a mut Uses,
        in_bodies: &'a mut Uses,
        in_rules: &'a mut Uses,
        is_in_block: bool,
    }

    impl UseVisitor<'_> {
        /// Adds the `use`s among the tokens of a macro call, at any depth.
        fn tokens(&mut self, tokens: TokenStream, is_rules: bool) {
            let tokens: Vec<TokenTree> = tokens.into_iter().collect();
            let mut at = 0;
            while let Some(token) = tokens.get(at) {
                if let Some((_, rules)) = local_definition(&tokens[at..]) {
                    self.tokens(rules, true);
                    at += DEFINITION_LEN;
                    continue;
                }
                match token {
                    TokenTree::Group(group) => self.tokens(group.stream(), is_rules),
                    // Not the bound `use<..>`.
                    TokenTree::Ident(word)
                        if word == "use" && !is_punct(tokens.get(at + 1), '<') =>
                    {
                        let uses = match is_rules {
                            true => &mut *self.in_rules,
                            false => &mut *self.in_bodies,
                        };
                        let rest = &tokens[at..];
                        let end = rest.iter().position(|token| is_punct(Some(token), ';'));
                        uses.add_tokens(end.map_or(rest, |end| &rest[..=end]));
                    }
                    _ => {}
                }
                at += 1;
            }
        }
    }

    impl<'ast> Visit<'ast> for UseVisitor<'_> {
        fn visit_item_use(&mut self, item: &'ast syn::ItemUse) {
            match self.is_in_block {
                true => self.in_bodies.add(item),
                false => self.of_module.add(item),
            }
        }

        fn visit_block(&mut self, block: &'ast syn::Block) {
            let outer = std::mem::replace(&mut self.is_in_block, true);
            visit::visit_block(self, block);
            self.is_in_block = outer;
        }

        fn visit_macro(&mut self, mac: &'ast syn::Macro) {
            self.tokens(mac.tokens.clone(), mac.path.is_ident("macro_rules"));
        }
    }

    let mut all = ProgramUses::default();
    for_each_text(program, "", &mut |text, module, is_body| {
        if !text.contains("use") {
            return;
        }
        let mut uses = UseVisitor {
            of_module: all.of_modules.entry(module.to_string()).or_default(),
            in_bodies: all.in_bodies.entry(module.to_string()).or_default(),
            in_rules: &mut all.in_rules,
            is_in_block: false,
        };
        // Parse errors are reported elsewhere.
        if is_body {
            if let Ok(body) = parse_body(text, 1) {
                uses.visit_block(&body.block);
            }
        } else if let Ok(file) = syn::parse_file(text) {
            uses.visit_file(&file);
        }
    });
    all
}

/// Returns the macro that an item defines, if it is a `macro_rules!`. `enclosing` is as for
/// [`collect_source_macros`], and `number` is that of the macro in the program.
fn macro_def(
    item: &syn::Item,
    module: &str,
    enclosing: Option<&Pred>,
    number: usize,
) -> Option<MacroDef> {
    let syn::Item::Macro(item) = item else {
        return None;
    };
    let name = item.ident.as_ref()?.to_string();
    let definition = Definition::of_program(number, name.clone(), &item.mac.tokens, module);
    Some(MacroDef {
        module: module.to_string(),
        name,
        definition: Rc::new(definition),
        cfg: enclosing.map_or_else(always, |outer| outer.and(&Pred::of(&item.attrs))),
    })
}

/// The predicate that holds in every configuration.
fn always() -> Pred {
    Pred::All(Vec::new())
}

/// The definitions that a call under the predicate `gate` may resolve to, each with the predicate
/// under which it does: its own `#[cfg(..)]`, and that of no later definition.
fn alternatives(definitions: &[&MacroDef], gate: &Pred) -> Vec<(Pred, TokenStream)> {
    let mut no_later = always();
    let mut all = Vec::new();
    for one in definitions {
        let own = one.cfg.beyond(gate);
        all.push((no_later.and(&own), one.definition.rules.clone()));
        if own.is_none() {
            break;
        }
        no_later = no_later.and(&Pred::Not(Box::new(own)));
    }
    all
}

/// Parses the items of raw Rust that may contain a macro. The check of the code reports a parse
/// error.
fn items_in(text: &str) -> Vec<syn::Item> {
    if !text.contains('!') {
        return Vec::new();
    }
    let parsed = syn::parse_str::<syn::File>(text);
    parsed.map(|file| file.items).unwrap_or_default()
}

impl<'a> Configured<'a> {
    /// Expands the macro calls of a program. `program` is already
    /// [stripped](crate::domain::cfg_strip::strip) for the configuration `cfg`. Without `cfg`, the
    /// result has the code of every configuration.
    pub fn of(program: &'a Program, cfg: Option<&KnownCfg>) -> Self {
        let mut known = Vec::new();
        let enclosing = cfg.is_none().then(always);
        collect_source_macros(program, "", enclosing.as_ref(), &mut known);
        if known.is_empty() {
            return Self {
                written: program,
                expanded: Cow::Borrowed(program),
                macros: Macros::new(HashMap::new(), known, uses_of(program), cfg),
                unexpanded: Vec::new(),
                gated: Vec::new(),
            };
        }
        let mut round = 1;
        loop {
            let count = known.len();
            let mut walk = Walk {
                cfg,
                names: Vec::new(),
                known: Macros::new(HashMap::new(), known, ProgramUses::default(), cfg),
                found: Vec::new(),
                ends: Vec::new(),
                gate: always(),
                file: None,
                written: WrittenCall::default(),
                unexpanded: Vec::new(),
                unresolved: Vec::new(),
                gated: Vec::new(),
            };
            let mut result = walk.program(program, "");
            walk.leave(String::new(), 0, "");
            // If a macro defined another one, a call that precedes it was expanded without that one.
            let is_complete = walk.found.len() <= count;
            if is_complete || round == MAX_ROUNDS {
                let ends = walk.ends.into_iter().collect();
                let macros = Macros::new(ends, walk.found, uses_of(&result), cfg);
                if let Some(cfg) = cfg {
                    strip_expanded(&mut result, &macros, cfg);
                }
                let mut unexpanded = walk.unexpanded;
                let late = walk.unresolved.into_iter().filter(|_| !is_complete);
                for call in late {
                    let found = macros.look_up(&call.path, &call.module, |_| Vec::new());
                    let call = call.unexpanded;
                    let is_reported = unexpanded
                        .iter()
                        .any(|one| (&one.file, one.span) == (&call.file, call.span));
                    if matches!(found, Lookup::Found(_)) && !is_reported {
                        unexpanded.push(call);
                    }
                }
                return Self {
                    written: program,
                    expanded: Cow::Owned(result),
                    macros,
                    unexpanded,
                    gated: walk.gated,
                };
            }
            known = walk.found;
            round += 1;
        }
    }
}

/// Traverses a program in source order, which is how rustc scopes `macro_rules!` textually.
struct Walk<'c> {
    /// The configuration of the program, if one was given.
    cfg: Option<&'c KnownCfg>,
    /// The macros in textual scope: a later one shadows an earlier one of the same name.
    names: Vec<MacroDef>,
    /// The macros known before this pass.
    known: Macros,
    /// The definitions found so far, in the source and in expansions.
    found: Vec<MacroDef>,
    /// The names in scope at the end of each module traversed so far.
    ends: Vec<(String, BTreeMap<String, MacroDef>)>,
    /// The `#[cfg(..)]`s that enclose the current code. Trivially true if a configuration was
    /// given.
    gate: Pred,
    /// The file of the current module.
    file: Option<String>,
    written: WrittenCall,
    /// The results, as in [`Configured`].
    unexpanded: Vec<Unexpanded>,
    gated: Vec<GatedCode>,
    unresolved: Vec<UnresolvedCall>,
}

/// The current call written in the program, whose expansion may contain other calls.
#[derive(Default)]
struct WrittenCall {
    name: String,
    line: usize,
    /// The number of calls expanded for it.
    calls: usize,
    /// Whether its scope or path determines its macro ([`Lookup::Found`]).
    is_certain: bool,
    /// The first of these calls that is not expanded.
    unexpanded: Option<Unexpanded>,
}

/// A call by a path that does not lead to a macro known in this pass.
struct UnresolvedCall {
    path: Vec<String>,
    module: String,
    unexpanded: Unexpanded,
}

/// A macro call, with its attributes.
#[derive(Clone, Copy)]
struct Call<'a> {
    attrs: &'a [syn::Attribute],
    mac: &'a syn::Macro,
}

/// The text that completes some items or members into items.
type Around = (&'static str, &'static str);

/// A member of an `impl`, a `trait` or an `extern` block.
trait Member: Parse + ToTokens {
    /// The block that such a member is in.
    const AROUND: Around;

    /// Returns the macro call, if this member is one (`None`: it is an ordinary member).
    fn call(&self) -> Option<Call<'_>>;
}

impl Member for syn::ImplItem {
    const AROUND: Around = ("impl T {", "}");

    fn call(&self) -> Option<Call<'_>> {
        match self {
            Self::Macro(item) => Some(Call {
                attrs: &item.attrs,
                mac: &item.mac,
            }),
            _ => None,
        }
    }
}

impl Member for syn::TraitItem {
    const AROUND: Around = ("trait T {", "}");

    fn call(&self) -> Option<Call<'_>> {
        match self {
            Self::Macro(item) => Some(Call {
                attrs: &item.attrs,
                mac: &item.mac,
            }),
            _ => None,
        }
    }
}

impl Member for syn::ForeignItem {
    const AROUND: Around = ("unsafe extern \"C\" {", "}");

    fn call(&self) -> Option<Call<'_>> {
        match self {
            Self::Macro(item) => Some(Call {
                attrs: &item.attrs,
                mac: &item.mac,
            }),
            _ => None,
        }
    }
}

/// The replacement of a macro call among the members of a block.
struct Edit {
    range: Range<usize>,
    replacement: String,
    /// The name of the macro.
    name: String,
}

/// The positions of the replacements in the edited text. The edits are in the order of the text.
fn positions(edits: &[Edit]) -> Vec<MemberExpansion> {
    let (mut added, mut removed) = (0, 0);
    let mut all = Vec::new();
    for edit in edits {
        let start = edit.range.start + added - removed;
        all.push(MemberExpansion {
            range: start..start + edit.replacement.len(),
            name: edit.name.clone(),
        });
        added += edit.replacement.len();
        removed += edit.range.len();
    }
    all
}

/// The call site that an expansion is attributed to.
#[derive(Clone, Copy)]
struct CallSite<'a> {
    module: &'a str,
    /// The name of the macro of the outermost call.
    outermost: &'a str,
    span: Span,
}

impl Walk<'_> {
    fn program(&mut self, program: &Program, module: &str) -> Program {
        let file = self.file.clone();
        if program.file.is_some() {
            self.file.clone_from(&program.file);
        }
        let gate = self.enter(|| of_module(program));
        let mut items = Vec::new();
        for item in &program.items {
            let gate = self.enter(|| of_item(item));
            self.item(item, module, &mut items);
            self.gate = gate;
        }
        self.gate = gate;
        self.file = file;
        Program {
            file: program.file.clone(),
            items,
            mocks: program.mocks.clone(),
            shadowed_effects: program.shadowed_effects.clone(),
        }
    }

    /// Adds an item of the program to `items`, with its calls expanded.
    fn item(&mut self, item: &Item, module: &str, items: &mut Vec<Item>) {
        match item {
            Item::ModInline {
                docs,
                attrs,
                visibility,
                name,
                contract,
                program,
                span,
            } => {
                let inner = submodule(module, name);
                let mark = self.names.len();
                let program = self.program(program, &inner);
                self.leave(inner, mark, attrs);
                items.push(Item::ModInline {
                    docs: docs.clone(),
                    attrs: attrs.clone(),
                    visibility: visibility.clone(),
                    name: name.clone(),
                    contract: contract.clone(),
                    program,
                    span: *span,
                });
            }
            Item::RawRust { text, span, .. } => {
                let read = items_in(text);
                if let [syn::Item::Macro(call)] = read.as_slice()
                    && let Some(mut expansion) = self.expand_item_call(call, module, *span)
                {
                    items.append(&mut expansion);
                    return;
                }
                read.iter().for_each(|one| self.define(one, module));
                let mut item = item.clone();
                if let Item::RawRust {
                    text, members_from, ..
                } = &mut item
                {
                    let edits = self.expand_in_blocks(text, &read, module, *span);
                    *members_from = positions(&edits);
                }
                items.push(item);
            }
            Item::ImplBlock(block) => {
                let mut block = block.clone();
                let members = block.raw_items.into_iter();
                block.raw_items = members.map(|one| self.member(one, module)).collect();
                items.push(Item::ImplBlock(block));
            }
            Item::EffectTrait(decl) => {
                items.push(Item::EffectTrait(self.effect_trait(decl.clone(), module)));
            }
            _ => items.push(item.clone()),
        }
    }

    /// Adds the predicate of the code that is processed next to those that enclose it. Returns the
    /// value of `gate` to restore after that code. If a configuration was given, the predicate
    /// holds in it, and is not evaluated.
    fn enter(&mut self, pred: impl FnOnce() -> Pred) -> Pred {
        let outer = self.gate.clone();
        if self.cfg.is_none() {
            self.gate = outer.and(&pred());
        }
        outer
    }

    /// Records the names in scope at the end of a module. The macros it defined go out of scope,
    /// unless it is a `#[macro_use] mod`.
    fn leave(&mut self, module: String, mark: usize, attrs: &str) {
        let names = self.names.iter();
        let names = names.map(|one| (one.name.clone(), one.clone())).collect();
        self.ends.push((module, names));
        if !is_macro_use(attrs) {
            self.names.truncate(mark);
        }
    }

    /// Adds the macro that an item defines, if it is a `macro_rules!`.
    fn define(&mut self, item: &syn::Item, module: &str) {
        let enclosing = self.cfg.is_none().then_some(&self.gate);
        if let Some(one) = macro_def(item, module, enclosing, self.found.len()) {
            self.names.push(one.clone());
            self.found.push(one);
        }
    }

    /// Runs the expansion of a call written in the program, on this line. If it leads to too many
    /// calls, it is rejected, and everything recorded during it is discarded.
    fn expand_outermost<T>(
        &mut self,
        call: &syn::Macro,
        line: usize,
        expand_call: impl FnOnce(&mut Self) -> Option<T>,
    ) -> Option<T> {
        let (names, found, ends) = (self.names.len(), self.found.len(), self.ends.len());
        let gated = self.gated.len();
        self.written = WrittenCall {
            name: name_of(call),
            line,
            ..WrittenCall::default()
        };
        let result = expand_call(self).filter(|_| self.written.calls <= MAX_CALLS);
        if result.is_none() {
            self.names.truncate(names);
            self.found.truncate(found);
            self.ends.truncate(ends);
            self.gated.truncate(gated);
        }
        if self.written.calls > MAX_CALLS && self.written.is_certain {
            let why = NotExpanded::Calls(MAX_CALLS);
            self.written.unexpanded = Some(self.describe(call, 0, why));
        }
        self.unexpanded.extend(self.written.unexpanded.take());
        result
    }

    /// Describes a call in the expansion of the current written call, or that call itself, which
    /// has the `depth` 0.
    fn describe(&self, call: &syn::Macro, depth: usize, why: NotExpanded) -> Unexpanded {
        Unexpanded {
            name: name_of(call),
            expanded_from: (depth > 0).then(|| self.written.name.clone()),
            why,
            file: self.file.clone(),
            span: Span::new(self.written.line),
        }
    }

    /// Resolves a call and applies the rules of its macro (`None`: it calls no macro of the
    /// program, or cannot be expanded). If a configuration was given, there is one expansion.
    /// Otherwise, there is one for each definition that a `#[cfg(..)]` may select, with its
    /// predicate.
    fn expansions(
        &mut self,
        call: &syn::Macro,
        module: &str,
        depth: usize,
    ) -> Option<(bool, Vec<(Pred, TokenStream)>)> {
        let path = names_of(&call.path);
        let in_scope = |name: &str| {
            let names = self.names.iter().rev();
            names.filter(|one| one.name == name).collect()
        };
        let (is_found, rules) = match self.known.look_up(&path, module, in_scope) {
            Lookup::Found(all) => (true, alternatives(&all, &self.gate)),
            Lookup::Guess(all) => (false, alternatives(&all, &self.gate)),
            Lookup::Missing => (false, Vec::new()),
        };
        if depth == 0 {
            self.written.is_certain = is_found;
        }
        if !is_found && path.len() > 1 {
            let unexpanded = self.describe(call, depth, NotExpanded::Rounds);
            self.unresolved.push(UnresolvedCall {
                path,
                module: module.to_string(),
                unexpanded,
            });
        }
        if rules.is_empty() {
            return None;
        }
        // Nothing is certain about what the expansion of another macro would contain.
        let is_certain = is_found && self.written.is_certain;
        if depth >= MAX_DEPTH {
            self.fail(call, depth, is_certain, NotExpanded::Depth(MAX_DEPTH));
            return None;
        }
        self.written.calls += 1;
        if self.written.calls > MAX_CALLS {
            return None;
        }
        let mut all = Vec::new();
        for (pred, rules) in rules {
            match expand(rules, call.tokens.clone()) {
                Ok(tokens) => all.push((pred, tokens)),
                Err(why) => self.fail(call, depth, is_certain, why),
            }
        }
        Some((is_certain, all))
    }

    /// Records that a call is not expanded, if it is the first one for the current written call and
    /// it certainly calls a macro of the program.
    fn fail(&mut self, call: &syn::Macro, depth: usize, is_certain: bool, why: NotExpanded) {
        if is_certain && self.written.unexpanded.is_none() {
            self.written.unexpanded = Some(self.describe(call, depth, why));
        }
    }

    /// Expands a call into items or members, and evaluates their `#[cfg(..)]`s. If no configuration
    /// was given, they get the `#[cfg(..)]`s of the call and of the macro instead. `None` is as for
    /// [`Self::expansions`].
    fn expand_call<T: Parse + ToTokens>(
        &mut self,
        call: Call<'_>,
        around: Around,
        module: &str,
        depth: usize,
    ) -> Option<Vec<T>> {
        let gate = self.enter(|| Pred::of(call.attrs));
        let result = self.expand_here(call, around, module, depth);
        self.gate = gate;
        result
    }

    /// The same as [`Self::expand_call`], where `gate` includes the predicate of the call.
    fn expand_here<T: Parse + ToTokens>(
        &mut self,
        call: Call<'_>,
        around: Around,
        module: &str,
        depth: usize,
    ) -> Option<Vec<T>> {
        let (is_certain, expansions) = self.expansions(call.mac, module, depth)?;
        let mut result = None;
        for (pred, tokens) in expansions {
            let parsed = match self.cfg {
                Some(cfg) => strip_tokens(tokens, around, cfg)
                    .and_then(|tokens| parse_all::<T>.parse2(tokens)),
                None => {
                    self.collect_gated(&tokens, around, &pred);
                    parse_with_cfgs(tokens, &(text_of(call.attrs) + &pred.attr_text()))
                }
            };
            match parsed {
                Ok(parsed) => result.get_or_insert_with(Vec::new).extend(parsed),
                Err(_) => self.fail(call.mac, depth, is_certain, NotExpanded::Syntax),
            }
        }
        result
    }

    /// Records the code with a `#[cfg(..)]` in an expansion, which the predicate `pred` selects.
    fn collect_gated(&mut self, tokens: &TokenStream, around: Around, pred: &Pred) {
        let text = tokens.to_string();
        for (range, own, all) in nested(&in_part(around.0, &text, around.1)) {
            // A `compile_error!` is meant to be in no configuration.
            if own.has_atoms() && !text[range.clone()].contains("compile_error") {
                self.gated.push(GatedCode {
                    enclosing: self.gate.and(pred),
                    pred: all,
                    expanded_from: self.written.name.clone(),
                    file: self.file.clone(),
                    line: self.written.line,
                });
            }
        }
    }

    /// Expands a call in item position into items, as [`Self::expand_call`].
    fn expand_items(
        &mut self,
        call: &syn::ItemMacro,
        module: &str,
        depth: usize,
    ) -> Option<Vec<syn::Item>> {
        if call.ident.is_some() {
            return None;
        }
        let call = Call {
            attrs: &call.attrs,
            mac: &call.mac,
        };
        self.expand_call(call, ("", ""), module, depth)
    }

    /// Expands a call written in item position in a module into the items of the program.
    fn expand_item_call(
        &mut self,
        call: &syn::ItemMacro,
        module: &str,
        span: Span,
    ) -> Option<Vec<Item>> {
        let outermost = name_of(&call.mac);
        let site = CallSite {
            module,
            outermost: &outermost,
            span,
        };
        self.expand_outermost(&call.mac, span.line, |walk| {
            let expansion = walk.expand_items(call, module, 0)?;
            let mut items = Vec::new();
            walk.add_expansion(expansion, site, 1, &mut items);
            Some(items)
        })
    }

    /// Expands a call in member position into members, as [`Self::expand_call`].
    fn expand_members<T: Member>(
        &mut self,
        call: Call<'_>,
        module: &str,
        depth: usize,
    ) -> Option<Vec<T>> {
        let expansion = self.expand_call(call, T::AROUND, module, depth)?;
        Some(self.members(expansion, module, depth + 1))
    }

    /// Returns the members with each macro call replaced by its expansion.
    fn members<T: Member>(&mut self, members: Vec<T>, module: &str, depth: usize) -> Vec<T> {
        let mut all = Vec::new();
        for member in members {
            let call = member.call();
            match call.and_then(|call| self.expand_members::<T>(call, module, depth)) {
                Some(expansion) => all.extend(expansion),
                None => all.push(member),
            }
        }
        all
    }

    /// Expands the calls among the members of an item that comes from an expansion.
    fn expand_member_calls(&mut self, item: syn::Item, module: &str, depth: usize) -> syn::Item {
        match item {
            syn::Item::Impl(mut block) => {
                block.items = self.members(block.items, module, depth);
                syn::Item::Impl(block)
            }
            syn::Item::Trait(mut decl) => {
                decl.items = self.members(decl.items, module, depth);
                syn::Item::Trait(decl)
            }
            syn::Item::ForeignMod(mut block) => {
                block.items = self.members(block.items, module, depth);
                syn::Item::ForeignMod(block)
            }
            item => item,
        }
    }

    /// Returns a raw member of an `impl`, or its expansion if it is a macro call.
    fn member(&mut self, member: RawMember, module: &str) -> RawMember {
        let Ok(call) = syn::parse_str::<syn::ImplItemMacro>(&member.text) else {
            return member;
        };
        let written = Call {
            attrs: &call.attrs,
            mac: &call.mac,
        };
        let expansion = self.expand_outermost(&call.mac, member.span.line, |walk| {
            walk.expand_members::<syn::ImplItem>(written, module, 0)
        });
        match expansion {
            Some(members) => RawMember {
                docs: Vec::new(),
                text: one_line_text(&members),
                expanded_from: Some(name_of(&call.mac)),
                span: member.span,
            },
            None => member,
        }
    }

    /// Replaces the calls among the members of the blocks in a text with their expansions. The
    /// text after each call stays on its line. The text starts at `span`.
    fn expand_in_blocks(
        &mut self,
        text: &mut String,
        items: &[syn::Item],
        module: &str,
        span: Span,
    ) -> Vec<Edit> {
        let mut edits = Vec::new();
        for item in items {
            let gate = self.enter(|| Pred::of(&attrs_of(item)));
            match item {
                syn::Item::Impl(block) => {
                    self.expand_in_block(&block.items, text, module, span, &mut edits);
                }
                syn::Item::Trait(decl) => {
                    self.expand_in_block(&decl.items, text, module, span, &mut edits);
                }
                syn::Item::ForeignMod(block) => {
                    self.expand_in_block(&block.items, text, module, span, &mut edits);
                }
                _ => {}
            }
            self.gate = gate;
        }
        // Apply the last edit first, so that the ranges of the others stay valid.
        for edit in edits.iter().rev() {
            text.replace_range(edit.range.clone(), &edit.replacement);
        }
        edits
    }

    fn expand_in_block<T: Member>(
        &mut self,
        members: &[T],
        text: &str,
        module: &str,
        span: Span,
        edits: &mut Vec<Edit>,
    ) {
        for member in members {
            let Some(call) = member.call() else { continue };
            let line = span.line + member.span().start().line - 1;
            let expansion = self.expand_outermost(call.mac, line, |walk| {
                walk.expand_members::<T>(call, module, 0)
            });
            if let Some(expansion) = expansion {
                let range = member.span().byte_range();
                let breaks = text[range.clone()].matches('\n').count();
                edits.push(Edit {
                    range,
                    replacement: one_line_text(&expansion) + &"\n".repeat(breaks),
                    name: name_of(call.mac),
                });
            }
        }
    }

    /// Expands the calls among the members of the trait of an effect.
    fn effect_trait(&mut self, mut decl: EffectTraitDecl, module: &str) -> EffectTraitDecl {
        let read = items_in(&decl.raw_trait);
        let edits = self.expand_in_blocks(&mut decl.raw_trait, &read, module, decl.span);
        decl.members_from = positions(&edits);
        let moved = |at: usize| {
            let before = edits.iter().filter(|edit| edit.range.end <= at);
            before.fold(at, |at, edit| {
                at + edit.replacement.len() - edit.range.len()
            })
        };
        for method in &mut decl.methods {
            method.params_end = moved(method.params_end);
            if let Some(body) = &mut method.body_range {
                *body = moved(body.start)..moved(body.end);
            }
        }
        decl
    }

    /// Adds the items of an expansion to `items`.
    fn add_expansion(
        &mut self,
        expansion: Vec<syn::Item>,
        site: CallSite<'_>,
        depth: usize,
        items: &mut Vec<Item>,
    ) {
        let mut rest = TokenStream::new();
        self.add_expanded_items(expansion, site, depth, &mut rest, items);
        push_raw_rust(rest, site, items);
    }

    /// An expanded `mod` becomes a module of the program. The other items are raw Rust, collected
    /// in `rest`.
    fn add_expanded_items(
        &mut self,
        expansion: Vec<syn::Item>,
        site: CallSite<'_>,
        depth: usize,
        rest: &mut TokenStream,
        items: &mut Vec<Item>,
    ) {
        for item in expansion {
            // The calls in its block and the macros in its module are under its `#[cfg(..)]`s.
            // `expand_items` and `define` read those of a macro call or definition.
            let gate = self.enter(|| match &item {
                syn::Item::Macro(_) => always(),
                item => Pred::of(&attrs_of(item)),
            });
            match item {
                syn::Item::Mod(syn::ItemMod {
                    attrs,
                    vis,
                    ident,
                    content: Some((_, inner)),
                    ..
                }) => {
                    push_raw_rust(std::mem::take(rest), site, items);
                    let name = ident.to_string();
                    let module = submodule(site.module, &name);
                    let inside = CallSite {
                        module: &module,
                        outermost: site.outermost,
                        span: site.span,
                    };
                    let mark = self.names.len();
                    let within = self.expanded_module(&attrs, inner, inside, depth);
                    let attrs = outer_text(&attrs);
                    self.leave(module, mark, &attrs);
                    items.push(Item::ModInline {
                        docs: Vec::new(),
                        attrs,
                        visibility: visibility_of(&vis),
                        name,
                        contract: ModuleContract::default(),
                        program: Program {
                            file: None,
                            items: within,
                            mocks: Vec::new(),
                            shadowed_effects: BTreeMap::new(),
                        },
                        span: site.span,
                    });
                }
                syn::Item::Macro(inner) => match self.expand_items(&inner, site.module, depth) {
                    Some(nested) => {
                        self.add_expanded_items(nested, site, depth + 1, rest, items);
                    }
                    None => {
                        let inner = syn::Item::Macro(inner);
                        self.define(&inner, site.module);
                        inner.to_tokens(rest);
                    }
                },
                item => self
                    .expand_member_calls(item, site.module, depth)
                    .to_tokens(rest),
            }
            self.gate = gate;
        }
    }

    /// Returns the items of an expanded `mod` with these attributes. A `#![cfg(..)]` is evaluated;
    /// if no configuration was given, it becomes the first item, as in a parsed module.
    fn expanded_module(
        &mut self,
        attrs: &[syn::Attribute],
        inner: Vec<syn::Item>,
        site: CallSite<'_>,
        depth: usize,
    ) -> Vec<Item> {
        let inner_cfgs = attrs.iter().filter(|attr| {
            matches!(attr.style, syn::AttrStyle::Inner(_)) && attr.path().is_ident("cfg")
        });
        let inner_cfgs: Vec<syn::Attribute> = inner_cfgs.cloned().collect();
        let pred = Pred::of(&inner_cfgs);
        let mut items = Vec::new();
        match self.cfg {
            Some(cfg) if cfg.excludes(&pred) => return items,
            Some(_) => {}
            None => items.extend(inner_cfgs.iter().map(|attr| {
                let text = format!("#![{}]", on_one_line(attr.meta.to_token_stream()));
                raw_rust(text, site)
            })),
        }
        let gate = self.enter(|| pred);
        self.add_expansion(inner, site, depth, &mut items);
        self.gate = gate;
        items
    }
}

/// Parses items, or members of a block, up to the end of the input.
pub fn parse_all<T: Parse>(input: ParseStream<'_>) -> syn::Result<Vec<T>> {
    let mut all = Vec::new();
    while !input.is_empty() {
        all.push(input.parse::<T>()?);
    }
    Ok(all)
}

/// Parses items or members, and adds these `#[cfg(..)]`s to each.
fn parse_with_cfgs<T: Parse + ToTokens>(tokens: TokenStream, cfgs: &str) -> syn::Result<Vec<T>> {
    let parsed = parse_all::<T>.parse2(tokens)?;
    let cfgs: TokenStream = cfgs.parse()?;
    if cfgs.is_empty() {
        return Ok(parsed);
    }
    let parsed = parsed.into_iter();
    parsed.map(|one| syn::parse2(quote!(#cfgs #one))).collect()
}

/// The last segment of the path of a call.
fn name_of(call: &syn::Macro) -> String {
    names_of(&call.path).pop().unwrap_or_default()
}

/// Returns expanded members as one line of text.
fn one_line_text<T: Member>(members: &[T]) -> String {
    let mut tokens = TokenStream::new();
    members.iter().for_each(|one| one.to_tokens(&mut tokens));
    on_one_line(tokens).to_string()
}

/// Adds expanded raw Rust to `items`, on the line of its call.
fn push_raw_rust(tokens: TokenStream, site: CallSite<'_>, items: &mut Vec<Item>) {
    if tokens.is_empty() {
        return;
    }
    items.push(raw_rust(on_one_line(tokens).to_string(), site));
}

fn raw_rust(text: String, site: CallSite<'_>) -> Item {
    Item::RawRust {
        docs: Vec::new(),
        text,
        text_at: 0,
        blanked: BTreeSet::new(),
        expanded_from: Some(site.outermost.to_string()),
        members_from: Vec::new(),
        span: site.span,
    }
}

/// Returns the tokens without line breaks, and without the units of [`opaque`]: a literal that
/// contains a line break is written with `\n`, which keeps its value.
fn on_one_line(tokens: TokenStream) -> TokenStream {
    plain(tokens)
        .into_iter()
        .map(|token| match token {
            TokenTree::Group(group) => {
                let inside = on_one_line(group.stream());
                TokenTree::Group(Group::new(group.delimiter(), inside))
            }
            TokenTree::Literal(literal) if literal.to_string().contains('\n') => {
                TokenTree::Literal(escaped(literal))
            }
            token => token,
        })
        .collect()
}

fn escaped(literal: Literal) -> Literal {
    match syn::Lit::new(literal.clone()) {
        syn::Lit::Str(text) => Literal::string(&text.value()),
        syn::Lit::ByteStr(bytes) => Literal::byte_string(&bytes.value()),
        syn::Lit::CStr(text) => Literal::c_string(&text.value()),
        // No other kind of literal contains a line break.
        _ => literal,
    }
}

/// The outer attributes of an item, as [`Item::ModInline`] stores them.
fn outer_text(attrs: &[syn::Attribute]) -> String {
    let outer = attrs
        .iter()
        .filter(|attr| matches!(attr.style, syn::AttrStyle::Outer));
    let texts: Vec<String> = outer
        .map(|attr| on_one_line(attr.to_token_stream()).to_string())
        .collect();
    texts.join("\n")
}

fn is_macro_use(attrs: &str) -> bool {
    let read = syn::Attribute::parse_outer.parse_str(attrs);
    read.is_ok_and(|all| all.iter().any(|attr| attr.path().is_ident("macro_use")))
}

/// The visibility of an item of raw Rust.
pub fn visibility_of(vis: &syn::Visibility) -> Visibility {
    match vis {
        syn::Visibility::Inherited => Visibility::Private,
        syn::Visibility::Public(_) => Visibility::Public,
        syn::Visibility::Restricted(vis) => {
            let text = vis.to_token_stream().to_string();
            Visibility::Restricted(text.trim_start_matches("pub").trim().to_string())
        }
    }
}

/// Expands `input` with the rules of a `macro_rules!`: the first rule whose matcher matches all of
/// it is used. If it is not certain whether a rule matches, no later one is tried.
fn expand(rules: TokenStream, input: TokenStream) -> Result<TokenStream, NotExpanded> {
    let rules: Vec<TokenTree> = rules.into_iter().collect();
    for rule in rules.split(|token| is_punct(Some(token), ';')) {
        let [
            TokenTree::Group(matcher),
            arrow,
            end,
            TokenTree::Group(transcriber),
        ] = rule
        else {
            continue;
        };
        if !is_punct(Some(arrow), '=') || !is_punct(Some(end), '>') {
            continue;
        }
        let matcher = parts(matcher.stream(), true).ok_or(NotExpanded::Syntax)?;
        let mut steps = Vec::new();
        add_steps(&matcher, 0, &mut steps)?;
        let Some(bindings) = match_steps(&steps, input.clone())? else {
            continue;
        };
        let transcriber = parts(transcriber.stream(), false);
        let tokens = transcriber.and_then(|parts| transcribe(&parts, &bindings));
        return tokens.map(separated).ok_or(NotExpanded::Syntax);
    }
    Err(NotExpanded::NoRule)
}

/// The kinds of fragments, by their specifiers.
const KINDS: [(&str, Kind); 14] = [
    ("block", Kind::Block),
    ("expr", Kind::Expr),
    ("ident", Kind::Ident),
    ("item", Kind::Item),
    ("lifetime", Kind::Lifetime),
    ("literal", Kind::Literal),
    ("meta", Kind::Meta),
    ("pat", Kind::Pat),
    ("pat_param", Kind::PatParam),
    ("path", Kind::Path),
    ("stmt", Kind::Stmt),
    ("tt", Kind::Tt),
    ("ty", Kind::Ty),
    ("vis", Kind::Vis),
];

/// The kind of a fragment.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    Block,
    Expr,
    Ident,
    Item,
    Lifetime,
    Literal,
    Meta,
    Pat,
    PatParam,
    Path,
    Stmt,
    Tt,
    Ty,
    Vis,
}

impl Kind {
    fn named(name: &str) -> Option<Self> {
        let mut all = KINDS.iter();
        all.find(|(own, _)| *own == name).map(|(_, kind)| *kind)
    }
}

thread_local! {
    /// A span for each kind, whose source text is the specifier. Spans are valid in one thread.
    static KIND_SPANS: Vec<(Kind, proc_macro2::Span)> = {
        let of = |(name, kind): &(&str, Kind)| {
            let tokens = name.parse::<TokenStream>().ok()?;
            Some((*kind, tokens.into_iter().next()?.span()))
        };
        KINDS.iter().filter_map(of).collect()
    };
}

/// The code of a fragment as one unit: a group without delimiters, which `syn` parses as one
/// expression or type. Its span tells the kind ([`kind_of`]), as nothing else in a token can.
fn opaque(kind: Kind, code: TokenStream) -> TokenTree {
    let mut unit = Group::new(Delimiter::None, code);
    KIND_SPANS.with(|spans| {
        if let Some((_, span)) = spans.iter().find(|(own, _)| *own == kind) {
            unit.set_span(*span);
        }
    });
    TokenTree::Group(unit)
}

/// The kind of a unit of [`opaque`].
fn kind_of(unit: &Group) -> Option<Kind> {
    Kind::named(&unit.span().source_text()?)
}

/// The tokens with those of each unit of [`opaque`] in its place.
fn plain(tokens: TokenStream) -> TokenStream {
    let mut all = TokenStream::new();
    for token in tokens {
        match token {
            TokenTree::Group(group) => {
                let inside = plain(group.stream());
                if group.delimiter() == Delimiter::None {
                    all.extend(inside);
                } else {
                    let mut own = Group::new(group.delimiter(), inside);
                    own.set_span(group.span());
                    all.extend([TokenTree::Group(own)]);
                }
            }
            token => all.extend([token]),
        }
    }
    all
}

/// The tokens with a mark for each unit of [`opaque`], so that the text tells `0` from a `$e:expr`
/// that is `0`: another rule may match it.
fn with_kinds(tokens: TokenStream) -> TokenStream {
    let of = |token| match token {
        TokenTree::Group(group) => {
            let inside = with_kinds(group.stream());
            if group.delimiter() == Delimiter::None {
                let kind = kind_of(&group).map(|kind| format!("{kind:?}"));
                quote!({ $ #kind #inside }).into_iter().next()
            } else {
                Some(TokenTree::Group(Group::new(group.delimiter(), inside)))
            }
        }
        token => Some(token),
    };
    tokens.into_iter().filter_map(of).collect()
}

/// The tokens, which mean the same when they are written as text, where the units of [`opaque`] are
/// not visible. None of them start a comment there: in `$a /$b`, with `*p` for `$b`, the `/` and the
/// `*` would.
fn separated(tokens: TokenStream) -> TokenStream {
    let tokens: Vec<TokenTree> = tokens.into_iter().collect();
    let separate = |(at, token): (usize, &TokenTree)| match token {
        TokenTree::Group(group) if group.delimiter() == Delimiter::None => {
            separated_unit(group, &tokens[..at], tokens.get(at + 1))
        }
        TokenTree::Group(group) => {
            let inside = separated(group.stream());
            let mut own = Group::new(group.delimiter(), inside);
            own.set_span(group.span());
            TokenTree::Group(own)
        }
        TokenTree::Punct(slash) if slash.as_char() == '/' && !is_punct(tokens.get(at + 1), '=') => {
            let mut own = Punct::new('/', Spacing::Alone);
            own.set_span(slash.span());
            TokenTree::Punct(own)
        }
        token => token.clone(),
    };
    tokens.iter().enumerate().map(separate).collect()
}

/// A unit of [`opaque`] between other tokens, with the delimiters that it needs in text.
fn separated_unit(unit: &Group, before: &[TokenTree], behind: Option<&TokenTree>) -> TokenTree {
    let code = unit.stream();
    let Some(kind) = kind_of(unit) else {
        return TokenTree::Group(unit.clone());
    };
    let needs_parentheses = match kind {
        Kind::Expr | Kind::Literal | Kind::Block => {
            syn::parse2(code.clone()).is_ok_and(|expr| expr_is_split(&expr, before.last(), behind))
        }
        // `&$t`, with `dyn A + B`.
        Kind::Ty => {
            let is_bounded = match syn::parse2(code.clone()) {
                Ok(syn::Type::TraitObject(ty)) => ty.bounds.len() > 1,
                Ok(syn::Type::ImplTrait(ty)) => ty.bounds.len() > 1,
                _ => false,
            };
            is_bounded && is_pointer(before)
        }
        // `&$p`, with `1 | 2`.
        Kind::Pat | Kind::PatParam => {
            let read = syn::Pat::parse_multi_with_leading_vert.parse2(code.clone());
            matches!(read, Ok(syn::Pat::Or(_) | syn::Pat::Range(_)))
        }
        _ => false,
    };
    if needs_parentheses {
        let group = Group::new(Delimiter::Parenthesis, code);
        return opaque(kind, TokenStream::from(TokenTree::Group(group)));
    }
    // `$s $t`: rustc needs no `;` after such a statement.
    let is_followed = match behind {
        None => false,
        Some(TokenTree::Punct(p)) => matches!(p.as_char(), '#' | '*' | '&'),
        Some(_) => true,
    };
    if kind == Kind::Stmt && (is_followed || behind.is_none() && is_let(&code)) {
        let ends = code.clone().into_iter().last();
        if !is_punct(ends.as_ref(), ';') {
            return opaque(kind, quote!(#code ;));
        }
    }
    TokenTree::Group(unit.clone())
}

/// Whether the tokens around an expression may split it, or join its end.
fn expr_is_split(expr: &syn::Expr, before: Option<&TokenTree>, behind: Option<&TokenTree>) -> bool {
    use syn::Expr;
    let is_any = |token, all: &[char]| all.iter().any(|ch| is_punct(token, *ch));
    let is_first = before.is_none() || is_punct(before, ',');
    let is_last = behind.is_none() || is_punct(behind, ',');
    // `f($a, $b)`
    if is_first && is_last && (before.is_some() || behind.is_some()) {
        return false;
    }
    match expr {
        Expr::Array(_)
        | Expr::Await(_)
        | Expr::Call(_)
        | Expr::Field(_)
        | Expr::Index(_)
        | Expr::Lit(_)
        | Expr::Macro(_)
        | Expr::MethodCall(_)
        | Expr::Paren(_)
        | Expr::Path(_)
        | Expr::Repeat(_)
        | Expr::Try(_)
        | Expr::Tuple(_) => false,
        // `-1`, which may also be the argument of a type
        Expr::Unary(unary)
            if matches!(unary.op, syn::UnOp::Neg(_)) && matches!(*unary.expr, Expr::Lit(_)) =>
        {
            is_any(behind, &['.', '?'])
        }
        // As a statement, it ends at its `}`. It may also be the argument of a type, or a body.
        Expr::Block(_) => {
            let is_argument = is_any(before, &['<', ',']) && is_any(behind, &['>', ',']);
            matches!(behind, Some(TokenTree::Punct(p)) if p.as_char() != ';') && !is_argument
        }
        _ => true,
    }
}

/// Whether a type after these tokens is that of a reference or a pointer: `&'a mut`, `*const`.
fn is_pointer(before: &[TokenTree]) -> bool {
    match before {
        [.., TokenTree::Punct(p)] => p.as_char() == '&',
        [.., TokenTree::Ident(word)] if word == "mut" || word == "const" => true,
        [.., quote, TokenTree::Ident(_)] => is_punct(Some(quote), '\''),
        _ => false,
    }
}

fn is_let(statement: &TokenStream) -> bool {
    let read = |input: ParseStream<'_>| {
        input.call(syn::Attribute::parse_outer)?;
        let is_let = input.peek(syn::Token![let]);
        input.parse::<TokenStream>()?;
        Ok(is_let)
    };
    read.parse2(statement.clone()).unwrap_or(false)
}

/// The operators of more than one character. rustc reads each as one token.
const OPERATORS: [&str; 25] = [
    "==", "=>", "!=", "<=", "<-", "<<", "<<=", ">=", ">>", ">>=", "&&", "&=", "||", "|=", "+=",
    "-=", "->", "*=", "/=", "%=", "^=", "::", "..", "...", "..=",
];

/// The number of tokens here that are the first token of rustc: of an operator, or of a lifetime.
fn token_len(tokens: &[TokenTree]) -> usize {
    let mut text = String::new();
    let mut longest = 1;
    for (at, token) in tokens.iter().take(3).enumerate() {
        let TokenTree::Punct(p) = token else {
            break;
        };
        if at == 0 && p.as_char() == '\'' {
            return tokens.len().min(2);
        }
        text.push(p.as_char());
        if OPERATORS.contains(&text.as_str()) {
            longest = at + 1;
        }
        if p.spacing() == Spacing::Alone {
            break;
        }
    }
    longest
}

/// The text of a token of rustc.
fn token_text(tokens: &[TokenTree]) -> String {
    tokens.iter().map(ToString::to_string).collect()
}

/// The tokens, of which the last one is not joined with what follows it: rustc does not join the
/// tokens of a macro with those of a fragment.
fn detached(mut tokens: Vec<TokenTree>) -> Vec<TokenTree> {
    if let Some(TokenTree::Punct(last)) = tokens.last_mut()
        && last.as_char() != '\''
    {
        let mut own = Punct::new(last.as_char(), Spacing::Alone);
        own.set_span(last.span());
        *last = own;
    }
    tokens
}

/// A piece of the matcher or the transcriber of a rule.
enum Part {
    /// One token of rustc, or a unit of [`opaque`].
    Token(Vec<TokenTree>),
    Group(Delimiter, proc_macro2::Span, Vec<Part>),
    /// `$name:kind` in a matcher, and `$name` in a transcriber.
    Name {
        name: String,
        /// `None`, in a matcher: the specifier is unknown, such as `expr_2021`.
        kind: Option<Kind>,
        /// The tokens `$name`.
        written: [TokenTree; 2],
    },
    /// `$( .. ) , *`
    Repeat {
        inner: Vec<Part>,
        separator: Option<Vec<TokenTree>>,
        operator: char,
    },
}

/// The binding of a metavariable: one fragment, or one binding per repetition of the enclosing
/// `$( .. )`.
#[derive(Clone)]
enum Value {
    One(TokenStream),
    Each(Vec<Value>),
}

type Bindings = BTreeMap<String, Value>;

fn is_punct(token: Option<&TokenTree>, ch: char) -> bool {
    matches!(token, Some(TokenTree::Punct(p)) if p.as_char() == ch)
}

fn parts(tokens: TokenStream, is_matcher: bool) -> Option<Vec<Part>> {
    let tokens: Vec<TokenTree> = tokens.into_iter().collect();
    let mut all = Vec::new();
    let mut at = 0;
    while let Some(token) = tokens.get(at) {
        at += 1;
        match token {
            TokenTree::Group(group) if group.delimiter() != Delimiter::None => {
                let inner = parts(group.stream(), is_matcher)?;
                all.push(Part::Group(group.delimiter(), group.span(), inner));
            }
            TokenTree::Punct(p) if p.as_char() == '$' => match tokens.get(at)? {
                TokenTree::Ident(name) => {
                    at += 1;
                    if name == "crate" {
                        all.push(Part::Token(vec![TokenTree::Ident(name.clone())]));
                        continue;
                    }
                    let kind = match (tokens.get(at), tokens.get(at + 1)) {
                        (Some(colon), Some(TokenTree::Ident(kind)))
                            if is_matcher && is_punct(Some(colon), ':') =>
                        {
                            at += 2;
                            Kind::named(&kind.to_string())
                        }
                        _ => None,
                    };
                    all.push(Part::Name {
                        name: name.to_string(),
                        kind,
                        written: [token.clone(), TokenTree::Ident(name.clone())],
                    });
                }
                TokenTree::Group(group) => {
                    let inner = parts(group.stream(), is_matcher)?;
                    at += 1;
                    // An operator directly after the group is not a separator: `$( .. )* *`.
                    let operator_at = |at: usize| match tokens.get(at) {
                        Some(TokenTree::Punct(p)) if matches!(p.as_char(), '*' | '+' | '?') => {
                            (token_len(&tokens[at..]) == 1).then_some(p.as_char())
                        }
                        _ => None,
                    };
                    let (separator, operator) = match operator_at(at) {
                        Some(operator) => (None, operator),
                        None => {
                            let end = at + token_len(tokens.get(at..)?);
                            let separator = tokens.get(at..end)?.to_vec();
                            at = end;
                            (Some(detached(separator)), operator_at(at)?)
                        }
                    };
                    at += 1;
                    all.push(Part::Repeat {
                        inner,
                        separator,
                        operator,
                    });
                }
                // `${count(..)}` and the like
                _ => return None,
            },
            _ => {
                let end = (at - 1 + token_len(&tokens[at - 1..])).min(tokens.len());
                let mut own = tokens[at - 1..end].to_vec();
                // What replaces the `$x` in `<$x` is not a part of the operator.
                if is_punct(tokens.get(end), '$') {
                    own = detached(own);
                }
                all.push(Part::Token(own));
                at = end;
            }
        }
    }
    Some(all)
}

/// A step of a matcher. Its groups and repetitions are flat, as rustc matches the alternatives of a
/// repetition side by side: `$(a)* a b` matches `a a b`.
enum Step {
    /// The text of a token.
    Token(String),
    /// A unit of [`opaque`]: a macro in an expansion may have one in a matcher.
    Unit,
    Open(Delimiter),
    Close,
    Fragment {
        name: String,
        kind: Option<Kind>,
        /// The number of enclosing repetitions.
        depth: usize,
    },
    /// The start of a repetition. `behind` is the step after it.
    Repeat {
        names: Vec<String>,
        depth: usize,
        may_be_skipped: bool,
        behind: usize,
    },
    /// The end of a repetition, whose first step is `first`.
    Again {
        first: usize,
        separator: Option<String>,
        is_once: bool,
    },
}

/// Adds the steps of the parts of a matcher, in `depth` repetitions.
fn add_steps(parts: &[Part], depth: usize, steps: &mut Vec<Step>) -> Result<(), NotExpanded> {
    for part in parts {
        match part {
            Part::Token(tokens) => steps.push(match tokens.as_slice() {
                [TokenTree::Group(_)] => Step::Unit,
                tokens => Step::Token(token_text(tokens)),
            }),
            Part::Group(delimiter, _, inner) => {
                steps.push(Step::Open(*delimiter));
                add_steps(inner, depth, steps)?;
                steps.push(Step::Close);
            }
            Part::Name { name, kind, .. } => steps.push(Step::Fragment {
                name: name.clone(),
                kind: *kind,
                depth,
            }),
            Part::Repeat {
                inner,
                separator,
                operator,
            } => {
                // rustc rejects such a macro. It could be matched without end.
                if separator.is_none() && may_be_empty(inner) {
                    return Err(NotExpanded::Syntax);
                }
                let mut names = Vec::new();
                names_in(inner, &mut names);
                let start = steps.len();
                let repeat = |behind| Step::Repeat {
                    names,
                    depth,
                    may_be_skipped: *operator != '+',
                    behind,
                };
                steps.push(Step::Unit);
                add_steps(inner, depth + 1, steps)?;
                steps.push(Step::Again {
                    first: start + 1,
                    separator: separator.as_deref().map(token_text),
                    is_once: *operator == '?',
                });
                steps[start] = repeat(steps.len());
            }
        }
    }
    Ok(())
}

/// Whether the parts of a matcher may match no tokens.
fn may_be_empty(parts: &[Part]) -> bool {
    parts.iter().all(|part| match part {
        Part::Token(_) | Part::Group(..) => false,
        Part::Name { kind, .. } => *kind == Some(Kind::Vis),
        Part::Repeat {
            inner, operator, ..
        } => *operator != '+' || may_be_empty(inner),
    })
}

/// The arguments of a call, and how far they are matched.
struct Input {
    tokens: Vec<TokenTree>,
    at: usize,
    /// The tokens around the current group, each with the position after it.
    around: Vec<(Vec<TokenTree>, usize)>,
}

/// What follows in the arguments of a call.
enum Next {
    End,
    Close,
    Open(Delimiter),
    /// The text of a token of rustc, and the number of its tokens here.
    Token(String, usize),
    /// A unit of [`opaque`].
    Unit(Group),
}

impl Input {
    fn rest(&self) -> &[TokenTree] {
        self.tokens.get(self.at..).unwrap_or_default()
    }

    fn next(&self) -> Next {
        let rest = self.rest();
        match rest.first() {
            None if self.around.is_empty() => Next::End,
            None => Next::Close,
            Some(TokenTree::Group(group)) if group.delimiter() == Delimiter::None => {
                Next::Unit(group.clone())
            }
            Some(TokenTree::Group(group)) => Next::Open(group.delimiter()),
            Some(_) => {
                let len = token_len(rest);
                Next::Token(token_text(&rest[..len]), len)
            }
        }
    }

    /// Moves behind `next`: into a group, or out of it.
    fn advance(&mut self, next: &Next) {
        match next {
            Next::End => {}
            Next::Close => {
                if let Some((tokens, at)) = self.around.pop() {
                    (self.tokens, self.at) = (tokens, at);
                }
            }
            Next::Open(_) => {
                if let Some(TokenTree::Group(group)) = self.rest().first() {
                    let inside = group.stream().into_iter().collect();
                    let outer = std::mem::replace(&mut self.tokens, inside);
                    self.around.push((outer, self.at + 1));
                    self.at = 0;
                }
            }
            Next::Token(_, len) => self.at += len,
            Next::Unit(_) => self.at += 1,
        }
    }

    fn take(&mut self, count: usize) -> Vec<TokenTree> {
        let taken = self.rest().iter().take(count).cloned().collect();
        self.at += count;
        taken
    }
}

/// A way to match the input so far: the next step, and the bindings.
struct Way {
    step: usize,
    bindings: Rc<Bindings>,
}

/// Matches all of the input (`None`: it does not match). As in rustc, a fragment is parsed only if
/// nothing else can match there, and never again as another one. rustc rejects a call for which more
/// than one way is left.
fn match_steps(steps: &[Step], input: TokenStream) -> Result<Option<Bindings>, NotExpanded> {
    let mut input = Input {
        tokens: input.into_iter().collect(),
        at: 0,
        around: Vec::new(),
    };
    let mut ways = vec![Way {
        step: 0,
        bindings: Rc::default(),
    }];
    loop {
        let next = input.next();
        let is_end = matches!(next, Next::End | Next::Close);
        let (mut moved, mut parsed, mut ended) = (Vec::new(), Vec::new(), Vec::new());
        while let Some(mut way) = ways.pop() {
            let Some(step) = steps.get(way.step) else {
                if matches!(next, Next::End) {
                    ended.push(way);
                }
                continue;
            };
            way.step += 1;
            let is_next = match (step, &next) {
                (Step::Token(text), Next::Token(own, _)) => text == own,
                (Step::Open(delimiter), Next::Open(own)) => delimiter == own,
                (Step::Close, Next::Close) => true,
                _ => false,
            };
            if is_next {
                moved.push(way);
                continue;
            }
            match step {
                Step::Token(_) | Step::Open(_) | Step::Close => {}
                Step::Unit if is_end => {}
                Step::Unit => return Err(NotExpanded::Uncertain),
                Step::Fragment { .. } if is_end => {}
                Step::Fragment { name, kind, depth } => {
                    let kind = kind.ok_or(NotExpanded::Syntax)?;
                    if let Some(count) = fragment(kind, &next, input.rest())? {
                        parsed.push((way, name, *depth, kind, count));
                    }
                }
                Step::Repeat {
                    names,
                    depth,
                    may_be_skipped,
                    behind,
                } => {
                    let bindings = Rc::make_mut(&mut way.bindings);
                    for name in names {
                        bind(bindings, name, *depth, Value::Each(Vec::new()));
                    }
                    if *may_be_skipped {
                        ways.push(Way {
                            step: *behind,
                            bindings: Rc::clone(&way.bindings),
                        });
                    }
                    ways.push(way);
                }
                Step::Again {
                    first,
                    separator,
                    is_once,
                } => {
                    let again = Way {
                        step: *first,
                        bindings: Rc::clone(&way.bindings),
                    };
                    match (separator, &next) {
                        _ if *is_once => {}
                        (None, _) => ways.push(again),
                        (Some(separator), Next::Token(own, _)) if separator == own => {
                            moved.push(again);
                        }
                        _ => {}
                    }
                    ways.push(way);
                }
            }
        }
        if matches!(next, Next::End) {
            return match (ended.pop(), ended.is_empty()) {
                (None, _) => Ok(None),
                (Some(way), true) => Ok(Some(Rc::unwrap_or_clone(way.bindings))),
                (Some(_), false) => Err(NotExpanded::Uncertain),
            };
        }
        match (parsed.pop(), moved.is_empty()) {
            (None, true) => return Ok(None),
            (None, false) => {
                input.advance(&next);
                ways = moved;
            }
            (Some((mut way, name, depth, kind, count)), true) if parsed.is_empty() => {
                let code = captured(kind, input.take(count));
                let bindings = Rc::make_mut(&mut way.bindings);
                bind(bindings, name, depth, Value::One(code));
                ways.push(way);
            }
            _ => return Err(NotExpanded::Uncertain),
        }
    }
}

/// Binds a name in the current one of `depth` nested repetitions.
fn bind(bindings: &mut Bindings, name: &str, depth: usize, value: Value) {
    if depth == 0 {
        bindings.insert(name.to_string(), value);
        return;
    }
    let mut current = bindings.get_mut(name);
    for _ in 1..depth {
        current = match current {
            Some(Value::Each(all)) => all.last_mut(),
            _ => None,
        };
    }
    if let Some(Value::Each(all)) = current {
        all.push(value);
    }
}

/// The code that a fragment is bound to.
fn captured(kind: Kind, tokens: Vec<TokenTree>) -> TokenStream {
    let code = match (kind, tokens.as_slice()) {
        (Kind::Ident | Kind::Lifetime | Kind::Tt, _) => {
            return detached(tokens).into_iter().collect();
        }
        // A fragment that was passed on is not nested in another one.
        (_, [TokenTree::Group(unit)]) if unit.delimiter() == Delimiter::None => unit.stream(),
        _ => detached(tokens).into_iter().collect(),
    };
    TokenStream::from(opaque(kind, code))
}

fn names_in(parts: &[Part], names: &mut Vec<String>) {
    for part in parts {
        match part {
            Part::Token(_) => {}
            Part::Name { name, .. } => names.push(name.clone()),
            Part::Group(_, _, inner) | Part::Repeat { inner, .. } => names_in(inner, names),
        }
    }
}

/// Returns the number of tokens that a fragment of this kind matches (`None`: rustc would not parse
/// one here, and may use another rule). An error is syntax that rustc would parse, or reject, and
/// that is not parsed here.
fn fragment(kind: Kind, next: &Next, rest: &[TokenTree]) -> Result<Option<usize>, NotExpanded> {
    let may_start = match (next, rest.split_first()) {
        (Next::Unit(unit), Some((_, behind))) => match passed_on(kind, unit, behind) {
            Passed::Refused => return Ok(None),
            Passed::Empty => return Ok(Some(0)),
            Passed::Whole => return Ok(Some(1)),
            Passed::Parsed => true,
            Passed::Unknown => return Err(NotExpanded::Uncertain),
        },
        (Next::Token(text, _), Some((first, _))) => may_start(kind, first, text),
        (Next::Open(_), Some((first, _))) => may_start(kind, first, ""),
        _ => false,
    };
    if !may_start {
        return Ok(None);
    }
    match (kind, next) {
        (Kind::Tt | Kind::Lifetime, Next::Token(_, len)) => Ok(Some(*len)),
        (Kind::Tt | Kind::Ident, _) => Ok(Some(1)),
        _ => parsed_len(kind, rest)
            .map(Some)
            .ok_or(NotExpanded::Uncertain),
    }
}

/// Whether a word is not an identifier.
fn is_reserved(word: &str) -> bool {
    matches!(word, "_" | "Self") || KEYWORDS.contains(&word)
}

/// Whether rustc parses a fragment of this kind if this token, which has this text, is next. The
/// token is not a unit of [`opaque`].
fn may_start(kind: Kind, first: &TokenTree, text: &str) -> bool {
    let is_name = !is_reserved(text) || matches!(text, "crate" | "self" | "Self" | "super");
    let is_lifetime = is_punct(Some(first), '\'');
    let delimiter = match first {
        TokenTree::Group(group) => Some(group.delimiter()),
        _ => None,
    };
    let is_list = matches!(delimiter, Some(Delimiter::Parenthesis | Delimiter::Bracket));
    let is_word = matches!(first, TokenTree::Ident(_));
    let is_literal = matches!(first, TokenTree::Literal(_));
    let starts_type = match first {
        TokenTree::Group(_) => is_list,
        TokenTree::Ident(_) => {
            is_name
                || matches!(
                    text,
                    "_" | "for" | "impl" | "fn" | "unsafe" | "extern" | "typeof" | "dyn"
                )
        }
        TokenTree::Punct(_) => {
            is_lifetime || matches!(text, "!" | "*" | "&" | "&&" | "?" | "<" | "<<" | "::")
        }
        TokenTree::Literal(_) => false,
    };
    match kind {
        Kind::Tt | Kind::Item | Kind::Stmt => true,
        Kind::Ident => is_word && text != "_",
        Kind::Lifetime => is_lifetime,
        Kind::Block => delimiter == Some(Delimiter::Brace),
        Kind::Literal => is_literal || matches!(text, "-" | "true" | "false"),
        Kind::Path | Kind::Meta => is_word || text == "::",
        Kind::Ty => starts_type,
        Kind::Vis => is_word && text != "priv" || text == "," || starts_type,
        Kind::Pat | Kind::PatParam => {
            is_list
                || is_word
                || is_literal
                || matches!(text, "&" | "&&" | "-" | ".." | "..." | "::" | "<" | "<<")
                || kind == Kind::Pat && text == "|"
        }
        Kind::Expr if is_word => {
            is_name
                || matches!(
                    text,
                    "_" | "async"
                        | "break"
                        | "const"
                        | "continue"
                        | "do"
                        | "false"
                        | "for"
                        | "gen"
                        | "if"
                        | "loop"
                        | "match"
                        | "move"
                        | "return"
                        | "static"
                        | "true"
                        | "try"
                        | "unsafe"
                        | "while"
                        | "yield"
                )
        }
        Kind::Expr => {
            is_literal
                || is_lifetime
                || delimiter.is_some()
                || matches!(
                    text,
                    "!" | "-"
                        | "*"
                        | "|"
                        | "||"
                        | "&"
                        | "&&"
                        | ".."
                        | "..."
                        | "..="
                        | "<"
                        | "<<"
                        | "::"
                        | "#"
                )
        }
    }
}

/// How a fragment matches where a fragment that was passed on is next.
enum Passed {
    /// It does not: rustc uses another rule.
    Refused,
    /// It matches no tokens.
    Empty,
    /// It is the one that was passed on.
    Whole,
    /// It is parsed, and starts with the one that was passed on.
    Parsed,
    /// rustc rejects it, or it depends on more than the kinds.
    Unknown,
}

/// How a fragment of this kind matches a unit of [`opaque`] with these tokens behind it.
fn passed_on(kind: Kind, unit: &Group, behind: &[TokenTree]) -> Passed {
    let Some(passed) = kind_of(unit) else {
        return match kind {
            Kind::Tt => Passed::Whole,
            _ => Passed::Unknown,
        };
    };
    let next = token_text(&behind[..token_len(behind).min(behind.len())]);
    let next = next.as_str();
    let is_braced = matches!(behind.first(), Some(TokenTree::Group(group)) if group.delimiter() == Delimiter::Brace);
    // It is complete: neither a segment nor the rest of a call or a `struct` can be added to it.
    let is_complete = matches!(next, "::" | "!") || is_braced;
    match (kind, passed) {
        (Kind::Tt, _) => Passed::Whole,
        (Kind::Vis, Kind::Vis) => Passed::Whole,
        (Kind::Vis, _) => Passed::Empty,
        (Kind::Ident | Kind::Lifetime, _) => Passed::Refused,

        (Kind::Expr, Kind::Path) if is_complete => Passed::Whole,
        (Kind::Expr, Kind::Expr | Kind::Literal | Kind::Path | Kind::Block) => Passed::Parsed,
        (Kind::Expr, _) => Passed::Refused,

        (Kind::Literal, Kind::Literal) => Passed::Whole,
        (Kind::Literal, Kind::Expr) if syn::parse2::<syn::Lit>(unit.stream()).is_ok() => {
            Passed::Whole
        }
        (Kind::Literal, _) => Passed::Refused,

        (Kind::Ty, Kind::Ty) => Passed::Whole,
        (Kind::Ty, Kind::Path) if matches!(next, "::" | "<" | "!") => Passed::Whole,
        (Kind::Ty, Kind::Path) => Passed::Parsed,
        (Kind::Ty, _) => Passed::Refused,

        (Kind::Block, Kind::Block) => Passed::Whole,
        (Kind::Block, Kind::Expr | Kind::Literal | Kind::Stmt) => Passed::Unknown,
        (Kind::Block, _) => Passed::Refused,

        (Kind::Path, Kind::Path) | (Kind::Meta, Kind::Meta) => Passed::Whole,
        (Kind::Path, Kind::Ty) => {
            let read = syn::parse2::<syn::TypePath>(unit.stream());
            match read.is_ok_and(|ty| ty.qself.is_none()) {
                true => Passed::Whole,
                false => Passed::Unknown,
            }
        }
        (Kind::Meta, Kind::Path) => Passed::Parsed,
        (Kind::Meta, Kind::Ty) => {
            let read = syn::Path::parse_mod_style.parse2(unit.stream());
            match read.is_ok() {
                true => Passed::Parsed,
                false => Passed::Unknown,
            }
        }
        (Kind::Path | Kind::Meta, Kind::Block | Kind::Item | Kind::Vis) => Passed::Refused,
        (Kind::Path | Kind::Meta, _) => Passed::Unknown,

        (Kind::PatParam, Kind::Pat | Kind::PatParam) => Passed::Whole,
        (Kind::Pat, Kind::Pat | Kind::PatParam) => Passed::Parsed,
        (Kind::Pat | Kind::PatParam, Kind::Expr) => {
            match matches!(next, ".." | "..=" | "...") || kind == Kind::Pat && next == "|" {
                true => Passed::Parsed,
                false => Passed::Whole,
            }
        }
        (Kind::Pat | Kind::PatParam, Kind::Path) if matches!(next, "::" | "!") => Passed::Unknown,
        (Kind::Pat | Kind::PatParam, Kind::Literal | Kind::Path) => Passed::Parsed,
        (Kind::Pat | Kind::PatParam, Kind::Ty | Kind::Meta) => Passed::Unknown,
        (Kind::Pat | Kind::PatParam, _) => Passed::Refused,

        (Kind::Stmt, Kind::Stmt | Kind::Item) | (Kind::Item, Kind::Item) => Passed::Whole,
        (Kind::Stmt, Kind::Path) if is_complete => Passed::Unknown,
        (Kind::Item, Kind::Path) if next == "::" => Passed::Unknown,
        (Kind::Stmt, Kind::Expr | Kind::Literal | Kind::Path | Kind::Block | Kind::Vis)
        | (Kind::Item, Kind::Vis | Kind::Path) => Passed::Parsed,
        (Kind::Stmt | Kind::Item, _) => Passed::Unknown,
    }
}

/// The number of tokens of the fragment that these start with (`None`: it cannot be parsed).
fn parsed_len(kind: Kind, tokens: &[TokenTree]) -> Option<usize> {
    fn one<T: Parse>(input: ParseStream<'_>) -> syn::Result<()> {
        input.parse::<T>().map(drop)
    }
    let parse: fn(ParseStream<'_>) -> syn::Result<()> = match kind {
        Kind::Ty => one::<syn::Type>,
        Kind::Expr => one::<syn::Expr>,
        Kind::Literal => one::<syn::Lit>,
        Kind::Vis => one::<syn::Visibility>,
        Kind::Path => |input| {
            let read = input.parse::<syn::TypePath>()?;
            // `Fn(A) -> B`
            let last = read.path.segments.last();
            if input.peek(syn::token::Paren) && last.is_some_and(|one| one.arguments.is_none()) {
                input.parse::<syn::ParenthesizedGenericArguments>()?;
            }
            Ok(())
        },
        Kind::Meta => one::<syn::Meta>,
        Kind::Block => one::<syn::Block>,
        Kind::Item => one::<syn::Item>,
        Kind::Stmt => statement,
        Kind::Pat => |input| syn::Pat::parse_multi_with_leading_vert(input).map(drop),
        Kind::PatParam => |input| syn::Pat::parse_single(input).map(drop),
        Kind::Ident | Kind::Lifetime | Kind::Tt => return None,
    };
    let parser = |input: ParseStream<'_>| {
        parse(input)?;
        input.parse::<TokenStream>()
    };
    let is_unit = |token: &TokenTree| matches!(token, TokenTree::Group(group) if group.delimiter() == Delimiter::None);
    let mut tokens = tokens.to_vec();
    // `$p + B`: `syn` adds bounds to a path, but not to a unit of `opaque` that is one.
    if kind == Kind::Ty
        && let Some(first) = tokens.first_mut().filter(|first| is_unit(first))
    {
        *first = TokenTree::Ident(Ident::new("T", first.span()));
    }
    let left = parser.parse2(tokens.iter().cloned().collect()).ok()?;
    let count = tokens.len().checked_sub(left.into_iter().count())?;
    if count == 0 && kind != Kind::Vis {
        return None;
    }
    // `syn` may stop within a unit, so that what is left is not the tokens behind it.
    let is_whole = !tokens.iter().any(is_unit)
        || parse
            .parse2(tokens[..count].iter().cloned().collect())
            .is_ok();
    is_whole.then_some(count)
}

/// Parses a statement as `$s:stmt` does: a `;` after a `let` or an expression is not a part of it.
fn statement(input: ParseStream<'_>) -> syn::Result<()> {
    if input.parse::<Option<syn::Token![;]>>()?.is_some() {
        return Ok(());
    }
    let ahead = input.fork();
    let is_item = match ahead.parse::<syn::Item>() {
        Ok(syn::Item::Macro(call)) => call.ident.is_some(),
        Ok(_) => true,
        Err(_) => false,
    };
    if is_item {
        return input.parse::<syn::Item>().map(drop);
    }
    input.call(syn::Attribute::parse_outer)?;
    if input.parse::<Option<syn::Token![let]>>()?.is_none() {
        return syn::Expr::parse_with_earlier_boundary_rule(input).map(drop);
    }
    syn::Pat::parse_multi_with_leading_vert(input)?;
    if input.parse::<Option<syn::Token![:]>>()?.is_some() {
        input.parse::<syn::Type>()?;
    }
    if input.parse::<Option<syn::Token![=]>>()?.is_some() {
        input.parse::<syn::Expr>()?;
        if input.parse::<Option<syn::Token![else]>>()?.is_some() {
            input.parse::<syn::Block>()?;
        }
    }
    Ok(())
}

/// Transcribes the parts, replacing each metavariable with its binding. A name that the matcher does
/// not have stays: it may be one of a macro that the expansion defines.
fn transcribe(parts: &[Part], bindings: &Bindings) -> Option<TokenStream> {
    let mut out = TokenStream::new();
    for part in parts {
        match part {
            Part::Token(tokens) => out.extend(tokens.iter().cloned()),
            Part::Group(delimiter, span, inner) => {
                let mut group = Group::new(*delimiter, transcribe(inner, bindings)?);
                group.set_span(*span);
                out.extend([TokenTree::Group(group)]);
            }
            Part::Name { name, written, .. } => match bindings.get(name) {
                Some(Value::One(tokens)) => out.extend(tokens.clone()),
                Some(Value::Each(_)) => return None,
                None => out.extend(written.iter().cloned()),
            },
            Part::Repeat {
                inner, separator, ..
            } => {
                let mut names = Vec::new();
                names_in(inner, &mut names);
                let each: Vec<(&String, &Vec<Value>)> = names
                    .iter()
                    .filter_map(|name| match bindings.get(name) {
                        Some(Value::Each(each)) => Some((name, each)),
                        _ => None,
                    })
                    .collect();
                let count = each.first()?.1.len();
                for repetition in 0..count {
                    let mut here = bindings.clone();
                    for (name, each) in &each {
                        here.insert((*name).clone(), each.get(repetition)?.clone());
                    }
                    if repetition > 0 {
                        out.extend(separator.iter().flatten().cloned());
                    }
                    out.extend(transcribe(inner, &here)?);
                }
            }
        }
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::cfg::Atom;
    use crate::domain::parser::parse_program;

    fn rules_of(macros: &Macros, path: &str, module: &str) -> Option<String> {
        let path: Vec<String> = path.split("::").map(str::to_string).collect();
        let rules = macros.rules(&path, module)?;
        Some(rules.to_string().replace(' ', ""))
    }

    /// The raw Rust items at the root, each with the macro it was expanded from.
    fn raw_rust(program: &Program) -> Vec<(&str, Option<&str>)> {
        let items = program.items.iter();
        items
            .filter_map(|item| match item {
                Item::RawRust {
                    text,
                    expanded_from,
                    ..
                } => Some((text.as_str(), expanded_from.as_deref())),
                _ => None,
            })
            .collect()
    }

    #[test]
    fn a_name_is_known_from_its_definition_to_the_end_of_its_module() {
        let program = parse_program(
            "macro_rules! a { () => { struct Root; }; }\n\
             macro_rules! b { () => { struct Before; }; }\n\
             macro_rules! c { () => { struct Around; }; }\n\
             mod one { macro_rules! a { () => { struct One; }; } }\n\
             mod two {}\n\
             #[macro_use]\n\
             mod three { macro_rules! b { () => { struct Used; }; } }\n\
             mod five { macro_rules! b { () => { struct Elsewhere; }; } }\n\
             mod four {\n\
             macro_rules! c { () => { struct Inside; }; }\n\
             macro_rules! d { () => { struct Only; }; }\n\
             }\n\
             macro_rules! outer { () => { macro_rules! made { () => { struct Made; }; } }; }\n\
             outer!();\n",
        )
        .unwrap();
        let macros = Configured::of(&program, None).macros;
        let is = |name: &str, module: &str, of: &str| {
            let rules = rules_of(&macros, name, module).unwrap_or_default();
            assert!(rules.contains(of), "{name} in `{module}`: {rules}");
        };
        is("a", "one", "One");
        is("a", "two", "Root");
        is("a", "", "Root");
        is("b", "", "Used");
        is("c", "", "Around");
        is("c", "four", "Inside");
        is("made", "", "Made");
        is("d", "", "Only");
        assert_eq!(rules_of(&macros, "none", ""), None);
    }

    #[test]
    fn a_path_resolves_to_the_macro_of_its_module() {
        let program = parse_program(
            "macro_rules! m { () => { struct Root; }; }\n\
             mod a {\n\
             macro_rules! m { () => { struct A; }; }\n\
             mod low { macro_rules! m { () => { struct LowOfA; }; } }\n\
             }\n\
             mod b {\n\
             macro_rules! outer { () => { macro_rules! made { () => { struct Made; }; } }; }\n\
             outer!();\n\
             macro_rules! m { () => { struct B; }; }\n\
             }\n\
             mod last { macro_rules! m { () => { struct Last; }; } }\n",
        )
        .unwrap();
        let macros = Configured::of(&program, None).macros;
        for (path, module, of) in [
            ("m", "b", "B"),
            ("crate::m", "b", "Root"),
            ("crate::a::m", "b", "A"),
            ("self::m", "b", "B"),
            ("super::m", "b", "Root"),
            ("super::a::m", "b", "A"),
            ("super::m", "a::low", "A"),
            // A submodule of the calling module, or else a module that a `use` may have imported.
            ("low::m", "a", "LowOfA"),
            ("a::m", "b", "A"),
            ("low::m", "b", "LowOfA"),
            ("crate::b::made", "a", "Made"),
            // A call of a `#[macro_export]` macro: the named module does not define it.
            ("crate::made", "a", "Made"),
            ("crate::a::low::none::m", "b", "Last"),
        ] {
            let rules = rules_of(&macros, path, module).unwrap_or_default();
            let of = format!("struct{of};");
            assert!(rules.contains(&of), "{path} in `{module}`: {rules}");
        }
        assert_eq!(rules_of(&macros, "crate::a::none", "a"), None);
    }

    #[test]
    fn a_call_may_precede_the_expansion_that_defines_its_macro() {
        let program = parse_program(
            "mod b { crate::a::inner!(); }\n\
             mod a {\n\
             macro_rules! outer { () => { macro_rules! inner { () => { struct T; }; } }; }\n\
             outer!();\n\
             }\n",
        )
        .unwrap();
        let result = Configured::of(&program, None).expanded;
        let Item::ModInline { program: b, .. } = &result.items[0] else {
            panic!("{result:?}");
        };
        assert_eq!(raw_rust(b), [("struct T ;", Some("inner"))]);
    }

    #[test]
    fn a_recursive_macro_is_expanded_only_to_the_maximum_depth() {
        let program = parse_program(
            "macro_rules! m { () => {}; ($n:ident $($r:tt)*) => { struct $n; m!($($r)*); }; }\n\
             m!(A B C D E F G H I J);\n",
        )
        .unwrap();
        let result = Configured::of(&program, None).expanded;
        let (text, by) = raw_rust(&result).last().copied().unwrap();
        assert_eq!(by, Some("m"));
        assert!(text.contains("struct H ;"), "{text}");
        assert!(!text.contains("struct I ;"), "{text}");
    }

    #[test]
    fn a_call_that_leads_to_too_many_calls_is_not_expanded() {
        // Each level of recursion expands to `calls` calls of the next.
        let of = |calls: usize| {
            let calls = "m!($($t)* a);".repeat(calls);
            parse_program(&format!(
                "macro_rules! m {{ ($($t:tt)*) => {{ {calls} }}; }}\n\
                 macro_rules! all {{ () => {{\n\
                 macro_rules! inside {{ () => {{}}; }}\n\
                 mod made {{}}\n\
                 m!();\n\
                 }}; }}\n\
                 all!();\n\
                 struct Behind;\n"
            ))
            .unwrap()
        };
        let program = of(6);
        let Configured {
            expanded: result,
            macros,
            unexpanded,
            ..
        } = Configured::of(&program, None);
        // The program is unchanged, and nothing found during the expansion is kept.
        assert_eq!(*result, program);
        assert_eq!(rules_of(&macros, "inside", ""), None);
        assert_eq!(macros.at_end.len(), 1);
        let too_many = NotExpanded::Calls(MAX_CALLS);
        assert_eq!(reasons(&unexpanded), [("all", too_many, 7)]);

        let program = of(2);
        let Configured {
            expanded: result,
            macros,
            unexpanded,
            ..
        } = Configured::of(&program, None);
        assert!(result.items.len() > program.items.len());
        assert!(rules_of(&macros, "inside", "").is_some());
        let too_deep = NotExpanded::Depth(MAX_DEPTH);
        assert_eq!(reasons(&unexpanded), [("m", too_deep, 7)]);
    }

    /// The name, the reason and the line of each call that is not expanded.
    fn reasons(all: &[Unexpanded]) -> Vec<(&str, NotExpanded, usize)> {
        let all = all.iter();
        all.map(|one| (one.name.as_str(), one.why, one.span.line))
            .collect()
    }

    #[test]
    fn a_call_that_is_not_expanded_is_listed_with_the_reason() {
        for (text, expected) in [
            (
                "macro_rules! m { (one) => {}; }\nm!(two);\n",
                vec![("m", NotExpanded::NoRule, 2)],
            ),
            (
                "macro_rules! m { ($e:expr_2021) => {}; }\nm!(1);\n",
                vec![("m", NotExpanded::Syntax, 2)],
            ),
            (
                "macro_rules! m { () => { ${count(x)} }; }\nm!();\n",
                vec![("m", NotExpanded::Syntax, 2)],
            ),
            (
                "macro_rules! m { (one) => {}; }\ntrait T {\n    m!(two);\n}\n",
                vec![("m", NotExpanded::NoRule, 3)],
            ),
            // Two calls in the expansion of one written call.
            (
                "macro_rules! m { (one) => {}; }\nmacro_rules! outer { () => { m!(two); m!(three); }; }\nouter!();\n",
                vec![("m", NotExpanded::NoRule, 3)],
            ),
            // A path determines the macro, too.
            (
                "mod a { macro_rules! m { (one) => {}; } }\ncrate::a::m!(two);\n",
                vec![("m", NotExpanded::NoRule, 2)],
            ),
            // The macro of the other module is not in scope: this may be one of another crate.
            (
                "mod a { macro_rules! m { (one) => {}; } }\nm!(two);\n",
                Vec::new(),
            ),
            ("macro_rules! m { () => {}; }\nother!();\n", Vec::new()),
        ] {
            let program = parse_program(text).unwrap();
            let unexpanded = Configured::of(&program, None).unexpanded;
            assert_eq!(reasons(&unexpanded), expected, "{text}");
        }
    }

    #[test]
    fn a_macro_found_only_in_the_last_pass_is_a_reason() {
        // Each module calls the macro that the expansion in the next module defines.
        let of = |modules: usize| {
            let mut content = "struct End;".to_string();
            for at in 1..=modules {
                content = format!("macro_rules! d{at} {{ () => {{ {content} }}; }}");
            }
            let calls = (1..modules).map(|at| {
                let next = at + 1;
                format!("mod a{at} {{ crate::a{next}::d{next}!(); }}\n")
            });
            let calls: String = calls.collect();
            parse_program(&format!("{calls}mod a{modules} {{ {content} }}\n")).unwrap()
        };
        let program = of(4);
        assert!(Configured::of(&program, None).unexpanded.is_empty());
        let program = of(14);
        let unexpanded = Configured::of(&program, None).unexpanded;
        let reasons: Vec<NotExpanded> = unexpanded.iter().map(|one| one.why).collect();
        assert_eq!(reasons, [NotExpanded::Rounds]);
    }

    fn known(on: &[&str], all: &[&str]) -> KnownCfg {
        let atoms = |all: &[&str]| -> Vec<Atom> {
            let all = all.iter();
            all.map(|name| Atom::new(name, None)).collect()
        };
        KnownCfg::among(
            atoms(on).into_iter().collect(),
            atoms(all).into_iter().collect(),
        )
    }

    #[test]
    fn an_expansion_is_stripped_at_every_depth() {
        let program = parse_program(
            "macro_rules! inner { () => { struct Inner; }; }\n\
             macro_rules! m { ($(#[$a:meta])* $n:ident) => {\n\
             $(#[$a])* struct $n;\n\
             #[cfg(a)] inner!();\n\
             #[cfg(not(a))] mod off {}\n\
             mod gone { #![cfg(not(a))] struct Gone; }\n\
             impl T { #[cfg(a)] fn on() { #[cfg(not(a))] off(); on(); } #[cfg(not(a))] fn off() {} }\n\
             #[cfg(unknown)] struct Unknown;\n\
             }; }\n\
             m!(#[cfg(not(a))] Passed);\n",
        )
        .unwrap();
        let cfg = known(&["a"], &["a"]);
        let result = Configured::of(&program, Some(&cfg));
        let text: Vec<&str> = raw_rust(&result.expanded)
            .into_iter()
            .filter(|(_, by)| by.is_some())
            .map(|(text, _)| text)
            .collect();
        let text = text.join(" ");
        for (part, is_there) in [
            ("struct Passed", false),
            ("struct Inner", true),
            ("fn on", true),
            ("off ()", false),
            // It is not known whether the option is set.
            ("struct Unknown", true),
        ] {
            assert_eq!(text.contains(part), is_there, "{part}: {text}");
        }
        let modules: Vec<(&str, usize)> = result
            .expanded
            .items
            .iter()
            .filter_map(|item| match item {
                Item::ModInline { name, program, .. } => Some((name.as_str(), program.items.len())),
                _ => None,
            })
            .collect();
        assert_eq!(modules, [("gone", 0)]);
        assert!(result.gated.is_empty());
    }

    #[test]
    fn without_a_configuration_a_call_is_expanded_by_each_definition_with_its_cfg() {
        let program = parse_program(
            "macro_rules! m { () => { struct Zero; }; }\n\
             #[cfg(a)] macro_rules! m { () => { struct One; }; }\n\
             #[cfg(b)] macro_rules! m { () => { #[cfg(c)] struct Two; }; }\n\
             #[cfg(d)] m!();\n",
        )
        .unwrap();
        let result = Configured::of(&program, None);
        let expanded = raw_rust(&result.expanded);
        let mut texts: Vec<String> = Vec::new();
        for (text, _) in expanded.into_iter().filter(|(_, by)| by.is_some()) {
            texts.push(text.replace(' ', ""));
        }
        let text = texts.concat();
        for part in [
            "#[cfg(d)]#[cfg(all(b))]#[cfg(c)]structTwo;",
            "#[cfg(d)]#[cfg(all(not(all(b)),a))]structOne;",
            "#[cfg(d)]#[cfg(all(not(all(b)),not(all(a))))]structZero;",
        ] {
            assert!(text.contains(part), "{part}: {text}");
        }
        let [gated] = result.gated.as_slice() else {
            panic!("{:?}", result.gated);
        };
        assert_eq!((gated.expanded_from.as_str(), gated.line), ("m", 4));
        assert_eq!(gated.pred.to_string(), "all(c)");
        assert_eq!(gated.enclosing.to_string(), "all(d, b)");
    }

    #[test]
    fn a_call_in_a_body_is_expanded_without_what_its_cfgs_remove() {
        let program = parse_program(
            "macro_rules! m { ($a:meta) => { #[$a] { off(); } on(); }; }\n\
             macro_rules! plain { () => { on() }; }\n",
        )
        .unwrap();
        let cfg = known(&[], &["a"]);
        let macros = Configured::of(&program, Some(&cfg)).macros;
        let text = generated(&macros, "m", "cfg(a)").unwrap();
        assert!(text.contains("on") && !text.contains("off"), "{text}");
        let text = generated(&macros, "m", "cfg(not(a))").unwrap();
        assert!(text.contains("on") && text.contains("off"), "{text}");
        let text = generated(&macros, "plain", "").unwrap();
        assert!(text.contains("on"), "{text}");
        // Every configuration at once.
        let macros = Configured::of(&program, None).macros;
        assert!(generated(&macros, "m", "cfg(a)").is_none());
        assert_eq!(
            atoms_in(&macros, "m!(cfg(a))"),
            BTreeSet::from([Atom::new("a", None)])
        );
    }

    #[test]
    fn a_call_in_a_body_whose_code_depends_on_an_unknown_configuration_is_not_expanded() {
        let program =
            parse_program("macro_rules! m { ($a:meta) => { #[$a] { off(); } on(); }; }\n").unwrap();
        let why = |cfg: Option<&KnownCfg>| {
            let macros = Configured::of(&program, cfg).macros;
            why_not_generated(&macros, "m", "cfg(a)")
        };
        assert_eq!(why(None), Some(NotExpanded::Configuration));
        assert_eq!(why(Some(&known(&[], &["a"]))), None);
    }

    /// Why a call in a body at the root is not expanded.
    fn why_not_generated(macros: &Macros, name: &str, args: &str) -> Option<NotExpanded> {
        let (path, args) = ([name.to_string()], args.parse().unwrap());
        let call = BodyCall {
            path: &path,
            args: &args,
            module: "",
            local: &[],
        };
        let definition = macros.definition_of(&call)?;
        macros.code_of_call(&definition, &call).err()
    }

    #[test]
    fn a_call_that_is_not_expanded_has_the_names_that_its_items_may_have() {
        for (rules, args, expected) in [
            (
                "fn a() {} const fn b() {} static mut C: u8 = 0; mod d {}",
                "",
                "C a b d",
            ),
            (
                "struct A; enum B {} union C {} trait D {} type E = u8;",
                "",
                "A B C D E",
            ),
            ("fn r#a() {}", "", "a"),
            // No item is declared here.
            (
                "let a: *const T = f::<fn(&'static str) -> u8>; let _: V<const N>;",
                "",
                "",
            ),
            (
                "use m::a; use m::{b as c, d::{self, e}, f::*};",
                "",
                "a c d e",
            ),
            // `$crate` stands for no name, and `$n` for any of those in the arguments.
            ("use $crate::a;", "x", "a"),
            ("fn $n() {}", "x, y::z", "x y z"),
            ("low!();", "", "l"),
            ("low!(a);", "", "a l"),
        ] {
            let program = parse_program(&format!(
                "macro_rules! low {{ () => {{ fn l() {{}} }}; ($n:ident) => {{ fn $n() {{}} }}; }}\n\
                 macro_rules! m {{ ($e:expr_2021) => {{ {rules} }}; }}\n"
            ))
            .unwrap();
            let macros = Configured::of(&program, None).macros;
            let calls = macros.calls_of_body(format!("m!({args})").parse().unwrap(), "", None);
            let CodeOfCall::Rules(missing) = &calls.at(1).unwrap().code else {
                panic!("expanded: {rules}");
            };
            let names: Vec<&str> = missing.names.iter().map(String::as_str).collect();
            assert_eq!(names.join(" "), expected, "{rules}");
        }
    }

    /// The code that a call in a body at the root generates, as text ([`Macros::code_of_call`]).
    fn generated(macros: &Macros, name: &str, args: &str) -> Option<String> {
        let (path, args) = ([name.to_string()], args.parse().unwrap());
        let call = BodyCall {
            path: &path,
            args: &args,
            module: "",
            local: &[],
        };
        let definition = macros.definition_of(&call)?;
        let code = macros.code_of_call(&definition, &call).ok()?;
        let mut texts = Vec::new();
        for piece in &code.pieces {
            for token in piece.code.clone() {
                let TokenTree::Group(code) = token else {
                    panic!("{token}");
                };
                texts.push(without_calls(code.stream(), piece).to_string());
            }
            for called in piece.calls.values() {
                if let Called::Rules { definition, .. } = called {
                    texts.push(definition.plain.to_string());
                }
            }
        }
        Some(texts.join(" "))
    }

    /// The code of a piece, in which `{}` replaces each call that has a piece of its own.
    fn without_calls(tokens: TokenStream, piece: &Piece) -> TokenStream {
        let tokens: Vec<TokenTree> = tokens.into_iter().collect();
        let mut out = TokenStream::new();
        let mut at = 0;
        while let Some(token) = tokens.get(at) {
            let (_, end) = path_at(&tokens, at);
            let bang = tokens.get(end).filter(|_| end > at);
            let called = bang.and_then(|bang| piece.called(bang.span().byte_range().start));
            if let Some(Called::Piece { .. }) = called {
                out.extend(quote!({}));
                at = end + 2;
                continue;
            }
            out.extend([match token {
                TokenTree::Group(group) => {
                    let inside = without_calls(group.stream(), piece);
                    TokenTree::Group(Group::new(group.delimiter(), inside))
                }
                token => token.clone(),
            }]);
            at += 1;
        }
        out
    }

    /// The options that [`Macros::cfgs_in_call`] finds.
    fn atoms_in(macros: &Macros, call: &str) -> BTreeSet<Atom> {
        let call: syn::Macro = syn::parse_str(call).unwrap();
        let mut atoms = BTreeSet::new();
        for pred in macros.cfgs_in_call(&call, &[]).preds {
            pred.atoms(&mut atoms);
        }
        atoms
    }

    #[test]
    fn the_calls_in_the_expansion_of_a_body_call_are_expanded_with_their_arguments() {
        let program = parse_program(
            "macro_rules! inner { ($m:meta) => { #[cfg($m)] { gated(); } always(); }; }\n\
             macro_rules! outer { ($m:meta) => { inner!($m); }; }\n\
             macro_rules! each { () => {}; ($m:meta; $($r:tt)*) => { inner!($m); each!($($r)*); }; }\n\
             macro_rules! by { ($cb:ident, $m:meta) => { $cb!($m); }; }\n\
             macro_rules! strict { (one) => { #[cfg(a)] { gated(); } }; }\n\
             macro_rules! wrong { () => { strict!(two()); }; }\n",
        )
        .unwrap();
        let cfg = known(&["a"], &["a", "b"]);
        let macros = Configured::of(&program, Some(&cfg)).macros;
        for (name, args, is_there) in [
            ("outer", "a", true),
            ("outer", "b", false),
            ("each", "b; b;", false),
            ("each", "b; a;", true),
            ("by", "inner, b", false),
            // No rule matches the nested call: its rules and its arguments are read.
            ("wrong", "", true),
        ] {
            let text = generated(&macros, name, args).unwrap();
            assert_eq!(text.contains("gated"), is_there, "{name}: {text}");
            assert!(name == "wrong" || text.contains("always"), "{name}: {text}");
            assert_eq!(text.contains("two"), name == "wrong", "{name}: {text}");
        }
        let macros = Configured::of(&program, None).macros;
        let atoms = |all: &[&str]| -> BTreeSet<Atom> {
            all.iter().map(|name| Atom::new(name, None)).collect()
        };
        assert_eq!(atoms_in(&macros, "each!(b; a;)"), atoms(&["a", "b"]));
        assert_eq!(atoms_in(&macros, "by!(inner, b)"), atoms(&["b"]));
        // The arguments of a macro of another crate.
        assert_eq!(atoms_in(&macros, "other!(1, outer!(b))"), atoms(&["b"]));
    }

    /// The number of pieces of a call in a body at the root.
    fn pieces(macros: &Macros, name: &str, args: &str) -> usize {
        let (path, args) = ([name.to_string()], args.parse().unwrap());
        let call = BodyCall {
            path: &path,
            args: &args,
            module: "",
            local: &[],
        };
        let definition = macros.definition_of(&call).unwrap();
        let code = macros.code_of_call(&definition, &call);
        code.unwrap_or_else(|why| panic!("{name}: {why}"))
            .pieces
            .len()
    }

    #[test]
    fn equal_calls_share_a_piece_at_every_depth() {
        let chain = (0..11).map(|at| {
            let next = at + 1;
            format!("macro_rules! d{at} {{ ($x:tt) => {{ d{next}!(k) + d{next}!(k) }}; }}\n")
        });
        let chain: String = chain.collect();
        let program = parse_program(&format!(
            "{chain}macro_rules! d11 {{ ($x:tt) => {{ 1 }}; }}\n\
             macro_rules! rest {{ () => {{ 0 }}; ($h:tt $($t:tt)*) => {{ rest!($($t)*) + rest!($($t)*) }}; }}\n\
             macro_rules! own {{ (@ $x:tt) => {{ 1 }}; ($h:tt $($t:tt)*) => {{ own!(@ $h) + own!($($t)*) }}; () => {{ 0 }}; }}\n\
             macro_rules! mark {{ (@) => {{ 0 }}; (@ $h:tt $($t:tt)*) => {{ mark!(@ $($t)*) + mark!(@ $($t)*) }}; }}\n",
        ))
        .unwrap();
        let macros = Configured::of(&program, None).macros;
        // The arguments `k` of the two calls in each macro are written in two places.
        assert_eq!(pieces(&macros, "d0", "k"), 1 + 2 * 11);
        // No argument is from the rules of the macro, so each of its calls has the level 0.
        assert_eq!(pieces(&macros, "rest", "a a a a a a a a a a a"), 12);
        assert_eq!(pieces(&macros, "own", "a b c"), 7);
        // Each `@` is from the rules, so the level grows with the depth, and only with it.
        assert_eq!(
            pieces(&macros, "mark", "@ a a a a a a a a a a a"),
            1 + 2 * 11
        );
    }

    /// The origins of the tokens `name` in the pieces of a call in a body at the root, each once.
    fn origins(macros: &Macros, call: &str, name: &str) -> BTreeSet<Origin> {
        let call: syn::Macro = syn::parse_str(call).unwrap();
        let path = names_of(&call.path);
        let call = BodyCall {
            path: &path,
            args: &call.tokens,
            module: "",
            local: &[],
        };
        let definition = macros.definition_of(&call).unwrap();
        let code = macros.code_of_call(&definition, &call).unwrap();
        let mut all = BTreeSet::new();
        for piece in &code.pieces {
            let mut spans = Vec::new();
            token_spans(&piece.code, &mut spans);
            let named = spans
                .iter()
                .filter(|span| span.source_text().as_deref() == Some(name));
            let tokens = named.filter_map(|span| piece.tokens.get(&span.byte_range().start));
            all.extend(tokens.map(|token| token.written.origin.clone()));
        }
        all
    }

    #[test]
    fn an_expansion_has_another_origin_than_that_of_its_arguments() {
        let program = parse_program(
            "macro_rules! m { (@ $s:ident) => { $s + bad() }; ($n:expr) => {{ let bad = $n; m!(@ bad) }}; }\n\
             macro_rules! plain { ($s:ident $t:ident) => { $s + bad() }; ($n:ident) => {{ let bad = 1; plain!($n $n) }}; }\n",
        )
        .unwrap();
        let macros = Configured::of(&program, None).macros;
        assert_eq!(origins(&macros, "m!(1)", "bad").len(), 2);
        // The arguments of the second call have no token of the rules.
        assert_eq!(origins(&macros, "plain!(x)", "bad").len(), 1);
    }

    #[test]
    fn the_expansion_of_a_body_call_is_limited() {
        // Each macro of the chain calls the next one twice, with the same arguments.
        let chain = (0..60).map(|at| {
            let next = at + 1;
            format!("macro_rules! m{at} {{ () => {{ m{next}!(); m{next}!(); }}; }}\n")
        });
        let chain: String = chain.collect();
        let program = parse_program(&format!(
            "{chain}\
             macro_rules! m60 {{ () => {{ #[cfg(a)] {{ gated(); }} always(); }}; }}\n\
             macro_rules! deep {{ ($($t:tt)*) => {{ #[cfg(a)] {{ gated(); }} deep!($($t)* a); }}; }}\n\
             macro_rules! wide {{ ($($t:tt)*) => {{ #[cfg(a)] {{ gated(); }} wide!($($t)* a); wide!($($t)* b); }}; }}\n",
        ))
        .unwrap();
        let cfg = known(&[], &["a"]);
        let macros = Configured::of(&program, Some(&cfg)).macros;
        // Equal calls are expanded once, so the chain is within the limit.
        let text = generated(&macros, "m0", "").unwrap();
        assert!(text.contains("always") && !text.contains("gated"), "{text}");
        // The rules are read instead.
        assert!(generated(&macros, "deep", "").is_none());
        assert!(generated(&macros, "wide", "").is_none());
    }

    #[test]
    fn a_call_in_member_position_is_replaced_by_its_expansion_and_moves_no_line() {
        let program = parse_program(
            "macro_rules! one { ($n:ident) => { fn $n() {} }; }\n\
             macro_rules! two { ($a:ident $b:ident) => { one!($a); one!($b); }; }\n\
             macro_rules! foreign { () => { safe fn abs(n: i32) -> i32; }; }\n\
             macro_rules! block { () => { impl T { one!(e); } }; }\n\
             trait S {\n\
             two!(\n\
             a\n\
             b\n\
             );\n\
             fn c();\n\
             }\n\
             unsafe extern \"C\" { foreign!(); }\n\
             block!();\n\
             impl T { two!(f g); other::three!(h); }\n",
        )
        .unwrap();
        let result = Configured::of(&program, None).expanded;
        let passed = raw_rust(&result);
        let texts: Vec<(&str, Option<&str>)> = passed[passed.len() - 3..].to_vec();
        assert_eq!(
            texts,
            [
                ("trait S {\nfn a () { } fn b () { }\n\n\n\nfn c();\n}", None,),
                (
                    "unsafe extern \"C\" { safe fn abs (n : i32) -> i32 ; }",
                    None,
                ),
                ("impl T { fn e () { } }", Some("block")),
            ]
        );
        let members = result.items.iter().find_map(|item| match item {
            Item::ImplBlock(block) => Some(&block.raw_items),
            _ => None,
        });
        let members: Vec<(&str, Option<&str>, usize)> = members
            .unwrap()
            .iter()
            .map(|one| {
                (
                    one.text.as_str(),
                    one.expanded_from.as_deref(),
                    one.span.line,
                )
            })
            .collect();
        assert_eq!(
            members,
            [
                ("fn f () { } fn g () { }", Some("two"), 14),
                ("other::three!(h);", None, 14),
            ]
        );
    }

    #[test]
    fn the_ranges_in_the_trait_of_an_effect_stay_valid_after_a_call() {
        let program = parse_program(
            "macro_rules! m { () => { fn first(&self) -> u32 { 1 } }; }\n\
             #[effect]\n\
             trait T {\n\
             fn before(&self) -> u32 { 2 }\n\
             m!();\n\
             fn behind(&self) -> u32 { 3 }\n\
             }\n",
        )
        .unwrap();
        let result = Configured::of(&program, None).expanded;
        let decl = result.items.iter().find_map(|item| match item {
            Item::EffectTrait(decl) => Some(decl),
            _ => None,
        });
        let decl = decl.unwrap();
        assert!(decl.raw_trait.contains("fn first"), "{}", decl.raw_trait);
        let bodies: Vec<&str> = decl
            .methods
            .iter()
            .map(|method| {
                assert_eq!(&decl.raw_trait[method.params_end..=method.params_end], ")");
                &decl.raw_trait[method.body_range.clone().unwrap()]
            })
            .collect();
        assert_eq!(bodies, ["{ 2 }", "{ 3 }"]);
    }

    #[test]
    fn a_call_is_resolved_in_its_textual_scope() {
        let program = parse_program(
            "macro_rules! m { () => { struct First; }; }\n\
             m!();\n\
             macro_rules! m { () => { struct Second; }; }\n\
             m!();\n",
        )
        .unwrap();
        let result = Configured::of(&program, None).expanded;
        let texts: Vec<&str> = raw_rust(&result)
            .into_iter()
            .filter(|(_, by)| by.is_some())
            .map(|(text, _)| text)
            .collect();
        assert_eq!(texts, ["struct First ;", "struct Second ;"]);
    }

    #[test]
    fn an_expansion_belongs_to_the_outermost_call_and_an_expanded_mod_is_a_module() {
        let program = parse_program(
            "macro_rules! inner { ($n:ident) => { pub(crate) mod $n { pub struct T; } struct After; }; }\n\
             macro_rules! outer { () => { inner!(m); }; }\n\
             outer!();\n",
        )
        .unwrap();
        let result = Configured::of(&program, None).expanded;
        let found = result.items.iter().find_map(|item| match item {
            Item::ModInline {
                name,
                visibility,
                program,
                span,
                ..
            } => Some((name.as_str(), visibility, program, span.line)),
            _ => None,
        });
        let (name, visibility, within, line) = found.unwrap();
        assert_eq!((name, line), ("m", 3));
        assert_eq!(*visibility, Visibility::Restricted("(crate)".to_string()));
        assert_eq!(raw_rust(within), [("pub struct T ;", Some("outer"))]);
        assert_eq!(
            raw_rust(&result).last(),
            Some(&("struct After ;", Some("outer")))
        );
    }

    #[test]
    fn an_expansion_is_on_one_line_and_keeps_its_values() {
        let program = parse_program(
            "macro_rules! text { () => {\n\
             /** one\n\
             two */\n\
             const S: (&str, &[u8]) = (\"a\n\
             b\", br\"c\n\
             d\");\n\
             }; }\n\
             text!();\n",
        )
        .unwrap();
        let result = Configured::of(&program, None).expanded;
        let passed = raw_rust(&result);
        let (text, _) = passed.last().copied().unwrap();
        assert!(!text.contains('\n'), "{text}");
        let file = syn::parse_file(text).unwrap();
        let [syn::Item::Const(item)] = file.items.as_slice() else {
            panic!("{text}");
        };
        let syn::Expr::Tuple(tuple) = &*item.expr else {
            panic!("{text}");
        };
        let values: Vec<String> = tuple
            .elems
            .iter()
            .filter_map(|elem| match elem {
                syn::Expr::Lit(lit) => match &lit.lit {
                    syn::Lit::Str(text) => Some(text.value()),
                    syn::Lit::ByteStr(bytes) => String::from_utf8(bytes.value()).ok(),
                    _ => None,
                },
                _ => None,
            })
            .collect();
        assert_eq!(values, ["a\nb", "c\nd"]);
        let doc = match &item.attrs[0].meta {
            syn::Meta::NameValue(doc) => match &doc.value {
                syn::Expr::Lit(lit) => match &lit.lit {
                    syn::Lit::Str(text) => text.value(),
                    _ => panic!("{text}"),
                },
                _ => panic!("{text}"),
            },
            _ => panic!("{text}"),
        };
        assert_eq!(doc, " one\ntwo ");
    }

    fn expand_str(rules: &str, input: &str) -> Option<String> {
        let tokens = expand(rules.parse().unwrap(), input.parse().unwrap());
        tokens.ok().map(|tokens| tokens.to_string())
    }

    fn assert_expands(rules: &str, input: &str, want: &str) {
        let close = |text: String| text.replace(' ', "");
        assert_eq!(
            expand_str(rules, input).map(close),
            Some(close(want.to_string())),
            "{rules}"
        );
    }

    #[test]
    fn a_rule_is_transcribed_with_its_bindings() {
        assert_expands(
            "($n:ident) => { struct $n(String); }",
            "Key",
            "struct Key(String);",
        );
        assert_expands(
            "($(#[$m:meta])* $v:vis $n:ident) => { $(#[$m])* $v struct $n { at: u64 } };",
            "#[doc = \"a\"] #[derive(Clone)] pub(crate) Key",
            "#[doc = \"a\"] #[derive(Clone)] pub(crate) struct Key { at: u64 }",
        );
        assert_expands("($n:ident) => { struct $n; }", "Key", "struct Key;");
        assert_expands(
            "($n:ident { $($f:ident: $t:ty),* $(,)? }) => { struct $n { $($f: Vec<$t>),* } }",
            "Row { a: u64, b: Option<(u8, u8)>, }",
            "struct Row { a: Vec<u64>, b: Vec<Option<(u8, u8)>> }",
        );
        assert_expands(
            "($($n:ident => [$($t:ty)|+]);* ) => { $(enum $n { $(A($t)),+ })* }",
            "A => [u8 | u16]; B => [String]",
            "enum A { A(u8), A(u16) } enum B { A(String) }",
        );
        assert_expands(
            "($($a:expr),+) => { [$($a),+] }",
            "1 + 2, f(3)",
            "[1 + 2, f(3)]",
        );
        assert_expands(
            "($t:ty) => { impl $crate::T for $t {} }",
            "a::B<C>",
            "impl crate::T for a::B<C> {}",
        );
    }

    /// Which of two rules matches: the one with this matcher, or else the one with `$($x:tt)*`.
    /// An error is a call of which that is not certain.
    fn is_matched(matcher: &str, input: TokenStream) -> Result<bool, NotExpanded> {
        let rules = format!("({matcher}) => {{ yes }}; ($($rest:tt)*) => {{ no }}");
        let tokens = expand(rules.parse().unwrap(), input)?;
        Ok(tokens.to_string() == "yes")
    }

    /// The arguments that a macro with this matcher, called with `given`, passes on as `passed`.
    fn passed(matcher: &str, given: &str, passed: &str) -> TokenStream {
        let rules = format!("({matcher}) => {{ {passed} }}");
        expand(rules.parse().unwrap(), given.parse().unwrap())
            .unwrap_or_else(|why| panic!("{matcher}: {given}: {why}"))
    }

    // The results in the following tests are those of rustc 1.95, edition 2024.

    #[test]
    fn a_rule_matches_the_tokens_that_it_matches_in_rustc() {
        for operator in OPERATORS {
            let one = operator.parse().unwrap();
            assert_eq!(is_matched("$x:tt", one), Ok(true), "{operator}");
            let one = operator.parse().unwrap();
            assert_eq!(is_matched(operator, one), Ok(true), "{operator}");
            let apart: String = operator.chars().flat_map(|ch| [ch, ' ']).collect();
            let two = apart.parse().unwrap();
            assert_eq!(is_matched("$x:tt", two), Ok(false), "{apart}");
            let two = apart.parse().unwrap();
            assert_eq!(is_matched(operator, two), Ok(false), "{apart}");
            let one = operator.parse().unwrap();
            assert_eq!(is_matched(&apart, one), Ok(false), "{operator}");
        }
        for (matcher, input, expected) in [
            ("$x:tt", "=-", false),
            ("$x:tt", "===", false),
            ("$x:tt $y:tt", "===", true),
            ("$x:tt", "&&=", false),
            ("$x:tt", "?=", false),
            ("$x:tt", "'a", true),
            ("'a", "'a", true),
            ("'a", "'b", false),
            ("<$t:ty>", "<Vec<u8>>", true),
            ("$t:ty > ;", "Vec<u8>> ;", true),
            ("$(a)* a b", "a a b", true),
            ("$(a)* a b", "a b", true),
            ("$(a)? b", "b", true),
            ("$(a)? b", "a a b", false),
            ("$(a),+", "", false),
            ("$(a),+", "a, a", true),
            ("$(a),*", "a,", false),
            ("$(a),+ , b", "a, b", true),
            ("$($x:tt)=>*", "a => b", true),
            ("$($x:tt)&&*", "a && b", true),
            ("$($x:ident)+*", "a b *", true),
            ("$($x:ident)* *", "a b *", true),
            ("$($x:expr),* $(,)?", "1, 2,", true),
            ("$($x:ident),* ; $($y:expr),*", "a, b ; 1, 2", true),
            ("$($x:ident $(= $y:expr)?),*", "a, b = 1", true),
            ("{ $($x:tt)* }", "{ a }", true),
            ("{ $($x:tt)* }", "( a )", false),
            ("$v:vis", "", false),
            ("($v:vis)", "()", false),
            ("$v:vis ,", ",", true),
            ("$v:vis $n:ident", "x", true),
            ("$v:vis struct", "struct", true),
            ("$(#[$m:meta])* $v:vis $n:ident", "#[a] pub x", true),
            ("$(#[$m:meta])* $v:vis $n:ident", "x", true),
            ("$x:expr", "let a = 1", false),
            ("$x:expr", "_", true),
            ("$x:expr", "const { 1 }", true),
            ("$x:expr", "fn", false),
            ("$x:expr", "==", false),
            ("$x:expr", "#[a] 1", true),
            ("$x:expr", "..=5", true),
            ("$x:expr", "1..", true),
            ("$x:expr", "a b", false),
            ("$x:expr", "a = b", true),
            ("$x:expr", "|a| a", true),
            ("$x:expr ; $y:expr", "S { a: 1 } ; 2", true),
            ("$x:ident", "_", false),
            ("$x:ident", "fn", true),
            ("$x:ident", "r#fn", true),
            ("fn", "r#fn", false),
            ("$x:ident", "a b", false),
            ("$x:lifetime", "'a", true),
            ("$x:lifetime", "'a'", false),
            ("$x:literal", "-1", true),
            ("$x:literal", "true", true),
            ("$x:literal", "x", false),
            ("$x:ty", "dyn A + B", true),
            ("$x:ty", "_", true),
            ("$x:ty", "!", true),
            ("$x:ty", "for<'a> fn(&'a u8)", true),
            ("$x:ty", "*const u8", true),
            ("$x:ty", "1", false),
            ("$x:ty", "struct", false),
            ("$x:path", "::a", true),
            ("$x:path", "Vec<u8>", true),
            ("$x:path", "Fn(A) -> B", true),
            ("$x:path", "<A as B>::C", false),
            ("$x:path", "1", false),
            ("$x:pat", "| A", true),
            ("$x:pat_param", "| A", false),
            ("$x:pat_param | B", "A | B", true),
            ("$x:pat", "1..=5", true),
            ("$x:pat", "..=5", false),
            ("$x:pat", "&&a", true),
            ("$x:pat", "'a'", true),
            ("$x:pat", "'a", false),
            ("$x:pat", "#[a] x", false),
            ("$x:block", "{ 1 }", true),
            ("$x:block", "unsafe { 1 }", false),
            ("$x:block", "(1)", false),
            ("$x:stmt", "let a = 1", true),
            ("$x:stmt", "let a = 1;", false),
            ("$x:stmt ;", "let a = 1;", true),
            ("$x:stmt", "let a: u8", true),
            ("$x:stmt", "let Some(a) = b else { return }", true),
            ("$x:stmt", "f(x)", true),
            ("$x:stmt", "f(x);", false),
            ("$x:stmt", "a + b", true),
            ("$x:stmt", "return", true),
            ("$x:stmt", ";", true),
            ("$x:stmt", "struct S;", true),
            ("$x:stmt", "use a::b;", true),
            ("$x:stmt", "m!{ x }", true),
            ("$($x:stmt;)*", "let a = 1; f(a); m!(x); a = 2;", true),
            ("$x:item", "m!(x);", true),
            ("$x:item", "macro_rules! a { () => {} }", true),
            ("$($x:item)*", "fn a() {} pub const B: u8 = 1;", true),
            ("[$($x:item)*]", "[]", true),
            ("$x:meta", "a::b(c)", true),
            ("$x:meta", "a = 1", true),
            ("$x:meta", "a[b]", true),
            ("$x:meta", "unsafe(no_mangle)", true),
            ("$x:meta", "1", false),
        ] {
            let found = is_matched(matcher, input.parse().unwrap());
            assert_eq!(found, Ok(expected), "{matcher}: {input}");
        }
    }

    #[test]
    fn a_later_rule_is_not_tried_if_an_earlier_one_may_match() {
        for (matcher, input) in [
            // rustc rejects these calls.
            ("$($x:ident)* end", "a end"),
            ("$x:expr", "1 +"),
            ("$x:item", "x"),
            ("$x:pat", "fn"),
            ("$x:stmt", "="),
        ] {
            let found = is_matched(matcher, input.parse().unwrap());
            assert_eq!(found, Err(NotExpanded::Uncertain), "{matcher}: {input}");
        }
        // This specifier is not supported, but the rules before it are.
        for (matcher, input, expected) in [
            ("$x:expr_2021", "1", Err(NotExpanded::Syntax)),
            ("a $x:expr_2021", "1", Ok(false)),
        ] {
            let found = is_matched(matcher, input.parse().unwrap());
            assert_eq!(found, expected, "{matcher}: {input}");
        }
        let program = parse_program(
            "macro_rules! m { ($x:expr) => { struct A; }; ($($x:tt)*) => { struct B; }; }\n\
             m!(1 +);\n",
        )
        .unwrap();
        let unexpanded = Configured::of(&program, None).unexpanded;
        assert_eq!(reasons(&unexpanded), [("m", NotExpanded::Uncertain, 2)]);
    }

    #[test]
    fn a_fragment_that_is_passed_on_matches_as_in_rustc() {
        const ALL: &str = "tt ident lifetime expr literal ty path pat pat_param block stmt item \
                           meta vis";
        // The kinds that match the fragment, and those that rustc rejects. A `vis` matches nothing
        // before any other fragment, so what is behind it does not match.
        for (kind, given, matching, rejected) in [
            (
                "expr",
                "x",
                "tt expr pat pat_param stmt",
                "path block item meta",
            ),
            (
                "expr",
                "-1",
                "tt expr literal pat pat_param stmt",
                "path block item meta",
            ),
            (
                "expr",
                "a + b",
                "tt expr pat pat_param stmt",
                "path block item meta",
            ),
            (
                "expr",
                "f!(1)",
                "tt expr pat pat_param stmt",
                "path block item meta",
            ),
            (
                "literal",
                "1",
                "tt expr literal pat pat_param stmt",
                "path block item meta",
            ),
            ("ty", "T", "tt ty path meta", "pat pat_param stmt item"),
            (
                "ty",
                "Vec<u8>",
                "tt ty path",
                "pat pat_param stmt item meta",
            ),
            ("ty", "&u8", "tt ty", "path pat pat_param stmt item meta"),
            (
                "path",
                "a::b",
                "tt expr ty path pat pat_param stmt meta",
                "item",
            ),
            ("pat", "x", "tt pat pat_param", "path stmt item meta"),
            ("pat", "A | B", "tt pat pat_param", "path stmt item meta"),
            ("block", "{ 1 }", "tt expr block stmt", "item"),
            ("stmt", "let a = 1", "tt stmt", "path block item meta"),
            ("stmt", "a", "tt stmt", "path block item meta"),
            ("item", "struct S;", "tt stmt item", ""),
            ("meta", "a(b)", "tt meta", "path pat pat_param stmt item"),
            (
                "ident",
                "x",
                "tt ident expr ty path pat pat_param stmt meta",
                "item",
            ),
            (
                "tt",
                "x",
                "tt ident expr ty path pat pat_param stmt meta",
                "item",
            ),
            ("tt", "==", "tt", "stmt item"),
            ("lifetime", "'a", "tt lifetime", "expr ty block stmt item"),
        ] {
            let is_in = |all: &str, kind: &str| all.split(' ').any(|one| one == kind);
            for target in ALL.split_whitespace() {
                let input = passed(&format!("$x:{kind}"), given, "$x");
                let found = is_matched(&format!("$x:{target}"), input);
                let shown = format!("`{given}`, a `{kind}`, for a `{target}`: {found:?}");
                if is_in(rejected, target) {
                    assert_ne!(found, Ok(true), "{shown}");
                } else {
                    assert_eq!(found, Ok(is_in(matching, target)), "{shown}");
                }
            }
            // The tokens of a rule match only what is not opaque.
            let is_transparent = is_in("ident tt lifetime", kind);
            let input = passed(&format!("$x:{kind}"), given, "$x");
            assert_eq!(is_matched(given, input), Ok(is_transparent), "{given}");
        }
        for given in ["pub", "pub(crate)", ""] {
            for (target, expected) in [
                ("$x:tt", true),
                ("$x:vis", true),
                ("$x:ident", false),
                ("$x:expr", false),
                ("$x:ty", false),
                ("", false),
                ("pub", false),
            ] {
                let input = passed("$x:vis ,", &format!("{given},"), "$x");
                assert_eq!(is_matched(target, input), Ok(expected), "{given}: {target}");
            }
        }
    }

    #[test]
    fn a_fragment_that_is_passed_on_with_other_tokens_matches_as_in_rustc() {
        for (matcher, given, code, target, expected) in [
            ("$e:expr", "a", "$e + 1", "$x:expr", true),
            ("$e:expr", "a", "$e.b", "$x:expr", true),
            ("$e:expr", "1", "- $e", "$x:literal", true),
            ("$e:expr", "a", "$e;", "$x:stmt ;", true),
            ("$e:expr", "a", "($e)", "(a)", false),
            ("$e:expr", "a", "($e)", "($x:tt)", true),
            ("$v:vis $n:ident", "x", "$v $n", "$x:ident", false),
            ("$v:vis $n:ident", "x", "$v $n", "$x:vis $y:ident", true),
            ("$v:vis $n:ident", "x", "$v struct $n;", "$x:item", true),
            (
                "$v:vis $n:ident",
                "x",
                "$v struct $n;",
                "struct $x:ident;",
                false,
            ),
            (
                "$v:vis $n:ident",
                "pub x",
                "$v struct $n;",
                "$x:vis struct $y:ident;",
                true,
            ),
            ("$t:ty", "A", "Vec<$t>", "$x:ty", true),
            ("$t:ty", "A", "$t<B>", "$x:ty", false),
            ("$t:ty", "A", "$t::new()", "$x:expr", false),
            ("$t:ty", "A", "<$t>::new()", "$x:expr", true),
            ("$t:path", "A", "$t::new()", "$x:expr", false),
            ("$t:path", "A", "$t { a: 1 }", "$x:expr", false),
            ("$t:path", "A", "$t(1)", "$x:expr", true),
            ("$t:path", "m", "$t!(1)", "$x:expr", false),
            ("$t:path", "m", "$t!(1);", "$x:item", true),
            ("$t:path", "m", "$t = 1", "$x:meta", true),
            ("$t:path", "A", "$t::B", "$x:path", false),
            ("$t:path", "A", "$t(b)", "$x:pat", true),
            ("$t:path", "A", "$t + B", "$x:ty", true),
            ("$p:pat", "a", "$p | b", "$x:pat", true),
            ("$p:pat", "a", "Some($p)", "$x:pat", true),
            ("$m:meta", "a", "#[$m] struct S;", "$x:item", true),
            ("$m:meta", "a", "#[$m] x", "#[a] $x:ident", false),
            ("$b:block", "{ 1 }", "$b + 1", "$x:expr", true),
            ("$b:block", "{ 1 }", "fn f() $b", "$x:item", true),
            ("$b:block", "{ 1 }", "$b", "{ $($x:tt)* }", false),
            ("$s:stmt", "a", "$s;", "$x:stmt ;", true),
            ("$s:stmt", "a", "$s + 1", "$x:stmt", false),
            ("$i:item", "struct S;", "$i struct T;", "$($x:item)*", true),
            ("$l:literal", "1", "a = $l", "$x:meta", true),
            ("$l:literal", "1", "$l..=2", "$x:pat", true),
            ("$e:expr", "1", "$e..=2", "$x:pat", true),
            ("$l:lifetime", "'a", "&$l u8", "$x:ty", true),
            ("$l:lifetime", "'a", "$l: loop {}", "$x:expr", true),
            ("$a:tt", "<", "$a-1", "<- 1", false),
            ("$a:tt", "<", "$a - 1", "< - 1", true),
            ("$a:tt", "=", "$a=", "==", false),
            ("$a:tt", "=", "=$a", "==", false),
            ("$a:tt $b:tt", ">=>", "$a", ">=", true),
            ("$x:ident", "a", "$x:expr", "a : expr", true),
            ("$x:ident", "a", "$y:expr", "$x:tt y : expr", true),
            ("$($e:expr),*", "a, b", "$($e),*", "$($x:expr),*", true),
            ("$($e:expr),*", "a, b", "$($e);*", "$a:tt ; $b:tt", true),
            ("$($e:tt)*", "a + b", "$($e)*", "$x:expr", true),
        ] {
            // `$x` in the rule that receives them is written as a token.
            let found = is_matched(target, passed(matcher, given, code));
            assert_eq!(found, Ok(expected), "`{code}` for `{target}`");
        }
    }

    #[test]
    fn the_text_of_an_expansion_means_what_the_expansion_does() {
        for (matcher, code, given, text) in [
            ("$a:expr", "$a.f()", "*r", "(*r).f()"),
            ("$a:expr", "$a.f()", "r", "r.f()"),
            ("$a:expr", "$a.f()", "g(r)[0]", "g(r)[0].f()"),
            ("$a:expr", "$a.f()", "{ r }", "({ r }).f()"),
            ("$a:expr, $b:expr", "$a * $b", "1 + 2, 3", "(1 + 2) * 3"),
            (
                "$a:expr",
                "if $a {}",
                "S { a: 1 } == b",
                "if (S { a: 1 } == b) {}",
            ),
            ("$a:expr", "f($a, 1)", "1 + 2", "f(1 + 2, 1)"),
            ("$a:literal", "$a.abs()", "-1", "(-1).abs()"),
            ("$a:literal", "S<$a>", "-1", "S< -1>"),
            ("$a:expr", "S<$a>", "{ N }", "S<{ N }>"),
            ("$t:ty", "&$t", "dyn A + B", "&(dyn A + B)"),
            ("$t:ty", "&'a mut $t", "dyn A + B", "&'a mut (dyn A + B)"),
            ("$t:ty", "Box<$t>", "dyn A + B", "Box<dyn A + B>"),
            (
                "$t:ty",
                "impl T for $t {}",
                "&'a u8",
                "impl T for &'a u8 {}",
            ),
            ("$p:pat", "&$p", "1 | 2", "&(1 | 2)"),
            ("$p:pat", "let $p = a", "(b, _)", "let (b, _) = a"),
            ("$($s:stmt)*", "$($s)*", "let a = 1 f(a)", "let a = 1; f(a)"),
            ("$s:stmt", "$s; 1", "let a = 1", "let a = 1; 1"),
            ("$s:stmt", "{ $s }", "a", "{ a }"),
            // Tokens that are not joined in rustc.
            ("$a:tt", "$a-1", "<", "< -1"),
            ("$a:expr, $b:expr", "$a /$b", "1, *p", "1 / (*p)"),
            // Passed on once more, and with parentheses of its own.
            ("$a:expr", "$a.f()", "(*r)", "(*r).f()"),
        ] {
            let rules = format!("({matcher}) => {{ {code} }}");
            let found = expand(rules.parse().unwrap(), given.parse().unwrap()).unwrap();
            let tokens = |text: &str| {
                let tokens: TokenStream = text.parse().unwrap();
                let mut all = Vec::new();
                leaves(tokens, &mut all);
                all
            };
            for found in [found.to_string(), plain(found.clone()).to_string()] {
                assert_eq!(tokens(&found), tokens(text), "{code} of {given}: {found}");
            }
        }
    }

    /// The tokens of rustc, with the delimiters.
    fn leaves(tokens: TokenStream, all: &mut Vec<String>) {
        let tokens: Vec<TokenTree> = tokens.into_iter().collect();
        let mut at = 0;
        while let Some(token) = tokens.get(at) {
            let len = token_len(&tokens[at..]);
            match token {
                TokenTree::Group(group) => {
                    all.push(format!("{:?}", group.delimiter()));
                    leaves(group.stream(), all);
                    all.push("end".to_string());
                }
                _ => all.push(token_text(&tokens[at..at + len])),
            }
            at += len;
        }
    }

    #[test]
    fn every_kind_of_fragment_is_expanded_in_a_module() {
        for (matcher, code, given, text) in [
            (
                "$t:ty",
                "impl T for $t {}",
                "Vec<u8>",
                "impl T for Vec<u8> {}",
            ),
            (
                "$t:ty",
                "impl $t { fn f() {} }",
                "S",
                "impl S { fn f() {} }",
            ),
            (
                "$t:ty",
                "struct S { a: $t }",
                "&'static u8",
                "struct S { a: &'static u8 }",
            ),
            (
                "$t:ty",
                "struct S($t);",
                "dyn A + B",
                "struct S(dyn A + B);",
            ),
            (
                "$t:ty",
                "fn f() { <$t>::new(); }",
                "S",
                "fn f() { <S>::new(); }",
            ),
            ("$t:path", "impl $t for S {}", "a::T", "impl a::T for S {}"),
            ("$t:path", "fn f<A: $t>() {}", "a::T", "fn f<A: a::T>() {}"),
            ("$t:path", "use $t;", "a::T", "use a::T;"),
            ("$t:path", "$t!(1);", "other", "other!(1);"),
            (
                "$v:vis $n:ident",
                "$v struct $n { $v a: u8 }",
                "pub(crate) S",
                "pub(crate) struct S { pub(crate) a: u8 }",
            ),
            (
                "$v:vis $n:ident",
                "$v struct $n($v u8);",
                "S",
                "struct S(u8);",
            ),
            (
                "$v:vis $n:ident",
                "impl T { $v fn $n() {} }",
                "f",
                "impl T { fn f() {} }",
            ),
            (
                "$e:expr",
                "const N: u8 = $e * 2;",
                "1 + 1",
                "const N: u8 = (1 + 1) * 2;",
            ),
            ("$e:expr", "enum E { A = $e }", "1", "enum E { A = 1 }"),
            (
                "$e:expr",
                "struct S { a: [u8; $e] }",
                "N",
                "struct S { a: [u8; N] }",
            ),
            (
                "$l:literal",
                "#[doc = $l] struct S;",
                "\"a\"",
                "#[doc = \"a\"] struct S;",
            ),
            ("$l:literal", "type A = S<$l>;", "-1", "type A = S<-1>;"),
            (
                "$m:meta",
                "#[$m] struct S;",
                "derive(Clone)",
                "#[derive(Clone)] struct S;",
            ),
            ("$b:block", "fn f() $b", "{ g() }", "fn f() { g() }"),
            (
                "$i:item",
                "mod m { $i }",
                "struct S;",
                "mod m { struct S; }",
            ),
            (
                "$($i:item)*",
                "$($i)*",
                "struct S; fn f() {}",
                "struct S; fn f() {}",
            ),
            ("$i:item", "#[a] $i", "struct S;", "#[a] struct S;"),
            (
                "$p:pat",
                "fn f($p: (u8, u8)) {}",
                "(a, b)",
                "fn f((a, b): (u8, u8)) {}",
            ),
            (
                "$p:pat",
                "fn f() { match a { &$p => {} } }",
                "1 | 2",
                "fn f() { match a { &(1 | 2) => {} } }",
            ),
            (
                "$s:stmt",
                "fn f() { $s; }",
                "let a = 1",
                "fn f() { let a = 1; }",
            ),
            (
                "$a:lifetime",
                "struct S<$a> { a: &$a u8 }",
                "'a",
                "struct S<'a> { a: &'a u8 }",
            ),
            ("$a:tt", "fn f() { a $a b; }", "==", "fn f() { a == b; }"),
        ] {
            // Once directly, and once passed on by another macro.
            let by_another = "macro_rules! by { ($($t:tt)*) => { made!($($t)*); }; }\n";
            for call in ["made", "by"] {
                for cfg in [None, Some(known(&[], &[]))] {
                    let program = parse_program(&format!(
                        "macro_rules! made {{ ({matcher}) => {{ {code} }}; }}\n{by_another}{call}!({given});\n"
                    ))
                    .unwrap();
                    let result = Configured::of(&program, cfg.as_ref());
                    assert_eq!(reasons(&result.unexpanded), [], "{code}");
                    let read = |text: &str| parse_program(text).unwrap();
                    let written = read(text);
                    let texts = |program: &Program| {
                        let mut all = Vec::new();
                        texts_of(program, &mut all);
                        all.concat().split_whitespace().collect::<String>()
                    };
                    let expanded = Program {
                        items: result.expanded.items[2..].to_vec(),
                        ..written.clone()
                    };
                    let found = texts(&expanded);
                    let close: String = text.split_whitespace().collect();
                    assert_eq!(found, close, "{code}");
                }
            }
        }
    }

    /// The texts of the raw Rust of a program, and of its modules.
    fn texts_of(program: &Program, all: &mut Vec<String>) {
        for item in &program.items {
            match item {
                Item::RawRust { text, .. } => all.push(text.clone()),
                Item::ModInline { name, program, .. } => {
                    all.push(format!("mod {name} {{"));
                    texts_of(program, all);
                    all.push("}".to_string());
                }
                _ => {}
            }
        }
    }

    #[test]
    fn a_fragment_stays_opaque_from_one_expansion_to_the_next() {
        // The rule of `inner!` that matches tells whether `$e` is still a fragment.
        let rules = "(0) => { struct Tokens; }; ($e:expr) => { struct Fragment; }; \
                     ($($t:tt)*) => { struct Others; };";
        for (outer, name) in [
            ("($e:expr) => { inner!($e); };", "Fragment"),
            ("($e:tt) => { inner!($e); };", "Tokens"),
            (
                "($e:expr) => { #[cfg(off)] struct Off; inner!($e); };",
                "Fragment",
            ),
            ("($e:expr) => { impl T { inner!($e); } };", "Fragment"),
        ] {
            let program = parse_program(&format!(
                "macro_rules! inner {{ {} }}\nmacro_rules! outer {{ {outer} }}\nouter!(0);\n",
                if outer.contains("impl") {
                    rules
                        .replace("struct", "type")
                        .replace(';', " = u8;")
                        .replace("}; = u8;", "};")
                        .replace("} = u8;", "};")
                } else {
                    rules.to_string()
                }
            ))
            .unwrap();
            for cfg in [None, Some(known(&[], &["off"]))] {
                let result = Configured::of(&program, cfg.as_ref());
                let mut texts = Vec::new();
                texts_of(&result.expanded, &mut texts);
                let text = texts[2..].concat();
                assert!(text.contains(name), "{outer}: {text}");
            }
        }
    }

    #[test]
    fn a_macro_may_define_one_with_metavariables() {
        let program = parse_program(
            "macro_rules! outer { ($n:ident) => {\n\
             macro_rules! $n { ($t:ty) => { struct Made($t); }; }\n\
             }; }\n\
             outer!(made);\n\
             made!(u8);\n",
        )
        .unwrap();
        let result = Configured::of(&program, None);
        assert_eq!(reasons(&result.unexpanded), []);
        let (text, _) = raw_rust(&result.expanded).last().copied().unwrap();
        assert_eq!(text.replace(' ', ""), "structMade(u8);");
    }

    #[test]
    fn a_body_call_is_told_from_one_with_the_same_text() {
        // The two calls of `inner!` differ only in whether `0` is a fragment.
        let program = parse_program(
            "macro_rules! inner { (0) => { tokens() }; ($e:expr) => { fragment() }; }\n\
             macro_rules! outer { ($e:expr) => { #[cfg(a)] { off(); } inner!(0); inner!($e); }; }\n\
             macro_rules! by { ($m:path) => { #[cfg(a)] { off(); } $m!(0); }; }\n",
        )
        .unwrap();
        let macros = Configured::of(&program, Some(&known(&[], &["a"]))).macros;
        let text = generated(&macros, "outer", "0").unwrap();
        assert!(
            text.contains("tokens") && text.contains("fragment"),
            "{text}"
        );
        let text = generated(&macros, "by", "inner").unwrap();
        assert!(text.contains("tokens") && !text.contains("inner"), "{text}");
    }

    #[test]
    fn an_expression_passed_to_a_body_call_stays_one_expression() {
        let program = parse_program(
            "macro_rules! dup { ($r:ident, $v:expr, $e:expr) => {{\n\
             #[cfg(debug_assertions)] let _c = 1;\n\
             #[cfg(not(debug_assertions))] let _c = 0;\n\
             let $r: &Vec<u32> = $v; $e.clone().len()\n\
             }}; }\n",
        )
        .unwrap();
        let cfg = known(&[], &["debug_assertions"]);
        let macros = Configured::of(&program, Some(&cfg)).macros;
        let text = generated(&macros, "dup", "r, v, *r").unwrap();
        let text: String = text.split_whitespace().collect();
        assert_eq!(
            text,
            "{#[cfg(not(debug_assertions))]let_c=0;letr:&Vec<u32>=v;(*r).clone().len()}"
        );
    }

    #[test]
    fn a_cfg_in_a_fragment_is_evaluated() {
        let program = parse_program(
            "macro_rules! m { ([$($s:stmt;)*] $e:expr) => { $($s;)* f($e.g(), #[cfg(a)] off()); }; }\n\
             macro_rules! items { ($($i:item)*) => { $($i)* struct Last; }; }\n\
             items!(#[cfg(a)] struct Off; struct On;);\n",
        )
        .unwrap();
        let cfg = known(&[], &["a"]);
        let result = Configured::of(&program, Some(&cfg));
        let mut texts = Vec::new();
        texts_of(&result.expanded, &mut texts);
        assert_eq!(texts[2..], ["struct On ; struct Last ;"]);
        let args = "[let a = 1; #[cfg(a)] off(); b(a);] *r";
        let text = generated(&result.macros, "m", args).unwrap();
        assert!(!text.contains("off"), "{text}");
        let text: String = text.split_whitespace().collect();
        assert_eq!(text, "leta=1;b(a);f((*r).g(),);");
    }

    #[test]
    fn the_kind_of_a_macro_call_is_known_only_if_its_name_determines_it() {
        let text = "fn has_a_cfg() { #[cfg(a)] {} }\n\
            macro_rules! own { () => {}; }\n\
            mod m { macro_rules! inner { () => {}; } pub(crate) use inner; }\n\
            mod uses {\n\
                use crate::m::inner;\n\
                use crate::m::inner as renamed;\n\
                use crate::m::inner as dbg;\n\
                use dep::assert;\n\
                use std::vec;\n\
                use std::format as print;\n\
                use dep::own;\n\
                fn f() { use dep::matches; }\n\
            }\n\
            mod twice { fn f() { use std::vec; } fn g() { use dep::vec; } }\n";
        let program = parse_program(text).unwrap();
        let macros = Configured::of(&program, Some(&known(&["a"], &["a"]))).macros;
        let rules = TokenStream::new();
        let local = Rc::new(Definition::in_body(
            &Ident::new("vec", proc_macro2::Span::call_site()),
            &rules,
        ));
        let kind = |path: &str, module: &str, local: LocalMacros<'_>| {
            kind_in(&macros, path, module, local, &BTreeSet::new())
        };
        for (path, module, expected) in [
            // A `use` decides, before the other macros of the name.
            ("inner", "uses", "own inner"),
            ("renamed", "uses", "unknown"),
            ("dbg", "uses", "unknown"),
            ("assert", "uses", "unknown"),
            ("vec", "uses", "standard"),
            ("print", "uses", "unknown"),
            ("own", "uses", "unknown"),
            ("matches", "uses", "unknown"),
            ("vec", "twice", "unknown"),
            // It is one of its module only.
            ("assert", "", "standard"),
            // A macro of the program.
            ("own", "", "own own"),
            ("inner", "", "own inner"),
            ("crate::m::inner", "", "own inner"),
            ("dep::own", "", "unknown"),
            // One of the standard library.
            ("println", "", "standard"),
            ("pin", "", "standard"),
            ("std::pin::pin", "", "standard"),
            ("core::ptr::addr_of_mut", "", "standard"),
            ("alloc::vec", "", "standard"),
            ("stringify", "", "not code"),
            ("std::stringify", "", "not code"),
            ("dep::assert", "", "unknown"),
            ("dep::stringify", "", "unknown"),
            ("quote", "", "unknown"),
            ("std::thread_local", "", "unknown"),
        ] {
            assert_eq!(kind(path, module, &[]), expected, "{path} in `{module}`");
        }
        // A macro of the body shadows all others, but not by a path.
        let local = [local];
        assert_eq!(kind("vec", "uses", &local), "own vec");
        assert_eq!(kind("std::vec", "uses", &local), "standard");
        // So may one of the hidden names.
        let hidden = BTreeSet::from(["vec".to_string()]);
        let kind = |path: &str| kind_in(&macros, path, "uses", &[], &hidden);
        assert_eq!(kind("vec"), "unknown");
        assert_eq!(kind("std::vec"), "standard");
        let hidden = BTreeSet::from(["r#vec".to_string()]);
        assert_eq!(kind_in(&macros, "vec", "uses", &[], &hidden), "unknown");
        let raw = Rc::new(Definition::in_body(
            &Ident::new_raw("vec", proc_macro2::Span::call_site()),
            &rules,
        ));
        assert_eq!(
            kind_in(&macros, "vec", "uses", &[raw], &BTreeSet::new()),
            "unknown"
        );
    }

    /// The kind of a call of this path in a body of `module`.
    fn kind_in(
        macros: &Macros,
        path: &str,
        module: &str,
        local: LocalMacros<'_>,
        hidden: &BTreeSet<String>,
    ) -> String {
        let path: Vec<String> = path.split("::").map(str::to_string).collect();
        let call = BodyCall {
            path: &path,
            args: &TokenStream::new(),
            module,
            local,
        };
        match macros.kind_of(&call, hidden) {
            MacroKind::Standard => "standard".to_string(),
            MacroKind::Own(definition) => format!("own {}", definition.name),
            MacroKind::NotCode => "not code".to_string(),
            MacroKind::Unknown => "unknown".to_string(),
        }
    }

    #[test]
    fn a_use_that_may_not_apply_to_a_call_makes_its_macro_unknown() {
        const MODULE: &str = "fn has_a_cfg() { #[cfg(a)] {} }\n\
            mod m { macro_rules! dbg { () => {}; } pub(crate) use dbg; }\n";
        // Each program, a path called at the root, and its kind.
        for (text, path, expected) in [
            // In the arguments of a call, at any depth.
            ("fn f() { x!({ [use dep::vec;] }); }", "vec", "unknown"),
            ("fn f() { x!({ use dep::vec; }); }", "std::vec", "standard"),
            ("fn f() { x!({ use dep::vec; }); }", "format", "standard"),
            ("fn f() { x!({ use std::vec; }); }", "vec", "standard"),
            ("mod n { fn f() { x!(use dep::vec;); } }", "vec", "standard"),
            // In rules, of whichever module and wherever they are.
            (
                "mod n { macro_rules! i { () => { use dep::vec; }; } }",
                "vec",
                "unknown",
            ),
            (
                "mod n { fn f() { macro_rules! i { () => { use dep::vec; }; } } }",
                "vec",
                "unknown",
            ),
            (
                "mod n { fn f() { x!(macro_rules! i { () => { use dep::vec; }; }); } }",
                "vec",
                "unknown",
            ),
            (
                "macro_rules! i { () => { use std::vec; }; }",
                "vec",
                "standard",
            ),
            // `$crate` can be read.
            (
                "macro_rules! i { () => { use $crate::m::dbg; }; }",
                "dbg",
                "own dbg",
            ),
            (
                "macro_rules! i { () => { use $crate::m::dbg; }; }",
                "vec",
                "standard",
            ),
            // One that cannot be read may import any name, but does not change a path.
            (
                "macro_rules! i { ($p:path) => { use $p; }; }",
                "vec",
                "unknown",
            ),
            (
                "macro_rules! i { ($p:path) => { use $p; }; }",
                "stringify",
                "unknown",
            ),
            (
                "macro_rules! i { ($p:path) => { use $p; }; }",
                "std::vec",
                "standard",
            ),
            (
                "macro_rules! i { ($p:path) => { use $p; }; }",
                "dbg",
                "unknown",
            ),
            // So may one of the program.
            (
                "use m::dbg as other;\nmacro_rules! i { ($p:path) => { use $p; }; }\nmacro_rules! id { () => {}; }",
                "id",
                "unknown",
            ),
            // A raw identifier is the same name.
            ("use dep::a as r#vec;", "vec", "unknown"),
            ("fn f() { use dep::a as r#vec; }", "vec", "unknown"),
            ("macro_rules! r#vec { () => {}; }", "vec", "unknown"),
            ("use dep::a as r#vec;", "format", "standard"),
            ("fn f() { x!(use dep::vec); }", "vec", "unknown"),
            ("mod n { fn f() { x!(use dep::vec); } }", "vec", "standard"),
            // The bound of a type is none.
            (
                "macro_rules! i { () => { fn g<'a>() -> impl Sized + use<'a> {} }; }",
                "vec",
                "standard",
            ),
            // Another macro of the name may be the one that is called.
            (
                "macro_rules! dbg { (a) => {}; }\nfn f() { use crate::m::dbg; }",
                "dbg",
                "unknown",
            ),
            (
                "macro_rules! dbg { (a) => {}; }\nfn f() { x!({ use crate::m::dbg; }); }",
                "dbg",
                "unknown",
            ),
            (
                "macro_rules! dbg { (a) => {}; }\nmacro_rules! i { () => { use $crate::m::dbg; }; }",
                "dbg",
                "unknown",
            ),
            ("use m::*;\nfn f() { use std::dbg; }", "dbg", "unknown"),
            (
                "use m::*;\nmacro_rules! i { () => { use std::dbg; }; }",
                "dbg",
                "unknown",
            ),
            ("use std::dbg;\nfn f() { use std::dbg; }", "dbg", "standard"),
        ] {
            let program = parse_program(&format!("{MODULE}{text}\n")).unwrap();
            let macros = Configured::of(&program, Some(&known(&["a"], &["a"]))).macros;
            let kind = kind_in(&macros, path, "", &[], &BTreeSet::new());
            assert_eq!(kind, expected, "`{path}` in {text}");
        }
    }

    /// Whether a call of `m` in a body at the root has the same code with and without the token
    /// `extra` in its arguments.
    fn is_same_without_extra(rules: &str, args: &str) -> bool {
        let program = parse_program(rules).unwrap();
        let macros = Configured::of(&program, Some(&known(&[], &[]))).macros;
        // Both are parsed from one text, so that the tokens have the same positions.
        let args: TokenStream = args.parse().unwrap();
        fn without(tokens: TokenStream) -> TokenStream {
            let kept = tokens
                .into_iter()
                .filter(|token| token.to_string() != "extra");
            let kept = kept.map(|token| match token {
                TokenTree::Group(group) => {
                    let mut own = Group::new(group.delimiter(), without(group.stream()));
                    own.set_span(group.span());
                    TokenTree::Group(own)
                }
                token => token,
            });
            kept.collect()
        }
        let expand = |args: &TokenStream| {
            let path = ["m".to_string()];
            let call = BodyCall {
                path: &path,
                args,
                module: "",
                local: &[],
            };
            let definition = macros.definition_of(&call).unwrap();
            macros.code_of_call(&definition, &call).unwrap()
        };
        let (whole, rest) = (expand(&args), expand(&without(args)));
        assert!(macros.have_same_code(&whole, &whole, ""));
        macros.have_same_code(&whole, &rest, "")
    }

    #[test]
    fn expansions_are_compared_by_the_code_in_them() {
        for (rules, args, is_same) in [
            // An argument that the expansion does not have, and one that it has.
            ("macro_rules! m { ($($t:tt)*) => { 1 }; }", "extra", true),
            (
                "macro_rules! m { ($($t:tt)*) => { $($t)* }; }",
                "a extra",
                false,
            ),
            // The same text, written in two rules.
            (
                "macro_rules! m { () => { f() }; (extra) => { f() }; }",
                "extra",
                false,
            ),
            // The arguments of an expanded call do not count, but its expansion does.
            (
                "macro_rules! n { ($($t:tt)*) => { 1 }; }\nmacro_rules! m { ($($t:tt)*) => { n!($($t)*) }; }",
                "a extra",
                true,
            ),
            (
                "macro_rules! n { ($($t:tt)*) => { $($t)* }; }\nmacro_rules! m { ($($t:tt)*) => { n!($($t)*) }; }",
                "a extra",
                false,
            ),
            // The expansion leads back to itself.
            (
                "macro_rules! m { ($($t:tt)*) => { m!($($t)*) }; }",
                "a extra",
                true,
            ),
            // The arguments of `stringify!` are not code.
            (
                "macro_rules! m { ($($t:tt)*) => { stringify!($($t)*) }; }",
                "a extra",
                true,
            ),
            (
                "macro_rules! m { ($($t:tt)*) => { std::stringify!($($t)*) }; }",
                "a extra",
                true,
            ),
            // Those of an unknown macro, and of one that cannot be expanded, may be.
            (
                "macro_rules! m { ($($t:tt)*) => { dep::n!($($t)*) }; }",
                "a extra",
                false,
            ),
            (
                "macro_rules! n { () => {}; }\nmacro_rules! m { ($($t:tt)*) => { dep::n!($($t)*) }; }",
                "a extra",
                false,
            ),
            (
                "macro_rules! n { (b) => {}; }\nmacro_rules! m { ($($t:tt)*) => { n!($($t)*) }; }",
                "a extra",
                false,
            ),
            (
                "macro_rules! m { ($($t:tt)*) => { vec!($($t)*) }; }",
                "a extra",
                false,
            ),
        ] {
            assert_eq!(is_same_without_extra(rules, args), is_same, "{rules}");
        }
    }

    #[test]
    fn the_first_matching_rule_is_used() {
        let rules = "(one $n:ident) => { struct $n(u64); }; ($n:ident) => { struct $n(String); };";
        assert_expands(rules, "one Key", "struct Key(u64);");
        assert_expands(rules, "Key", "struct Key(String);");
        assert_eq!(expand_str(rules, "Key + 1"), None);
        assert_eq!(expand_str("($($n:ident)+) => { }", ""), None);
    }
}
