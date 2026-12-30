//! Expansion of the program's own `macro_rules!` into items: `id!(Key);` may expand to a type and
//! its `impl`s.
//!
//! [`Configured::of`] returns the program in one configuration, both as written and with each call
//! replaced by its expansion, and the [`Macros`] of the program. It is the only place where a
//! program is expanded:
//!
//! ```text
//! Configured --> written    `#[deps(..)]` and `#[seal_fields(..)]`, which read a macro where it is
//!            |              defined
//!            --> expanded   the names of the program (`Symbols::of`), every other rule, the proofs
//!            |              (`verus_lower`), the value generators of `rsfx test` (`own_types`)
//!            --> unexpanded the warning W0408
//! ```
//!
//! A call is expanded in item position in a module, and in member position in an `impl`, a `trait`
//! or an `extern` block.
//!
//! A call in a function body or in a contract is only read for effects and allocations. The rules
//! of its macro are read, all of them, unless a `cfg` is in the call or in a macro that the call may
//! lead to. Then the code that the call generates is read ([`Macros::code_of_call`]), and
//! [`Macros::cfgs_in_call`] finds its predicates in the same way.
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
//! elsewhere in the program may be a macro of another crate.
//!
//! ## Differences from rustc
//!
//! * A macro that a `use` renames (`use a::say as shout;`) is not found by the new name.
//! * If a module redefines a macro after a function, a call in the body of that function resolves
//!   to the later definition.
//! * Macro hygiene is not implemented: a local of the rule and an identifier passed in by the call
//!   are the same name here if they are spelled alike (`h!(t)` for a rule that has a `let t`). A
//!   correct program may be rejected for it. Rename the local in the rule.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::fmt;
use std::ops::Range;

use proc_macro2::{Delimiter, Group, Ident, Literal, Punct, Spacing, TokenStream, TokenTree};
use quote::{ToTokens, quote};
use syn::parse::{Parse, ParseStream, Parser};
use syn::spanned::Spanned;

use crate::domain::ast::{
    EffectTraitDecl, Item, MemberExpansion, ModuleContract, Program, RawMember, Span, Visibility,
};
use crate::domain::cfg::{KnownCfg, Pred, attrs_of, text_of};
use crate::domain::cfg_strip::{
    in_part, nested, of_item, of_module, strip_statements, strip_tokens,
};
use crate::domain::symbols::{module_at, names_of, submodule};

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

/// Whether the macro quotes its input tokens: they are not code of this program.
pub fn is_quote(name: &str) -> bool {
    matches!(
        name,
        "quote" | "quote_spanned" | "parse_quote" | "parse_quote_spanned" | "stringify"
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
    /// It is nested deeper than `MAX_DEPTH`.
    Depth,
    /// It leads to more than `MAX_CALLS` calls.
    Calls,
    /// None of the rules of the macro matches it.
    NoRule,
    /// The macro, or its expansion, has syntax that cannot be parsed here.
    Syntax,
    /// Its macro was found only in the last of `MAX_ROUNDS` passes.
    Rounds,
}

impl fmt::Display for NotExpanded {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Depth => write!(f, "macro calls are nested more than {MAX_DEPTH} deep"),
            Self::Calls => write!(f, "it leads to more than {MAX_CALLS} macro calls"),
            Self::NoRule => f.write_str("no rule of the macro matches it"),
            Self::Syntax => f.write_str("the macro uses syntax that rsfx does not support"),
            Self::Rounds => write!(
                f,
                "its macro is defined through more than {MAX_ROUNDS} levels of macros that define macros"
            ),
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

/// The `macro_rules!` of a program, and the one each name resolves to in each module.
#[derive(Default, Clone)]
pub struct Macros {
    /// The macro of each name in scope at the end of each module.
    at_end: HashMap<String, BTreeMap<String, MacroDef>>,
    /// Every definition of each name, in program order.
    all: BTreeMap<String, Vec<MacroDef>>,
    /// The configuration of the program, if one was given.
    cfg: Option<KnownCfg>,
}

/// A `macro_rules!`, from the source or from an expansion, with its module.
#[derive(Clone)]
struct MacroDef {
    module: String,
    name: String,
    rules: TokenStream,
    /// Its `#[cfg(..)]`s, with the enclosing ones. Trivially true if a configuration was given.
    cfg: Pred,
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
        cfg: Option<&KnownCfg>,
    ) -> Self {
        let mut all: BTreeMap<String, Vec<MacroDef>> = BTreeMap::new();
        for one in found {
            all.entry(one.name.clone()).or_default().push(one);
        }
        Self {
            at_end,
            all,
            cfg: cfg.cloned(),
        }
    }

    /// Returns the rules of the macro that `path` resolves to in a function body of `module`
    /// (`None`: the program defines no macro of its last name). `$crate` is written as `crate`.
    pub fn rules(&self, path: &[String], module: &str) -> Option<&TokenStream> {
        let at_end = |name: &str| self.at_end.get(module).and_then(|names| names.get(name));
        match self.look_up(path, module, |name| at_end(name).into_iter().collect()) {
            Lookup::Found(all) | Lookup::Guess(all) => all.into_iter().next().map(|one| &one.rules),
            Lookup::Missing => None,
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

    /// Returns the rules of the macro of a call in a function body (`None`: neither the body nor the
    /// program defines one of its name).
    pub fn rules_of_call<'a>(&'a self, call: &BodyCall<'a>) -> Option<&'a TokenStream> {
        let walk = BodyWalk::new(self, call.module, call.local, false);
        walk.definitions(call.path).into_iter().next()
    }

    /// The code that a call in a function body generates, without what its `#[cfg(..)]`s remove.
    /// `None`: all the rules of its macro are to be read instead, because
    ///
    /// - the call leads to no `cfg`,
    /// - no configuration was given, and the code depends on it,
    /// - no rule of the macro matches the call, or
    /// - the call leads to more than `MAX_BODY_CALLS` calls, or deeper than `MAX_BODY_DEPTH`.
    pub fn code_of_call(&self, call: &BodyCall<'_>) -> Option<Vec<Generated>> {
        let mut walk = BodyWalk::new(self, call.module, call.local, false);
        if walk.definitions(call.path).is_empty() || !walk.may_reach_cfg(call.path, call.args) {
            return None;
        }
        walk.expand(call.path, call.args, 0);
        walk.expand_nested();
        let is_every_configuration = self.cfg.is_none() && !walk.preds.iter().all(Pred::is_none);
        (walk.is_complete && !is_every_configuration).then_some(walk.generated)
    }

    /// The predicates that [`Self::code_of_call`] may evaluate for a call in a function body and
    /// for the calls in its arguments. `local` are the macros defined in the body. Every macro of
    /// the name counts: a predicate too many only adds a configuration.
    pub fn cfgs_in_call(&self, call: &syn::Macro, local: &[(String, TokenStream)]) -> Vec<Pred> {
        if self.all.is_empty() && local.is_empty() {
            return Vec::new();
        }
        let path = names_of(&call.path);
        let local = local.iter().map(|(name, rules)| (name.as_str(), rules));
        let local: Vec<(&str, &TokenStream)> = local.collect();
        let mut walk = BodyWalk::new(self, "", &local, true);
        if walk.may_reach_cfg(&path, &call.tokens) {
            walk.expand(&path, &call.tokens, 0);
            walk.without_calls(call.tokens.clone(), 0);
            walk.expand_nested();
        }
        walk.preds
    }
}

/// The macros that a function body defines, in order: the name and the rules of each.
pub type LocalMacros<'a> = &'a [(&'a str, &'a TokenStream)];

/// A macro call in a function body, or in a contract.
#[derive(Clone, Copy)]
pub struct BodyCall<'a> {
    pub path: &'a [String],
    pub args: &'a TokenStream,
    pub module: &'a str,
    pub local: LocalMacros<'a>,
}

/// A piece of the code that a call in a function body generates.
pub struct Generated {
    /// The arguments of the call that expands to this piece: the call itself, or one that it leads
    /// to.
    pub args: TokenStream,
    /// The code, in which `{}` replaces each call that has a piece of its own.
    pub code: TokenStream,
}

/// Expands a call in a function body, and the calls in its expansion.
struct BodyWalk<'a> {
    macros: &'a Macros,
    module: &'a str,
    local: LocalMacros<'a>,
    /// Whether a call is expanded by every macro of its name, and not only by the one that it
    /// resolves to.
    by_every_definition: bool,
    /// The calls expanded so far: the path and the arguments of each.
    seen: BTreeSet<(Vec<String>, String)>,
    /// The expansions whose own calls are not expanded yet, with the depth of their call.
    left: VecDeque<(Generated, usize)>,
    generated: Vec<Generated>,
    /// The predicates in the expansions.
    preds: Vec<Pred>,
    /// Whether `generated` has all the code.
    is_complete: bool,
}

impl<'a> BodyWalk<'a> {
    fn new(
        macros: &'a Macros,
        module: &'a str,
        local: LocalMacros<'a>,
        by_every_definition: bool,
    ) -> Self {
        Self {
            macros,
            module,
            local,
            by_every_definition,
            seen: BTreeSet::new(),
            left: VecDeque::new(),
            generated: Vec::new(),
            preds: Vec::new(),
            is_complete: true,
        }
    }

    /// The rules of the macros that expand a call. A macro of the body shadows one of the program.
    fn definitions(&self, path: &[String]) -> Vec<&'a TokenStream> {
        let macros = self.macros;
        let local = self.local.iter().rev();
        let local = local.filter(|(name, _)| matches!(path, [only] if only == name));
        let local = local.map(|(_, rules)| *rules);
        if self.by_every_definition {
            let program = path.last().and_then(|name| macros.all.get(name));
            let program = program.into_iter().flatten().map(|one| &one.rules);
            local.chain(program).collect()
        } else {
            let mut all = local.chain(macros.rules(path, self.module));
            all.next().into_iter().collect()
        }
    }

    /// Whether a `cfg` is in a call, or in the rules of a macro that it may lead to.
    fn may_reach_cfg(&self, path: &[String], args: &TokenStream) -> bool {
        let mut named = NamedPaths::default();
        let mut followed = BTreeSet::from([path.to_vec()]);
        let mut left: Vec<&TokenStream> = self.definitions(path);
        left.push(args);
        while !left.is_empty() {
            if left.iter().any(|tokens| mentions_cfg(tokens)) {
                return true;
            }
            for tokens in left.drain(..) {
                named.collect(tokens.clone());
            }
            let next: Vec<Vec<String>> = named
                .may_be_called()
                .filter(|path| !followed.contains(*path))
                .cloned()
                .collect();
            for path in next {
                left.extend(self.definitions(&path));
                followed.insert(path);
            }
        }
        false
    }

    /// Expands one call, unless an equal one was expanded before. Returns whether it is a call of a
    /// macro of the body or of the program.
    fn expand(&mut self, path: &[String], args: &TokenStream, depth: usize) -> bool {
        let definitions = self.definitions(path);
        if definitions.is_empty() {
            return false;
        }
        let call = (path.to_vec(), args.to_string());
        if self.seen.contains(&call) {
            return true;
        }
        if depth > MAX_BODY_DEPTH || self.seen.len() >= MAX_BODY_CALLS {
            self.is_complete = false;
            return true;
        }
        self.seen.insert(call);
        for rules in definitions {
            match expand(rules.clone(), args.clone()) {
                Ok(tokens) => {
                    let code = self.configured(tokens);
                    let args = args.clone();
                    self.left.push_back((Generated { args, code }, depth));
                }
                Err(_) if depth == 0 => self.is_complete = false,
                // What it generates is unknown: all of its rules and its arguments are read.
                Err(_) => {
                    self.generated.push(Generated {
                        args: TokenStream::new(),
                        code: rules.clone(),
                    });
                    let (args, code) = (args.clone(), args.clone());
                    self.left.push_back((Generated { args, code }, depth));
                }
            }
        }
        true
    }

    /// Returns the expansion of a call without the code that the configuration excludes, and
    /// records its predicates.
    fn configured(&mut self, tokens: TokenStream) -> TokenStream {
        match strip_statements(&tokens, self.macros.cfg.as_ref()) {
            Ok(mut statements) => {
                self.preds.append(&mut statements.preds);
                statements.code
            }
            // Which of the code is excluded is unknown, so all of it is kept.
            Err(_) => tokens,
        }
    }

    /// Expands the calls in the expansions, and those in their expansions in turn.
    fn expand_nested(&mut self) {
        while let Some((one, depth)) = self.left.pop_front() {
            let code = self.without_calls(one.code, depth);
            let args = one.args;
            self.generated.push(Generated { args, code });
        }
    }

    /// Expands the calls in the expansion of a call of this depth, and returns the expansion
    /// without them.
    fn without_calls(&mut self, tokens: TokenStream, depth: usize) -> TokenStream {
        let tokens: Vec<TokenTree> = tokens.into_iter().collect();
        let mut out = TokenStream::new();
        let mut at = 0;
        while let Some(token) = tokens.get(at) {
            let end = match token {
                TokenTree::Group(group) => {
                    let inside = self.without_calls(group.stream(), depth);
                    out.extend([TokenTree::Group(Group::new(group.delimiter(), inside))]);
                    at += 1;
                    continue;
                }
                // The calls in the rules of a macro are not calls of this code.
                TokenTree::Ident(_) if local_definition(&tokens[at..]).is_some() => {
                    at + DEFINITION_LEN
                }
                TokenTree::Ident(_) => {
                    let (path, end) = path_at(&tokens, at);
                    if let Some(args) = args_at(&tokens, end)
                        && self.expand(&path, &args, depth + 1)
                    {
                        out.extend([TokenTree::Group(Group::new(
                            Delimiter::Brace,
                            TokenStream::new(),
                        ))]);
                        at = end + 2;
                        continue;
                    }
                    end
                }
                _ => at + 1,
            };
            out.extend(tokens[at..end].iter().cloned());
            at = end;
        }
        out
    }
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
pub fn local_definition(tokens: &[TokenTree]) -> Option<(String, TokenStream)> {
    match tokens {
        [
            TokenTree::Ident(word),
            TokenTree::Punct(mark),
            TokenTree::Ident(name),
            TokenTree::Group(rules),
            ..,
        ] if word == "macro_rules" && mark.as_char() == '!' => {
            Some((name.to_string(), rules.stream()))
        }
        _ => None,
    }
}

/// Whether a `cfg` is among the tokens.
fn mentions_cfg(tokens: &TokenStream) -> bool {
    tokens.clone().into_iter().any(|token| match token {
        TokenTree::Group(group) => mentions_cfg(&group.stream()),
        TokenTree::Ident(name) => name == "cfg",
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
                let items = items_in(text);
                let defs = items.iter();
                found.extend(defs.filter_map(|item| macro_def(item, module, enclosing.as_ref())));
            }
            _ => {}
        }
    }
}

/// Returns the macro that an item defines, if it is a `macro_rules!`. `enclosing` is as for
/// [`collect_source_macros`].
fn macro_def(item: &syn::Item, module: &str, enclosing: Option<&Pred>) -> Option<MacroDef> {
    let syn::Item::Macro(item) = item else {
        return None;
    };
    Some(MacroDef {
        module: module.to_string(),
        name: item.ident.as_ref()?.to_string(),
        rules: item.mac.tokens.clone(),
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
        all.push((no_later.and(&own), one.rules.clone()));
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
                macros: Macros::new(HashMap::new(), known, cfg),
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
                known: Macros::new(HashMap::new(), known, cfg),
                found: Vec::new(),
                ends: Vec::new(),
                gate: always(),
                file: None,
                written: WrittenCall::default(),
                unexpanded: Vec::new(),
                unresolved: Vec::new(),
                gated: Vec::new(),
            };
            let result = walk.program(program, "");
            walk.leave(String::new(), 0, "");
            // If a macro defined another one, a call that precedes it was expanded without that one.
            let is_complete = walk.found.len() <= count;
            if is_complete || round == MAX_ROUNDS {
                let macros = Macros::new(walk.ends.into_iter().collect(), walk.found, cfg);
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
        if let Some(one) = macro_def(item, module, enclosing) {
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
            self.written.unexpanded = Some(self.describe(call, 0, NotExpanded::Calls));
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
            self.fail(call, depth, is_certain, NotExpanded::Depth);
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
fn parse_all<T: Parse>(input: ParseStream<'_>) -> syn::Result<Vec<T>> {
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
        blanked: BTreeSet::new(),
        expanded_from: Some(site.outermost.to_string()),
        members_from: Vec::new(),
        span: site.span,
    }
}

/// Returns the tokens without line breaks: a literal that contains one is written with `\n`, which
/// keeps its value.
fn on_one_line(tokens: TokenStream) -> TokenStream {
    tokens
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
/// it is used.
fn expand(rules: TokenStream, input: TokenStream) -> Result<TokenStream, NotExpanded> {
    let rules: Vec<TokenTree> = rules.into_iter().collect();
    let input: Vec<TokenTree> = input.into_iter().collect();
    let mut why = NotExpanded::NoRule;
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
        let mut bindings = Bindings::new();
        let matcher = parts(matcher.stream()).ok_or(NotExpanded::Syntax)?;
        if match_parts(&matcher, &input, &mut bindings) == Some(input.len()) {
            let transcriber = parts(transcriber.stream());
            let tokens = transcriber.and_then(|parts| transcribe(&parts, &bindings));
            return tokens.map(without_comments).ok_or(NotExpanded::Syntax);
        }
        if has_unknown_kind(&matcher) {
            why = NotExpanded::Syntax;
        }
    }
    Err(why)
}

/// The tokens, of which none start a comment when they are written as text: in `$a /$b`, with `*p`
/// for `$b`, the `/` and the `*` would.
fn without_comments(tokens: TokenStream) -> TokenStream {
    let tokens: Vec<TokenTree> = tokens.into_iter().collect();
    let separate = |(at, token): (usize, &TokenTree)| match token {
        TokenTree::Group(group) => {
            let inside = without_comments(group.stream());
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

/// Whether a matcher has a metavariable whose fragment specifier is not one of [`is_kind`], such as
/// `$e:expr_2021`: in a matcher, each has a specifier.
fn has_unknown_kind(matcher: &[Part]) -> bool {
    matcher.iter().any(|part| match part {
        Part::Token(_) => false,
        Part::Name(_, kind) => kind.is_empty(),
        Part::Group(_, inner) | Part::Repeat { inner, .. } => has_unknown_kind(inner),
    })
}

/// A piece of the matcher or the transcriber of a rule.
enum Part {
    Token(TokenTree),
    Group(Delimiter, Vec<Part>),
    /// `$name:kind` in a matcher, and `$name` in a transcriber (the kind is empty).
    Name(String, String),
    /// `$( .. ) , *`
    Repeat {
        inner: Vec<Part>,
        separator: Option<TokenTree>,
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

fn parts(tokens: TokenStream) -> Option<Vec<Part>> {
    let tokens: Vec<TokenTree> = tokens.into_iter().collect();
    let mut all = Vec::new();
    let mut at = 0;
    while let Some(token) = tokens.get(at) {
        at += 1;
        match token {
            TokenTree::Group(group) => {
                all.push(Part::Group(group.delimiter(), parts(group.stream())?))
            }
            TokenTree::Punct(p) if p.as_char() == '$' => match tokens.get(at)? {
                TokenTree::Ident(name) => {
                    at += 1;
                    let kind = match (tokens.get(at), tokens.get(at + 1)) {
                        (Some(TokenTree::Punct(p)), Some(TokenTree::Ident(kind)))
                            if p.as_char() == ':' && is_kind(kind) =>
                        {
                            at += 2;
                            kind.to_string()
                        }
                        _ => String::new(),
                    };
                    if name == "crate" {
                        all.push(Part::Token(TokenTree::Ident(name.clone())));
                    } else {
                        all.push(Part::Name(name.to_string(), kind));
                    }
                }
                TokenTree::Group(group) => {
                    let inner = parts(group.stream())?;
                    at += 1;
                    let operator_of = |token: Option<&TokenTree>| match token {
                        Some(TokenTree::Punct(p)) if matches!(p.as_char(), '*' | '+' | '?') => {
                            Some(p.as_char())
                        }
                        _ => None,
                    };
                    let (separator, operator) = match operator_of(tokens.get(at + 1)) {
                        // `$( .. ),*`, and not `$( .. )* *`
                        Some(after)
                            if operator_of(tokens.get(at + 2)).is_some()
                                || operator_of(tokens.get(at)).is_none() =>
                        {
                            at += 2;
                            (tokens.get(at - 2).cloned(), after)
                        }
                        _ => {
                            at += 1;
                            (None, operator_of(tokens.get(at - 1))?)
                        }
                    };
                    all.push(Part::Repeat {
                        inner,
                        separator,
                        operator,
                    });
                }
                // `${count(..)}` and the like
                _ => return None,
            },
            _ => all.push(Part::Token(token.clone())),
        }
    }
    Some(all)
}

/// Whether `name` is a fragment specifier. A transcriber may have a literal `:` after a
/// metavariable (`$field: u64`).
fn is_kind(name: &Ident) -> bool {
    matches!(
        name.to_string().as_str(),
        "block"
            | "expr"
            | "ident"
            | "item"
            | "lifetime"
            | "literal"
            | "meta"
            | "pat"
            | "pat_param"
            | "path"
            | "stmt"
            | "tt"
            | "ty"
            | "vis"
    )
}

/// Matches the parts against a prefix of `tokens`, and records the bindings. Returns the number of
/// tokens matched.
fn match_parts(parts: &[Part], tokens: &[TokenTree], bindings: &mut Bindings) -> Option<usize> {
    let mut at = 0;
    for part in parts {
        let rest = &tokens[at..];
        at += match part {
            Part::Token(token) => (rest.first()?.to_string() == token.to_string()).then_some(1)?,
            Part::Group(delimiter, inner) => {
                let TokenTree::Group(group) = rest.first()? else {
                    return None;
                };
                let within: Vec<TokenTree> = group.stream().into_iter().collect();
                let all = group.delimiter() == *delimiter
                    && match_parts(inner, &within, bindings)? == within.len();
                all.then_some(1)?
            }
            Part::Name(name, kind) => {
                let count = fragment(kind, rest)?;
                bindings.insert(
                    name.clone(),
                    Value::One(rest[..count].iter().cloned().collect()),
                );
                count
            }
            Part::Repeat {
                inner,
                separator,
                operator,
            } => {
                let mut matched = 0;
                let mut repetitions = Vec::new();
                loop {
                    let skip = usize::from(separator.is_some() && !repetitions.is_empty());
                    let separated = skip == 0 || is_separator(part, rest.get(matched));
                    let mut repetition = Bindings::new();
                    let next = rest.get(matched + skip..).filter(|_| separated);
                    match next.and_then(|next| match_parts(inner, next, &mut repetition)) {
                        Some(count) if count > 0 => matched += skip + count,
                        _ => break,
                    }
                    repetitions.push(repetition);
                    if *operator == '?' {
                        break;
                    }
                }
                if *operator == '+' && repetitions.is_empty() {
                    return None;
                }
                let mut names = Vec::new();
                names_in(inner, &mut names);
                for name in names {
                    let each = repetitions
                        .iter()
                        .filter_map(|repetition| repetition.get(&name).cloned())
                        .collect();
                    bindings.insert(name, Value::Each(each));
                }
                matched
            }
        };
    }
    Some(at)
}

fn is_separator(repeat: &Part, token: Option<&TokenTree>) -> bool {
    match (repeat, token) {
        (
            Part::Repeat {
                separator: Some(separator),
                ..
            },
            Some(token),
        ) => separator.to_string() == token.to_string(),
        _ => false,
    }
}

fn names_in(parts: &[Part], names: &mut Vec<String>) {
    for part in parts {
        match part {
            Part::Token(_) => {}
            Part::Name(name, _) => names.push(name.clone()),
            Part::Group(_, inner) | Part::Repeat { inner, .. } => names_in(inner, names),
        }
    }
}

/// Returns the number of tokens that a fragment of this specifier matches.
fn fragment(kind: &str, tokens: &[TokenTree]) -> Option<usize> {
    fn one<T: Parse>(input: ParseStream<'_>) -> syn::Result<()> {
        input.parse::<T>().map(drop)
    }
    let parse: fn(ParseStream<'_>) -> syn::Result<()> = match kind {
        "tt" => return tokens.first().map(|_| 1),
        // Any identifier or keyword except `_`.
        "ident" => {
            return matches!(tokens.first(), Some(TokenTree::Ident(name)) if name != "_")
                .then_some(1);
        }
        "ty" => one::<syn::Type>,
        "expr" => one::<syn::Expr>,
        "literal" => one::<syn::Lit>,
        "lifetime" => one::<syn::Lifetime>,
        "vis" => one::<syn::Visibility>,
        "path" => one::<syn::TypePath>,
        "meta" => one::<syn::Meta>,
        "block" => one::<syn::Block>,
        "item" => one::<syn::Item>,
        "stmt" => one::<syn::Stmt>,
        "pat" => |input| syn::Pat::parse_multi_with_leading_vert(input).map(drop),
        "pat_param" => |input| syn::Pat::parse_single(input).map(drop),
        _ => return None,
    };
    let parser = |input: ParseStream<'_>| {
        parse(input)?;
        input.parse::<TokenStream>()
    };
    let left = parser.parse2(tokens.iter().cloned().collect()).ok()?;
    let count = tokens.len().checked_sub(left.into_iter().count())?;
    (count > 0 || kind == "vis").then_some(count)
}

/// Transcribes the parts, replacing each metavariable with its binding.
fn transcribe(parts: &[Part], bindings: &Bindings) -> Option<TokenStream> {
    let mut out = TokenStream::new();
    for part in parts {
        match part {
            Part::Token(token) => out.extend([token.clone()]),
            Part::Group(delimiter, inner) => {
                out.extend([TokenTree::Group(Group::new(
                    *delimiter,
                    transcribe(inner, bindings)?,
                ))]);
            }
            Part::Name(name, _) => match bindings.get(name)? {
                Value::One(tokens) => out.extend(tokens.clone()),
                Value::Each(_) => return None,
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
                        out.extend(separator.clone());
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
        assert_eq!(reasons(&unexpanded), [("all", NotExpanded::Calls, 7)]);

        let program = of(2);
        let Configured {
            expanded: result,
            macros,
            unexpanded,
            ..
        } = Configured::of(&program, None);
        assert!(result.items.len() > program.items.len());
        assert!(rules_of(&macros, "inside", "").is_some());
        assert_eq!(reasons(&unexpanded), [("m", NotExpanded::Depth, 7)]);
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
    fn a_call_in_a_body_is_stripped_only_if_its_expansion_has_a_cfg() {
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
        assert!(generated(&macros, "plain", "").is_none());
        // Every configuration at once.
        let macros = Configured::of(&program, None).macros;
        assert!(generated(&macros, "m", "cfg(a)").is_none());
        assert_eq!(
            atoms_in(&macros, "m!(cfg(a))"),
            BTreeSet::from([Atom::new("a", None)])
        );
    }

    /// The code that a call in a body at the root generates, as text ([`Macros::code_of_call`]).
    fn generated(macros: &Macros, name: &str, args: &str) -> Option<String> {
        let (path, args) = ([name.to_string()], args.parse().unwrap());
        let code = macros.code_of_call(&BodyCall {
            path: &path,
            args: &args,
            module: "",
            local: &[],
        })?;
        let code = code.iter().map(|one| one.code.to_string());
        Some(code.collect::<Vec<_>>().join(" "))
    }

    /// The options that [`Macros::cfgs_in_call`] finds.
    fn atoms_in(macros: &Macros, call: &str) -> BTreeSet<Atom> {
        let call: syn::Macro = syn::parse_str(call).unwrap();
        let mut atoms = BTreeSet::new();
        for pred in macros.cfgs_in_call(&call, &[]) {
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

    #[test]
    fn the_first_matching_rule_is_used() {
        let rules = "(one $n:ident) => { struct $n(u64); }; ($n:ident) => { struct $n(String); };";
        assert_expands(rules, "one Key", "struct Key(u64);");
        assert_expands(rules, "Key", "struct Key(String);");
        assert_eq!(expand_str(rules, "Key + 1"), None);
        assert_eq!(expand_str("($($n:ident)+) => { }", ""), None);
    }
}
