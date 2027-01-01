//! A function body, the value of a `const` or a `static`, or a contract as one text in which the
//! code that its macro calls generate stands in their place, so that a rule reads it like a written
//! one.
//!
//! ```text
//! body as written --> the calls in it --> plan: which code is put in place of which call
//!                                           |
//!                                           v
//!                                         text --> tree (Body), the calls that stay (BodyCalls)
//!                                           |
//!                                           +----> SourceMap: position --> where it is written
//!                                                    CodeOfFn::location --> Location: the line, the
//!                                                                           macro and the place for
//!                                                                           a diagnostic
//!                                                    written_*, copies --> where an edit of the
//!                                                                          generated Rust is written
//! ```
//!
//! ## The place of a call
//!
//! How the code is put into the text depends on the syntax around the call:
//!
//! ```text
//! a statement                 as it is, with a `;` if it ends with an expression without one
//! the end of a block          as it is
//! an item, a member           as it is
//! a value, a type, a pattern  ( .. )
//! ```
//!
//! So a `let` and an item of a macro are in scope after the call. A call at the end of generated
//! code is in the place of the call that generates it. A call in the arguments of a macro of the
//! standard library is in the place that they give it, and in arguments that cannot be parsed it is
//! a value. The arguments of `stringify!` are no code and stay as they are.
//!
//! ## The calls that stay
//!
//! A call that is written in the body is replaced with all the code that it leads to, or stays with
//! its arguments as they are written. It stays if
//!
//! - it cannot be expanded, or it is not certain which macro it is one of,
//! - some of its code cannot be parsed in the place where it is put,
//! - the code leads back to itself, or the text would grow by more than [`MAX_ADDED`] bytes, or
//! - the text would be nested deeper than [`MAX_NESTING`].
//!
//! A call in generated code that cannot be expanded, or of which the macro is not certain, stays in
//! that code, which is put into the text all the same. It is not expanded from the text: a rule of a
//! macro could match a token inside a fragment there, which `rustc` does not allow
//! ([`StayingCalls`]).
//!
//! ## The text of a call
//!
//! A call that stays although its code is known has a text of its own ([`ExpandedBody::of_call`]),
//! made and read in the same way. Each piece of the expansion is in it once. What does not fit, or
//! is there already but means something else at the second place, stays again and has the next text
//! ([`call_code`](crate::domain::call_code)). So no text is nested too deeply, and a macro that
//! doubles its code ends.
//!
//! The code is in something that keeps its syntax, such as an `impl Self { .. }` for members. That
//! is neither a scope nor the owner of `Self`, and [`ExpandedBody::root`] returns what is in it. Code
//! that cannot be parsed in any place has no tree, only its tokens ([`Root::Tokens`]).
//!
//! The source map of such a text leads to the body as written as well. What its names refer to
//! outside of it is found by [`SourceMap::around`] and [`SourceMap::defined_outside`].
//!
//! ## Variables
//!
//! Each time that the code of a call is put into the text, the tokens from the rules of its macro
//! get an [`Origin`](crate::domain::macros::Origin) of their own. Tokens from the arguments keep
//! theirs. [`SourceMap::defined_at`] leads from such an origin to the place where the macro is
//! defined, whose variables its rules see.

use std::borrow::Cow;
use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use std::rc::Rc;

use proc_macro2::{Delimiter, Ident, TokenStream, TokenTree};
use syn::parse::Parser;
use syn::visit::{self, Visit};
use syn::{Expr, Pat, Stmt};

use crate::domain::ast::Diagnostic;
use crate::domain::body::{Body, Using, as_rust, body_of, parse_body, take_blocks};
use crate::domain::code::RsfxCode;
use crate::domain::generated_items::{CodeText, bang_of};
use crate::domain::macro_args::{macro_args, matches_args, takes_pattern};
use crate::domain::macros::{
    BodyCalls, Called, CodeOfCall, DEFINITION_LEN, Definition, Expansion, FIRST_NUMBER, KnownCall,
    MacroId, Macros, MissingCall, Piece, Source, StayingCalls, TokenFrom, Written, call_before,
    ends_definitions, is_certainly_of, local_definition, parse_all, positions_of_args,
};
use crate::domain::scopes::TextId;
use crate::domain::symbols::{Placed, Symbols, names_of};
use crate::domain::word::Word;
use crate::domain::written::{Places, StatementPlace, WrittenBody};

/// The maximum number of bytes that the code of macros may add to one body. A macro that calls
/// another one twice doubles its code at each level.
const MAX_ADDED: usize = 60_000;

/// The maximum depth of the syntax tree of the text: the number of blocks, items, expressions,
/// patterns and types around one of them. Code without brackets is deep as well: `a + 1 + 1` is a sum
/// in a sum, and `a.b().c()` a call in a call. If the body as written is deeper, its depth is the
/// maximum.
///
/// The checks walk the tree recursively, and one that is too deep overflows the stack. The tests
/// `a_macro_that_is_nested_deeply_does_not_overflow_the_stack`,
/// `a_macro_with_a_long_chain_does_not_overflow_the_stack` and
/// `code_of_macros_that_is_nested_to_the_maximum_does_not_overflow_the_stack` check that this value
/// fits the default stack of a thread.
const MAX_NESTING: usize = 60;

/// Code that is expanded: a body or a contract, or an expression in a type or a discriminant, in a
/// `{ .. }`.
#[derive(Clone, Copy)]
pub struct Code<'a> {
    pub text: &'a str,
    pub module: &'a str,
    /// [`Placed::unexpanded`]
    pub unexpanded: Option<usize>,
}

impl<'a> Code<'a> {
    pub fn of(placed: &'a Placed<'_>) -> Self {
        Self {
            text: &placed.func.body,
            module: &placed.module,
            unexpanded: placed.unexpanded,
        }
    }
}

/// What a text consists of, without what keeps the syntax of the code of a call.
pub enum Root<'c> {
    /// A body, or the code of a call at the end of a block: a scope of its own.
    Block(&'c syn::Block),
    /// The code of a call in the place of a statement or of an item. The items are in scope around
    /// the call already ([`generated_items`](crate::domain::generated_items)).
    Statements(&'c [Stmt]),
    Value(&'c Expr),
    Type(&'c syn::Type),
    Pattern(&'c Pat),
    Impl(&'c [syn::ImplItem]),
    Trait(&'c [syn::TraitItem]),
    Extern(&'c [syn::ForeignItem]),
    /// Code that cannot be parsed in any place.
    Tokens(&'c TokenStream),
}

/// What only the text of a call has.
struct OwnText {
    /// The body or the contract that the call is from. The macros that it defines have the
    /// positions of that text.
    root: Rc<ExpandedBody>,
    /// How the code was parsed (`None`: it cannot be parsed).
    place: Option<Place>,
}

/// A function body, the value of a `const` or a `static`, or a contract, in which the code that its
/// macro calls generate stands in their place. Or the code of one call that stays in such a text.
pub struct ExpandedBody {
    /// The text as a tree. Each token has a position of its own.
    pub body: Body,
    /// The tokens of the text, at the same positions.
    pub tokens: TokenStream,
    pub map: SourceMap,
    /// The calls that stay, by the position of their `!` in this text.
    calls: Rc<BodyCalls>,
    /// Whether the text with the code of the calls cannot be parsed. This is the body as written
    /// then, and [`warn_unread`] reports it. That is not expected: each part was parsed in its place.
    is_unread: bool,
    /// `None`: it is no text of a call.
    own: Option<OwnText>,
    /// The places of the calls in the text.
    sites: OnceCell<Sites>,
    /// [`Self::args_of`]
    args: OnceCell<BTreeMap<usize, Vec<usize>>>,
    /// [`Self::written_body`], if this is the body as written.
    written: OnceCell<Rc<WrittenBody>>,
}

impl ExpandedBody {
    /// `calls` are those of the code as written. `None`: the code cannot be parsed.
    pub fn of(code: &Code<'_>, macros: &Macros, calls: &Rc<BodyCalls>) -> Option<Self> {
        let written = code.text;
        let body = parse_body(written, 1).ok()?;
        let lines = line_starts(written);
        let tokens: TokenStream = written.parse().ok()?;
        let as_written = |body, lines| Self {
            body,
            tokens: tokens.clone(),
            map: SourceMap {
                lines,
                expanded: None,
            },
            calls: Rc::clone(calls),
            is_unread: false,
            own: None,
            sites: OnceCell::new(),
            args: OnceCell::new(),
            written: OnceCell::new(),
        };
        if calls.is_empty() {
            return Some(as_written(body, lines));
        }
        let (splices, kept) = plan_body(&body, &tokens, calls);
        if splices.is_empty() {
            return Some(as_written(body, lines));
        }
        let mut writer = Writer {
            places: Places::new(Rc::new(WrittenBody::of(&body, tokens.clone()))),
            ..Writer::default()
        };
        let mut from = Copied {
            text: written,
            at: 0,
            splices: &splices,
            kept: &kept,
            frame: None,
        };
        writer.copy(&mut from, tokens.clone());
        writer.text.push_str(&written[from.at..]);
        let text = writer.text.parse::<TokenStream>().ok();
        let expanded = text.clone().and_then(|text| body_of(text).ok());
        let (Some(expanded), Some(text)) = (expanded, text) else {
            debug_assert!(false, "each part was parsed in its place: {}", writer.text);
            return Some(Self {
                is_unread: true,
                ..as_written(body, lines)
            });
        };
        let unexpanded = code.unexpanded;
        let unexpanded = unexpanded.and_then(|at| writer.body_at.get(&at).copied());
        let staying = &writer.staying;
        let calls = macros.calls_of_expanded_body(text.clone(), code.module, unexpanded, staying);
        let is_known = |at: usize| writer.kept.contains(&at) || writer.staying.contains(at);
        debug_assert!(
            calls.positions().all(is_known),
            "a call is neither replaced nor kept: {}",
            writer.text
        );
        writer.places.read_text(text.clone(), &calls);
        Some(Self {
            body: expanded,
            tokens: text,
            map: SourceMap {
                lines,
                expanded: Some(writer.finish()),
            },
            calls: Rc::new(calls),
            is_unread: false,
            own: None,
            sites: OnceCell::new(),
            args: OnceCell::new(),
            written: OnceCell::new(),
        })
    }

    /// The code of a call that stays in this text, as a text of its own (`None`: its code is not
    /// known). The `!` of the call is at `bang`. Each piece is in it at most once, and there are at most
    /// `most` of them. `module` is that of the body.
    pub fn of_call(
        self: &Rc<Self>,
        bang: usize,
        most: usize,
        macros: &Macros,
        module: &str,
    ) -> Option<Self> {
        let CodeOfCall::Expanded { expansion, number } = &self.calls.at(bang)?.code else {
            return None;
        };
        let mut planner = OwnPlanner {
            expansion,
            placed: BTreeSet::new(),
            left: most,
            deepest: MAX_NESTING,
        };
        let (place, plan) = planner.outermost(*number, self.place_of(bang));
        let root = match &self.own {
            Some(own) => Rc::clone(&own.root),
            None => Rc::clone(self),
        };
        let generated = self.map.generated_at(bang);
        let mut writer = Writer {
            pieces: self.map.pieces(),
            calls: self.map.names_of_calls(),
            own: Some(OwnMap {
                inherited: generated.len(),
                ..OwnMap::default()
            }),
            places: Places::new(root.written_body()),
            root: Some(Rc::clone(&root)),
            generated,
            ..Writer::default()
        };
        let (before, behind) = place.map_or(("{", "}"), Place::container);
        writer.text.push_str(before);
        let splice = Splice {
            range: 0..0,
            bang,
            expansion: Rc::clone(expansion),
            plan: Rc::new(plan),
        };
        let parent = Parent::Text {
            code: self,
            args: self.args_of(bang),
        };
        writer.splice(&splice, parent);
        writer.text.push_str(behind);
        let text = writer.text.parse::<TokenStream>();
        debug_assert!(text.is_ok(), "tokens are written as text: {}", writer.text);
        let tokens = text.ok()?;
        let body = place.and_then(|_| body_of(tokens.clone()).ok());
        debug_assert!(
            body.is_some() || place.is_none(),
            "each part was parsed in its place: {}",
            writer.text
        );
        // Without a tree, the tokens are read.
        let place = place.filter(|_| body.is_some());
        let calls = macros.calls_of_expanded_body(tokens.clone(), module, None, &writer.staying);
        debug_assert!(
            calls.positions().all(|at| writer.staying.contains(at)),
            "a call is neither replaced nor kept: {}",
            writer.text
        );
        writer.places.read_text(tokens.clone(), &calls);
        let text = TextId::Own {
            around: Rc::new(self.calls.text().clone()),
            call: bang,
        };
        let without_tree = || {
            let empty = syn::Block {
                brace_token: syn::token::Brace::default(),
                stmts: Vec::new(),
            };
            as_rust(tokens.clone()).with_block(empty)
        };
        Some(Self {
            body: body.unwrap_or_else(without_tree),
            tokens,
            map: SourceMap {
                lines: Rc::clone(&self.map.lines),
                expanded: Some(writer.finish()),
            },
            calls: Rc::new(calls.in_text(text)),
            is_unread: false,
            own: Some(OwnText { root, place }),
            sites: OnceCell::new(),
            args: OnceCell::new(),
            written: OnceCell::new(),
        })
    }

    /// The body or the contract as it is written, of which no call has its own text.
    fn written_body(&self) -> Rc<WrittenBody> {
        let as_written = || Rc::new(WrittenBody::of(&self.body, self.tokens.clone()));
        match self.map.places() {
            Some(places) => Rc::clone(places.body()),
            None => Rc::clone(self.written.get_or_init(as_written)),
        }
    }

    /// What the text consists of.
    pub fn root(&self) -> Root<'_> {
        let block = &self.body.block;
        let Some(own) = &self.own else {
            return Root::Block(block);
        };
        let Some(place) = own.place else {
            return Root::Tokens(&self.tokens);
        };
        match (place, block.stmts.as_slice()) {
            (Place::Statement | Place::Item, stmts) => Root::Statements(stmts),
            (Place::Value, [Stmt::Expr(value, None)]) => Root::Value(value),
            (Place::Type | Place::Pattern, [Stmt::Local(local)]) => match &local.pat {
                Pat::Type(typed) if place == Place::Type => Root::Type(&typed.ty),
                pat => Root::Pattern(pat),
            },
            (Place::ImplItem, [Stmt::Item(syn::Item::Impl(item))]) => Root::Impl(&item.items),
            (Place::TraitItem, [Stmt::Item(syn::Item::Trait(item))]) => Root::Trait(&item.items),
            (Place::ForeignItem, [Stmt::Item(syn::Item::ForeignMod(item))]) => {
                Root::Extern(&item.items)
            }
            _ => Root::Block(block),
        }
    }

    /// The calls that stay.
    pub fn calls(&self) -> &BodyCalls {
        &self.calls
    }

    /// The positions of the tokens in the arguments of the call whose `!` is at this position, if its
    /// code is known. They are all of them, also the `with` that the tree does not have.
    pub(crate) fn args_of(&self, bang: usize) -> &[usize] {
        let args = self.args.get_or_init(|| {
            let mut args = BTreeMap::new();
            visit_calls(self.tokens.clone(), &mut |call| {
                let code = self.calls.at(call.bang).map(|own| &own.code);
                if let Some(CodeOfCall::Expanded { .. }) = code {
                    args.insert(call.bang, positions_of_args(&call.args));
                }
                Arguments::Read
            });
            args
        });
        args.get(&bang).map_or(&[], Vec::as_slice)
    }

    /// The numbers of the arguments that are names in the code of the call whose `!` is at this
    /// position, without those that the macro drops.
    pub fn args_named_by(&self, bang: usize) -> BTreeSet<usize> {
        match self.calls.at(bang).map(|call| &call.code) {
            Some(CodeOfCall::Expanded { expansion, number }) => {
                let names = names_from_args(expansion.piece(*number)).into_iter();
                names.map(|(number, _)| number).collect()
            }
            Some(CodeOfCall::Rules(_) | CodeOfCall::Left) | None => BTreeSet::new(),
        }
    }

    /// The place of the call in the text whose `!` is at this position. In arguments that cannot be
    /// parsed, it is a guess.
    pub(crate) fn place_of(&self, bang: usize) -> Place {
        self.sites().of_call(bang).place
    }

    /// The `using`s in the code of the text. In the arguments of a call that stays although its code is
    /// known, the macro may take the word for something else: that is seen in its code.
    pub(crate) fn usings(&self) -> impl Iterator<Item = &Using> {
        let calls = self.calls.positions().filter(|bang| self.is_certain(*bang));
        let args: BTreeSet<usize> = calls
            .flat_map(|bang| self.args_of(bang).iter().copied())
            .collect();
        let usings = self.body.usings.iter();
        usings
            .filter(move |(at, _)| !args.contains(at))
            .map(|(_, using)| using)
    }

    /// The `using`s in the arguments of this call.
    pub(crate) fn usings_in(&self, bang: usize) -> impl Iterator<Item = &Using> {
        let args = self.args_of(bang).iter();
        args.filter_map(|at| self.body.usings.get(at))
    }

    /// The depth of the syntax tree around this call in the text.
    pub(crate) fn depth_of(&self, bang: usize) -> usize {
        self.sites().of_call(bang).depth
    }

    /// The highest number of nodes of the syntax tree around one.
    pub(crate) fn nesting(&self) -> usize {
        self.sites().deepest
    }

    fn sites(&self) -> &Sites {
        self.sites.get_or_init(|| {
            let mut sites = Sites::default();
            match self.root() {
                Root::Tokens(_) => {}
                Root::Statements(stmts) => sites.statements(stmts, Place::Statement),
                _ => sites.visit_block(&self.body.block),
            }
            sites
        })
    }

    /// The number of tokens in the text of a call.
    pub(crate) fn len(&self) -> usize {
        let expanded = self.map.expanded.as_ref();
        expanded.map_or(0, |one| one.tokens.len())
    }

    /// Whether it is certain which macro this call in the text is one of.
    pub(crate) fn is_certain(&self, bang: usize) -> bool {
        let call = self.calls.at(bang);
        call.is_some_and(|call| is_certainly_of(call.is_known, call.is_certain))
    }

    /// For the [`Scopes`](crate::domain::scopes::Scopes) of code in this text.
    pub fn text(&self) -> CodeText {
        CodeText::Body(Rc::clone(&self.calls))
    }

    /// Why this call in the text [stays](self) there (`None`: neither the body nor the program
    /// defines its macro).
    pub fn staying(&self, call: &syn::Macro) -> Option<Staying<'_>> {
        let call = self.calls.at(bang_of(call))?;
        if !is_certainly_of(call.is_known, call.is_certain) {
            return Some(Staying::Uncertain);
        }
        Some(match &call.code {
            CodeOfCall::Expanded { expansion, number } => Staying::Large {
                expansion,
                number: *number,
            },
            CodeOfCall::Rules(_) | CodeOfCall::Left => Staying::Own,
        })
    }

    /// Whether the arguments of this call in the text are not code.
    pub fn takes_no_code(&self, call: &syn::Macro) -> bool {
        self.calls.takes_no_code(bang_of(call))
    }

    /// The macros whose rules the code of this call in the text may be from
    /// ([`Macros::macros_behind`]). `module` is that of the body.
    pub fn macros_of_call(
        &self,
        call: &syn::Macro,
        macros: &Macros,
        module: &str,
    ) -> Vec<Rc<Definition>> {
        let called = self.calls.at(bang_of(call));
        called.map_or_else(Vec::new, |called| {
            macros.macros_behind(called, &call.tokens, module)
        })
    }

    /// The macros whose rules the code of the calls that stay may be from
    /// ([`Macros::macros_behind`]). `module` is that of the body.
    pub fn macros_of_calls(&self, macros: &Macros, module: &str) -> Vec<Rc<Definition>> {
        macros_behind_calls(self.tokens.clone(), &self.calls, macros, module)
    }

    /// Where the tokens of the text are written, without those in the rules of the macros that are
    /// defined in it. A token of such rules is among them if a call has it in its place.
    pub fn sources_of_code(&self) -> BTreeSet<Source> {
        fn collect(tokens: TokenStream, map: &SourceMap, sources: &mut BTreeSet<Source>) {
            let tokens: Vec<TokenTree> = tokens.into_iter().collect();
            let mut at = 0;
            while let Some(token) = tokens.get(at) {
                if local_definition(&tokens[at..]).is_some() {
                    at += DEFINITION_LEN;
                    continue;
                }
                sources.extend(map.written(start_of(token)).map(|one| one.source()));
                if let TokenTree::Group(group) = token {
                    collect(group.stream(), map, sources);
                }
                at += 1;
            }
        }
        let mut sources = BTreeSet::new();
        collect(self.tokens.clone(), &self.map, &mut sources);
        sources
    }

    fn unread_warning(&self, placed: &Placed<'_>) -> Option<Diagnostic> {
        if !self.is_unread {
            return None;
        }
        let func = &*placed.func;
        let message = format!(
            "the macro calls in function `{}` are not expanded, because rsfx cannot parse the body with their code in it: `#[no_swallow]` and `#[no_wildcard_match]` do not check that code, and the checks of effects and linear values only search it for effects",
            func.name.written()
        );
        let line = func.body_span.line;
        let mut warning = Diagnostic::new(RsfxCode::W0408, message, line);
        warning.name_macro(placed.expanded_from.as_ref().map(Word::written));
        Some(warning)
    }
}

/// Why a call of a macro of the body or of the program, or what may be one, is in the text.
#[derive(Clone, Copy)]
pub enum Staying<'c> {
    /// It cannot be expanded.
    Own,
    /// It is not certain which macro it is one of.
    Uncertain,
    /// It can be expanded, but its code does not fit: it exceeds [`MAX_ADDED`] or [`MAX_NESTING`],
    /// leads back to itself or cannot be parsed in its place. So are the calls among the arguments
    /// of another one that stays.
    Large {
        expansion: &'c Expansion,
        /// That of the piece of the call.
        number: usize,
    },
}

/// The macros whose rules the code of the calls among some tokens of `module` may be from
/// ([`Macros::macros_behind`]). `calls` are those of these tokens.
pub fn macros_behind_calls(
    tokens: TokenStream,
    calls: &BodyCalls,
    macros: &Macros,
    module: &str,
) -> Vec<Rc<Definition>> {
    let mut all = Vec::new();
    if calls.is_empty() {
        return all;
    }
    visit_calls(tokens, &mut |call| {
        if let Some(called) = calls.at(call.bang) {
            all.extend(macros.macros_behind(called, &call.args, module));
        }
        Arguments::Read
    });
    all
}

/// Warns ([`W0408`](crate::domain::code::RsfxCode::W0408)) if the code of the macro calls in a body is
/// not checked because the text with it cannot be parsed. Each rule that reads the body calls it,
/// and the warning is reported once.
pub fn warn_unread(placed: &Placed<'_>, symbols: &Symbols, diagnostics: &mut Vec<Diagnostic>) {
    let code = symbols.expanded_body(placed);
    let Some(warning) = code.and_then(|code| code.unread_warning(placed)) else {
        return;
    };
    let warning = warning.in_file(symbols.file_of(&placed.module));
    if !diagnostics.contains(&warning) {
        diagnostics.push(warning);
    }
}

// ---- the source map ----

/// Where each token of an [`ExpandedBody`] is written, by its position there.
pub struct SourceMap {
    /// The position of the start of each line of the body as written.
    lines: Rc<[usize]>,
    /// `None`: the text is that of the body as written.
    expanded: Option<Expanded>,
}

/// From where a token comes into the text of a call.
enum Outside {
    /// It is an argument of the call, at this position of the text with the call.
    Argument(usize),
    /// It is at this position of the rules of a macro that is defined outside of the text, in a
    /// body or by the code of another call.
    Rules(Rc<Definition>, usize),
}

/// A piece of an [`Expansion`] in the text of a call.
pub struct PlacedPiece {
    /// Its number in the expansion.
    pub number: usize,
    /// Its code in the text.
    pub range: Range<usize>,
}

/// A macro that the text of a call defines.
pub struct MacroOfText<'m> {
    pub id: &'m MacroId,
    /// The position of its name.
    pub name_at: usize,
    /// The position in the text of each token of its rules, by the position in the rules.
    pub rules: &'m BTreeMap<usize, usize>,
}

/// The macros that generated code defines, the last one last.
type Generated = Vec<(MacroId, Rc<GeneratedDefinition>)>;

/// What only the source map of the text of a call has.
#[derive(Default)]
struct OwnMap {
    pieces: Vec<PlacedPiece>,
    outside: BTreeMap<usize, Outside>,
    defined: Generated,
    /// The macros in scope at each call with code of its own, by the position of its `!`.
    generated_at: BTreeMap<usize, Generated>,
    /// The number of macros in scope at the call that an outer text defines.
    inherited: usize,
}

struct Expanded {
    tokens: BTreeMap<usize, SourceToken>,
    /// The delimiters in generated code, by the position of the opening one. In `tokens`, one that
    /// the rules of a macro write counts as the token after it.
    delimiters: BTreeMap<usize, SourceToken>,
    /// The name of the macro of each call in the body whose code is in the text, by the position of
    /// its `!` in the body.
    calls: BTreeMap<usize, String>,
    /// For [`SourceMap::defined_at`].
    definitions: BTreeMap<usize, usize>,
    /// The macros of modules whose rules have tokens in the text, by their number in the program.
    macros: BTreeMap<usize, Rc<Definition>>,
    /// For the edits.
    places: Places,
    /// The number of pieces in this text and in those around it.
    pieces: usize,
    /// `None`: it is no text of a call.
    own: Option<OwnMap>,
}

/// A token of the text.
#[derive(Clone)]
struct SourceToken {
    written: Written,
    /// The calls that generate it (`None`: it is no token from the rules of a macro).
    calls: Option<Calls>,
}

/// Two of the calls that lead to a token from the rules of a macro, by the position of their `!` in
/// the body.
#[derive(Clone, Copy)]
struct Calls {
    /// The innermost one that is not in the rules of a macro. It has the line and the name for a
    /// diagnostic.
    at_call_site: usize,
    /// The innermost one that is written in the body, also in the rules of a macro that is defined
    /// there. Every call of that macro leads to it, so it tells places apart.
    in_body: usize,
}

impl SourceToken {
    fn of_body(at: usize) -> Self {
        Self {
            written: Written::at_call_site(at),
            calls: None,
        }
    }
}

/// The place of a token in the source. Several tokens of an [`ExpandedBody`] have the same one if a
/// macro uses an argument twice, or if a macro of the body is called twice.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SourcePlace {
    /// This position of the body, also in the rules of a macro that is defined there.
    Body(usize),
    /// This position in the rules of the macro `number` of the program, for the call whose `!` is at
    /// `call` in the body, also in the rules of a macro that is defined there.
    Rules {
        call: usize,
        number: usize,
        at: usize,
    },
}

impl SourceMap {
    /// Where the token at this position is written (`None`: no token starts there).
    pub fn written(&self, at: usize) -> Option<Written> {
        match &self.expanded {
            None => Some(Written::at_call_site(at)),
            Some(expanded) => Some(expanded.tokens.get(&at)?.written.clone()),
        }
    }

    /// The token that starts at this position, or else the one before it.
    fn token(&self, at: usize) -> SourceToken {
        let Some(expanded) = &self.expanded else {
            return SourceToken::of_body(at);
        };
        let before = expanded.tokens.range(..=at).next_back();
        before.map_or_else(|| SourceToken::of_body(0), |(_, token)| token.clone())
    }

    /// The token that starts at this position.
    fn token_at(&self, at: usize) -> Option<SourceToken> {
        match &self.expanded {
            None => Some(SourceToken::of_body(at)),
            Some(expanded) => expanded.tokens.get(&at).cloned(),
        }
    }

    /// The same for the delimiter that opens there, also for one that the rules of a macro write.
    fn delimiter_at(&self, at: usize) -> Option<SourceToken> {
        let delimiters = self.expanded.as_ref().map(|one| &one.delimiters);
        let known = delimiters.and_then(|all| all.get(&at)).cloned();
        known.or_else(|| self.token_at(at))
    }

    /// The number of pieces in this text and in those around it.
    fn pieces(&self) -> usize {
        self.expanded.as_ref().map_or(0, |one| one.pieces)
    }

    fn names_of_calls(&self) -> BTreeMap<usize, String> {
        let expanded = self.expanded.as_ref();
        expanded.map_or_else(BTreeMap::new, |one| one.calls.clone())
    }

    fn own(&self) -> Option<&OwnMap> {
        self.expanded.as_ref()?.own.as_ref()
    }

    /// The macros in scope at the call in the text of a call whose `!` is at this position, as far as
    /// generated code defines them.
    fn generated_at(&self, bang: usize) -> Generated {
        let known = self.own().and_then(|own| own.generated_at.get(&bang));
        known.cloned().unwrap_or_default()
    }

    /// The position in the text with the call, if this token is an argument of the call.
    pub fn around(&self, at: usize) -> Option<usize> {
        match self.own()?.outside.get(&at)? {
            Outside::Argument(at) => Some(*at),
            Outside::Rules(..) => None,
        }
    }

    /// The tokens from the rules of macros that a body or the text of another call defines: the
    /// position, the macro, and the position in its rules.
    pub fn defined_outside(&self) -> impl Iterator<Item = (usize, &Definition, usize)> {
        let own = self.own().into_iter();
        let outside = own.flat_map(|own| &own.outside);
        outside.filter_map(|(at, from)| match from {
            Outside::Argument(_) => None,
            Outside::Rules(definition, there) => Some((*at, &**definition, *there)),
        })
    }

    /// The pieces in the text of a call.
    pub fn placed_pieces(&self) -> impl Iterator<Item = &PlacedPiece> {
        let own = self.own().into_iter();
        own.flat_map(|own| &own.pieces)
    }

    /// The macros that the text of a call defines.
    pub fn defined(&self) -> impl Iterator<Item = MacroOfText<'_>> {
        let own = self.own().into_iter();
        own.flat_map(|own| &own.defined)
            .map(|(id, one)| MacroOfText {
                id,
                name_at: one.at,
                rules: &one.positions,
            })
    }

    /// The position of the `!` in the body of the innermost call written there that leads to the call
    /// whose `!` is at this position: the one that [`SourcePlace::Rules`] has for its code.
    pub fn call_in_body(&self, bang: usize) -> usize {
        let token = self.token(bang);
        match (token.written.source(), token.calls) {
            (Source::Rules { .. }, Some(calls)) => calls.in_body,
            (Source::Body(at) | Source::Rules { at, .. }, _) => at,
        }
    }

    /// The position in the body that the token at this position counts as: its own, or for one from
    /// the rules of a macro, that of the `!` of the innermost call that is not in such rules.
    pub fn in_body(&self, at: usize) -> usize {
        let token = self.token(at);
        let call = token.calls.map(|calls| calls.at_call_site);
        call.unwrap_or(token.written.at)
    }

    /// The line for a diagnostic about the token at this position, counted from 1 in the body: that
    /// of [`Self::in_body`].
    pub fn body_line(&self, at: usize) -> usize {
        let at = self.in_body(at);
        self.lines.partition_point(|start| *start <= at)
    }

    /// The macro of the call that generates the token at this position (`None`: the token is
    /// written in the body, outside of the rules of a macro).
    pub fn generated_by(&self, at: usize) -> Option<&str> {
        let call = self.token(at).calls?.at_call_site;
        let name = self.expanded.as_ref()?.calls.get(&call)?;
        Some(name.as_str())
    }

    /// The same as [`Self::token`], except that a delimiter that the rules of a macro write is
    /// one of these rules.
    fn selector(&self, at: usize) -> SourceToken {
        let expanded = self.expanded.as_ref();
        let delimiter = expanded.and_then(|one| one.delimiters.get(&at));
        delimiter.cloned().unwrap_or_else(|| self.token(at))
    }

    /// [`Self::generated_by`] for a token that selects something, such as the name of a field or
    /// the `(` around the parts of a pattern.
    pub fn selector_generated_by(&self, at: usize) -> Option<&str> {
        let call = self.selector(at).calls?.at_call_site;
        let name = self.expanded.as_ref()?.calls.get(&call)?;
        Some(name.as_str())
    }

    /// The macro of a module whose rules have the token at this position (`None`: the token is
    /// written in the body, also in the rules of a macro that is defined there). The token may be
    /// a delimiter.
    pub fn macro_of(&self, at: usize) -> Option<&Definition> {
        let Source::Rules { number, .. } = self.selector(at).written.source() else {
            return None;
        };
        let macros = &self.expanded.as_ref()?.macros;
        macros.get(&number).map(|one| &**one)
    }

    /// The module that defines this macro. Its code counts as code of that module for some rules.
    pub fn module_of(&self, at: usize) -> Option<&str> {
        self.macro_of(at)?.module.as_deref()
    }

    /// The macros of modules whose rules have tokens in the text.
    pub fn macros(&self) -> impl Iterator<Item = &Definition> {
        let expanded = self.expanded.iter();
        expanded.flat_map(|expanded| expanded.macros.values().map(|one| &**one))
    }

    /// The tokens of the text that are from the rules of these macros, each as [`Source::Rules`].
    pub fn tokens_of_macros(&self) -> impl Iterator<Item = Source> {
        let tokens = self.expanded.iter().flat_map(|one| one.tokens.values());
        let sources = tokens.map(|token| token.written.source());
        sources.filter(|source| matches!(source, Source::Rules { .. }))
    }

    pub fn place(&self, at: usize) -> SourcePlace {
        let token = self.token(at);
        match (token.written.source(), token.calls) {
            (Source::Rules { number, at }, Some(calls)) => SourcePlace::Rules {
                call: calls.in_body,
                number,
                at,
            },
            (Source::Body(at) | Source::Rules { at, .. }, _) => SourcePlace::Body(at),
        }
    }

    /// The position in the text of the name of the macro whose expansion has this number, if the
    /// macro is defined there (`None` also for a macro of a module).
    pub fn defined_at(&self, number: usize) -> Option<usize> {
        self.expanded.as_ref()?.definitions.get(&number).copied()
    }

    // ---- where an edit of the text can be written ----

    fn places(&self) -> Option<&Places> {
        self.expanded.as_ref().map(|expanded| &expanded.places)
    }

    /// The start of the token at this position in the body as written, outside of the rules of a
    /// macro (`None`: it is from such rules).
    pub fn written_start(&self, at: usize) -> Option<usize> {
        match self.places() {
            None => Some(at),
            Some(places) => Some(places.token(at)?.start),
        }
    }

    /// The opening and the closing delimiter in the body as written of the group that opens at this
    /// position (`None`: the rules of a macro have them). `close` is that in the text.
    pub fn written_delimiters(&self, open: usize, close: usize) -> Option<(usize, usize)> {
        match self.places() {
            None => Some((open, close)),
            Some(places) => places.token(open).map(|group| (group.start, group.end - 1)),
        }
    }

    /// The same tokens in the body as written, if it has them one after another.
    pub fn written_range(&self, range: &Range<usize>) -> Option<Range<usize>> {
        match self.places() {
            None => Some(range.clone()),
            Some(places) => places.range(range),
        }
    }

    /// The same code in the body as written, where the code of a call may stand for the call.
    pub fn written_code(&self, range: &Range<usize>) -> Option<Range<usize>> {
        match self.places() {
            None => Some(range.clone()),
            Some(places) => places.code(range),
        }
    }

    /// From the token at `start` up to the one at `next`, or up to the call that generates it, in
    /// the body as written.
    pub fn written_up_to(&self, start: usize, next: usize) -> Option<Range<usize>> {
        match self.places() {
            None => Some(start..next),
            Some(places) => places.up_to(start, next),
        }
    }

    /// Where a statement can be inserted in the body as written before the one at `at`, which is in
    /// the block whose `{` is at `block`: in the same block, before that statement or before the one
    /// with the call that generates it.
    pub fn written_statement(&self, block: usize, at: usize) -> Option<StatementPlace<'_>> {
        let Some(places) = self.places() else {
            return Some(StatementPlace {
                at,
                cfg_of_call: None,
            });
        };
        let token = self.token(at);
        let call = token.calls.map(|calls| calls.at_call_site);
        places.statement(block, at, call.unwrap_or(token.written.at))
    }

    /// Where a statement can be inserted in the body as written at the start of the block whose `{`
    /// is at `brace`. In the text, that is at `first`.
    pub fn written_block_start(&self, brace: usize, first: usize) -> Option<usize> {
        match self.places() {
            None => Some(first),
            Some(places) => places.block_start(brace),
        }
    }

    /// The positions in the code of the text of the token that starts at this position in the body as
    /// written.
    pub fn copies_of(&self, written: usize) -> Cow<'_, [usize]> {
        match self.places() {
            None => Cow::Owned(vec![written]),
            Some(places) => Cow::Borrowed(places.copies_of(written)),
        }
    }
}

fn line_starts(text: &str) -> Rc<[usize]> {
    let ends = text.match_indices('\n').map(|(at, _)| at + 1);
    std::iter::once(0).chain(ends).collect()
}

/// Where a diagnostic about some code of a body points.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Location {
    /// The line in the file.
    pub line: usize,
    /// The macro whose expansion has the code.
    pub macro_name: Option<String>,
    /// Tells it from the other places of the function: a rule reports a place once.
    pub place: (TextKind, SourcePlace),
}

/// Which text of a function some code is in.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TextKind {
    /// The parameters.
    Head,
    /// The body, or the value of a `const` or a `static`.
    Body,
    /// The contract of this number.
    Contract(usize),
}

/// The lines of some code in the file.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LinesInFile {
    /// The code starts on this line.
    From(usize),
    /// All of it counts as this line.
    At(usize),
}

/// A body, or a contract, with its place in the function.
pub struct CodeOfFn {
    code: Rc<ExpandedBody>,
    kind: TextKind,
    /// The line of the function.
    line: usize,
    lines: LinesInFile,
    /// [`Placed::expanded_from`]
    expanded_from: Option<String>,
}

impl CodeOfFn {
    /// `code` is that of `placed`.
    pub fn new(placed: &Placed<'_>, code: Rc<ExpandedBody>, kind: TextKind) -> Self {
        Self {
            code,
            kind,
            line: placed.func.span.line,
            lines: LinesInFile::From(placed.func.body_span.line),
            expanded_from: placed
                .expanded_from
                .as_ref()
                .map(|one| one.written().to_string()),
        }
    }

    /// An expression in a declaration, which the macro `expanded_from` generates.
    pub fn of_declaration(
        code: Rc<ExpandedBody>,
        lines: LinesInFile,
        expanded_from: Option<String>,
    ) -> Self {
        let (LinesInFile::From(line) | LinesInFile::At(line)) = lines;
        Self {
            code,
            kind: TextKind::Body,
            line,
            lines,
            expanded_from,
        }
    }

    /// The code of a call that stays in this text ([`ExpandedBody::of_call`]), which is at the same
    /// place in the function.
    pub fn of_call(&self, code: Rc<ExpandedBody>) -> Self {
        Self {
            code,
            kind: self.kind,
            line: self.line,
            lines: self.lines,
            expanded_from: self.expanded_from.clone(),
        }
    }

    pub fn code(&self) -> &Rc<ExpandedBody> {
        &self.code
    }

    /// The macro to name for what the token at this position selects
    /// ([`SourceMap::selector_generated_by`]), as [`Self::location`] tells it for a token.
    pub fn selector_macro(&self, at: usize) -> Option<String> {
        let of_function = self.expanded_from.as_deref();
        let macro_name = of_function.or_else(|| self.code.map.selector_generated_by(at));
        macro_name.map(str::to_string)
    }

    /// The location of the token at this position of the text. For a function that is itself
    /// expanded from a macro, that macro is the one to name.
    pub fn location(&self, at: usize) -> Location {
        let map = &self.code.map;
        let of_function = self.expanded_from.as_deref();
        let macro_name = of_function.or_else(|| map.generated_by(at));
        Location {
            line: match self.lines {
                LinesInFile::From(first) => first + map.body_line(at) - 1,
                LinesInFile::At(line) => line,
            },
            macro_name: macro_name.map(str::to_string),
            place: (self.kind, map.place(at)),
        }
    }

    /// The location of a token at the position `at` of the rules of the macro `number` of the
    /// program, where the call whose `!` is at `bang` in this text leads to all the rules of a
    /// macro. `name` is the macro of that call.
    pub fn location_in_rules(&self, bang: usize, name: &str, number: usize, at: usize) -> Location {
        let location = self.location(bang);
        let call = self.code.map.call_in_body(bang);
        Location {
            line: location.line,
            macro_name: location.macro_name.or_else(|| Some(name.to_string())),
            place: (self.kind, SourcePlace::Rules { call, number, at }),
        }
    }

    /// The location of the token at this position of the parameters. They are assembled anew before
    /// they are parsed, so all of them count as the line of the function.
    pub fn location_in_head(&self, at: usize) -> Location {
        Location {
            line: self.line,
            macro_name: self.expanded_from.clone(),
            place: (TextKind::Head, SourcePlace::Body(at)),
        }
    }
}

// ---- the places of the calls ----

/// The syntax that a macro call stands for.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Place {
    /// A statement that another one, or a `;`, follows.
    Statement,
    /// The end of a block.
    Tail,
    Value,
    Type,
    Pattern,
    Item,
    ImplItem,
    TraitItem,
    ForeignItem,
}

impl Place {
    /// What is written before and after the code in this place.
    fn around(self, needs_semicolon: bool) -> (&'static str, &'static str) {
        match self {
            Self::Value | Self::Type | Self::Pattern => (" (", ") "),
            _ if needs_semicolon => (" ", "; "),
            _ => (" ", " "),
        }
    }

    fn is_in_parentheses(self) -> bool {
        matches!(self, Self::Value | Self::Type | Self::Pattern)
    }

    /// What is written before and after the text of a call in this place, so that it can be parsed
    /// as a block. [`ExpandedBody::root`] returns the code in it.
    fn container(self) -> (&'static str, &'static str) {
        match self {
            Self::Statement | Self::Tail | Self::Value | Self::Item => ("{", "}"),
            Self::Type => ("{ let _:", "; }"),
            Self::Pattern => ("{ let", "; }"),
            Self::ImplItem => ("{ impl Self {", "} }"),
            Self::TraitItem => ("{ trait Members {", "} }"),
            Self::ForeignItem => ("{ extern \"C\" {", "} }"),
        }
    }
}

/// The place of one call, with what belongs to the call beyond its path and its arguments.
#[derive(Clone, Copy)]
struct Site {
    place: Place,
    /// The start of its attributes, and the end of its `;`: the code replaces them as well.
    start: Option<usize>,
    end: Option<usize>,
    /// The number of nodes of the syntax tree around it.
    depth: usize,
}

impl Site {
    fn new(place: Place) -> Self {
        Self {
            place,
            start: None,
            end: None,
            depth: 0,
        }
    }

    fn of_statement(
        place: Place,
        attrs: &[syn::Attribute],
        semicolon: Option<syn::Token![;]>,
    ) -> Self {
        let first = attrs.first();
        Self {
            start: first.map(|attr| attr.pound_token.span.byte_range().start),
            end: semicolon.map(|semicolon| semicolon.span.byte_range().end),
            ..Self::new(place)
        }
    }

    /// What the code replaces, for a call at `call`.
    fn range(&self, call: &Range<usize>) -> Range<usize> {
        self.start.unwrap_or(call.start)..self.end.unwrap_or(call.end)
    }
}

/// The places of the calls in some code, and the depth of its syntax tree.
#[derive(Default)]
struct Sites {
    /// By the position of their `!`.
    calls: BTreeMap<usize, Site>,
    /// The `!`s of the calls whose arguments do not count: the code of the call replaces them.
    replaced: BTreeSet<usize>,
    /// The number of nodes around what is being read.
    depth: usize,
    /// The highest number of nodes around one.
    deepest: usize,
}

/// How some statements end.
#[derive(Default)]
struct End {
    /// Whether it is an expression, or a call, without a `;`.
    is_open: bool,
    /// The position of the `!`, if it is a call.
    call: Option<usize>,
}

impl End {
    fn of(stmts: &[Stmt]) -> Self {
        let call = match stmts.last() {
            Some(Stmt::Expr(Expr::Macro(call), None)) => Some(&call.mac),
            Some(Stmt::Macro(call)) if call.semi_token.is_none() => Some(&call.mac),
            Some(Stmt::Expr(_, None)) => None,
            _ => return Self::default(),
        };
        Self {
            is_open: true,
            call: call.map(bang_of),
        }
    }
}

impl Sites {
    /// Those of a piece in this place (`None`: its code is not the syntax that belongs there).
    fn of_piece(piece: &Piece, place: Place, replaced: BTreeSet<usize>) -> Option<(Self, End)> {
        let code = piece.rust()?;
        let mut sites = Self {
            replaced,
            ..Self::default()
        };
        let mut end = End::default();
        match place {
            Place::Statement | Place::Tail => {
                let stmts = &piece.block()?.stmts;
                sites.statements(stmts, place);
                end = End::of(stmts);
            }
            Place::Value => sites.visit_expr(&syn::parse2(code).ok()?),
            Place::Type => sites.visit_type(&syn::parse2(code).ok()?),
            Place::Pattern => {
                let pat = Pat::parse_multi_with_leading_vert.parse2(code).ok()?;
                sites.visit_pat(&pat);
            }
            Place::Item => {
                let items = parse_all::<syn::Item>.parse2(code).ok()?;
                items.iter().for_each(|item| sites.visit_item(item));
            }
            Place::ImplItem => {
                let items = parse_all::<syn::ImplItem>.parse2(code).ok()?;
                items.iter().for_each(|item| sites.visit_impl_item(item));
            }
            Place::TraitItem => {
                let items = parse_all::<syn::TraitItem>.parse2(code).ok()?;
                items.iter().for_each(|item| sites.visit_trait_item(item));
            }
            Place::ForeignItem => {
                let items = parse_all::<syn::ForeignItem>.parse2(code).ok()?;
                items.iter().for_each(|item| sites.visit_foreign_item(item));
            }
        }
        Some((sites, end))
    }

    /// The place of the call whose `!` is there. It is not known only in the attributes of another
    /// call.
    fn of_call(&self, bang: usize) -> Site {
        let known = self.calls.get(&bang).copied();
        known.unwrap_or_else(|| Site {
            depth: self.deepest,
            ..Site::new(Place::Value)
        })
    }

    /// Reads what is in a node of the tree.
    fn node(&mut self, read: impl FnOnce(&mut Self)) {
        self.deepest = self.deepest.max(self.depth);
        self.depth += 1;
        read(self);
        self.depth -= 1;
    }

    /// Adds a call, and those in its arguments.
    fn add(&mut self, call: &syn::Macro, site: Site) {
        let bang = bang_of(call);
        let depth = self.depth;
        self.calls.insert(bang, Site { depth, ..site });
        if !self.replaced.contains(&bang) {
            self.node(|sites| sites.args(call));
        }
    }

    fn args(&mut self, call: &syn::Macro) {
        let name = names_of(&call.path).pop().unwrap_or_default();
        if takes_pattern(name.key()) {
            match matches_args(call) {
                Some(args) => {
                    self.visit_expr(&args.value);
                    self.visit_pat(&args.pat);
                    args.guard.iter().for_each(|guard| self.visit_expr(guard));
                }
                None => self.unparsed(&call.tokens),
            }
        } else {
            match macro_args(name.key(), call) {
                Some(args) => args.iter().for_each(|arg| self.visit_expr(arg)),
                None => self.unparsed(&call.tokens),
            }
        }
    }

    /// Reads arguments that cannot be parsed. The checks read the blocks in them, so the depth of
    /// these counts. But a call is a value there, wherever it is.
    fn unparsed(&mut self, tokens: &TokenStream) {
        let mut blocks = Vec::new();
        take_blocks(tokens.clone(), &mut blocks);
        let mut inside = Self {
            calls: BTreeMap::new(),
            replaced: std::mem::take(&mut self.replaced),
            depth: self.depth,
            deepest: self.deepest,
        };
        blocks.iter().for_each(|block| inside.visit_block(block));
        self.replaced = inside.replaced;
        self.deepest = inside.deepest;
        let mut bangs = BTreeSet::new();
        collect_bangs(tokens.clone(), &mut bangs);
        for bang in bangs {
            let site = Site {
                depth: inside
                    .calls
                    .get(&bang)
                    .map_or(self.depth, |site| site.depth),
                ..Site::new(Place::Value)
            };
            self.calls.insert(bang, site);
        }
    }

    /// `last` is the place of a call at the end, without a `;`.
    fn statements(&mut self, stmts: &[Stmt], last: Place) {
        for (at, stmt) in stmts.iter().enumerate() {
            let is_last = at + 1 == stmts.len();
            let (attrs, call, semicolon) = match stmt {
                Stmt::Macro(call) => (&call.attrs, &call.mac, call.semi_token),
                Stmt::Expr(Expr::Macro(call), None) if is_last => (&call.attrs, &call.mac, None),
                _ => {
                    self.visit_stmt(stmt);
                    continue;
                }
            };
            let place = match is_last && semicolon.is_none() {
                true => last,
                false => Place::Statement,
            };
            self.add(call, Site::of_statement(place, attrs, semicolon));
        }
    }
}

impl<'ast> Visit<'ast> for Sites {
    fn visit_block(&mut self, block: &'ast syn::Block) {
        self.node(|sites| sites.statements(&block.stmts, Place::Tail));
    }

    fn visit_expr(&mut self, expr: &'ast Expr) {
        match expr {
            Expr::Macro(call) => self.add(&call.mac, Site::new(Place::Value)),
            _ => self.node(|sites| visit::visit_expr(sites, expr)),
        }
    }

    fn visit_type(&mut self, ty: &'ast syn::Type) {
        match ty {
            syn::Type::Macro(call) => self.add(&call.mac, Site::new(Place::Type)),
            _ => self.node(|sites| visit::visit_type(sites, ty)),
        }
    }

    fn visit_pat(&mut self, pat: &'ast Pat) {
        match pat {
            Pat::Macro(call) => self.add(&call.mac, Site::new(Place::Pattern)),
            _ => self.node(|sites| visit::visit_pat(sites, pat)),
        }
    }

    fn visit_item(&mut self, item: &'ast syn::Item) {
        match item {
            syn::Item::Macro(call) => self.visit_item_macro(call),
            _ => self.node(|sites| visit::visit_item(sites, item)),
        }
    }

    fn visit_item_macro(&mut self, call: &'ast syn::ItemMacro) {
        if call.ident.is_none() {
            let site = Site::of_statement(Place::Item, &call.attrs, call.semi_token);
            self.add(&call.mac, site);
        } else {
            // The rules of a `macro_rules!` are code only where it is called, but the checks read
            // the blocks in them.
            self.node(|sites| sites.unparsed(&call.mac.tokens));
        }
    }

    fn visit_impl_item_macro(&mut self, call: &'ast syn::ImplItemMacro) {
        let site = Site::of_statement(Place::ImplItem, &call.attrs, call.semi_token);
        self.add(&call.mac, site);
    }

    fn visit_trait_item_macro(&mut self, call: &'ast syn::TraitItemMacro) {
        let site = Site::of_statement(Place::TraitItem, &call.attrs, call.semi_token);
        self.add(&call.mac, site);
    }

    fn visit_foreign_item_macro(&mut self, call: &'ast syn::ForeignItemMacro) {
        let site = Site::of_statement(Place::ForeignItem, &call.attrs, call.semi_token);
        self.add(&call.mac, site);
    }
}

// ---- the calls among tokens ----

/// A macro call among some tokens.
pub(crate) struct TokenCall {
    /// The position of its `!`.
    pub(crate) bang: usize,
    /// From its path to the end of its arguments.
    pub(crate) range: Range<usize>,
    args: TokenStream,
}

/// Whether the calls in the arguments of a call are to be visited.
enum Arguments {
    Read,
    /// They are not: the arguments stay as they are, or the code of the call replaces them.
    Skip,
}

/// The call whose `!` is at this index.
pub(crate) fn call_at(tokens: &[TokenTree], bang: usize) -> Option<TokenCall> {
    let (path, args) = call_before(tokens, bang)?;
    // Between the names of the path are two tokens each.
    let mut first = (bang + 2).checked_sub(3 * path.len())?;
    let is_colon = |token: &TokenTree| matches!(token, TokenTree::Punct(p) if p.as_char() == ':');
    if let [.., one, two] = &tokens[..first]
        && is_colon(one)
        && is_colon(two)
    {
        first -= 2;
    }
    let end = tokens.get(bang + 1)?.span().byte_range().end;
    Some(TokenCall {
        bang: start_of(&tokens[bang]),
        range: start_of(&tokens[first])..end,
        args,
    })
}

pub(crate) fn start_of(token: &TokenTree) -> usize {
    token.span().byte_range().start
}

/// Visits the macro calls among some tokens, in order, except those in the rules of a macro.
fn visit_calls(tokens: TokenStream, visit: &mut dyn FnMut(TokenCall) -> Arguments) {
    let tokens: Vec<TokenTree> = tokens.into_iter().collect();
    let mut at = 0;
    while let Some(token) = tokens.get(at) {
        if local_definition(&tokens[at..]).is_some() {
            at += DEFINITION_LEN;
            continue;
        }
        if let Some(call) = call_at(&tokens, at) {
            match visit(call) {
                // The next token has them.
                Arguments::Read => {}
                Arguments::Skip => at += 1,
            }
        } else if let TokenTree::Group(group) = token {
            visit_calls(group.stream(), visit);
        }
        at += 1;
    }
}

/// Collects the positions of the `!`s among some tokens.
fn collect_bangs(tokens: TokenStream, bangs: &mut BTreeSet<usize>) {
    for token in tokens {
        match &token {
            TokenTree::Group(group) => collect_bangs(group.stream(), bangs),
            TokenTree::Punct(p) if p.as_char() == '!' => {
                bangs.insert(start_of(&token));
            }
            _ => {}
        }
    }
}

// ---- the plan ----

/// The code that is put in the place of one call.
struct Splice {
    /// What it replaces.
    range: Range<usize>,
    /// The position of the `!` of the call.
    bang: usize,
    expansion: Rc<Expansion>,
    plan: Rc<Plan>,
}

/// A piece of an [`Expansion`] in one place, with the code of the calls in it.
struct Plan {
    /// Its number in the expansion.
    number: usize,
    place: Place,
    needs_semicolon: bool,
    /// The text of the piece, in a `{ .. }`.
    text: String,
    splices: Vec<Splice>,
    /// The `!`s in it of the calls of which the macro is not certain, and those in arguments that
    /// stay as they are.
    kept: BTreeSet<usize>,
    /// The length of the whole code.
    len: usize,
    /// The highest number of nodes of the syntax tree around one in the whole code.
    depth: usize,
}

/// Adds a splice behind the others. An attribute of its call is replaced with the call, and may
/// itself have a call in it.
fn push_splice(splices: &mut Vec<Splice>, splice: Splice) {
    splices.retain(|before| before.range.end <= splice.range.start);
    splices.push(splice);
}

/// What replaces the calls in a body, and the positions of the `!`s in and of the others.
fn plan_body(
    body: &Body,
    tokens: &TokenStream,
    calls: &BodyCalls,
) -> (Vec<Splice>, BTreeSet<usize>) {
    let mut sites = Sites::default();
    sites.visit_block(&body.block);
    let deepest = sites.deepest.max(MAX_NESTING);
    let mut left = MAX_ADDED;
    let mut splices = Vec::new();
    let mut kept = BTreeSet::new();
    visit_calls(tokens.clone(), &mut |call| {
        if calls.takes_no_code(call.bang) {
            collect_bangs(call.args, &mut kept);
            return Arguments::Skip;
        }
        let Some(own) = calls.at(call.bang) else {
            return Arguments::Read;
        };
        if let CodeOfCall::Expanded { expansion, number } = &own.code
            && is_certainly_of(own.is_known, own.is_certain)
        {
            let site = sites.of_call(call.bang);
            let range = site.range(&call.range);
            let plan = Planner::new(expansion).plan(*number, site.place);
            if let Some(plan) = plan
                && let added = plan.len.saturating_sub(range.len())
                && added <= left
                && site.depth + plan.depth <= deepest
            {
                left -= added;
                let splice = Splice {
                    range,
                    bang: call.bang,
                    expansion: Rc::clone(expansion),
                    plan,
                };
                push_splice(&mut splices, splice);
                return Arguments::Skip;
            }
        }
        kept.insert(call.bang);
        collect_bangs(call.args, &mut kept);
        Arguments::Skip
    });
    (splices, kept)
}

/// Plans the code of one call in a body. The time is proportional to the number of its pieces, also
/// if the code is much longer.
struct Planner<'a> {
    expansion: &'a Rc<Expansion>,
    /// `None`: the call stays because of this piece. That is so as well for a piece that is still
    /// being planned: it leads back to itself.
    plans: BTreeMap<(usize, Place), Option<Rc<Plan>>>,
}

impl<'a> Planner<'a> {
    fn new(expansion: &'a Rc<Expansion>) -> Self {
        Self {
            expansion,
            plans: BTreeMap::new(),
        }
    }

    fn plan(&mut self, number: usize, place: Place) -> Option<Rc<Plan>> {
        if let Some(known) = self.plans.get(&(number, place)) {
            return known.clone();
        }
        self.plans.insert((number, place), None);
        let plan = self.plan_piece(number, place).map(Rc::new);
        self.plans.insert((number, place), plan.clone());
        plan
    }

    fn plan_piece(&mut self, number: usize, place: Place) -> Option<Plan> {
        let piece = self.expansion.piece(number);
        let code = code_in(piece)?;
        let mut kept = BTreeSet::new();
        let mut called = Vec::new();
        visit_calls(code, &mut |call| match piece.called(call.bang) {
            Some(Called::Piece {
                number,
                is_known,
                is_certain,
                ..
            }) => {
                if is_certainly_of(*is_known, *is_certain) {
                    called.push((call, *number));
                } else {
                    kept.insert(call.bang);
                    collect_bangs(call.args, &mut kept);
                }
                Arguments::Skip
            }
            Some(Called::NotCode) => {
                collect_bangs(call.args, &mut kept);
                Arguments::Skip
            }
            Some(Called::Rules { .. }) | None => Arguments::Read,
        });
        let replaced: BTreeSet<usize> = called.iter().map(|(call, _)| call.bang).collect();
        let is_replaced = |bang: usize| replaced.contains(&bang);
        let (sites, end) = Sites::of_piece(piece, place, replaced.clone())?;
        // The code of a call at the end has the same place, and so the `;` that it needs.
        let needs_semicolon =
            place == Place::Statement && end.is_open && !end.call.is_some_and(is_replaced);
        let text = piece.code.to_string();
        let (before, behind) = place.around(needs_semicolon);
        // Without the braces around it.
        let mut len = text.len() - 2 + before.len() + behind.len();
        let mut depth = sites.deepest;
        let mut splices = Vec::new();
        for (call, number) in called {
            let site = sites.of_call(call.bang);
            let range = site.range(&call.range);
            let plan = self.plan(number, site.place)?;
            len = len.saturating_add(plan.len).saturating_sub(range.len());
            depth = depth.max(site.depth + plan.depth);
            let splice = Splice {
                range,
                bang: call.bang,
                expansion: Rc::clone(self.expansion),
                plan,
            };
            push_splice(&mut splices, splice);
        }
        Some(Plan {
            number,
            place,
            needs_semicolon,
            text,
            splices,
            kept,
            len,
            depth: depth + usize::from(place.is_in_parentheses()),
        })
    }
}

/// Plans the text of a call. Unlike for a body, a call in it that does not fit stays alone, and so
/// does one whose piece is in the text already. The calls are taken in the order of the text.
struct OwnPlanner<'a> {
    expansion: &'a Rc<Expansion>,
    /// The pieces in the text so far.
    placed: BTreeSet<usize>,
    /// The number of pieces that may still be added.
    left: usize,
    /// The maximum depth of the syntax tree.
    deepest: usize,
}

impl OwnPlanner<'_> {
    /// Plans the piece of the call itself, and returns the place that its code can be parsed in:
    /// this one, or else one of the others. A piece may be as deep as it is.
    fn outermost(&mut self, number: usize, place: Place) -> (Option<Place>, Plan) {
        self.placed.insert(number);
        self.left = self.left.saturating_sub(1);
        let piece = self.expansion.piece(number);
        for place in [
            place,
            Place::Value,
            Place::Tail,
            Place::Type,
            Place::Pattern,
            Place::Item,
        ] {
            if let Some((sites, end)) = sites_with_args(piece, place) {
                let depth = sites.deepest + usize::from(place.is_in_parentheses());
                self.deepest = self.deepest.max(depth);
                return (Some(place), self.plan(number, place, 0, (&sites, &end)));
            }
        }
        // The place of a call in such code is not known.
        self.left = 0;
        let (sites, end) = (Sites::default(), End::default());
        (None, self.plan(number, Place::Tail, 0, (&sites, &end)))
    }

    /// Plans the piece of a call in the text, around which there are `around` nodes (`None`: the call
    /// stays).
    fn inner(&mut self, number: usize, place: Place, around: usize) -> Option<Plan> {
        if self.left == 0 || self.placed.contains(&number) {
            return None;
        }
        let (sites, end) = sites_with_args(self.expansion.piece(number), place)?;
        if around + sites.deepest + usize::from(place.is_in_parentheses()) > self.deepest {
            return None;
        }
        self.placed.insert(number);
        self.left -= 1;
        Some(self.plan(number, place, around, (&sites, &end)))
    }

    fn plan(
        &mut self,
        number: usize,
        place: Place,
        around: usize,
        (sites, end): (&Sites, &End),
    ) -> Plan {
        let expansion = self.expansion;
        let piece = expansion.piece(number);
        let around = around + usize::from(place.is_in_parentheses());
        let mut kept = BTreeSet::new();
        let mut splices = Vec::new();
        let code = code_in(piece).unwrap_or_default();
        visit_calls(code, &mut |call| match piece.called(call.bang) {
            Some(Called::Piece {
                number,
                is_known,
                is_certain,
                ..
            }) => {
                let site = sites.of_call(call.bang);
                let plan = is_certainly_of(*is_known, *is_certain)
                    .then(|| self.inner(*number, site.place, around + site.depth));
                match plan.flatten() {
                    Some(plan) => {
                        let splice = Splice {
                            range: site.range(&call.range),
                            bang: call.bang,
                            expansion: Rc::clone(expansion),
                            plan: Rc::new(plan),
                        };
                        push_splice(&mut splices, splice);
                    }
                    None => collect_bangs(call.args, &mut kept),
                }
                Arguments::Skip
            }
            Some(Called::NotCode) => {
                collect_bangs(call.args, &mut kept);
                Arguments::Skip
            }
            Some(Called::Rules { .. }) | None => Arguments::Read,
        });
        let is_replaced = |bang: usize| splices.iter().any(|splice| splice.bang == bang);
        let needs_semicolon =
            place == Place::Statement && end.is_open && !end.call.is_some_and(is_replaced);
        let text = piece.code.to_string();
        Plan {
            number,
            place,
            needs_semicolon,
            len: text.len(),
            text,
            splices,
            kept,
            depth: sites.deepest,
        }
    }
}

/// The places of the calls in a piece in this place, and how the code ends. The arguments of every
/// call count for the depth.
fn sites_with_args(piece: &Piece, place: Place) -> Option<(Sites, End)> {
    Sites::of_piece(piece, place, BTreeSet::new())
}

/// The code of a piece, without the braces around it.
fn code_in(piece: &Piece) -> Option<TokenStream> {
    match piece.code.clone().into_iter().next()? {
        TokenTree::Group(code) if code.delimiter() == Delimiter::Brace => Some(code.stream()),
        _ => None,
    }
}

// ---- the text ----

/// A macro that generated code defines, where that code is in the text.
struct GeneratedDefinition {
    /// The position of its name.
    at: usize,
    /// Where each token of its rules is written, by the position in the rules.
    rules: BTreeMap<usize, Written>,
    /// The same for the delimiters in them that the rules of a macro write.
    delimiters: BTreeMap<usize, Written>,
    /// The position in the text of each token of the rules, by the position in the rules.
    positions: BTreeMap<usize, usize>,
}

/// What has the call of a piece.
#[derive(Clone, Copy)]
enum Parent<'f> {
    Body,
    Piece(&'f Frame<'f>),
    /// The text in which the call stays whose own text is written. `args` are the positions of the
    /// tokens in its arguments.
    Text {
        code: &'f ExpandedBody,
        args: &'f [usize],
    },
}

impl Parent<'_> {
    /// The token at this position of it.
    fn token(self, at: usize) -> Option<SourceToken> {
        match self {
            Self::Body => Some(SourceToken::of_body(at)),
            Self::Piece(frame) => frame.token(at),
            Self::Text { code, .. } => code.map.token_at(at),
        }
    }

    /// The same for the delimiter that opens there.
    fn delimiter(self, at: usize) -> Option<SourceToken> {
        match self {
            Self::Body => Some(SourceToken::of_body(at)),
            Self::Piece(frame) => frame.delimiter(at),
            Self::Text { code, .. } => code.map.delimiter_at(at),
        }
    }
}

/// A piece whose code is being put into the text.
struct Frame<'f> {
    parent: Parent<'f>,
    expansion: &'f Rc<Expansion>,
    piece: &'f Piece,
    /// For the text of a call: [`OwnText::root`].
    root: Option<&'f ExpandedBody>,
    /// For the text of a call: whether the macro is defined outside of it, and not by a module.
    is_outside: bool,
    /// The positions of the tokens in the arguments of the call, in the text with it.
    args: &'f [usize],
    /// Takes the place of the level in the origins of the tokens from the rules.
    number: usize,
    /// Those of the tokens from the rules.
    calls: Calls,
    /// The macro of the call, if generated code in the text defines it.
    generated: Option<Rc<GeneratedDefinition>>,
}

impl Frame<'_> {
    /// The token at this position of the piece (`None`: the expansion added it).
    fn token(&self, at: usize) -> Option<SourceToken> {
        match self.piece.tokens.get(&at)?.from {
            TokenFrom::Args(number) => self.parent.token(*self.args.get(number)?),
            TokenFrom::Rules(at) => self.of_rules(at),
        }
    }

    /// From where the token at this position of the piece comes into the text of a call.
    fn outside(&self, at: usize) -> Option<Outside> {
        match self.piece.tokens.get(&at)?.from {
            TokenFrom::Args(number) => {
                let at = *self.args.get(number)?;
                match self.parent {
                    Parent::Body => None,
                    Parent::Piece(frame) => frame.outside(at),
                    Parent::Text { .. } => Some(Outside::Argument(at)),
                }
            }
            TokenFrom::Rules(at) => {
                let definition = &self.piece.definition;
                self.is_outside
                    .then(|| Outside::Rules(Rc::clone(definition), at))
            }
        }
    }

    /// [`Self::token`] for the delimiter that opens at this position, also for one that the rules of a
    /// macro write.
    fn delimiter(&self, at: usize) -> Option<SourceToken> {
        match *self.piece.delimiters.get(&at)? {
            TokenFrom::Args(number) => self.parent.delimiter(*self.args.get(number)?),
            TokenFrom::Rules(at) => self.of_rules(at),
        }
    }

    /// The token at this position in the rules of the macro of the call.
    fn of_rules(&self, at: usize) -> Option<SourceToken> {
        let definition = &self.piece.definition;
        let written = match &self.generated {
            Some(generated) => {
                let token = generated.rules.get(&at);
                let written = token.or_else(|| generated.delimiters.get(&at))?;
                definition.in_expansion(written, self.number)
            }
            None => {
                let written = definition.written_at_definition(at)?;
                let of_root = self.root.filter(|_| self.is_outside);
                // The macro has the positions of that text, and not those of the body as written.
                let of_root = of_root.filter(|_| written.origin.is_call_site());
                let token = of_root.and_then(|root| root.map.delimiter_at(written.at));
                let written = token.map_or_else(|| written.clone(), |token| token.written);
                definition.in_expansion(&written, self.number)
            }
        };
        Some(SourceToken {
            written,
            calls: Some(self.calls),
        })
    }
}

/// The names in the code of a piece that are arguments of its call, each with its number among them.
fn names_from_args(piece: &Piece) -> Vec<(usize, Ident)> {
    let mut names = Vec::new();
    ident_tokens(piece.code.clone(), &mut names);
    let passed = names.into_iter().filter_map(|name| {
        let at = name.span().byte_range().start;
        match piece.tokens.get(&at)?.from {
            TokenFrom::Args(number) => Some((number, name)),
            TokenFrom::Rules(_) => None,
        }
    });
    passed.collect()
}

/// Collects the identifiers among some tokens, in order.
pub(crate) fn ident_tokens(tokens: TokenStream, idents: &mut Vec<Ident>) {
    for token in tokens {
        match token {
            TokenTree::Group(group) => ident_tokens(group.stream(), idents),
            TokenTree::Ident(ident) => idents.push(ident),
            _ => {}
        }
    }
}

/// A text of which the parts between the splices are copied.
struct Copied<'t> {
    text: &'t str,
    /// Up to here, it is copied.
    at: usize,
    /// Those that are left.
    splices: &'t [Splice],
    kept: &'t BTreeSet<usize>,
    /// `None`: it is the body.
    frame: Option<&'t Frame<'t>>,
}

impl Copied<'_> {
    /// Where this token is written (`None`: the expansion added it). Of a group, that is where its
    /// delimiters are.
    fn source(&self, token: &TokenTree) -> Option<Source> {
        let at = start_of(token);
        let Some(frame) = self.frame else {
            return Some(Source::Body(at));
        };
        let token = match token {
            TokenTree::Group(_) => frame.delimiter(at),
            _ => frame.token(at),
        };
        token.map(|token| token.written.source())
    }
}

#[derive(Default)]
struct Writer {
    text: String,
    tokens: BTreeMap<usize, SourceToken>,
    /// [`Expanded::delimiters`]
    delimiters: BTreeMap<usize, SourceToken>,
    /// The number of pieces in the text so far.
    pieces: usize,
    /// [`Expanded::calls`]
    calls: BTreeMap<usize, String>,
    /// [`Expanded::definitions`]
    definitions: BTreeMap<usize, usize>,
    /// [`Expanded::macros`]
    macros: BTreeMap<usize, Rc<Definition>>,
    /// The macros in scope that generated code defines, the last one last.
    generated: Vec<(MacroId, Rc<GeneratedDefinition>)>,
    /// The position in the text of each token that is copied from the body.
    body_at: BTreeMap<usize, usize>,
    /// The calls in generated code that stay.
    staying: StayingCalls,
    /// The `!`s of the calls in the body that stay, and those in arguments there that stay as they
    /// are.
    kept: BTreeSet<usize>,
    /// The opening delimiters that no text has: they count as the next token.
    waiting: Vec<usize>,
    last: Option<SourceToken>,
    /// [`Expanded::places`]
    places: Places,
    /// For the text of a call.
    own: Option<OwnMap>,
    /// For the text of a call: [`OwnText::root`].
    root: Option<Rc<ExpandedBody>>,
}

impl Writer {
    fn finish(self) -> Expanded {
        Expanded {
            tokens: self.tokens,
            delimiters: self.delimiters,
            calls: self.calls,
            definitions: self.definitions,
            macros: self.macros,
            places: self.places,
            pieces: self.pieces,
            own: self.own,
        }
    }

    fn add(&mut self, at: usize, token: SourceToken) {
        for waiting in self.waiting.drain(..) {
            self.tokens.insert(waiting, token.clone());
        }
        self.tokens.insert(at, token.clone());
        self.last = Some(token);
    }

    /// Adds a token that no text has: it counts as the one before it.
    fn add_like_last(&mut self, at: usize) {
        if let Some(last) = &self.last {
            self.tokens.insert(at, last.clone());
        }
    }

    /// Copies the text of these tokens, with the splices in it. The caller copies what follows the
    /// last token.
    fn copy(&mut self, from: &mut Copied<'_>, tokens: TokenStream) {
        let tokens: Vec<TokenTree> = tokens.into_iter().collect();
        let mut at = 0;
        while let Some(token) = tokens.get(at) {
            let start = start_of(token);
            if let Some((splice, others)) = from.splices.split_first()
                && splice.range.contains(&start)
            {
                self.text.push_str(&from.text[from.at..splice.range.start]);
                self.splice(splice, from.frame.map_or(Parent::Body, Parent::Piece));
                from.at = splice.range.end;
                from.splices = others;
                let is_replaced = |token: &TokenTree| start_of(token) < splice.range.end;
                while tokens.get(at).is_some_and(is_replaced) {
                    at += 1;
                }
                continue;
            }
            // The text up to here is copied as it is, once the next splice or the end is reached.
            let shown = self.text.len();
            let new = |start: usize| shown + (start - from.at);
            if let Some(frame) = from.frame
                && let Some((name, _)) = local_definition(&tokens[at..])
            {
                let name = name.span().byte_range().start;
                self.define(frame, name, &new);
            }
            let new_start = new(start);
            self.token(from, token, new_start);
            if let TokenTree::Group(group) = token {
                let before = self.generated.len();
                self.copy(from, group.stream());
                if ends_definitions(&tokens, at) {
                    self.generated.truncate(before);
                }
            }
            // The code of a call in a group has another length than the call.
            let end = self.text.len() + (token.span().byte_range().end - from.at);
            if let Some(Source::Body(written)) = from.source(token) {
                self.places.add_token(new_start..end, written);
            }
            at += 1;
        }
    }

    /// Records a token that is copied to the position `new`.
    fn token(&mut self, from: &Copied<'_>, token: &TokenTree, new: usize) {
        let start = start_of(token);
        if from.kept.contains(&start) {
            let kept = match from.frame {
                None => &mut self.kept,
                Some(_) => &mut self.staying.others,
            };
            kept.insert(new);
        }
        let Some(frame) = from.frame else {
            self.body_at.insert(start, new);
            self.add(new, SourceToken::of_body(start));
            return;
        };
        if let Some(delimiter) = frame.delimiter(start) {
            self.delimiters.insert(new, delimiter);
        }
        if let Some(own) = &mut self.own {
            own.outside
                .extend(frame.outside(start).map(|from| (new, from)));
            if let Some(Called::Piece {
                number,
                is_known,
                is_certain,
                ..
            }) = frame.piece.called(start)
            {
                let call = KnownCall {
                    expansion: Rc::clone(frame.expansion),
                    number: *number,
                    is_known: *is_known,
                    is_certain: *is_certain,
                };
                self.staying.expanded.insert(new, call);
                own.generated_at.insert(new, self.generated.clone());
            }
        }
        if let Some(Called::Rules {
            definition,
            local,
            missing,
        }) = frame.piece.called(start)
        {
            let all = local.iter().chain([definition]);
            let defined_at = all.filter_map(|one| Some((one.id().clone(), self.position_of(one)?)));
            let call = MissingCall {
                defined_at: defined_at.collect(),
                definition: Rc::clone(definition),
                local: local.clone(),
                missing: missing.clone(),
            };
            self.staying.missing.insert(new, call);
        }
        match (frame.token(start), token) {
            (Some(written), _) => self.add(new, written),
            (None, TokenTree::Group(_)) => self.waiting.push(new),
            (None, _) => self.add_like_last(new),
        }
    }

    /// Records the macro that the code of a piece defines with its name at `name`. `new` returns
    /// where a token of the definition is copied to.
    fn define(&mut self, frame: &Frame<'_>, name: usize, new: &dyn Fn(usize) -> usize) {
        let Some(definition) = frame.piece.defined(name) else {
            return;
        };
        let rules = definition.positions().filter_map(|(at, defined_at)| {
            let token = frame.token(defined_at)?;
            Some((at, token.written))
        });
        let delimiters = definition.other_positions().filter_map(|(at, defined_at)| {
            let delimiter = frame.delimiter(defined_at)?;
            Some((at, delimiter.written))
        });
        let positions = definition.positions();
        let generated = Rc::new(GeneratedDefinition {
            at: new(name),
            rules: rules.collect(),
            delimiters: delimiters.collect(),
            positions: positions
                .map(|(at, defined_at)| (at, new(defined_at)))
                .collect(),
        });
        let id = definition.id();
        if let Some(own) = &mut self.own {
            own.defined.push((id.clone(), Rc::clone(&generated)));
        }
        self.generated.push((id.clone(), generated));
    }

    /// The macro in scope with this id that generated code defines.
    fn generated(&self, id: &MacroId) -> Option<&Rc<GeneratedDefinition>> {
        let mut generated = self.generated.iter().rev();
        generated.find(|(one, _)| one == id).map(|(_, one)| one)
    }

    /// The position of the name of a macro that is defined in the text (`None`: a module defines
    /// it, or for the text of a call, one around it).
    fn position_of(&self, definition: &Definition) -> Option<usize> {
        match definition.id() {
            MacroId::Program(_) => None,
            MacroId::Body(_) => self.body_at.get(&definition.name_at?).copied(),
            MacroId::Generated(_) => {
                let inherited = self.own.as_ref().map_or(0, |own| own.inherited);
                let of_text = self.generated.get(inherited..)?;
                let mut of_text = of_text.iter().rev();
                let found = of_text.find(|(one, _)| one == definition.id());
                found.map(|(_, one)| one.at)
            }
        }
    }

    /// Writes the code of a call in `parent`.
    fn splice(&mut self, splice: &Splice, parent: Parent<'_>) {
        let plan = &*splice.plan;
        let piece = splice.expansion.piece(plan.number);
        let definition = &piece.definition;
        let number = FIRST_NUMBER + self.pieces;
        self.pieces += 1;

        let generated = self.generated(definition.id()).cloned();
        let defined_at = self.position_of(definition);
        if let Some(at) = defined_at {
            self.definitions.insert(number, at);
        }
        let is_of_module = matches!(definition.id(), MacroId::Program(_));
        let is_outside = self.own.is_some() && !is_of_module && defined_at.is_none();
        if let MacroId::Program(number) = definition.id() {
            let definition = Rc::clone(definition);
            self.macros.insert(*number, definition);
        }

        let args = match parent {
            Parent::Body => splice.expansion.outermost().1,
            Parent::Piece(parent) => match parent.piece.called(splice.bang) {
                Some(Called::Piece { args, .. }) => args.as_slice(),
                Some(Called::Rules { .. } | Called::NotCode) | None => &[],
            },
            Parent::Text { args, .. } => args,
        };
        let bang = parent.token(splice.bang);
        // Those around the call.
        let outer = match parent {
            Parent::Body => None,
            Parent::Piece(parent) => Some(parent.calls),
            Parent::Text { .. } => bang.as_ref().and_then(|bang| bang.calls),
        };
        let bang = bang.map(|bang| bang.written);
        let bang_source = bang.as_ref().map(Written::source);
        let in_body = match (bang_source, outer) {
            (Some(Source::Body(at)), _) => at,
            (_, Some(outer)) => outer.in_body,
            (_, None) => splice.bang,
        };
        let at_call_site = bang.filter(|bang| bang.origin.is_call_site());
        let at_call_site = match (at_call_site, outer) {
            (None, Some(outer)) => outer.at_call_site,
            (at_call_site, _) => {
                let call = at_call_site.map_or(splice.bang, |bang| bang.at);
                self.calls
                    .insert(call, definition.name().written().to_string());
                call
            }
        };
        let calls = Calls {
            at_call_site,
            in_body,
        };

        let (before, behind) = plan.place.around(plan.needs_semicolon);
        let start = self.text.len();
        self.text.push_str(before);
        if plan.place.is_in_parentheses() {
            self.waiting.push(self.text.len() - 1);
        }
        let root = self.root.clone();
        let frame = Frame {
            parent,
            expansion: &splice.expansion,
            piece,
            root: root.as_deref(),
            is_outside,
            args,
            number,
            calls,
            generated,
        };
        let mut from = Copied {
            text: &plan.text,
            // Without the braces around it.
            at: 1,
            splices: &plan.splices,
            kept: &plan.kept,
            frame: Some(&frame),
        };
        self.copy(&mut from, code_in(piece).unwrap_or_default());
        self.text.push_str(&plan.text[from.at..plan.text.len() - 1]);
        if plan.place.is_in_parentheses() || plan.needs_semicolon {
            self.add_like_last(self.text.len());
        }
        self.text.push_str(behind);
        let code = &self.text[start..];
        let first = code.len() - code.trim_start().len();
        let range = start + first..start + code.trim_end().len();
        if let Some(own) = &mut self.own {
            own.pieces.push(PlacedPiece {
                number: plan.number,
                range: range.clone(),
            });
        }
        if let Some(Source::Body(bang)) = bang_source {
            self.places.add_call(range, bang);
        }
    }
}

#[cfg(test)]
mod tests {
    use quote::ToTokens;

    use super::*;
    use crate::domain::macros::{Configured, NotExpanded};
    use crate::domain::parser::parse_program;

    /// Calls `check` with the expanded body of the first function `f`, or with its contract, and
    /// with its location in the file.
    fn with_code<T>(
        source: &str,
        is_contract: bool,
        check: impl FnOnce(&ExpandedBody, &CodeOfFn) -> T,
    ) -> T {
        let program = parse_program(source).unwrap();
        let configured = Configured::of(&program, None);
        let symbols = Symbols::of(&configured);
        let (code, _) = symbols.code_of(&configured.expanded);
        let is_it = |one: &&Placed<'_>| one.func.name == "f" && one.is_contract == is_contract;
        let placed = code.iter().find(is_it).unwrap();
        let body = symbols.expanded_body(placed).unwrap();
        let kind = match is_contract {
            true => TextKind::Contract(0),
            false => TextKind::Body,
        };
        check(&body, &CodeOfFn::new(placed, Rc::clone(&body), kind))
    }

    /// The text without the spaces.
    fn text_of(body: &ExpandedBody) -> String {
        without_spaces(&body.body.block.to_token_stream().to_string())
    }

    fn without_spaces(text: &str) -> String {
        text.split_whitespace().collect()
    }

    fn expanded(source: &str) -> String {
        with_code(source, false, |body, _| text_of(body))
    }

    fn assert_expands(rules: &str, body: &str, expected: &str) {
        let source = format!("{rules}\nfn f() {body}\n");
        assert_eq!(expanded(&source), without_spaces(expected), "{source}");
    }

    /// The positions of each token with this text, in order.
    fn positions_of(body: &ExpandedBody, text: &str) -> Vec<usize> {
        fn collect(tokens: TokenStream, text: &str, found: &mut Vec<usize>) {
            for token in tokens {
                match &token {
                    TokenTree::Group(group) => collect(group.stream(), text, found),
                    _ if token.to_string() == text => found.push(start_of(&token)),
                    _ => {}
                }
            }
        }
        let mut found = Vec::new();
        collect(body.body.block.to_token_stream(), text, &mut found);
        found
    }

    #[test]
    fn the_code_of_a_call_is_put_in_its_place() {
        for (rules, body, expected) in [
            // a statement
            ("() => { let a = 1; };", "{ m!(); a }", "{ let a = 1; a }"),
            ("() => { a() };", "{ m!(); }", "{ a(); }"),
            ("() => { a(); b() };", "{ m! {} c }", "{ a(); b(); c }"),
            ("() => {};", "{ #[allow(unused)] m!(); c }", "{ c }"),
            // the end of a block
            ("() => { let a = 1; a };", "{ m!() }", "{ let a = 1; a }"),
            ("() => { a(); };", "{ { m!() } }", "{ { a(); } }"),
            // a value
            ("() => { 1 + 2 };", "{ m!() * 3 }", "{ (1 + 2) * 3 }"),
            ("() => { 1 };", "{ let a = m!(); }", "{ let a = (1); }"),
            ("() => { -1 };", "{ g(m! {}, m![]) }", "{ g((-1), (-1)) }"),
            // a type and a pattern
            (
                "() => { u8 };",
                "{ let a: m!() = b; }",
                "{ let a: (u8) = b; }",
            ),
            (
                "() => { A | B };",
                "{ match a { m!() => 1, _ => 2 } }",
                "{ match a { (A | B) => 1, _ => 2 } }",
            ),
            // an item and a member
            (
                "() => { fn a() {} fn b() {} };",
                "{ mod n { m!(); } impl S { m! {} } }",
                "{ mod n { fn a() {} fn b() {} } impl S { fn a() {} fn b() {} } }",
            ),
            (
                "() => { fn a(); };",
                "{ trait T { m!(); } extern \"C\" { m!(); } }",
                "{ trait T { fn a(); } extern \"C\" { fn a(); } }",
            ),
            // the arguments of a macro of the standard library
            (
                "() => { 1 };",
                "{ println!(\"{}\", m!()); matches!(m!(), m!() if m!()) }",
                "{ println!(\"{}\", (1)); matches!((1), (1) if (1)) }",
            ),
            (
                "() => { a(); };",
                "{ vec![{ m!(); 1 }] }",
                "{ vec![{ a(); 1 }] }",
            ),
            // the two forms of rsfx
            (
                "($($t:tt)*) => { $($t)* };",
                "{ m!(using A = b; c) }",
                "{ let A = b; c }",
            ),
            (
                "($($t:tt)*) => { { using A = b; $($t)* } };",
                "{ a(m!(go(with |n: u8| n))) }",
                "{ a(({ let A = b; go(|n: u8| n) })) }",
            ),
            // arguments that cannot be parsed, and those that are no code
            (
                "() => { 1 };",
                "{ other!(a => m!()) }",
                "{ other!(a => (1)) }",
            ),
            (
                "() => { 1 };",
                "{ stringify!(m!()) }",
                "{ stringify!(m!()) }",
            ),
        ] {
            let rules = format!("macro_rules! m {{ {rules} }}");
            assert_expands(&rules, body, expected);
        }
    }

    #[test]
    fn the_code_of_the_calls_in_an_expansion_is_put_in_it() {
        const LOW: &str = "macro_rules! low { () => { a() }; ($e:expr) => { $e + 1 }; }\n";
        for (rules, body, expected) in [
            // The last call has the place of the one that generates it.
            ("() => { b(); low!() };", "{ m!(); c }", "{ b(); a(); c }"),
            ("() => { b(); low!() };", "{ m!() }", "{ b(); a() }"),
            ("() => { low!() };", "{ 1 + m!() }", "{ 1 + ((a())) }"),
            // An argument is used twice, and one is a call.
            (
                "($e:expr) => { ($e, $e) };",
                "{ let x = m!(b); }",
                "{ let x = ((b, b)); }",
            ),
            (
                "($e:expr) => { [$e, low!($e)] };",
                "{ let x = m!(low!(2)); }",
                "{ let x = ([(2 + 1), ((2 + 1) + 1)]); }",
            ),
            // A macro that the expansion defines is in scope after the call.
            (
                "($n:ident) => { macro_rules! $n { () => { 7 }; } };",
                "{ m!(g); let x = g!(); }",
                "{ macro_rules! g { () => { 7 }; } let x = (7); }",
            ),
        ] {
            let rules = format!("{LOW}macro_rules! m {{ {rules} }}");
            assert_expands(&rules, body, expected);
        }
    }

    #[test]
    fn a_call_stays_if_its_code_is_not_known_or_does_not_fit() {
        for (rules, body) in [
            // No rule matches, no macro of the program, and no value.
            ("macro_rules! m { (a) => { 1 }; }", "{ m!(b) }"),
            ("macro_rules! m { () => { 1 }; }", "{ other!(1) }"),
            (
                "macro_rules! m { () => { let a = 1; }; }",
                "{ let b = m!(); }",
            ),
            // It leads back to itself.
            ("macro_rules! m { () => { m!() }; }", "{ m!() }"),
            // It is not certain which macro it is one of.
            ("mod n { macro_rules! low { () => { 1 }; } }", "{ low!() }"),
            // The code of a call in it does not fit.
            (
                "macro_rules! low { () => { let a = 1; }; }\n\
                 macro_rules! m { () => { 1 + low!() }; }",
                "{ m!() }",
            ),
        ] {
            assert_expands(rules, body, body);
        }
        // Only the one that cannot be expanded stays, with its reason, and the others in its
        // arguments are replaced.
        let source = "macro_rules! one { () => { 1 }; }\n\
                      macro_rules! low { (a) => { 1 }; }\n\
                      macro_rules! m { () => { let a = 2; low!(one!()) }; }\n\
                      fn f() { m!() }\n";
        with_code(source, false, |body, _| {
            assert_eq!(text_of(body), "{leta=2;low!((1))}");
            let bang = positions_of(body, "!");
            let call = body.calls.at(bang[0]).unwrap();
            assert!(matches!(call.code, CodeOfCall::Rules(_)));
            assert!(call.is_known && call.is_certain);
        });
    }

    /// Of `low!`, only the name is known. The code around it is in the text all the same. The call in
    /// its arguments is not expanded: its first rule would match the token `1`.
    #[test]
    fn a_call_of_which_the_macro_is_not_certain_stays_in_generated_code() {
        let source = "mod n { macro_rules! low { ($e:expr) => { $e }; } }\n\
                      macro_rules! inner { (1) => { first() }; ($e:expr) => { second($e) }; }\n\
                      macro_rules! m { ($e:expr) => { a(); low!(inner!($e)) }; }\n\
                      fn f() { m!(1); }\n";
        with_code(source, false, |body, _| {
            assert_eq!(text_of(body), "{a();low!(inner!(1));}");
            let bangs = positions_of(body, "!");
            assert_eq!(bangs.len(), 2);
            for bang in bangs {
                let call = body.calls.at(bang).unwrap();
                let CodeOfCall::Rules(missing) = &call.code else {
                    panic!("it is expanded from the text");
                };
                assert_eq!(missing.why, NotExpanded::OtherMacro);
            }
        });
    }

    /// `inner!` gets the argument as one unit, which its first rule does not match. In a text, the
    /// unit would be the token `1`.
    #[test]
    fn a_fragment_is_not_matched_again() {
        let rules = |behind: &str| {
            format!(
                "macro_rules! inner {{ (1) => {{ first() }}; ($e:expr) => {{ second($e) }}; }}\n\
                 macro_rules! outer {{ ($e:expr) => {{ inner!($e){behind} }}; }}"
            )
        };
        assert_expands(&rules(""), "{ outer!(1); }", "{ second(1); }");
        let long = format!(" + \"{}\".len()", "x".repeat(MAX_ADDED));
        assert_expands(&rules(&long), "{ outer!(1); }", "{ outer!(1); }");
    }

    /// The same if no rule matches: in the text, one would.
    #[test]
    fn a_call_that_cannot_be_expanded_is_not_tried_again() {
        let source = "macro_rules! inner { (1) => { first() }; }\n\
                      macro_rules! outer { ($e:expr) => { inner!($e) }; }\n\
                      fn f() { outer!(1); }\n";
        with_code(source, false, |body, _| {
            assert_eq!(text_of(body), "{inner!(1);}");
            let bang = positions_of(body, "!")[0];
            let call = body.calls.at(bang).unwrap();
            assert!(matches!(call.code, CodeOfCall::Rules(_)));
        });
    }

    #[test]
    fn a_call_in_an_attribute_of_a_call_is_replaced_with_it() {
        let rules = "macro_rules! doc { () => { \"text\" }; }\nmacro_rules! t { () => { a() }; }";
        assert_expands(rules, "{ #[doc = doc!()] t!(); b }", "{ a(); b }");
    }

    /// The call in the place of an item is found again behind the code of the other one.
    #[test]
    fn an_item_that_is_left_stays_left_in_the_text() {
        let source = "macro_rules! doc { () => { \"text\" }; }\n\
                      macro_rules! left { (a) => {}; }\n\
                      #[doc = doc!()]\n\
                      left!(b);\n";
        let program = parse_program(source).unwrap();
        let configured = Configured::of(&program, None);
        let symbols = Symbols::of(&configured);
        let (code, _) = symbols.code_of(&configured.expanded);
        let left = code.iter().find(|one| one.unexpanded.is_some()).unwrap();
        let body = symbols.expanded_body(left).unwrap();
        assert_eq!(text_of(&body), "{#[doc=(\"text\")]left!(b);}");
        let bang = positions_of(&body, "!")[0];
        assert_ne!(Some(bang), left.unexpanded);
        let call = body.calls.at(bang).unwrap();
        assert!(matches!(call.code, CodeOfCall::Left));
    }

    #[test]
    fn a_text_that_cannot_be_parsed_is_reported() {
        let program = parse_program("fn f() { a(); }\n").unwrap();
        let configured = Configured::of(&program, None);
        let symbols = Symbols::of(&configured);
        let (code, _) = symbols.code_of(&configured.expanded);
        let placed = &code[0];
        let body = |is_unread| ExpandedBody {
            body: parse_body(&placed.func.body, 1).unwrap(),
            tokens: placed.func.body.parse().unwrap(),
            map: SourceMap {
                lines: line_starts(""),
                expanded: None,
            },
            calls: Rc::default(),
            is_unread,
            own: None,
            sites: OnceCell::new(),
            args: OnceCell::new(),
            written: OnceCell::new(),
        };
        assert_eq!(body(false).unread_warning(placed), None);
        let warning = body(true).unread_warning(placed).unwrap();
        assert!(!warning.is_error());
        assert_eq!(warning.line, 1);
        assert!(warning.message.contains("function `f`"), "{warning:?}");
    }

    #[test]
    fn the_text_has_a_maximum_size_and_nesting() {
        // Each level doubles the code.
        let mut rules = "macro_rules! m0 { () => { a(); }; }\n".to_string();
        for level in 1..=40 {
            let below = level - 1;
            rules.push_str(&format!(
                "macro_rules! m{level} {{ () => {{ m{below}!(); m{below}!(); }}; }}\n"
            ));
        }
        // The calls are taken in order, as long as there is room.
        assert_expands(
            &rules,
            "{ m1!(); m40!(); m1!(); }",
            "{ a(); a(); m40!(); a(); a(); }",
        );
        let nested = |depth: usize, inside: &str| {
            format!("{}{inside}{}", "(".repeat(depth), ")".repeat(depth))
        };
        let rules = format!(
            "macro_rules! m {{ () => {{ {} }}; }}",
            nested(MAX_NESTING - 2, "1")
        );
        let is_replaced = |body: &str| {
            let source = format!("{rules}\nfn f() {body}\n");
            !expanded(&source).contains("m!")
        };
        // With the block of the body and the parentheses around the value.
        assert!(is_replaced("{ let a = m!(); }"));
        assert!(!is_replaced("{ let a = (m!()); }"));
        // What is written deeper is read as well.
        let deeper = nested(MAX_NESTING, "1");
        assert!(is_replaced(&format!("{{ let a = (m!()); {deeper} }}")));
    }

    /// Each of these is a node in a node, up to the `1` in the innermost one.
    #[test]
    fn code_without_brackets_is_nested_as_well() {
        for link in ["a + ", "!", "& ", "a = ", "|| "] {
            assert_maximum(&|depth| format!("{}1", link.repeat(depth)));
        }
        for link in [" + 1", ".max(1)", ".a", "?", " as u8"] {
            assert_maximum(&|depth| format!("1{}", link.repeat(depth)));
        }
        // An `if` and its block are two nodes, and the `else` of one has the next one.
        assert_maximum(&|depth| format!("{}{{ 1 }}", "if a { 1 } else ".repeat(depth - 2)));
        // In arguments that cannot be parsed, the blocks count. The call is a node as well.
        assert_maximum(&|depth| format!("other!(a => {{ 1{} }})", " + 1".repeat(depth - 2)));
    }

    /// `code(depth)` has so many nodes around its innermost one. Checks that a macro with this code
    /// is replaced up to the maximum.
    fn assert_maximum(code: &dyn Fn(usize) -> String) {
        // The body and the parentheses around the value are two more.
        for (depth, is_replaced) in [(MAX_NESTING - 2, true), (MAX_NESTING - 1, false)] {
            let code = code(depth);
            let rules = format!("macro_rules! m {{ () => {{ {code} }}; }}");
            let text = expanded(&format!("{rules}\nfn f() {{ let x = m!(); }}\n"));
            assert_eq!(!text.contains("m!"), is_replaced, "{depth}: {code}");
        }
    }

    #[test]
    fn a_position_leads_to_where_the_token_is_written() {
        let source = "macro_rules! twice {
    ($e:expr) => {
        $e + rule($e)
    };
}
macro_rules! outer {
    ($e:expr) => { outer_rule($e) };
}
fn f() {
    macro_rules! own { () => { of_body() }; }
    let a = twice!(
        arg
    );
    let b = outer!(
        twice!(1)
    );
    own!();
    own!();
}
";
        with_code(source, false, |body, code| {
            let of = |name: &str| -> Vec<Location> {
                let all = positions_of(body, name).into_iter();
                all.map(|at| code.location(at)).collect()
            };
            let lines = |name: &str| -> Vec<(usize, Option<String>)> {
                let all = of(name).into_iter();
                all.map(|one| (one.line, one.macro_name)).collect()
            };
            let named = |name: &str| Some(name.to_string());
            // Both are the same place.
            assert_eq!(lines("arg"), [(12, None), (12, None)]);
            assert_eq!(of("arg")[0].place, of("arg")[1].place);
            // Those of two calls are not. `outer!` has `twice!` in its argument, where it is written.
            let rule = [(11, named("twice")), (15, named("twice"))];
            assert_eq!(lines("rule"), rule);
            assert_ne!(of("rule")[0].place, of("rule")[1].place);
            assert_eq!(lines("outer_rule"), [(14, named("outer"))]);
            // The rules of a macro of the body are one place in it, after the definition itself.
            let own = of("of_body");
            assert_eq!(own.len(), 3);
            assert_eq!((own[1].line, own[2].line), (17, 18));
            assert_eq!(own[1].macro_name, named("own"));
            assert_eq!(own[0].place, own[1].place);
            assert_eq!(own[1].place, own[2].place);
            assert!(matches!(
                own[1].place,
                (TextKind::Body, SourcePlace::Body(_))
            ));
        });
    }

    /// The first group behind each token with this text, in order.
    fn groups_behind(body: &ExpandedBody, text: &str) -> Vec<Range<usize>> {
        fn collect(tokens: TokenStream, text: &str, found: &mut Vec<Range<usize>>) {
            let mut is_behind = false;
            for token in tokens {
                if let TokenTree::Group(group) = &token {
                    if is_behind {
                        found.push(group.span().byte_range());
                    }
                    collect(group.stream(), text, found);
                }
                is_behind = token.to_string() == text;
            }
        }
        let mut found = Vec::new();
        collect(body.tokens.clone(), text, &mut found);
        found
    }

    #[test]
    fn code_leads_to_where_an_edit_of_it_is_written() {
        let written = "{
    macro_rules! own { () => { of_body(5) }; }
    let x = m!(arg(1), two - three);
    let y = pair!(-, 7);
    let z = stringify!(m!(arg(1))).len() + text!(arg(2));
    own!();
}";
        let rules = "macro_rules! m { ($a:expr, $($t:tt)*) => { $a + rule($($t)*) + $a }; }
macro_rules! pair { ($a:tt, $b:tt) => { $a $b }; }
macro_rules! text { ($e:expr) => { ($e, stringify!($e)).0 }; }\n";
        with_code(&format!("{rules}fn f() {written}\n"), false, |body, _| {
            let map = &body.map;
            let show = |range: Option<Range<usize>>| range.map(|range| &written[range]);
            let args = positions_of(body, "arg");
            let groups = groups_behind(body, "arg");
            let first = written.find("arg").unwrap();

            // A token, and its copies: the one in `stringify!` is another one, and is not code.
            assert_eq!(map.written_start(args[0]), Some(first));
            assert_eq!(map.written_start(args[1]), Some(first));
            let copies = |at| {
                let written = map.written_start(at).into_iter();
                let copies = written.flat_map(|written| map.copies_of(written).into_owned());
                copies.collect::<Vec<_>>()
            };
            assert_eq!(copies(args[0]), args[..2]);
            assert!(copies(args[2]).is_empty());
            assert_eq!(copies(args[3]), args[3..4]);
            let (open, close) = (groups[1].start, groups[1].end - 1);
            let delimiters = map.written_delimiters(open, close);
            assert_eq!(delimiters, Some((first + 3, first + 5)));

            // What the rules of a macro write, also those of a macro of the body.
            let rule = positions_of(body, "rule")[0];
            let of_body = *positions_of(body, "of_body").last().unwrap();
            for (at, group) in [
                (rule, groups_behind(body, "rule").pop().unwrap()),
                (of_body, groups_behind(body, "of_body").pop().unwrap()),
            ] {
                assert_eq!(map.written_start(at), None);
                assert_eq!(map.written_delimiters(group.start, group.end - 1), None);
            }

            // Several tokens: only if they are one after another there as well.
            let call = args[0]..groups[0].end;
            assert_eq!(show(map.written_range(&call)), Some("arg(1)"));
            let two = positions_of(body, "two")[0];
            let three = positions_of(body, "three")[0];
            let both = map.written_range(&(two..three + 5));
            assert_eq!(show(both), Some("two - three"));
            assert_eq!(map.written_range(&(args[0]..rule)), None);
            let (minus, seven) = (positions_of(body, "-")[1], positions_of(body, "7")[0]);
            assert_eq!(show(map.written_range(&(seven..seven + 1))), Some("7"));
            assert_eq!(map.written_range(&(minus..seven + 1)), None);

            // The whole code of a call is the call.
            let [value, _] = groups_behind(body, "=").try_into().unwrap();
            assert_eq!(map.written_range(&value), None);
            let expected = Some("m!(arg(1), two - three)");
            assert_eq!(show(map.written_code(&value)), expected);
            let x = positions_of(body, "x")[0];
            assert_eq!(show(map.written_up_to(x, value.start)), Some("x = "));
            assert_eq!(map.written_up_to(x, args[0]), None);
            // The first `;` is in the rules of `own!`.
            let statement = positions_of(body, "let")[0]..positions_of(body, ";")[1] + 1;
            let expected = Some("let x = m!(arg(1), two - three);");
            assert_eq!(show(map.written_code(&statement)), expected);

            // Before a statement, or before the call that generates it.
            let block = positions_of(body, "macro_rules")[0];
            let brace = body.body.block.brace_token.span.open().byte_range().start;
            assert!(brace < block);
            let own = map.written_statement(brace, statement.start).unwrap();
            assert_eq!(own.cfg_of_call, None);
            assert!(written[own.at..].starts_with("let x"));
            let called = map.written_statement(brace, of_body).unwrap();
            assert_eq!(called.cfg_of_call, Some(""));
            assert!(written[called.at..].starts_with("own!()"));
            let in_rules = groups_behind(body, "rule").pop().unwrap().start;
            assert_eq!(map.written_statement(in_rules, of_body), None);
        });
    }

    /// `(` counts as the first token in it, and `)` and `;` as the last one.
    #[test]
    fn an_added_token_counts_as_the_one_beside_it() {
        let source = "macro_rules! m { ($e:expr) => { $e.a() }; ($e:expr;) => { b($e) }; }
fn f() {
    let x = m!(
        -1 + 2
    );
    m!(3;);
}
";
        with_code(source, false, |body, code| {
            let text = text_of(body);
            assert_eq!(text, "{letx=((-1+2).a());b(3);}");
            let minus = positions_of(body, "-")[0];
            // `((-1 + 2)`
            for before in [1, 2] {
                assert_eq!(code.location(minus - before), code.location(minus));
            }
            let (three, last) = (positions_of(body, "3")[0], positions_of(body, ";")[1]);
            assert_eq!(code.location(last), code.location(three));
        });
    }

    #[test]
    fn a_token_from_the_rules_has_another_origin_for_each_call() {
        let source = "macro_rules! m { ($e:expr) => { let a = $e; }; }
fn f() {
    m!(b);
    m!(b);
}
";
        with_code(source, false, |body, _| {
            let origins = |name: &str| {
                let all = positions_of(body, name).into_iter();
                let all = all.map(|at| body.map.written(at).unwrap().origin);
                all.collect::<Vec<_>>()
            };
            let [first, second] = origins("a").try_into().unwrap();
            assert_ne!(first, second);
            assert!(!first.is_call_site());
            assert!(origins("b").iter().all(|origin| origin.is_call_site()));
        });
    }

    /// Also if another macro has the call, and if a macro of a module defines the macro.
    #[test]
    fn the_module_of_a_token_is_that_of_the_macro_with_it_in_its_rules() {
        let source = "mod low {
    macro_rules! get { ($e:expr) => { $e.in_low }; }
    pub(crate) use get;
}
macro_rules! top { ($e:expr) => { $crate::low::get!($e).in_root }; }
macro_rules! def { ($n:ident) => { macro_rules! $n { () => { by_def() }; } }; }
mod user {
    fn f() {
        macro_rules! own { () => { of_body() }; }
        top!(arg);
        own!();
        def!(made);
        made!();
    }
}
";
        with_code(source, false, |body, _| {
            let of = |name: &str| {
                let at = *positions_of(body, name).last().unwrap();
                let name = body
                    .map
                    .macro_of(at)
                    .map(|one| one.name().written().to_string());
                (name, body.map.module_of(at).map(str::to_string))
            };
            let some = |name: &str, module: &str| (Some(name.into()), Some(module.into()));
            assert_eq!(of("in_low"), some("get", "low"));
            assert_eq!(of("in_root"), some("top", ""));
            assert_eq!(of("by_def"), some("def", ""));
            assert_eq!(of("arg"), (None, None));
            assert_eq!(of("of_body"), (None, None));
        });
    }

    #[test]
    fn the_rules_of_a_macro_of_the_body_are_code_only_where_a_call_has_them() {
        let source = "fn f() {
    macro_rules! own { () => { used() }; (a) => { unused() }; }
    own!();
}
";
        with_code(source, false, |body, _| {
            let sources = body.sources_of_code();
            let is_code = |name: &str| {
                let at = positions_of(body, name)[0];
                sources.contains(&body.map.written(at).unwrap().source())
            };
            assert!(is_code("used"));
            assert!(!is_code("unused"));
        });
    }

    /// In the text, the tokens of the macro have other positions than in the body as written.
    #[test]
    fn a_call_that_stays_in_generated_code_is_one_of_the_macro_as_the_text_defines_it() {
        let source = "macro_rules! long { () => { a_long_name_that_moves_what_follows() }; }
macro_rules! def { () => { macro_rules! made { (a) => { 1 }; } }; }
fn f() {
    long!();
    macro_rules! own { (a) => { 1 }; }
    def!();
    macro_rules! top { () => { own!(b); made!(b); }; }
    top!();
}
";
        with_code(source, false, |body, _| {
            for name in ["own", "made"] {
                // The definition, the call in the rules of `top!`, and that call in the text.
                let all = positions_of(body, name);
                let (defined, called) = (all[0], *all.last().unwrap());
                let bangs = positions_of(body, "!");
                let bang = *bangs.iter().find(|bang| **bang > called).unwrap();
                let call = body.calls.at(bang).unwrap();
                assert!(matches!(call.code, CodeOfCall::Rules(_)), "{name}");
                assert_eq!(call.definition.name_at, Some(defined), "{name}");
                let local = call.local.iter().find(|one| one.name() == name).unwrap();
                assert_eq!(local.name_at, Some(defined), "{name}");
            }
        });
    }

    /// A call that is not expanded may lead to every macro that the rules of its macro name.
    #[test]
    fn the_macros_of_the_calls_that_stay_are_known() {
        let source = "macro_rules! low { () => { 1 }; }
macro_rules! mid { (a) => { low!() }; }
macro_rules! named { () => { 1 }; }
macro_rules! by_name { ($m:ident) => { $m!(a) }; }
macro_rules! other { () => { 1 }; }
fn f() {
    other!();
    mid!(b);
    by_name!(named);
}
";
        let program = parse_program(source).unwrap();
        let configured = Configured::of(&program, None);
        let symbols = Symbols::of(&configured);
        let (code, _) = symbols.code_of(&configured.expanded);
        let body = symbols.expanded_body(&code[0]).unwrap();
        let macros = symbols.macros_of_calls(&body, "");
        let names: BTreeSet<&str> = macros.iter().map(|one| one.name().written()).collect();
        assert_eq!(names, BTreeSet::from(["low", "mid", "named"]));
    }

    /// A body with the syntax of rsfx, and a contract.
    #[test]
    fn a_body_with_the_syntax_of_rsfx_and_a_contract_are_expanded() {
        let source = "macro_rules! one { () => { 1u32 }; }
fn f(n: u32) -> u32
ensures result >= one!()
{
    let a = one!();
    using mut Store = store(one!());
    run(with |s| one!())
}
";
        with_code(source, false, |body, _| {
            let [using] = body.body.usings.values().collect::<Vec<_>>()[..] else {
                panic!("one `using`");
            };
            assert!(using.name == "Store" && using.is_mut);
            assert_eq!(body.body.with_closures.len(), 1);
            let text = text_of(body);
            assert_eq!(
                text,
                "{leta=(1u32);letmutStore=store((1u32));run(|s|(1u32))}"
            );
        });
        let contract = with_code(source, true, |body, _| text_of(body));
        assert_eq!(contract, "{result>=(1u32)}");
    }

    /// Code that is too deep for the text of a body, after another operand.
    fn long_sum() -> String {
        " + 1".repeat(MAX_NESTING + 10)
    }

    /// The position of the first call of this macro that stays in a text.
    fn staying_call(code: &ExpandedBody, name: &str) -> usize {
        let mut found = None;
        visit_calls(code.tokens.clone(), &mut |call| {
            let macro_of = code
                .calls
                .at(call.bang)
                .map(|own| own.definition.name().written());
            if found.is_none() && macro_of == Some(name) {
                found = Some(call.bang);
            }
            Arguments::Read
        });
        found.unwrap()
    }

    /// The text of that call.
    fn text_of_call(symbols: &Symbols, code: &CodeOfFn, name: &str) -> CodeOfFn {
        let bang = staying_call(code.code(), name);
        let text = symbols.text_of_call(code.code(), bang, 100, "");
        code.of_call(text.unwrap())
    }

    /// Calls `check` with the body of the first function `f`, and the text of the call of this macro
    /// that stays there.
    fn with_call(source: &str, name: &str, check: impl FnOnce(&Symbols, &CodeOfFn, &CodeOfFn)) {
        let program = parse_program(source).unwrap();
        let configured = Configured::of(&program, None);
        let symbols = Symbols::of(&configured);
        let (code, _) = symbols.code_of(&configured.expanded);
        let placed = code.iter().find(|one| one.func.name == "f").unwrap();
        let body = symbols.expanded_body(placed).unwrap();
        let body = CodeOfFn::new(placed, body, TextKind::Body);
        check(&symbols, &body, &text_of_call(&symbols, &body, name));
    }

    fn tokens_of(code: &CodeOfFn) -> String {
        without_spaces(&code.code().tokens.to_string())
    }

    /// The second call of `one!` is equal to the first one, and `low!` is too deep.
    #[test]
    fn the_text_of_a_call_has_each_piece_that_fits_once() {
        let long = long_sum();
        let source = format!(
            "macro_rules! one {{ () => {{ 1 }}; }}
macro_rules! low {{ () => {{ 2{long}{long} }}; }}
macro_rules! deep {{ ($e:expr) => {{ [low!(), one!(), $e, one!()] }}; }}
fn f(a: u32) -> [u32; 4] {{ deep!(a) }}
"
        );
        with_call(&source, "deep", |symbols, _, deep| {
            assert_eq!(tokens_of(deep), "{[low!(),(1),a,one!()]}");
            let low = text_of_call(symbols, deep, "low");
            assert_eq!(
                tokens_of(&low),
                without_spaces(&format!("{{ (2{long}{long}) }}"))
            );
            assert_eq!(tokens_of(&text_of_call(symbols, deep, "one")), "{(1)}");
        });
    }

    #[test]
    fn the_text_of_a_call_has_the_syntax_of_its_place() {
        let pattern = "A::<{ 1LONG }>(ref a)";
        for (code, body, expected) in [
            (
                "let a = 1LONG;",
                "{ m!(); c }",
                "{ let a = 1LONG; }".to_string(),
            ),
            ("1LONG", "{ m!() }", "{ 1LONG }".to_string()),
            ("1LONG", "{ let a = m!(); }", "{ (1LONG) }".to_string()),
            (
                "[u8; 1LONG]",
                "{ let a: m!() = b; }",
                "{ let _: ([u8; 1LONG]); }".to_string(),
            ),
            (
                pattern,
                "{ let m!() = b; }",
                format!("{{ let ({pattern}); }}"),
            ),
            (
                "fn a() { 1LONG; }",
                "{ mod n { m!(); } }",
                "{ fn a() { 1LONG; } }".to_string(),
            ),
            (
                "fn a() { 1LONG; }",
                "{ impl S { m! {} } }",
                "{ impl Self { fn a() { 1LONG; } } }".to_string(),
            ),
            (
                "fn a() { 1LONG; }",
                "{ trait T { m!(); } }",
                "{ trait Members { fn a() { 1LONG; } } }".to_string(),
            ),
            (
                "fn a(b: [u8; 1LONG]);",
                "{ extern \"C\" { m!(); } }",
                "{ extern \"C\" { fn a(b: [u8; 1LONG]); } }".to_string(),
            ),
            // In arguments that cannot be parsed, the place is not known.
            (
                "let a = 1LONG; a",
                "{ other!(a => m!()) }",
                "{ let a = 1LONG; a }".to_string(),
            ),
            (
                "Vec<[u8; 1LONG]>",
                "{ other!(a => m!()) }",
                "{ let _: (Vec<[u8; 1LONG]>); }".to_string(),
            ),
            (
                pattern,
                "{ other!(a => m!()) }",
                format!("{{ let ({pattern}); }}"),
            ),
        ] {
            let source = format!("macro_rules! m {{ () => {{ {code} }}; }}\nfn f() {body}\n");
            let source = source.replace("LONG", &long_sum());
            with_call(&source, "m", |_, _, text| {
                let expected = expected.replace("LONG", &long_sum());
                assert_eq!(tokens_of(text), without_spaces(&expected), "{source}");
                assert!(!matches!(text.code().root(), Root::Tokens(_)), "{source}");
            });
        }
    }

    #[test]
    fn code_that_cannot_be_parsed_in_any_place_has_only_its_tokens() {
        let source = "macro_rules! m { () => { => 1 }; }\nfn f() { other!(a => m!()) }\n";
        with_call(source, "m", |_, _, text| {
            assert_eq!(tokens_of(text), "{=>1}");
            assert!(matches!(text.code().root(), Root::Tokens(_)));
        });
    }

    /// The line and the macro are the same as for a call whose code is in the text of the body.
    #[test]
    fn a_position_in_the_text_of_a_call_leads_to_where_the_token_is_written() {
        let source = format!(
            "macro_rules! one {{ () => {{ 7 }}; }}
macro_rules! deep {{ ($e:expr) => {{ [one!(), $e, one!(), 2{}] }}; }}
fn f(arg: u32) -> [u32; 4] {{
    macro_rules! own {{ () => {{ 9 }}; }}
    deep!([
        arg,
        own!()
    ])
}}
",
            long_sum()
        );
        with_call(&source, "deep", |symbols, body, deep| {
            let location = |code: &CodeOfFn, token: &str| {
                let at = positions_of(code.code(), token)[0];
                code.location(at)
            };
            let shown = |code: &CodeOfFn, token: &str| {
                let location = location(code, token);
                (location.line, location.macro_name)
            };
            let in_rules = Some("deep".to_string());
            assert_eq!(shown(deep, "arg"), (6, None));
            assert_eq!(location(deep, "arg").place, location(body, "arg").place);
            assert_eq!(shown(deep, "2"), (5, in_rules.clone()));
            // `own!` is written in the argument, so it is the call that is named.
            assert_eq!(shown(deep, "9"), (7, Some("own".to_string())));
            // The first call is in the text, and the second one has a text of its own.
            assert_eq!(shown(deep, "7"), (5, in_rules.clone()));
            let one = text_of_call(symbols, deep, "one");
            assert_eq!(shown(&one, "7"), (5, in_rules));
        });
    }

    /// A variable of the macro is not taken for the one that the same rules declare in the text
    /// with the call.
    #[test]
    fn a_token_from_the_rules_has_another_origin_in_the_text_of_a_call() {
        let source = format!(
            "macro_rules! m {{ (a) => {{ let t = 1; }}; (b) => {{{{ let t = 2; t{} }}}}; }}
fn f() -> u32 {{ m!(a); m!(b) }}
",
            long_sum()
        );
        with_call(&source, "m", |_, body, text| {
            let origin = |code: &CodeOfFn| {
                let at = positions_of(code.code(), "t")[0];
                code.code().map.written(at).unwrap().origin
            };
            assert!(!origin(body).is_call_site());
            assert!(!origin(text).is_call_site());
            assert_ne!(origin(body), origin(text));
        });
    }

    #[test]
    fn functions_with_the_same_text_share_the_body_and_have_their_own_lines() {
        let source = "macro_rules! one { () => { 1 }; }
fn f() { one!(); }
fn g() { one!(); }
";
        let program = parse_program(source).unwrap();
        let configured = Configured::of(&program, None);
        let symbols = Symbols::of(&configured);
        let (code, _) = symbols.code_of(&configured.expanded);
        let [f, g] = &code[..] else {
            panic!("two functions");
        };
        let bodies = [f, g].map(|placed| symbols.expanded_body(placed).unwrap());
        assert!(Rc::ptr_eq(&bodies[0], &bodies[1]));
        let at = positions_of(&bodies[0], "1")[0];
        let lines = [f, g].map(|placed| {
            let code = CodeOfFn::new(placed, Rc::clone(&bodies[0]), TextKind::Body);
            code.location(at).line
        });
        assert_eq!(lines, [2, 3]);
    }
}
