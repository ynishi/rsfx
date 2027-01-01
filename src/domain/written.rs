//! Which code of an [`ExpandedBody`](crate::domain::expanded_body::ExpandedBody) stands in the body as
//! it is written, and where. Only there can an edit of the generated Rust be made: `rustc` expands
//! the macros itself, and the rules of a macro are not edited for one of its calls.
//!
//! ```text
//! body as written   m!(put(1)) + n!()                                  tokens, calls, statements
//! its text           (put(1) + 2)  +  (3)
//! of the body         ------       -                                   arguments
//! code of a call     ------------     ---                              calls
//! ```
//!
//! A range of the text is one of the body if the body has the same tokens one after another. The code
//! of a call that is written in the body may count as that call ([`Places::code`]).
//! [`SourceMap`](crate::domain::expanded_body::SourceMap) asks this module, and answers for a body
//! without any code of a macro itself.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

use proc_macro2::{TokenStream, TokenTree};
use syn::spanned::Spanned;
use syn::visit::{self, Visit};

use crate::domain::body::{Body, take_blocks};
use crate::domain::cfg;
use crate::domain::expanded_body::{call_at, start_of};
use crate::domain::macro_args::{macro_args, matches_args, takes_pattern};
use crate::domain::macros::{BodyCalls, DEFINITION_LEN, local_definition};
use crate::domain::symbols::names_of;

/// The body as written.
#[derive(Default)]
struct WrittenBody {
    /// The end of each token, by its start. A `(..)` is a token as well as those in it. The tokens
    /// in the rules of a `macro_rules!` are not among them.
    tokens: BTreeMap<usize, usize>,
    /// The macro calls, by the position of their `!`.
    calls: BTreeMap<usize, Range<usize>>,
    /// The rules of each `macro_rules!`, by the position of their opening delimiter.
    rules: BTreeMap<usize, usize>,
    /// The statements, by their start, also those in the arguments of a call.
    statements: BTreeMap<usize, Statement>,
}

struct Statement {
    end: usize,
    /// The position of the `{` of its block.
    block: usize,
    /// Its `#[cfg(..)]`s.
    cfg: String,
}

impl WrittenBody {
    fn of(body: &Body, tokens: TokenStream) -> Self {
        let mut written = Self::default();
        written.read(tokens);
        written.visit_block(&body.block);
        written
    }

    fn read(&mut self, tokens: TokenStream) {
        let tokens: Vec<TokenTree> = tokens.into_iter().collect();
        for (at, token) in tokens.iter().enumerate() {
            let range = token.span().byte_range();
            self.tokens.insert(range.start, range.end);
            if let Some(call) = call_at(&tokens, at) {
                self.calls.insert(call.bang, call.range);
            }
            let TokenTree::Group(group) = token else {
                continue;
            };
            let defined = (at + 1).checked_sub(DEFINITION_LEN);
            if defined.is_some_and(|from| local_definition(&tokens[from..]).is_some()) {
                self.rules.insert(range.start, range.end);
            } else {
                self.read(group.stream());
            }
        }
    }

    fn is_in_rules(&self, at: usize) -> bool {
        let before = self.rules.range(..at).next_back();
        before.is_some_and(|(_, end)| at < *end)
    }

    /// The start of the first token at this position or behind it.
    fn next(&self, at: usize) -> usize {
        let next = self.tokens.range(at..).next();
        next.map_or(usize::MAX, |(start, _)| *start)
    }
}

impl<'ast> Visit<'ast> for WrittenBody {
    fn visit_block(&mut self, block: &'ast syn::Block) {
        let brace = block.brace_token.span.open().byte_range().start;
        for stmt in &block.stmts {
            let range = stmt.span().byte_range();
            let statement = Statement {
                end: range.end,
                block: brace,
                cfg: cfg::text_of(&cfg::attrs_of(stmt)),
            };
            self.statements.insert(range.start, statement);
        }
        visit::visit_block(self, block);
    }

    fn visit_item_macro(&mut self, call: &'ast syn::ItemMacro) {
        if call.ident.is_none() {
            self.visit_macro(&call.mac);
        }
    }

    /// Reads the arguments.
    fn visit_macro(&mut self, call: &'ast syn::Macro) {
        let name = names_of(&call.path).pop().unwrap_or_default();
        let args = match takes_pattern(&name) {
            true => matches_args(call).map(|args| {
                let guard = args.guard.into_iter();
                std::iter::once(args.value).chain(guard).collect()
            }),
            false => macro_args(&name, call),
        };
        let args: Option<Vec<syn::Expr>> = args;
        match &args {
            Some(args) => args.iter().for_each(|arg| self.visit_expr(arg)),
            None => {
                let mut blocks = Vec::new();
                take_blocks(call.tokens.clone(), &mut blocks);
                blocks.iter().for_each(|block| self.visit_block(block));
            }
        }
    }
}

/// A token of the text that is one of the body, outside of the rules of a macro.
struct Argument {
    written: usize,
    /// Its end in the text.
    end: usize,
}

/// The code in the text of a call that is written in the body.
struct CallCode {
    /// Its end in the text.
    end: usize,
    /// The call, without the `;` behind it.
    written: Range<usize>,
}

/// Where a statement can be inserted before one of the text.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StatementPlace<'m> {
    pub at: usize,
    /// The `#[cfg(..)]`s of the statement of the body with the call that generates this one (`None`:
    /// the body has the same statement there).
    pub cfg_of_call: Option<&'m str>,
}

/// The code of the text that the body has as well.
#[derive(Default)]
pub struct Places {
    body: WrittenBody,
    /// By their position in the text.
    arguments: BTreeMap<usize, Argument>,
    /// The start of each of them, by its end.
    ends: BTreeMap<usize, usize>,
    /// By the position of the code in the text. Of several at one position, the innermost first.
    calls: BTreeMap<usize, Vec<CallCode>>,
    /// The start of every token of the text.
    starts: BTreeSet<usize>,
    /// The positions in the code of the text of each token of the body.
    copies: BTreeMap<usize, Vec<usize>>,
}

/// The end of a range of the body.
struct Followed {
    /// The start of the token behind it.
    next: usize,
    /// Its end, if its last part is a call.
    call_end: Option<usize>,
}

impl Places {
    pub fn new(body: &Body, tokens: TokenStream) -> Self {
        Self {
            body: WrittenBody::of(body, tokens),
            ..Self::default()
        }
    }

    /// Adds a token of the text that is at `written` in the body, also in the rules of a macro.
    pub fn add_token(&mut self, range: Range<usize>, written: usize) {
        if self.body.is_in_rules(written) {
            return;
        }
        let end = range.end;
        self.arguments
            .insert(range.start, Argument { written, end });
        self.ends.insert(end, range.start);
    }

    /// Adds the code of a call whose `!` is at `bang` in the body. Those of the calls among its
    /// arguments are added before it.
    pub fn add_call(&mut self, code: Range<usize>, bang: usize) {
        let Some(written) = self.body.calls.get(&bang) else {
            return;
        };
        if !code.is_empty() {
            let call = CallCode {
                end: code.end,
                written: written.clone(),
            };
            self.calls.entry(code.start).or_default().push(call);
        }
    }

    /// Reads the whole text, once every token and every call was added. `calls` are those in it.
    pub fn read_text(&mut self, tokens: TokenStream, calls: &BodyCalls) {
        self.read_tokens(tokens, calls, true);
    }

    fn read_tokens(&mut self, tokens: TokenStream, calls: &BodyCalls, is_code: bool) {
        let tokens: Vec<TokenTree> = tokens.into_iter().collect();
        // The groups whose tokens are no code.
        let mut rules = None;
        let mut no_code = None;
        for (at, token) in tokens.iter().enumerate() {
            let start = start_of(token);
            self.starts.insert(start);
            if is_code && let Some(argument) = self.arguments.get(&start) {
                self.copies.entry(argument.written).or_default().push(start);
            }
            if local_definition(&tokens[at..]).is_some() {
                rules = Some(at + DEFINITION_LEN - 1);
            }
            if call_at(&tokens, at).is_some_and(|call| calls.takes_no_code(call.bang)) {
                no_code = Some(at + 1);
            }
            if let TokenTree::Group(group) = token {
                let is_code = is_code && rules != Some(at) && no_code != Some(at);
                self.read_tokens(group.stream(), calls, is_code);
            }
        }
    }

    /// The token at this position, if the body has it.
    pub fn token(&self, at: usize) -> Option<Range<usize>> {
        let written = self.arguments.get(&at)?.written;
        Some(written..*self.body.tokens.get(&written)?)
    }

    /// The same tokens in the body.
    pub fn range(&self, range: &Range<usize>) -> Option<Range<usize>> {
        let start = self.arguments.get(&range.start)?.written;
        self.follow(range, start, false)?;
        Some(start..self.token(*self.ends.get(&range.end)?)?.end)
    }

    /// The same code in the body, where the code of a call counts as the call.
    pub fn code(&self, range: &Range<usize>) -> Option<Range<usize>> {
        self.starts_of(range.start).find_map(|start| {
            let followed = self.follow(range, start, true)?;
            let end = match followed.call_end {
                Some(end) => end,
                None => self.token(*self.ends.get(&range.end)?)?.end,
            };
            Some(start..end)
        })
    }

    /// The tokens of the body from the one at `start` up to the one at `next`, or up to the call
    /// whose code starts there.
    pub fn up_to(&self, start: usize, next: usize) -> Option<Range<usize>> {
        let from = self.arguments.get(&start)?.written;
        let followed = self.follow(&(start..next), from, false)?;
        let is_next = |at: usize| at == followed.next;
        self.starts_of(next)
            .any(is_next)
            .then_some(from..followed.next)
    }

    /// Where the code at this position may start in the body: the token, and each call that
    /// generates it.
    fn starts_of(&self, at: usize) -> impl Iterator<Item = usize> {
        let token = self.arguments.get(&at).map(|one| one.written);
        let calls = self.calls.get(&at).into_iter().flatten();
        token
            .into_iter()
            .chain(calls.map(|call| call.written.start))
    }

    /// Follows the tokens of a range of the text in the body, where the first one is at `start`
    /// (`None`: the body has other ones, or has them in another place).
    fn follow(&self, range: &Range<usize>, start: usize, has_calls: bool) -> Option<Followed> {
        let mut at = range.start;
        let mut next = start;
        let mut call_end = None;
        while at < range.end {
            let (end, written_end);
            match self.arguments.get(&at) {
                Some(argument) if argument.written == next => {
                    call_end = None;
                    (end, written_end) = match self.body.rules.get(&next) {
                        Some(rules_end) => (argument.end, *rules_end),
                        None => (at + 1, next + 1),
                    };
                }
                _ => {
                    let mut calls = self.calls.get(&at)?.iter().filter(|_| has_calls);
                    let call =
                        calls.find(|call| call.written.start == next && call.end <= range.end)?;
                    call_end = (call.end == range.end).then_some(call.written.end);
                    (end, written_end) = (call.end, call.written.end);
                }
            }
            at = self
                .starts
                .range(end..)
                .next()
                .copied()
                .unwrap_or(usize::MAX);
            next = self.body.next(written_end);
        }
        Some(Followed { next, call_end })
    }

    /// Where a statement can be inserted before the one at `at` in the text, in the block whose `{`
    /// is at `block`. `call` is the position in the body of the call that generates it.
    pub fn statement(&self, block: usize, at: usize, call: usize) -> Option<StatementPlace<'_>> {
        let own = self.arguments.get(&at).map(|one| one.written);
        if let Some(own) = own.filter(|own| self.body.statements.contains_key(own)) {
            return Some(StatementPlace {
                at: own,
                cfg_of_call: None,
            });
        }
        let block = self.arguments.get(&block)?.written;
        let call = own.unwrap_or(call);
        let mut before = self.body.statements.range(..=call).rev();
        let (at, statement) = before.find(|(_, one)| one.block == block && call < one.end)?;
        Some(StatementPlace {
            at: *at,
            cfg_of_call: Some(&statement.cfg),
        })
    }

    /// Where a statement can be inserted at the start of the block whose `{` is at this position.
    pub fn block_start(&self, brace: usize) -> Option<usize> {
        let block = self.token(brace)?;
        Some(self.body.next(block.start + 1).min(block.end - 1))
    }

    /// The positions of the same token of the body in the code of the text. Those in the rules of a
    /// macro, and in arguments that are not code, are none.
    pub fn copies(&self, at: usize) -> &[usize] {
        let written = self.arguments.get(&at).map(|one| one.written);
        let copies = written.and_then(|written| self.copies.get(&written));
        copies.map_or(&[], Vec::as_slice)
    }
}
