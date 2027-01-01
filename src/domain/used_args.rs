//! What the expansion of a macro call has of the arguments of the call, and so which of the code
//! among them counts where it is written.
//!
//! In an [`ExpandedBody`](crate::domain::expanded_body::ExpandedBody), the code of most calls stands
//! in their place, and an argument is there as often as the macro uses it. Only for a call that stays
//! in the text, [`CodeReader`](crate::domain::macro_code::CodeReader) reads the arguments where they
//! are written, and what the expansion has of them tells which count:
//!
//! ```text
//! call that stays --> its expansion --> a token of the rules     --> checked in the expansion
//!     |                            \--> a token of the arguments
//!     |                                   refers to something else --> checked in the expansion
//!     |                                   refers to the same       --> a mark in UsedArgs
//!     |                                                                  |
//!     \--> the arguments, where they are written <-----------------------/  only what has a mark
//!                                                                           counts
//! call that cannot be expanded --> all the rules, and all the arguments, are checked
//! ```
//!
//! If it is not certain which macro a call is one of, its arguments count as those of a call that
//! cannot be expanded: another macro of the name may keep what this one drops.
//!
//! [`CodeReader`](crate::domain::macro_code::CodeReader) decides what a name in the expansion refers
//! to and makes the marks. [`Counted`] applies them. An argument without a mark counts as absent: it
//! has no effect, is no exit from the function, and consumes no linear value.
//!
//! ## Types
//!
//! A name without a mark may still be in the expansion and refer to something else there, such as a
//! variable of the macro. The code around it that does count has the types of the expansion:
//!
//! ```text
//! macro_rules! m { ($x:ident, $e:expr) => {{ let $x = 5u32; $e }}; }
//! m!(t, { let x = t; x + 1 })      `t` is the `5u32` of the macro, so `x` is a `u32`, whatever
//!                                  type the `t` around the call has
//! ```
//!
//! [`OtherNames`] has these names and types. [`flow`](crate::domain::flow) infers the types in the
//! body again with them.
//!
//! ## A call among the arguments of another one
//!
//! [`Counted::within`] decides what counts among the arguments of the inner call:
//!
//! ```text
//! around the call   the call                                  among its arguments
//! everything        as written, or cannot be expanded         everything
//! everything        takes no code (`stringify!`)              nothing
//! everything        expanded                                  what its expansion has
//! some              as written, or takes no code              the same
//! some, the call    expanded                                  what either expansion has
//!   has a mark      cannot be expanded                        everything
//! some, without     any                                       the same: the outer expansion does
//!   a mark                                                    not have this call, or has its code
//! ```

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use std::rc::Rc;

use proc_macro2::{Span, TokenStream};
use quote::ToTokens;
use syn::spanned::Spanned;
use syn::visit_mut::{self, VisitMut};
use syn::{Expr, Item, Stmt};

use crate::domain::macro_code::is_same_type;
use crate::domain::symbols::Ty;

/// What the expansion of a macro call has of the arguments, by their position in the body.
#[derive(Debug, Default)]
pub(crate) struct UsedArgs {
    /// The first token of each path and macro call, and the name of each method, that refers in
    /// the expansion to the same as where the call is.
    items: BTreeSet<usize>,
    /// The names that refer in the expansion to the same variable as where the call is.
    variables: BTreeSet<usize>,
    /// Every token that is in the expansion as code.
    tokens: BTreeSet<usize>,
    /// What refers in the expansion to something else.
    others: OtherNames,
}

/// The names among the arguments of macro calls that refer in the expansions to something else than
/// where they are written, and the types that the arguments have in these expansions. The positions
/// are those in the body.
#[derive(Debug, Clone, Default)]
pub(crate) struct OtherNames {
    /// The first token of each path that refers to another item, or to none where it is written.
    items: BTreeSet<usize>,
    /// The names that refer to a variable in the expansion.
    variables: BTreeSet<usize>,
    /// Every token of the arguments.
    tokens: BTreeSet<usize>,
    /// The type of each expression whose type is known in an expansion, by the positions of its
    /// first and its last token. That of a group is where it opens.
    types: BTreeMap<(usize, usize), Ty>,
}

impl OtherNames {
    /// Whether no argument has a name that refers to something else.
    pub(crate) fn is_empty(&self) -> bool {
        self.tokens.is_empty()
    }

    /// Whether the name at this position refers to a variable of the expansion.
    pub(crate) fn has_variable(&self, at: usize) -> bool {
        self.variables.contains(&at)
    }

    /// Whether the path that starts at this position refers to something else in the expansion.
    pub(crate) fn has_path(&self, at: usize) -> bool {
        self.items.contains(&at) || self.variables.contains(&at)
    }

    /// Adds those of another call.
    pub(crate) fn add(&mut self, other: Self) {
        self.items.extend(other.items);
        self.variables.extend(other.variables);
        self.tokens.extend(other.tokens);
        self.types.extend(other.types);
    }

    /// The first and the last token of the code in this range (`None`: it does not start among the
    /// arguments).
    fn ends(&self, range: Range<usize>) -> Option<(usize, usize)> {
        let mut all = self.tokens.range(range.clone());
        let first = all.next().filter(|first| **first == range.start)?;
        Some((*first, *all.next_back().unwrap_or(first)))
    }

    /// The type that an expression has in the expansion, if that may be another one than where it is
    /// written (`Some(None)`: it is not known).
    pub(crate) fn type_of(&self, expr: &Expr) -> Option<Option<Ty>> {
        let ends = self.ends(expr.span().byte_range())?;
        if let Some(ty) = self.types.get(&ends) {
            return Some(Some(ty.clone()));
        }
        self.names(expr).then_some(None)
    }

    /// Whether what the expression names, calls or constructs is something else in the expansion.
    fn names(&self, expr: &Expr) -> bool {
        match expr {
            Expr::Path(path) => self.has_path(start_of_path(path.qself.as_ref(), &path.path)),
            Expr::Struct(literal) => {
                self.has_path(start_of_path(literal.qself.as_ref(), &literal.path))
            }
            Expr::Call(call) => self.names(&call.func),
            Expr::Paren(inner) => self.names(&inner.expr),
            Expr::Group(inner) => self.names(&inner.expr),
            _ => false,
        }
    }

    /// Whether these types, inferred where the expressions are written, are not those in the
    /// expansion.
    pub(crate) fn differs_from<'t>(
        &self,
        written: impl Iterator<Item = (Range<usize>, &'t Ty)>,
    ) -> bool {
        if !self.items.is_empty() {
            return true;
        }
        let mut same = 0;
        for (range, ty) in written {
            let Some(ends) = self.ends(range) else {
                continue;
            };
            match self.types.get(&ends) {
                Some(there) if is_same_type(there, ty) => same += 1,
                Some(_) => return true,
                None if self.variables.contains(&ends.0) => return true,
                None => {}
            }
        }
        same < self.types.len()
    }
}

impl UsedArgs {
    pub(crate) fn add_item(&mut self, at: usize) {
        self.items.insert(at);
    }

    pub(crate) fn add_variable(&mut self, at: usize) {
        self.variables.insert(at);
    }

    pub(crate) fn add_token(&mut self, at: usize) {
        self.tokens.insert(at);
    }

    /// Adds a path that refers to another item in the expansion.
    pub(crate) fn add_other_item(&mut self, at: usize) {
        self.others.items.insert(at);
    }

    /// Adds a name that refers in the expansion to another variable, or to one only there.
    pub(crate) fn add_other_variable(&mut self, at: usize) {
        self.others.variables.insert(at);
    }

    /// Whether a name refers to something else.
    pub(crate) fn has_others(&self) -> bool {
        !self.others.items.is_empty() || !self.others.variables.is_empty()
    }

    /// Sets the types that the arguments, with the tokens at `args`, have in the expansion.
    pub(crate) fn set_types(&mut self, args: &[usize], types: BTreeMap<(usize, usize), Ty>) {
        self.others.tokens = args.iter().copied().collect();
        self.others.types = types;
    }

    /// Takes what refers to something else.
    pub(crate) fn take_others(&mut self) -> OtherNames {
        std::mem::take(&mut self.others)
    }

    /// Adds a token of which it is not known what becomes of it.
    pub(crate) fn add_unknown(&mut self, at: usize) {
        self.add_item(at);
        self.add_variable(at);
        self.add_token(at);
    }
}

/// Which code counts where it is written.
#[derive(Debug, Clone, Default)]
pub(crate) enum Counted {
    #[default]
    All,
    /// Among the arguments of a call that was expanded: what one of these expansions has.
    Only(Vec<Rc<UsedArgs>>),
}

/// What a call does with its arguments.
#[derive(Debug)]
pub(crate) enum CallArgs {
    /// A macro of the standard library, or one of which nothing is known. So is a call that does not
    /// count: its code was read where the expansion around it has it.
    AsWritten,
    NotCode,
    Expanded(UsedArgs),
    /// A macro of the body or of the program that cannot be expanded. So is a call that was expanded
    /// as one of such a macro, but may be one of another macro of the name.
    NotExpanded,
}

impl Counted {
    fn is_any(&self, has: impl Fn(&UsedArgs) -> bool) -> bool {
        match self {
            Self::All => true,
            Self::Only(all) => all.iter().any(|used| has(used)),
        }
    }

    /// Whether the path, the macro call or the method at this position counts.
    pub(crate) fn item(&self, at: usize) -> bool {
        self.is_any(|used| used.items.contains(&at))
    }

    /// Whether the name at this position counts as that of a variable.
    pub(crate) fn variable(&self, at: usize) -> bool {
        self.is_any(|used| used.variables.contains(&at))
    }

    fn token(&self, span: Span) -> bool {
        self.is_any(|used| used.tokens.contains(&span.byte_range().start))
    }

    /// Whether a token in this range counts.
    fn any_token(&self, range: Range<usize>) -> bool {
        !range.is_empty() && self.is_any(|used| used.tokens.range(range.clone()).next().is_some())
    }

    /// What counts among the arguments of a call that is itself in this code, with its path at
    /// `call_at`.
    pub(crate) fn within(&self, call_at: usize, args: CallArgs) -> Self {
        match (self, args) {
            (Self::All, CallArgs::AsWritten | CallArgs::NotExpanded) => Self::All,
            (Self::All, CallArgs::NotCode) => Self::Only(Vec::new()),
            (Self::All, CallArgs::Expanded(used)) => Self::Only(vec![Rc::new(used)]),
            (Self::Only(all), CallArgs::Expanded(used)) if self.item(call_at) => {
                let all = all.iter().cloned().chain([Rc::new(used)]);
                Self::Only(all.collect())
            }
            (Self::Only(_), CallArgs::NotExpanded) if self.item(call_at) => Self::All,
            (Self::Only(_), _) => self.clone(),
        }
    }

    /// The expression with each part that does not count replaced by [`Expr::Verbatim`], which has
    /// the tokens of that part. So every other part keeps its position, line and span.
    pub(crate) fn part_of(&self, mut expr: Expr) -> Expr {
        if let Self::Only(_) = self {
            Part(self).visit_expr_mut(&mut expr);
        }
        expr
    }
}

/// The position by which the marks have a path.
pub(crate) fn start_of_path(qself: Option<&syn::QSelf>, path: &syn::Path) -> usize {
    let first = path.segments.first().map(|first| first.ident.span());
    let start = qself.map(|of| of.lt_token.span()).or(first);
    start.map_or(0, |start| start.byte_range().start)
}

/// Replaces what does not count in the code that it visits.
struct Part<'c>(&'c Counted);

impl Part<'_> {
    fn has(&self, code: &impl ToTokens) -> bool {
        self.0.any_token(code.span().byte_range())
    }

    /// Whether the expression itself counts, and not only what is in it.
    fn has_own(&self, expr: &Expr) -> bool {
        let counted = self.0;
        match expr {
            Expr::Path(path) => {
                let at = start_of_path(path.qself.as_ref(), &path.path);
                counted.item(at) || counted.variable(at)
            }
            Expr::Struct(literal) => {
                counted.item(start_of_path(literal.qself.as_ref(), &literal.path))
            }
            Expr::MethodCall(call) => counted.item(call.method.span().byte_range().start),
            Expr::Return(leave) => counted.token(leave.return_token.span),
            Expr::Break(leave) => counted.token(leave.break_token.span),
            Expr::Try(inner) => counted.token(inner.question_token.span),
            Expr::Await(wait) => counted.token(wait.await_token.span),
            Expr::Closure(closure) => counted.token(closure.or1_token.span),
            _ => true,
        }
    }
}

/// The parts of an expression that does not itself count.
fn parts_of(expr: Expr) -> Vec<Expr> {
    match expr {
        Expr::Struct(literal) => {
            let fields = literal.fields.into_iter().map(|field| field.expr);
            fields.chain(literal.rest.map(|rest| *rest)).collect()
        }
        Expr::MethodCall(call) => std::iter::once(*call.receiver).chain(call.args).collect(),
        Expr::Return(leave) => leave.expr.map(|value| *value).into_iter().collect(),
        Expr::Break(leave) => leave.expr.map(|value| *value).into_iter().collect(),
        Expr::Try(inner) => vec![*inner.expr],
        Expr::Await(wait) => vec![*wait.base],
        Expr::Closure(closure) => vec![*closure.body],
        _ => Vec::new(),
    }
}

/// These expressions, one after the other, in the place of the expression with the tokens `whole`: a
/// call of nothing that is known.
fn only(parts: Vec<Expr>, whole: TokenStream, span: Span) -> Expr {
    let func = Expr::Verbatim(whole);
    if parts.is_empty() {
        return func;
    }
    Expr::Call(syn::ExprCall {
        attrs: Vec::new(),
        func: Box::new(func),
        paren_token: syn::token::Paren(span),
        args: parts.into_iter().collect(),
    })
}

impl VisitMut for Part<'_> {
    fn visit_expr_mut(&mut self, expr: &mut Expr) {
        if !self.has(expr) {
            *expr = Expr::Verbatim(expr.to_token_stream());
            return;
        }
        if !self.has_own(expr) {
            let (whole, span) = (expr.to_token_stream(), expr.span());
            let outer = std::mem::replace(expr, Expr::Verbatim(TokenStream::new()));
            *expr = only(parts_of(outer), whole, span);
        }
        visit_mut::visit_expr_mut(self, expr);
    }

    fn visit_expr_match_mut(&mut self, choice: &mut syn::ExprMatch) {
        choice.arms.retain(|arm| self.has(arm));
        visit_mut::visit_expr_match_mut(self, choice);
    }

    fn visit_stmt_mut(&mut self, stmt: &mut Stmt) {
        if self.has(stmt) {
            visit_mut::visit_stmt_mut(self, stmt);
            return;
        }
        let whole = stmt.to_token_stream();
        *stmt = match stmt {
            Stmt::Local(local) => Stmt::Expr(Expr::Verbatim(whole), Some(local.semi_token)),
            Stmt::Expr(_, semi) => Stmt::Expr(Expr::Verbatim(whole), *semi),
            Stmt::Macro(call) => Stmt::Expr(Expr::Verbatim(whole), call.semi_token),
            Stmt::Item(_) => Stmt::Item(Item::Verbatim(whole)),
        };
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The position of the first word or sign `part` that is not in a longer word.
    fn position(text: &str, part: &str) -> usize {
        let is_word = part.starts_with(char::is_alphanumeric);
        let is_in_word = |ch: Option<char>| is_word && ch.is_some_and(char::is_alphanumeric);
        let is_whole = |(at, _): &(usize, &str)| {
            !is_in_word(text[..*at].chars().next_back())
                && !is_in_word(text[at + part.len()..].chars().next())
        };
        let found = text.match_indices(part).find(is_whole);
        found.unwrap().0
    }

    /// The marks of the words of `text` that are in one of the lists.
    fn used(text: &str, items: &[&str], variables: &[&str], tokens: &[&str]) -> UsedArgs {
        let mut used = UsedArgs::default();
        let at = |part: &&str| position(text, part);
        items.iter().map(at).for_each(|at| used.add_item(at));
        variables
            .iter()
            .map(at)
            .for_each(|at| used.add_variable(at));
        let all = items.iter().chain(variables).chain(tokens);
        all.map(at).for_each(|at| used.add_token(at));
        used
    }

    /// The part that counts of an expression, with `_` for what does not.
    fn part(text: &str, items: &[&str], variables: &[&str], tokens: &[&str]) -> String {
        struct Blank;
        impl VisitMut for Blank {
            fn visit_expr_mut(&mut self, expr: &mut Expr) {
                if let Expr::Verbatim(_) = expr {
                    *expr = syn::parse_quote!(_);
                }
                visit_mut::visit_expr_mut(self, expr);
            }
        }
        let expr: Expr = syn::parse_str(text).unwrap();
        let counted = Counted::Only(vec![Rc::new(used(text, items, variables, tokens))]);
        let mut expr = counted.part_of(expr);
        Blank.visit_expr_mut(&mut expr);
        expr.to_token_stream().to_string().replace(' ', "")
    }

    #[test]
    fn a_part_without_a_mark_is_replaced() {
        for (text, items, variables, tokens, expected) in [
            ("go(t)", &[][..], &[][..], &[][..], "_"),
            ("go(t)", &["go"], &["t"], &[], "go(t)"),
            ("go(t)", &["go"], &[], &["t"], "go(_)"),
            ("go(t)", &[], &["t"], &["go"], "_(t)"),
            ("a + t", &[], &["t"], &[], "_+t"),
            ("t.close(n)", &["close"], &["t", "n"], &[], "t.close(n)"),
            ("t.close(n)", &[], &["t", "n"], &["close"], "_(t,n)"),
            ("return t", &[], &["t"], &[], "_(t)"),
            ("return t", &[], &["t"], &["return"], "returnt"),
            ("break t", &[], &["t"], &[], "_(t)"),
            ("t?", &[], &["t"], &[], "_(t)"),
            ("t?", &[], &["t"], &["?"], "t?"),
            ("t.await", &[], &["t"], &[], "_(t)"),
            ("t.await", &[], &["t"], &["await"], "t.await"),
            ("|| t", &[], &["t"], &[], "_(t)"),
            ("|| t", &[], &["t"], &["||"], "||t"),
            ("S { a: t }", &[], &["t"], &["S"], "_(t)"),
            ("{ let a = go(); t }", &[], &["t"], &[], "{_;t}"),
            (
                "match t { A => 1, B => 2 }",
                &[],
                &["t"],
                &["1"],
                "matcht{A=>1,}",
            ),
        ] {
            assert_eq!(part(text, items, variables, tokens), expected, "{text}");
        }
    }

    #[test]
    fn a_replaced_part_keeps_its_span() {
        for text in ["t.close(n)", "return t", "t?", "t.await", "S { a: t }"] {
            let expr: Expr = syn::parse_str(text).unwrap();
            let marks = used(text, &[], &["t"], &[]);
            let part = Counted::Only(vec![Rc::new(marks)]).part_of(expr.clone());
            assert_eq!(part.span().byte_range(), expr.span().byte_range(), "{text}");
        }
    }

    #[test]
    fn what_counts_among_the_arguments_depends_on_both_calls() {
        const TEXT: &str = "call other a b";
        let [call, other, a, b] = ["call", "other", "a", "b"].map(|part| position(TEXT, part));
        let expanded = || CallArgs::Expanded(used(TEXT, &["b"], &[], &[]));
        let some = || Counted::Only(vec![Rc::new(used(TEXT, &["call", "a"], &[], &[]))]);
        let not_expanded = || CallArgs::NotExpanded;
        for (row, around, at, args, expected) in [
            (
                "all, as written",
                Counted::All,
                call,
                CallArgs::AsWritten,
                [true, true],
            ),
            (
                "all, unexpanded",
                Counted::All,
                call,
                not_expanded(),
                [true, true],
            ),
            (
                "all, no code",
                Counted::All,
                call,
                CallArgs::NotCode,
                [false, false],
            ),
            (
                "all, expanded",
                Counted::All,
                call,
                expanded(),
                [false, true],
            ),
            (
                "some, as written",
                some(),
                call,
                CallArgs::AsWritten,
                [true, false],
            ),
            (
                "some, no code",
                some(),
                call,
                CallArgs::NotCode,
                [true, false],
            ),
            ("some, expanded", some(), call, expanded(), [true, true]),
            (
                "some, unexpanded",
                some(),
                call,
                not_expanded(),
                [true, true],
            ),
            (
                "without a mark, expanded",
                some(),
                other,
                expanded(),
                [true, false],
            ),
            (
                "without a mark, unexpanded",
                some(),
                other,
                not_expanded(),
                [true, false],
            ),
        ] {
            let within = around.within(at, args);
            assert_eq!([within.item(a), within.item(b)], expected, "{row}");
        }
    }
}
