//! In [`types`](super): a macro call: its arguments, the variables that its tokens name, and what
//! is around it.

use std::collections::BTreeSet;

use proc_macro2::{Delimiter, Span, TokenStream, TokenTree};
use syn::Expr;
use syn::spanned::Spanned;

use crate::domain::body::take_blocks;
use crate::domain::expanded_body::{ExpandedBody, ident_tokens};
use crate::domain::generated_items::CodeText;
use crate::domain::macro_args::{Matches, macro_args, matches_args};
use crate::domain::macros::{CodeOfCall, Origin};
use crate::domain::no_alloc::uses_and_names;
use crate::domain::symbols::{Imports, Ty};
use crate::domain::word::Word;

use super::merge::join;
use super::{
    Around, AroundMacro, AroundMacros, BodyTypes, Certainty, Inferrer, NameUse, Passed, Var,
    Variable,
};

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

impl Inferrer<'_> {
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

    /// Records the variables in scope among the arguments of a macro call, or among the rules of a
    /// `macro_rules!`, by the position of `at` ([`BodyTypes::given`]).
    pub(super) fn record_passed(&mut self, at: Span, tokens: &TokenStream) {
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
    pub(super) fn unparsed(&mut self, tokens: &TokenStream) {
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

    pub(super) fn macro_call(&mut self, mac: &syn::Macro) -> Option<Ty> {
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
}
