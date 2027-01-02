//! In [`flow`](super): blocks, statements and the items in a body.

use super::{Frame, InnerFn, Inside, LocalName, Walk, Wanted};
use crate::domain::cfg;
use crate::domain::macros::positions_of_args;
use crate::domain::scopes::Namespace;
use crate::domain::symbols::{Ty, names_of};
use crate::domain::word::Word;
use std::rc::Rc;
use syn::spanned::Spanned;
use syn::{Expr, Pat, Stmt};

impl<'a> Walk<'a> {
    /// `tail`: the block's value is the function's return value.
    pub(super) fn block(&mut self, block: &syn::Block, tail: bool) -> Option<Ty> {
        self.text.scopes.enter_block(block, self.state.vars.len());
        let value = self.statements(block, tail);
        self.text.scopes.leave();
        value
    }

    /// The walk now enters the block where the names of the innermost scope apply.
    pub(super) fn enter_body(&mut self) {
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
        let brace = block.brace_token.span.open().byte_range().start;
        let mut value = None;
        let mut yielded = false;
        for (idx, stmt) in block.stmts.iter().enumerate() {
            self.enter_statement(stmt, Some(brace));
            let is_last = idx + 1 == block.stmts.len();
            match stmt {
                Stmt::Expr(expr, None) if is_last => {
                    value = self.value(expr, tail);
                    yielded = true;
                }
                Stmt::Macro(call)
                    if is_last
                        && call.semi_token.is_none()
                        && let Some(text) = self.text_of_call(&call.mac) =>
                {
                    value = self.code_of_call(&call.mac, text, Wanted::Value { tail }).0;
                    yielded = true;
                }
                _ => self.statement(stmt),
            }
        }
        self.frames.pop();
        if tail && !yielded {
            self.exit(false);
        }
        self.leave_scope(base);
        value
    }

    /// Finds where a statement can be inserted before this one in the body as written. `brace` is the
    /// `{` of its block (`None`: it is in the code of a call that is a statement itself, which has the
    /// place).
    pub(super) fn enter_statement(&mut self, stmt: &Stmt, brace: Option<usize>) {
        let start = stmt.span().byte_range().start;
        let code = Rc::clone(self.text.code());
        let written = code
            .map
            .written_statement(brace.unwrap_or(usize::MAX), start);
        if (written.is_some() || brace.is_some())
            && let Some(Frame::Block { statement, .. }) = self.frames.last_mut()
        {
            *statement = written.map(|written| written.at);
        }
        let Some(written) = written else { return };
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
            let value = value.span().byte_range().start;
            self.text.statements_of.insert(value, written.at);
        }
    }

    /// A statement whose value is not that of its block.
    pub(super) fn statement(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Local(local) => self.local(local),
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

    /// An item in a body: its code is checked with the function's, and may use no effect unless it
    /// is in a handler. The same applies to the code of a macro call in the place of an item or of a
    /// member.
    fn inner_item(&mut self, item: &syn::Item) {
        let mut inside = Inside::default();
        let mut handler = false;
        match item {
            syn::Item::Fn(item) => inside.blocks.push((&item.sig, &*item.block)),
            syn::Item::Const(item) => inside.values.push(&*item.expr),
            syn::Item::Static(item) => inside.values.push(&*item.expr),
            syn::Item::Macro(item) => match &item.ident {
                // The rules of a `macro_rules!` are read where it is called.
                Some(_) => self.define_macro(&item.mac),
                None => inside.calls.push(&item.mac),
            },
            syn::Item::ForeignMod(block) => {
                for item in &block.items {
                    if let syn::ForeignItem::Macro(item) = item {
                        inside.calls.push(&item.mac);
                    }
                }
            }
            syn::Item::Impl(item) => {
                handler = item.trait_.as_ref().is_some_and(|(_, path, _)| {
                    let traits = self.expand(&names_of(path), Namespace::Type);
                    traits.iter().any(|found| {
                        let name = found.path.last();
                        name.is_some_and(|name| {
                            self.symbols.effect_at(&found.module, name).is_some()
                        })
                    })
                });
                inside.add_impl(&item.items);
                inside.owner = Some(self.ty(&item.self_ty));
            }
            syn::Item::Trait(item) => inside.add_trait(&item.items),
            syn::Item::Mod(item) => {
                if let Some((_, items)) = &item.content {
                    self.text.scopes.enter_module(items, self.state.vars.len());
                    for item in items {
                        self.inner_item(item);
                    }
                    self.text.scopes.leave();
                }
            }
            _ => {}
        }
        let was_unrestricted = self.unrestricted;
        self.unrestricted |= handler;
        let was_lowered = self.lowered;
        self.lowered &= !handler;
        self.code_in_item(&inside);
        self.unrestricted = was_unrestricted;
        self.lowered = was_lowered;
    }

    /// Records what is around a `macro_rules!`.
    fn define_macro(&mut self, mac: &syn::Macro) {
        let around = (self.names_in_scope(), self.loops.len());
        let map = &self.text.code().map;
        let rules = positions_of_args(&mac.tokens).into_iter();
        let rules = rules.filter_map(|at| Some((map.written(at)?, around)));
        self.macros.extend(rules);
    }

    /// Walks the code in an item.
    pub(super) fn code_in_item(&mut self, inside: &Inside<'_>) {
        // No macro that is defined around the item names a variable in it.
        let macros = std::mem::take(&mut self.macros);
        let owner = std::mem::replace(&mut self.owner_of_item, inside.owner.clone());
        self.walk_detached(|walk| {
            for (sig, block) in &inside.blocks {
                let inner = InnerFn {
                    base: walk.state.vars.len(),
                    frame: walk.frames.len(),
                    depth: walk.text.scopes.depth(),
                    params: walk.params_in(sig),
                };
                walk.inner_fns.push(inner);
                walk.frames.push(Frame::Again);
                walk.block(block, false);
                walk.frames.pop();
                walk.inner_fns.pop();
            }
            for value in &inside.values {
                walk.frames.push(Frame::Bare);
                walk.value(value, false);
                walk.frames.pop();
            }
            for call in &inside.calls {
                // No variable is in scope there.
                let inner = InnerFn {
                    base: walk.state.vars.len(),
                    frame: walk.frames.len(),
                    depth: walk.text.scopes.depth(),
                    params: Vec::new(),
                };
                walk.inner_fns.push(inner);
                walk.frames.push(Frame::Bare);
                walk.macro_call(call);
                walk.frames.pop();
                walk.inner_fns.pop();
            }
        });
        self.owner_of_item = owner;
        self.macros.extend(macros);
    }

    /// The names that the parameters of a function in the body bind, with their types where these
    /// are known.
    fn params_in(&self, sig: &syn::Signature) -> Vec<(LocalName, Option<Ty>)> {
        let written = |ty: &syn::Type| {
            let ty = match &self.owner_of_item {
                Some(owner) => self.ty(ty).replace_self(owner),
                None => self.ty(ty),
            };
            Some(ty).filter(Ty::is_known)
        };
        let mut all = Vec::new();
        for input in &sig.inputs {
            match input {
                syn::FnArg::Receiver(this) => {
                    let name = self.name_in(this.self_token.span, Word::from_source("self"));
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
}

impl<'i> Inside<'i> {
    pub(super) fn add_impl(&mut self, items: &'i [syn::ImplItem]) {
        for item in items {
            match item {
                syn::ImplItem::Fn(item) => self.blocks.push((&item.sig, &item.block)),
                syn::ImplItem::Const(item) => self.values.push(&item.expr),
                syn::ImplItem::Macro(item) => self.calls.push(&item.mac),
                _ => {}
            }
        }
    }

    pub(super) fn add_trait(&mut self, items: &'i [syn::TraitItem]) {
        for item in items {
            match item {
                syn::TraitItem::Fn(item) => {
                    let default = item.default.iter();
                    self.blocks.extend(default.map(|block| (&item.sig, block)));
                }
                syn::TraitItem::Macro(item) => self.calls.push(&item.mac),
                _ => {}
            }
        }
    }
}

/// The expression that a statement destructures, if it evaluates it before anything else: it can
/// be moved into a variable before the statement.
pub(super) fn first_scrutinee(stmt: &Stmt) -> Option<&Expr> {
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
