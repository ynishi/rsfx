//! In [`types`](super): blocks, statements and items.

use syn::{Expr, Stmt};

use crate::domain::expanded_body::Root;
use crate::domain::symbols::{Ty, bounds_of, type_params};

use super::Inferrer;

impl Inferrer<'_> {
    /// Reads a whole text, and returns the type of its value.
    pub(super) fn root(&mut self, root: Root<'_>) -> Option<Ty> {
        match root {
            Root::Block(block) => self.block(block),
            Root::Statements(stmts) => self.statements(stmts),
            Root::Value(value) => self.expr(value),
            Root::Pattern(pat) => {
                self.bind(pat, None);
                None
            }
            Root::Impl(items) => {
                items.iter().for_each(|item| self.impl_item(item));
                None
            }
            Root::Trait(items) => {
                items.iter().for_each(|item| self.trait_item(item));
                None
            }
            Root::Tokens(tokens) => {
                self.unparsed(tokens);
                None
            }
            Root::Type(_) | Root::Extern(_) => None,
        }
    }

    pub(super) fn block(&mut self, block: &syn::Block) -> Option<Ty> {
        let base = self.vars.len();
        self.scopes.enter_block(block, base);
        let ty = self.statements(&block.stmts);
        self.scopes.leave();
        self.vars.truncate(base);
        ty
    }

    /// Reads statements in the current scope, and returns the type of the last one.
    fn statements(&mut self, stmts: &[Stmt]) -> Option<Ty> {
        let mut last = None;
        for stmt in stmts {
            last = None;
            match stmt {
                Stmt::Local(local) => {
                    let mut ty = None;
                    if let Some(init) = &local.init {
                        self.expect_annotated(local);
                        ty = self.expr(&init.expr);
                        if let Some((_, otherwise)) = &init.diverge {
                            self.expr(otherwise);
                        }
                    }
                    self.bind_local(local, ty);
                }
                Stmt::Expr(expr, semi) => {
                    let ty = self.expr(expr);
                    last = ty.filter(|_| semi.is_none());
                }
                Stmt::Macro(call) => {
                    let ty = self.macro_call(&call.mac);
                    last = ty.filter(|_| call.semi_token.is_none());
                }
                Stmt::Item(item) => self.item(item),
            }
        }
        last
    }

    /// Reads a member of an `impl` in a body.
    fn impl_item(&mut self, item: &syn::ImplItem) {
        match item {
            syn::ImplItem::Fn(item) => self.function(&item.sig, &item.block),
            syn::ImplItem::Const(item) => self.value(&item.expr),
            syn::ImplItem::Macro(item) => self.member_call(&item.mac),
            _ => {}
        }
    }

    /// Reads a member of a trait in a body.
    fn trait_item(&mut self, item: &syn::TraitItem) {
        match item {
            syn::TraitItem::Fn(item) => {
                if let Some(block) = &item.default {
                    self.function(&item.sig, block);
                }
            }
            syn::TraitItem::Const(item) => {
                if let Some((_, value)) = &item.default {
                    self.value(value);
                }
            }
            syn::TraitItem::Macro(item) => self.member_call(&item.mac),
            _ => {}
        }
    }

    /// Reads the code of an item declared in a body.
    fn item(&mut self, item: &syn::Item) {
        match item {
            syn::Item::Fn(item) => self.function(&item.sig, &item.block),
            syn::Item::Const(item) => self.value(&item.expr),
            syn::Item::Static(item) => self.value(&item.expr),
            syn::Item::Impl(item) => self.generic(&item.generics, |this| {
                let owner = this.scopes.owner_in_impl(item, this.owner.as_ref());
                let owner = Some(this.bounded(owner)).filter(Ty::is_known);
                let outer = std::mem::replace(&mut this.owner, owner);
                item.items.iter().for_each(|item| this.impl_item(item));
                this.owner = outer;
            }),
            syn::Item::Trait(item) => self.generic(&item.generics, |this| {
                let of = this.scopes.owner_in_trait(item);
                let outer = this.owner.replace(of);
                item.items.iter().for_each(|item| this.trait_item(item));
                this.owner = outer;
            }),
            syn::Item::Macro(item) => match &item.ident {
                // The rules of a `macro_rules!` may name the variables around it.
                Some(name) => {
                    let at = name.span().byte_range().start;
                    self.macros.insert(at, self.vars.len());
                    self.record_passed(name.span(), &item.mac.tokens);
                    self.unparsed(&item.mac.tokens);
                }
                None => {
                    self.macro_call(&item.mac);
                }
            },
            syn::Item::Mod(item) => {
                if let Some((_, items)) = &item.content {
                    self.scopes.enter_module(items, self.vars.len());
                    for item in items {
                        self.item(item);
                    }
                    self.scopes.leave();
                }
            }
            _ => {}
        }
    }

    /// Reads code of an item in a body: none of the variables around the item is in scope in it.
    fn detached(&mut self, read: impl FnOnce(&mut Self)) {
        let outer = std::mem::take(&mut self.vars);
        let macros = std::mem::take(&mut self.macros);
        let bound = self.scopes.detach();
        read(self);
        self.scopes.restore(bound);
        self.macros = macros;
        self.vars = outer;
    }

    /// Reads a function or a method in a body.
    fn function(&mut self, sig: &syn::Signature, block: &syn::Block) {
        let read = |this: &mut Self| {
            for input in &sig.inputs {
                match input {
                    syn::FnArg::Receiver(receiver) => {
                        let by_ref = receiver.reference.is_some() || Ty::of(&receiver.ty).by_ref;
                        this.bind_self(by_ref, Some(&receiver.self_token));
                    }
                    syn::FnArg::Typed(param) => {
                        let ty = this.annotated(&param.ty);
                        this.bind(&param.pat, ty);
                    }
                }
            }
            this.block(block);
        };
        self.detached(|this| this.generic(&sig.generics, read));
    }

    /// Reads a macro call in the place of a member of an `impl` or a trait in a body.
    fn member_call(&mut self, call: &syn::Macro) {
        self.detached(|this| {
            this.macro_call(call);
        });
    }

    /// Reads the value of a `const` or a `static` in a body.
    fn value(&mut self, value: &Expr) {
        self.detached(|this| {
            this.expr(value);
        });
    }

    /// Reads an item in a body that has these type parameters. Each shadows an outer one of its
    /// name.
    fn generic(&mut self, generics: &syn::Generics, read: impl FnOnce(&mut Self)) {
        let (bounds, params) = (self.bounds.clone(), self.params.len());
        let depth = self.scopes.depth();
        for name in type_params(generics) {
            self.bounds.remove(&name);
            self.params.push((name, depth));
        }
        for (name, bound) in bounds_of(generics) {
            let bound = self.scopes.resolve_type(bound, self.owner.as_ref());
            self.bounds.insert(name, bound);
        }
        read(self);
        self.params.truncate(params);
        self.bounds = bounds;
    }
}
