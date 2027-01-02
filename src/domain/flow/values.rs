//! In [`flow`](super): the type of each expression, and where its value is.

use super::exits::is_error;
use super::patterns::member_name;
use super::{ClosureHint, Count, Holds, Place, Root, Walk, Wanted};
use crate::domain::code::RsfxCode;
use crate::domain::linear_parts::{Gone, parts_left};
use crate::domain::scopes::Namespace;
use crate::domain::spent::Use;
use crate::domain::symbols::{Callee, Ty, names_of, names_of_expr};
use crate::domain::word::{Word, joined};
use syn::Expr;
use syn::punctuated::Punctuated;
use syn::spanned::Spanned;

impl<'a> Walk<'a> {
    /// The value of an expression, moved to the consumer of the expression.
    pub(super) fn value(&mut self, expr: &Expr, tail: bool) -> Option<Ty> {
        let ty = self.value_of(expr, tail);
        match expr {
            Expr::If(_) | Expr::Match(_) => self.or_linear(ty, self.text.types.expr(expr)),
            _ => ty,
        }
    }

    fn value_of(&mut self, expr: &Expr, tail: bool) -> Option<Ty> {
        let ty = match expr {
            // One branch may return a value constructed here and another a value that was not.
            Expr::If(branch) => return self.branch(branch, tail).map(Ty::any),
            Expr::Match(choice) => return self.choice(choice, tail).map(Ty::any),
            Expr::Block(inner) if inner.label.is_none() => return self.block(&inner.block, tail),
            Expr::Unsafe(inner) => return self.block(&inner.block, tail),
            Expr::Paren(inner) => return self.value(&inner.expr, tail),
            Expr::Macro(call) if let Some(text) = self.text_of_call(&call.mac) => {
                let wanted = Wanted::Value { tail };
                return self.code_of_call(&call.mac, text, wanted).0;
            }
            _ => {
                let (ty, place) = self.place(expr);
                self.take(place);
                ty
            }
        };
        if tail {
            if is_error(expr) {
                self.release_proofs();
            }
            self.exit(is_error(expr));
        }
        ty
    }

    pub(super) fn values<'e>(
        &mut self,
        exprs: impl IntoIterator<Item = &'e Expr>,
    ) -> Vec<Option<Ty>> {
        exprs
            .into_iter()
            .map(|expr| self.value(expr, false))
            .collect()
    }

    pub(super) fn borrow_value(&mut self, expr: &Expr) -> Option<Ty> {
        let (ty, place) = self.place(expr);
        self.discard_borrowed(ty.as_ref(), place, expr);
        ty
    }

    /// The type of an expression and where its value is, without moving it. A place of a variable
    /// counts as used as a whole, checked once for the outermost place.
    pub(super) fn place(&mut self, expr: &Expr) -> (Option<Ty>, Place) {
        self.record_use(expr, &Use::Whole);
        self.place_unchecked(expr)
    }

    /// [`Self::borrow_value`] for part of a place; the whole place has already been checked.
    fn borrow_part(&mut self, expr: &Expr) -> Option<Ty> {
        let (ty, place) = self.place_unchecked(expr);
        self.discard_borrowed(ty.as_ref(), place, expr);
        ty
    }

    /// Like [`Self::place`], but without checking the use: it was checked already, or nothing is
    /// used.
    pub(super) fn place_unchecked(&mut self, expr: &Expr) -> (Option<Ty>, Place) {
        let (ty, place) = self.place_of(expr);
        // No type that an operator returns is known to be linear.
        if let Expr::Binary(_) | Expr::Lit(_) = expr {
            return (ty, place);
        }
        let read = self.text.types.expr(expr);
        let ty = match place {
            Place::Temp => self.or_linear(ty, read),
            Place::Inside | Place::Part(_) if ty.is_none() => {
                self.or_linear(ty, read).map(Ty::referenced)
            }
            _ => ty,
        };
        (ty, place)
    }

    fn place_of(&mut self, expr: &Expr) -> (Option<Ty>, Place) {
        match expr {
            Expr::Path(path) => self.path(path),
            Expr::Paren(inner) => self.place_unchecked(&inner.expr),
            Expr::Group(inner) => self.place_unchecked(&inner.expr),
            Expr::Field(field) => self.field_place(expr, field),
            Expr::Index(index) => {
                self.borrow_value(&index.expr);
                self.borrow_value(&index.index);
                (None, Place::Inside)
            }
            Expr::Reference(inner) => self.reference(inner),
            Expr::Unary(unary) => self.unary(unary),
            Expr::Macro(call) => match self.text_of_call(&call.mac) {
                Some(text) => self.code_of_call(&call.mac, text, Wanted::Place),
                None => (self.macro_call(&call.mac), Place::Temp),
            },
            _ => (self.temporary(expr), Place::Temp),
        }
    }

    fn field_place(&mut self, expr: &Expr, field: &syn::ExprField) -> (Option<Ty>, Place) {
        let (base, at) = self.place_unchecked(&field.base);
        let member = member_name(&field.member);
        let ty = base.as_ref().and_then(|base| self.field_of(base, &member));
        // The field of a temporary that holds all its linear values is a temporary itself: moving
        // it out consumes them, and anything else drops it.
        if matches!(at, Place::Temp) && self.is_all_of(base.as_ref(), &member, ty.as_ref()) {
            return (ty, Place::Temp);
        }
        self.discard_borrowed(base.as_ref(), at, &field.base);
        (ty, self.part_at(expr).unwrap_or(Place::Inside))
    }

    /// Whether the field `member`, of the type `ty`, holds all the linear values of a value of
    /// `base`.
    fn is_all_of(&self, base: Option<&Ty>, member: &Word, ty: Option<&Ty>) -> bool {
        let Some(base) = base.filter(|_| self.is_linear(ty)) else {
            return false;
        };
        let mut gone = Gone::default();
        gone.add(vec![member.clone()]);
        parts_left(self.symbols, base, &gone).is_empty()
    }

    fn reference(&mut self, inner: &syn::ExprReference) -> (Option<Ty>, Place) {
        if let Some(ty) = self.borrow_capability(inner) {
            return (Some(ty), Place::Inside);
        }
        let ty = self.borrow_value(&inner.expr);
        if inner.mutability.is_some() {
            self.refill(&inner.expr);
        }
        if inner.mutability.is_some()
            && let Some(idx) = self.container_var(&inner.expr)
            && self.state.vars[idx].holds == Holds::Nothing
        {
            // It is empty here; the borrower may insert something.
            self.fill(idx, Holds::Maybe, self.line(inner.span()));
        }
        (ty.map(Ty::referenced), Place::Inside)
    }

    fn unary(&mut self, unary: &syn::ExprUnary) -> (Option<Ty>, Place) {
        if matches!(unary.op, syn::UnOp::Deref(_))
            && let Some(ty) = self.copied(unary)
        {
            return (Some(ty), Place::Inside);
        }
        // `*` is not a step of a place; the operand of `!` or `-` is a separate place.
        let (ty, place) = if matches!(unary.op, syn::UnOp::Deref(_)) {
            self.place_unchecked(&unary.expr)
        } else {
            self.place(&unary.expr)
        };
        if matches!(unary.op, syn::UnOp::Deref(_))
            && let Some(boxed) = ty
                .as_ref()
                .filter(|ty| ty.std_key() == "Box" && self.symbols.is_linear(ty))
        {
            return (boxed.args.first().cloned(), place);
        }
        self.discard_temporary(ty.as_ref(), place, self.line(unary.span()));
        if matches!(unary.op, syn::UnOp::Deref(_)) {
            return (ty, Place::Inside);
        }
        (None, Place::Temp)
    }

    /// The type of the value of an expression that is no place.
    fn temporary(&mut self, expr: &Expr) -> Option<Ty> {
        match expr {
            Expr::Call(call) => self.call(call),
            Expr::MethodCall(call) => self.method_call(call),
            Expr::If(_) | Expr::Match(_) | Expr::Unsafe(_) => self.value(expr, false),
            Expr::Block(block) => match &block.label {
                None => self.block(&block.block, false),
                Some(label) => self.labeled_block(label, &block.block, self.line(expr.span())),
            },
            Expr::Const(inner) => self.block(&inner.block, false),
            Expr::Binary(both) => {
                self.operator(both, expr);
                None
            }
            Expr::Let(_) => {
                self.condition(expr, None);
                None
            }
            Expr::Struct(literal) => self.struct_literal(literal),
            Expr::Tuple(tuple) => self.tuple(tuple),
            Expr::Array(array) => {
                self.values(&array.elems);
                None
            }
            Expr::Repeat(repeat) => {
                self.value(&repeat.expr, false);
                None
            }
            Expr::Cast(cast) => {
                self.borrow_value(&cast.expr);
                Some(self.ty(&cast.ty))
            }
            Expr::Range(range) => {
                self.values(range.start.iter().chain(&range.end).map(|e| &**e));
                None
            }
            Expr::Closure(closure) => {
                self.closure(closure, ClosureHint::default());
                None
            }
            Expr::Assign(assign) => {
                let ty = self.assigned(&assign.left, &assign.right);
                self.assign(&assign.left, ty, self.line(expr.span()));
                self.emptied_by(&assign.left, &assign.right);
                None
            }
            Expr::Await(wait) => {
                self.value(&wait.base, false);
                self.report_held_across(wait);
                None
            }
            Expr::Async(inner) => {
                self.async_block(inner);
                None
            }
            Expr::Loop(_) | Expr::While(_) | Expr::ForLoop(_) => self.loop_of(expr),
            _ => self.leaving(expr),
        }
    }

    fn tuple(&mut self, tuple: &syn::ExprTuple) -> Option<Ty> {
        let mut parts = self.values(&tuple.elems);
        self.or_read_all(&mut parts, &tuple.elems);
        Some(Ty::tuple(parts))
    }

    fn operator(&mut self, both: &syn::ExprBinary, expr: &Expr) {
        if matches!(both.op, syn::BinOp::And(_) | syn::BinOp::Or(_)) {
            let (held, not) = self.condition(expr, None);
            self.state = self.join(held, not, self.line(expr.span()));
        } else {
            self.borrow_value(&both.left);
            self.borrow_value(&both.right);
        }
    }

    fn struct_literal(&mut self, literal: &syn::ExprStruct) -> Option<Ty> {
        let owner = self.owner_of(&literal.path, None);
        let ty = if owner.variant.is_some() {
            Some(Ty::from_ref(&owner.of))
        } else {
            self.type_named(&self.expand(&names_of(&literal.path), Namespace::Type))
        };
        let ty = ty.map(|ty| self.constructed(ty));
        let holds_ports = ty.as_ref().is_some_and(|ty| ty.is_constructed);
        let mut given = Vec::new();
        for field in &literal.fields {
            let mut put = self.value(&field.expr, false);
            self.or_read(&mut put, &field.expr);
            let at = field.expr.span();
            if holds_ports && !self.is_borrowed(at) {
                self.pass_port(put.as_ref(), self.line(at));
            }
            given.push((member_name(&field.member), put));
        }
        if let Some(rest) = &literal.rest {
            // The explicitly written fields are not moved from it.
            let written: Vec<Word> = literal
                .fields
                .iter()
                .map(|field| member_name(&field.member))
                .collect();
            self.record_use(rest, &Use::Without(&written));
            let from = self.borrow_part(rest);
            if holds_ports {
                self.pass_port(from.as_ref(), self.line(rest.span()));
            }
            self.move_rest(&owner, rest, &written);
        }
        ty.map(|ty| Ty {
            is_constructed: ty.is_constructed,
            ..self.symbols.constructed_type(&owner, &given)
        })
    }

    /// Reports the linear values that are held across an `.await`.
    fn report_held_across(&mut self, wait: &syn::ExprAwait) {
        if self.state.reachable {
            let await_line = self.line(wait.await_token.span);
            let held: Vec<(String, String)> = self
                .state
                .vars
                .iter()
                .filter(|var| var.holds != Holds::Nothing)
                .map(|var| {
                    let ty = var.ty.as_ref().map(Ty::to_string).unwrap_or_default();
                    (var.name.text.written().to_string(), ty)
                })
                .collect();
            for (name, ty) in held {
                self.report(
                    RsfxCode::E0203,
                    format!(
                        "linear value `{name}: {ty}` in function `{}` is held across an `.await` point",
                        self.func.name.written()
                    ),
                    await_line,
                );
            }
        }
    }

    fn path(&mut self, path: &syn::ExprPath) -> (Option<Ty>, Place) {
        let names = names_of_expr(path);
        // In a function in the body, a parameter is neither the enclosing variable nor the function
        // of the same name.
        match path.path.get_ident().and_then(|name| self.root(name)) {
            Some(Root::Var(idx)) => {
                return (self.state.vars[idx].ty.clone(), Place::Var(idx));
            }
            Some(Root::Param(..)) => return (None, Place::Temp),
            None => {}
        }
        // The name of an item that a macro declares whose call stays: it is used only in the code
        // that the macro generates, which is read there.
        let mut calls = self.text.args_of.iter();
        if calls.any(|call| self.text.scopes.is_generated_by(&names, *call)) {
            return (None, Place::Temp);
        }
        let value = self.text.scopes.value(&names);
        let line = self.line(path.span());
        let callee = joined(&names);
        if value.is_state() {
            self.use_static(&callee, line);
            return (None, Place::Temp);
        }
        // A function passed as a value is called by the receiver: this function needs its effects.
        match value.callee(self.owner_type.as_ref()) {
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
                // A variant with fields is a function in value position.
                if let Some(variant) = self.variant_named(&value.found)
                    && self.symbols.fields_of(&variant).is_empty()
                {
                    return (
                        Some(self.symbols.constructed_type(&variant, &[])),
                        Place::Temp,
                    );
                }
                if names.len() == 1 {
                    return (self.type_named(&value.found), Place::Temp);
                }
            }
        }
        (None, Place::Temp)
    }

    /// Where the type of `expr` is not known, takes what the inference says of one that holds
    /// nothing linear, or that of a literal. In place, to keep the frames of the callers small.
    fn or_read(&self, ty: &mut Option<Ty>, expr: &Expr) {
        if ty.is_none() {
            let read = self.text.types.expr(expr);
            let read = read.filter(|ty| !self.symbols.is_linear(ty)).cloned();
            *ty = read.or_else(|| literal_type(expr));
        }
    }

    pub(super) fn or_read_all(
        &self,
        types: &mut [Option<Ty>],
        exprs: &Punctuated<Expr, syn::Token![,]>,
    ) {
        for (ty, expr) in types.iter_mut().zip(exprs) {
            self.or_read(ty, expr);
        }
    }
}

/// The type of a literal, with the default one of a number without a suffix.
fn literal_type(expr: &Expr) -> Option<Ty> {
    let lit = match expr {
        Expr::Paren(inner) => return literal_type(&inner.expr),
        Expr::Unary(inner) if matches!(inner.op, syn::UnOp::Neg(_)) => {
            return literal_type(&inner.expr);
        }
        Expr::Lit(lit) => &lit.lit,
        _ => return None,
    };
    let std = |name: &str| Ty::std(name, Vec::new());
    let number =
        |suffix: &str, default: &str| std(if suffix.is_empty() { default } else { suffix });
    match lit {
        syn::Lit::Int(int) => Some(number(int.suffix(), "i32")),
        syn::Lit::Float(float) => Some(number(float.suffix(), "f64")),
        syn::Lit::Bool(_) => Some(std("bool")),
        syn::Lit::Char(_) => Some(std("char")),
        syn::Lit::Str(_) => Some(std("str").referenced()),
        _ => None,
    }
}
