//! In [`flow`](super): the variables and their types: which one a name refers to, its uses, and
//! moving or dropping its value.

use super::patterns::member_name;
use super::{Frame, Holds, Line, LocalName, Place, Root, Var, Walk};
use crate::domain::code::RsfxCode;
use crate::domain::linear_parts::Gone;
use crate::domain::macros::{Origin, Written};
use crate::domain::spent::Use;
use crate::domain::symbols::Ty;
use crate::domain::types::innermost_variable;
use crate::domain::word::Word;
use proc_macro2::{Ident, Span};
use std::collections::BTreeSet;
use syn::Expr;
use syn::spanned::Spanned;

impl<'a> Walk<'a> {
    /// What a name refers to at the current position (`None`: no variable or parameter).
    pub(super) fn root(&self, name: &Ident) -> Option<Root<'_>> {
        self.root_of(&self.name(name))
    }

    /// How many variables and loops are around the macro whose rules have this name where it is
    /// written, with this origin where the macro is defined ([`innermost_variable`]).
    pub(super) fn around_macro(&self, name: &LocalName, origin: &Origin) -> Option<(usize, usize)> {
        let written = Written {
            origin: origin.clone(),
            at: name.at,
        };
        self.macros.get(&written).copied()
    }

    pub(super) fn root_of(&self, name: &LocalName) -> Option<Root<'_>> {
        let inner = self.inner_fns.last();
        // The parameters of the innermost function come before its variables.
        let (base, params) = inner.map_or((0, &[][..]), |inner| (inner.base, &inner.params[..]));
        let is_it = |at: usize, origin: &Origin| {
            let one = match at.checked_sub(params.len()) {
                None => &params[at].0,
                Some(at) => &self.state.vars[base + at].name,
            };
            one.text == name.text && one.origin == *origin
        };
        let around = |_, outer: &Origin| Some(self.around_macro(name, outer)?.0);
        let at = innermost_variable(self.names_in_scope(), &name.origin, is_it, around)?;
        // An item of a block entered since the variable was bound shadows it.
        match (at.checked_sub(params.len()), inner) {
            (Some(at), _) => {
                let var = base + at;
                (!self.text.scopes.hides_variable(&name.text, var)).then_some(Root::Var(var))
            }
            (None, Some(inner)) => {
                let ty = params[at].1.as_ref();
                let is_hidden = self.text.scopes.hides_since(&name.text, inner.depth);
                (!is_hidden).then_some(Root::Param(inner, ty))
            }
            (None, None) => None,
        }
    }

    /// The number of variables that the current position sees, with the parameters of a function in
    /// the body.
    pub(super) fn names_in_scope(&self) -> usize {
        let inner = self.inner_fns.last();
        let (base, params) = inner.map_or((0, 0), |inner| (inner.base, inner.params.len()));
        params + self.state.vars.len().saturating_sub(base)
    }

    /// The variable a name refers to at the current position (`None`: no variable, as for a
    /// parameter of a function in the body).
    pub(super) fn var_at(&self, name: &Ident) -> Option<usize> {
        self.var_of(&self.name(name))
    }

    pub(super) fn var_of(&self, name: &LocalName) -> Option<usize> {
        match self.root_of(name) {
            Some(Root::Var(var)) => Some(var),
            Some(Root::Param(..)) | None => None,
        }
    }

    /// Whether a variable is one that the arm binds in whose guard the walk is: Rust shows it
    /// there by reference only.
    pub(super) fn is_guarded(&self, var: usize) -> bool {
        self.frames
            .iter()
            .any(|frame| matches!(frame, Frame::Guard { from, to } if (*from..*to).contains(&var)))
    }

    /// The variable that contains a place, and the steps from the variable to the place. `*` and
    /// parentheses add no step. `None` for an indexed place, which uses the indexed value as a
    /// whole.
    pub(super) fn place_path(&self, expr: &Expr) -> Option<(usize, Vec<Word>)> {
        match expr {
            Expr::Path(path) => {
                let var = self.var_at(path.path.get_ident()?)?;
                Some((var, Vec::new()))
            }
            Expr::Paren(inner) => self.place_path(&inner.expr),
            Expr::Group(inner) => self.place_path(&inner.expr),
            Expr::Unary(inner) if matches!(inner.op, syn::UnOp::Deref(_)) => {
                self.place_path(&inner.expr)
            }
            Expr::Field(field) => {
                let (var, mut path) = self.place_path(&field.base)?;
                path.push(member_name(&field.member));
                Some((var, path))
            }
            _ => None,
        }
    }

    /// Records a use of `expr` in the way `how` describes: see [`Self::record_use_of_var`]. Does nothing
    /// if `expr` is not a place in a variable.
    pub(super) fn record_use(&mut self, expr: &Expr, how: &Use<'_>) {
        if let Some((var, place)) = self.place_path(expr) {
            let at = match how {
                Use::By(pat) | Use::Bound(pat) => pat.span(),
                Use::Whole | Use::Without(_) => expr.span(),
            };
            self.record_use_of_var(var, &place, how, at, at.byte_range().start);
        }
    }

    /// Records that `place` in the variable `var` is used at `at` in the way `how` describes, when
    /// the walk has reached the byte `when`. Reports
    /// [`E0206`](crate::domain::code::RsfxCode::E0206), once for each pattern, if the use
    /// accesses a struct that the pattern destructured.
    pub(super) fn record_use_of_var(
        &mut self,
        var: usize,
        place: &[Word],
        how: &Use<'_>,
        at: Span,
        when: usize,
    ) {
        if !self.state.reachable {
            return;
        }
        let other_variants = |path: &syn::Path| self.may_be_another_variant(path, None);
        let touched: Vec<((usize, usize), usize)> = self.state.vars[var]
            .destructured
            .iter()
            .filter(|record| record.is_accessed(place, how, &other_variants))
            .map(|record| (record.pattern_at, record.line))
            .collect();
        for (by, destructured_on) in touched {
            if !self.reused_patterns.insert(by) {
                continue;
            }
            // The use is before the pattern, or is that pattern again.
            let round = if self.is_up_to(when, by) {
                " in the next round of the loop"
            } else {
                ""
            };
            let message = format!(
                "linear value `{}` in function `{}` is used again{round}, but the pattern on line {destructured_on} destructured it",
                self.state.vars[var].name.text.written(),
                self.func.name.written()
            );
            self.report(RsfxCode::E0206, message, self.line(at));
        }
    }

    /// Whether this position of the text is not behind another one, which is given with the number of
    /// its text.
    fn is_up_to(&self, at: usize, (text, other): (usize, usize)) -> bool {
        if text == self.text.number {
            return at <= other;
        }
        let in_body = |text: usize, at| self.texts[text].place.code().map.in_body(at);
        // The same place in both is that of two copies, and the other one came first.
        in_body(self.text.number, at) < in_body(text, other)
    }

    pub(super) fn ty(&self, ty: &syn::Type) -> Ty {
        let mut params = self.placed.type_params.clone();
        params.extend(self.func.type_params());
        let resolved = |ty: Ty| {
            let owner = self.owner_type.as_ref();
            let ty = self.symbols.place_associated(ty, owner, self.module);
            let ty = ty.mark_params(&params);
            self.bounded(self.text.scopes.resolve_type(ty, None))
        };
        let full = resolved(Ty::full(ty));
        if self.symbols.is_linear(&full) {
            full
        } else {
            resolved(Ty::of(ty))
        }
    }

    /// For a type parameter, only its bound is known.
    pub(super) fn bounded(&self, mut ty: Ty) -> Ty {
        let name = ty.param_name().map(Word::from_source);
        if let Some(bound) = self.bounds.get(name.as_ref().unwrap_or(&ty.name)) {
            let bound = self.symbols.resolve_type(bound.clone(), self.module);
            (ty.name, ty.also, ty.home) = (bound.name, bound.also, bound.home);
        }
        ty.args = ty.args.into_iter().map(|arg| self.bounded(arg)).collect();
        ty
    }

    pub(super) fn is_linear(&self, ty: Option<&Ty>) -> bool {
        ty.is_some_and(|ty| self.symbols.is_linear(ty))
    }

    /// Returns `ty`, or the inferred type if only that one is linear.
    pub(super) fn or_linear(&self, ty: Option<Ty>, read: Option<&Ty>) -> Option<Ty> {
        match read {
            Some(read) if !self.is_linear(ty.as_ref()) && self.symbols.is_linear(read) => {
                Some(read.clone())
            }
            _ => ty,
        }
    }

    pub(super) fn bind(&mut self, name: LocalName, ty: Option<Ty>, line: Line) {
        let holds = if self.is_linear(ty.as_ref()) {
            Holds::Linear
        } else {
            Holds::Nothing
        };
        self.state.vars.push(Var {
            id: self.next_var,
            name,
            ty,
            line,
            holds,
            gone: Gone::default(),
            destructured: BTreeSet::new(),
        });
        self.next_var += 1;
    }

    pub(super) fn take(&mut self, place: Place) {
        match place {
            Place::Var(idx) => {
                self.state.vars[idx].holds = Holds::Nothing;
                self.state.vars[idx].gone.clear();
            }
            Place::Part(part) => {
                let (var, path) = self.parts[part].clone();
                self.lose(var, path);
            }
            Place::Inside | Place::Temp => {}
        }
    }

    /// A value that nothing moves.
    pub(super) fn discard(&mut self, ty: Option<&Ty>, line: Line) {
        if self.state.reachable
            && self.is_linear(ty)
            && let Some(ty) = ty
        {
            self.report(
                RsfxCode::E0201,
                format!(
                    "linear value of type `{ty}` in function `{}` is discarded without being consumed",
                    self.func.name.written()
                ),
                line,
            );
        }
    }

    /// The value at `place` was only borrowed.
    pub(super) fn discard_temporary(&mut self, ty: Option<&Ty>, place: Place, line: Line) {
        if matches!(place, Place::Temp) {
            self.discard(ty, line);
        }
    }

    /// The same for the value of an expression. Its span is only looked up if it is needed: that reads
    /// all the tokens of the expression.
    pub(super) fn discard_borrowed(&mut self, ty: Option<&Ty>, place: Place, expr: &Expr) {
        if matches!(place, Place::Temp) && self.is_linear(ty) {
            self.discard(ty, self.line(expr.span()));
        }
    }

    /// Whether a closure or an `async` block in whose code the walk is captures the variable.
    /// What that code finds out about it without moving it does not hold where the code is not
    /// run, or returns early.
    pub(super) fn is_captured(&self, var: usize) -> bool {
        self.floor.is_some_and(|floor| var < floor)
    }
}

/// The root variable of a place: `a` of `a.b.c`.
pub(super) fn root_name(expr: &Expr) -> Option<&Ident> {
    match expr {
        Expr::Path(path) => path.path.get_ident(),
        Expr::Field(field) => root_name(&field.base),
        Expr::Paren(inner) => root_name(&inner.expr),
        Expr::Unary(unary) => root_name(&unary.expr),
        Expr::Index(index) => root_name(&index.expr),
        _ => None,
    }
}
