//! In [`flow`](super): assignments, and the fields that are moved out of a variable, emptied or
//! filled again.

use super::containers::{makes_empty, may_be_empty};
use super::destructure::partition;
use super::patterns::member_name;
use super::variables::root_name;
use super::{Holds, Line, Moves, Place, Walk};
use crate::domain::linear_parts;
use crate::domain::linear_parts::parts_left;
use crate::domain::pattern::field_at;
use crate::domain::spent::Use;
use crate::domain::symbols::{ARRAY, FieldsOf, Ty};
use crate::domain::word::{Word, is_name};
use quote::ToTokens;
use syn::parse::Parser;
use syn::punctuated::Punctuated;
use syn::spanned::Spanned;
use syn::visit::Visit;
use syn::{Expr, Pat};

impl<'a> Walk<'a> {
    /// The place `left` gets a new value: what was destructured from it is present again.
    /// Assigning into a destructured part counts as a use of it.
    fn record_overwrite(&mut self, left: &Expr) {
        let Some((var, place)) = self.place_path(left) else {
            return;
        };
        self.state.vars[var]
            .destructured
            .retain(|spent| !spent.is_replaced_by(&place));
        self.record_use(left, &Use::Whole);
    }

    /// The value assigned to `left`, moved there. Where `left` destructures a variable
    /// (`T { id: n } = t`), Rust moves no more than a pattern would, and the lowering writes no
    /// move: the destructured locations are recorded.
    pub(super) fn assigned(&mut self, left: &Expr, value: &Expr) -> Option<Ty> {
        let pat = self.place_path(value).and_then(|_| pattern_assigned(left));
        let Some(pat) = pat else {
            return self.value(value, false);
        };
        self.record_use(value, &Use::By(&pat));
        let (ty, place) = self.scrutinee(value);
        let (_, kept) =
            partition(self.classify_destructures(&pat, value, ty.as_ref(), None, false));
        self.take(place);
        self.keep(kept, place);
        ty
    }

    /// Assigns a value of `ty` to `left`: for a destructuring assignment (`(x, _) = ..`), to each
    /// place separately.
    pub(super) fn assign(&mut self, left: &Expr, ty: Option<Ty>, line: Line) {
        let parts = match left {
            Expr::Infer(_) => {
                self.discard(ty.as_ref(), line);
                return;
            }
            // `..`
            Expr::Range(range) if range.start.is_none() && range.end.is_none() => return,
            Expr::Paren(inner) => return self.assign(&inner.expr, ty, line),
            Expr::Group(inner) => return self.assign(&inner.expr, ty, line),
            _ => self.parts_assigned(left, ty.as_ref()),
        };
        match parts {
            Some(parts) => {
                for (part, ty) in parts {
                    self.assign(part, ty, line);
                }
            }
            None => self.assign_place(left, ty, line),
        }
    }

    /// The parts of the left side of a destructuring assignment of a value of `ty`, each with the
    /// type it receives, where `ty` tells it. `None` for a single place.
    fn parts_assigned<'e>(
        &self,
        left: &'e Expr,
        ty: Option<&Ty>,
    ) -> Option<Vec<(&'e Expr, Option<Ty>)>> {
        let whole = ty.filter(|ty| ty.is_known());
        let row = |parts: &'e Punctuated<Expr, syn::Token![,]>,
                   type_of: &dyn Fn(usize) -> Option<Ty>,
                   fields: usize| {
            let rest = parts.iter().position(|part| matches!(part, Expr::Range(_)));
            let count = parts.len();
            let all = parts.iter().enumerate();
            all.map(|(idx, part)| (part, type_of(field_at(idx, rest, count, fields))))
                .collect::<Vec<_>>()
        };
        let field = |owner: &FieldsOf, field: &Word| {
            let ty = self.symbols.field(owner, field, Some(whole?));
            ty.filter(Ty::is_known)
        };
        match left {
            Expr::Tuple(tuple) => {
                let whole = whole.filter(|ty| ty.is_tuple());
                let part = |at: usize| {
                    let ty = self.field_of(whole?, &Word::from_source(&at.to_string()));
                    ty.filter(Ty::is_known)
                };
                let count = whole.map_or(0, |ty| ty.args.len());
                Some(row(&tuple.elems, &part, count))
            }
            Expr::Array(array) => {
                let whole = whole.filter(|ty| ty.name == ARRAY);
                let item = |_: usize| {
                    let whole = whole?;
                    let mut item = whole.args.first().filter(|ty| ty.is_known())?.clone();
                    item.by_ref |= whole.by_ref;
                    Some(item)
                };
                Some(row(&array.elems, &item, 0))
            }
            // A tuple struct, or the only variant of an `enum`: no other call can occur there.
            Expr::Call(call) => {
                let Expr::Path(path) = &*call.func else {
                    return None;
                };
                let owner = self.shape_named(&path.path, whole);
                let part = |at: usize| field(&owner, &Word::from_source(&at.to_string()));
                let count = self.symbols.fields_of(&owner).len();
                Some(row(&call.args, &part, count))
            }
            Expr::Struct(literal) => {
                let owner = self.shape_named(&literal.path, whole);
                let fields = literal.fields.iter();
                let parts = fields.map(|part| {
                    let ty = field(&owner, &member_name(&part.member));
                    (&part.expr, ty)
                });
                Some(parts.collect())
            }
            _ => None,
        }
    }

    fn assign_place(&mut self, left: &Expr, ty: Option<Ty>, line: Line) {
        // A value constructed here has only the ports whose effects were required, and stays so.
        let into = match left {
            Expr::Field(field) => root_name(&field.base),
            _ => root_name(left),
        };
        let into = into.and_then(|name| self.var_at(name));
        let into = into.and_then(|idx| self.state.vars[idx].ty.as_ref());
        if into.is_some_and(Ty::holds_constructed) {
            self.pass_port(ty.as_ref(), line);
        }
        let part = self.linear_part(left);
        let (old, place) = self.place_unchecked(left);
        // A field of a temporary is dropped with the value assigned to it.
        if matches!(left, Expr::Field(_)) {
            self.discard_temporary(old.as_ref(), place, line);
        }
        self.record_overwrite(left);
        if let Some((var, path)) = part {
            self.assign_part(var, &path, line);
        }
        let Place::Var(idx) = place else {
            return;
        };
        let overwritten = self.state.vars[idx].clone();
        if self.state.reachable {
            self.report_unconsumed(&overwritten, "is overwritten without being consumed");
        }
        let holds = if self.is_linear(ty.as_ref()) {
            Holds::Linear
        } else {
            Holds::Nothing
        };
        let id = self.next_var;
        self.next_var += 1;
        let var = &mut self.state.vars[idx];
        var.holds = holds;
        var.gone.clear();
        if holds == Holds::Linear {
            (var.id, var.line) = (id, line);
        }
        if ty.is_some() {
            var.ty = ty;
        }
    }
}

/// Fields that are moved out on their own, and places that hold no value.
impl Walk<'_> {
    /// The place of the field `expr`, if it can be moved out of a variable that holds a linear
    /// value.
    pub(super) fn part_at(&mut self, expr: &Expr) -> Option<Place> {
        let part = self.linear_part(expr)?;
        self.parts.push(part);
        Some(Place::Part(self.parts.len() - 1))
    }

    /// The variable and the path of a field in it that Rust allows to move out.
    fn linear_part(&self, expr: &Expr) -> Option<(usize, linear_parts::Path)> {
        let (var, path) = self.place_path(expr)?;
        let is_linear = self.is_linear(self.state.vars[var].ty.as_ref());
        (!path.is_empty() && is_linear && self.can_move_from(expr) == Moves::Taken)
            .then_some((var, path))
    }

    pub(super) fn variable_of(&self, place: Place) -> Option<usize> {
        match place {
            Place::Var(var) => Some(var),
            Place::Part(part) => Some(self.parts[part].0),
            Place::Inside | Place::Temp => None,
        }
    }

    /// A pattern that moves nothing tells that the place holds no linear value.
    pub(super) fn take_unmoved(&mut self, place: Place) {
        match place {
            Place::Part(part) if self.is_captured(self.parts[part].0) => {}
            _ => self.take(place),
        }
    }

    /// A pattern destructures the value at `place`. With a `ref` in it, a field stays where it is.
    pub(super) fn take_destructured(&mut self, pat: &Pat, place: Place) {
        if !(matches!(place, Place::Part(_)) && binds_ref(pat)) {
            self.take(place);
        }
    }

    /// The place at `path` of the variable holds no value any more.
    pub(super) fn lose(&mut self, var: usize, path: linear_parts::Path) {
        let symbols = self.symbols;
        let one = &mut self.state.vars[var];
        one.gone.add(path);
        if let Some(ty) = &one.ty
            && symbols.is_linear(ty)
            && parts_left(symbols, ty, &one.gone).is_empty()
        {
            one.holds = Holds::Nothing;
        }
    }

    /// The place `expr` may get a new value through `&mut`.
    pub(super) fn refill(&mut self, expr: &Expr) {
        if let Some((var, path)) = self.place_path(expr) {
            self.refill_at(var, &path);
        }
    }

    pub(super) fn refill_at(&mut self, var: usize, path: &[Word]) {
        let one = &mut self.state.vars[var];
        if one.gone.forget(path) && one.holds == Holds::Nothing {
            one.holds = Holds::Linear;
        }
    }

    /// The field at `path` of the variable gets a new value.
    fn assign_part(&mut self, var: usize, path: &[Word], line: Line) {
        let symbols = self.symbols;
        let id = self.next_var;
        self.next_var += 1;
        let one = &mut self.state.vars[var];
        let Some(ty) = one.ty.clone() else { return };
        // A value that is still there is lost: moving the fields out afterwards cannot make up for
        // it.
        if !one.gone.covers(path)
            && one.holds != Holds::Nothing
            && linear_parts::type_at(symbols, &ty, path).is_none_or(|ty| symbols.is_linear(&ty))
            && parts_left(symbols, &ty, &one.gone)
                .iter()
                .any(|left| left.starts_with(path) || path.starts_with(left))
        {
            one.gone.overwrite();
        }
        one.gone.remove_at(path);
        if one.holds == Holds::Nothing && !parts_left(symbols, &ty, &one.gone).is_empty() {
            one.holds = Holds::Linear;
            (one.id, one.line) = (id, line);
        }
    }

    /// `left = value`, where the value is `None` or an empty container: a field holds nothing then.
    pub(super) fn emptied_by(&mut self, left: &Expr, value: &Expr) {
        if makes_empty(value)
            && let Some((var, path)) = self.linear_part(left)
            && let Some(ty) = self.type_in_place(left)
            && (may_be_empty(&ty))
            && (ty.std_key() != "Option"
                || matches!(value, Expr::Path(path) if is_name(&path.path, "None")))
        {
            self.lose(var, path);
        }
    }

    /// `mem::take(&mut expr)` leaves an `Option` or a container of a field empty.
    pub(super) fn take_default(&mut self, expr: &Expr) {
        if let Some((var, path)) = self.linear_part(expr)
            && self.type_in_place(expr).is_some_and(|ty| may_be_empty(&ty))
        {
            self.lose(var, path);
        }
    }

    /// `Owner { .., ..rest }` moves the fields of `rest` that are not written.
    pub(super) fn move_rest(&mut self, owner: &FieldsOf, rest: &Expr, written: &[Word]) {
        let Some((var, path)) = self.place_path(rest) else {
            return;
        };
        if !self.is_linear(self.state.vars[var].ty.as_ref())
            || self.can_move_from(rest) != Moves::Taken
        {
            return;
        }
        let Some(of) = self.type_in_place(rest) else {
            return;
        };
        let symbols = self.symbols;
        for field in symbols.fields_of(owner) {
            if !written.contains(field) && self.can_move_field(&of, field) == Moves::Taken {
                let mut path = path.clone();
                path.push(field.clone());
                self.lose(var, path);
            }
        }
    }
}

/// Whether a name in the pattern is bound by reference.
fn binds_ref(pat: &Pat) -> bool {
    struct Refs(bool);
    impl<'ast> Visit<'ast> for Refs {
        fn visit_pat_ident(&mut self, name: &'ast syn::PatIdent) {
            self.0 |= name.by_ref.is_some();
            syn::visit::visit_pat_ident(self, name);
        }
    }
    let mut found = Refs(false);
    found.visit_pat(pat);
    found.0
}

/// The left side of a destructuring assignment as a pattern, in which each assigned place (`x.a`,
/// `*x`) is a name. `None` for a single place.
fn pattern_assigned(left: &Expr) -> Option<Pat> {
    fn name_places(left: &mut Expr) {
        match left {
            Expr::Tuple(tuple) => tuple.elems.iter_mut().for_each(name_places),
            Expr::Array(array) => array.elems.iter_mut().for_each(name_places),
            Expr::Call(call) => call.args.iter_mut().for_each(name_places),
            Expr::Struct(literal) => {
                let fields = literal.fields.iter_mut();
                fields.for_each(|field| name_places(&mut field.expr));
            }
            Expr::Paren(inner) => name_places(&mut inner.expr),
            Expr::Path(_) | Expr::Infer(_) | Expr::Range(_) => {}
            place => *place = syn::parse_quote_spanned!(place.span()=> place),
        }
    }
    match left {
        Expr::Paren(inner) => pattern_assigned(&inner.expr),
        Expr::Tuple(_) | Expr::Array(_) | Expr::Call(_) | Expr::Struct(_) => {
            let mut left = left.clone();
            name_places(&mut left);
            Pat::parse_single.parse2(left.to_token_stream()).ok()
        }
        _ => None,
    }
}
