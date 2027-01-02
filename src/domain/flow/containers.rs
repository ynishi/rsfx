//! In [`flow`](super): containers, `Option` and `Result`: their methods, and what a condition or a
//! pattern shows of them.

use super::{ClosureHint, Holds, Line, Moves, Place, Walk};
use crate::domain::code::RsfxCode;
use crate::domain::linear_parts;
use crate::domain::linear_parts::{
    clone_copies_reference, may_match, may_remain, none_holds_linear, variants_of,
};
use crate::domain::macro_args::matches_args;
use crate::domain::symbols::{ARRAY, Ty, names_of};
use crate::domain::types::{inserted_type_args, is_container, is_inserting, is_iterator};
use crate::domain::word::{Word, is_name};
use syn::{Expr, Pat};

/// A place with an `Option` or a `Result` that an expression shows.
pub(super) struct Shown {
    var: usize,
    path: linear_parts::Path,
    ty: Ty,
}

impl<'a> Walk<'a> {
    /// The container that a condition tests, and whether it is empty where the condition is true.
    pub(super) fn emptiness_test(&self, expr: &Expr) -> Option<(usize, bool)> {
        match expr {
            Expr::Paren(inner) => self.emptiness_test(&inner.expr),
            Expr::MethodCall(call) if Word::of(&call.method) == "is_empty" => {
                self.container_var(&call.receiver).map(|idx| (idx, true))
            }
            Expr::Binary(both) => {
                let is_empty = match both.op {
                    syn::BinOp::Eq(_) => true,
                    syn::BinOp::Ne(_) | syn::BinOp::Gt(_) => false,
                    _ => return None,
                };
                let (Expr::MethodCall(call), Expr::Lit(right)) = (&*both.left, &*both.right) else {
                    return None;
                };
                let is_zero =
                    matches!(&right.lit, syn::Lit::Int(int) if int.base10_digits() == "0");
                let idx = self.container_var(&call.receiver)?;
                (is_zero && Word::of(&call.method) == "len").then_some((idx, is_empty))
            }
            _ => None,
        }
    }

    /// The variable an expression names, if it is a container of linear values.
    pub(super) fn container_var(&self, expr: &Expr) -> Option<usize> {
        let Expr::Path(path) = expr else { return None };
        let idx = self.var_at(path.path.get_ident()?)?;
        let ty = self.state.vars[idx].ty.as_ref()?;
        (is_container(ty.std_key()) && self.symbols.is_linear(ty)).then_some(idx)
    }

    /// If `pat` matches every `Some` and it did not match, the container that `expr` (`v.pop()`)
    /// takes from is empty.
    pub(super) fn check_exhausted(&mut self, pat: &Pat, expr: &Expr) {
        if self.matches_every_payload(pat) {
            self.mark_empty(expr);
        }
    }

    /// `expr` (`v.pop()`) yielded `None`.
    pub(super) fn mark_empty(&mut self, expr: &Expr) {
        let Expr::MethodCall(call) = expr else { return };
        let Some(idx) = self.container_var(&call.receiver) else {
            return;
        };
        let name = Word::of(&call.method);
        let ty = self.state.vars[idx].ty.as_ref();
        let signals_empty = match ty.is_some_and(|ty| is_iterator(ty.std_key())) {
            true => matches!(name.key(), "next" | "next_back" | "peek"),
            false => matches!(
                name.key(),
                "pop"
                    | "pop_front"
                    | "pop_back"
                    | "pop_first"
                    | "pop_last"
                    | "first"
                    | "last"
                    | "front"
                    | "back"
                    | "peek"
            ),
        };
        if signals_empty {
            self.take(Place::Var(idx));
        }
    }

    /// `v.push(..)` and the like: the variable is non-empty from here on.
    pub(super) fn fill(&mut self, idx: usize, holds: Holds, line: Line) {
        let id = self.next_var;
        self.next_var += 1;
        let var = &mut self.state.vars[idx];
        if var.holds == Holds::Nothing {
            (var.id, var.line) = (id, line);
        }
        var.holds = holds;
    }

    /// A method of a container or an iterator that holds linear values, or receives one: what
    /// happens to the values inside. Type inference determines its return type.
    pub(super) fn container_call(
        &mut self,
        call: &syn::ExprMethodCall,
        name: &str,
        on: &Ty,
        place: Place,
        line: Line,
    ) -> Option<Ty> {
        let given = self.args(&call.args, None);
        let by_ref = on.by_ref;
        let is_iterator = is_iterator(on.std_key());
        // `into_iter().map(drop)`
        let drops = call.args.iter().any(|arg| names_function(arg, "drop"));
        if is_inserting(name) && !is_iterator {
            if name == "append"
                && let Some(Expr::Reference(from)) = call.args.first()
                && let Some(idx) = self.container_var(&from.expr)
            {
                self.take(Place::Var(idx));
            }
            let now = inserted_type_args(name, on, &given).map(|args| Ty { args, ..on.clone() });
            if let (Some(now), Place::Var(idx)) = (now, place)
                && !by_ref
                && self.symbols.is_linear(&now)
            {
                if !self.is_linear(self.state.vars[idx].ty.as_ref()) {
                    self.state.vars[idx].ty = Some(now);
                }
                self.fill(idx, Holds::Linear, line);
            }
            return None;
        }
        let may_drop = if is_iterator {
            matches!(
                name,
                "filter"
                    | "take"
                    | "take_while"
                    | "skip"
                    | "skip_while"
                    | "step_by"
                    | "nth"
                    | "nth_back"
                    | "last"
                    | "count"
                    | "find"
                    | "find_map"
                    | "rfind"
                    | "any"
                    | "all"
                    | "position"
                    | "rposition"
                    | "map_while"
                    | "max"
                    | "min"
                    | "max_by"
                    | "min_by"
                    | "max_by_key"
                    | "min_by_key"
            ) || (matches!(name, "next" | "next_back") && matches!(place, Place::Temp))
        } else {
            matches!(
                name,
                "clear"
                    | "truncate"
                    | "retain"
                    | "retain_mut"
                    | "dedup"
                    | "dedup_by"
                    | "dedup_by_key"
            )
        };
        let is_empty = matches!(place, Place::Var(idx) if !by_ref && self.state.vars[idx].holds == Holds::Nothing);
        if (may_drop || drops) && !is_empty && !(by_ref && is_iterator) && self.state.reachable {
            self.report(
                RsfxCode::E0201,
                format!(
                    "function `{}` may drop linear values of `{}` with `{name}`",
                    self.func.name.written(),
                    on.clone().owned()
                ),
                line,
            );
        }
        if by_ref {
            return None;
        }
        let takes = if is_iterator {
            !matches!(
                name,
                "next"
                    | "next_back"
                    | "nth"
                    | "nth_back"
                    | "peek"
                    | "peek_mut"
                    | "by_ref"
                    | "size_hint"
                    | "len"
                    | "find"
                    | "find_map"
                    | "any"
                    | "all"
                    | "position"
                    | "rposition"
            )
        } else {
            let is_whole = matches!(call.args.first(), Some(Expr::Range(range)) if range.start.is_none() && range.end.is_none());
            name == "clear"
                || name.starts_with("into")
                || (name == "drain" && (is_whole || call.args.is_empty()))
        };
        // For a temporary, what a method such as `any` leaves unread was reported above, so it is
        // taken here and not reported again.
        // Of a field, only iterating over it moves the whole container to where its values are
        // followed.
        if matches!(place, Place::Part(_)) && name != "into_iter" {
        } else if takes || (may_drop && matches!(place, Place::Temp)) {
            self.take(place);
        } else {
            self.discard_temporary(Some(on), place, line);
        }
        (name == "by_ref").then(|| on.clone().referenced())
    }

    /// A method that may get `&mut` of its receiver.
    pub(super) fn refill_receiver(
        &mut self,
        call: &syn::ExprMethodCall,
        ty: Option<&Ty>,
        name: &Word,
    ) {
        if !only_reads(ty, name.key()) {
            self.refill(&call.receiver);
        }
    }

    /// A method of `Result` or `Option` that does not only borrow its receiver.
    fn take_wrapped(&mut self, call: &syn::ExprMethodCall, name: &str, wrapped: &Ty, place: Place) {
        // A field stays where its method does not move the value out of it, or drops it, as
        // `map(drop)` does.
        if matches!(place, Place::Part(_)) {
            let mut args = call.args.iter();
            let drops =
                args.any(|arg| names_function(arg, "drop") || names_function(arg, "forget"));
            if drops || !self.moves_out(name, wrapped) {
                return;
            }
        }
        self.take(place);
    }

    /// A method of `Result` or `Option`: what happens to the value inside.
    pub(super) fn wrapper_call(
        &mut self,
        call: &syn::ExprMethodCall,
        name: &str,
        wrapped: &Ty,
        place: Place,
        line: Line,
    ) -> Option<Ty> {
        let payload = wrapped.payload();
        let takes_payload = matches!(
            name,
            "map" | "and_then" | "map_or" | "map_or_else" | "is_some_and" | "is_ok_and" | "inspect"
        );
        let borrows = matches!(
            name,
            "is_ok"
                | "is_err"
                | "is_some"
                | "is_none"
                | "as_ref"
                | "as_mut"
                | "as_deref"
                | "iter"
                | "clone"
                | "cloned"
                | "copied"
        );
        if !borrows {
            self.take_wrapped(call, name, wrapped, place);
        }
        let mut given = None;
        for arg in &call.args {
            given = match arg {
                Expr::Closure(closure) => self.closure(
                    closure,
                    ClosureHint {
                        param: payload.clone().filter(|_| takes_payload).map(|ty| {
                            if name == "inspect" {
                                ty.referenced()
                            } else {
                                ty
                            }
                        }),
                        capabilities: None,
                        is_ambiguous: false,
                    },
                ),
                _ => self.value(arg, false),
            };
        }
        if borrows {
            self.discard_temporary(Some(wrapped), place, line);
        }
        let again = |wrapper: &str, inner: Option<Ty>| Some(Ty::std(wrapper, vec![inner?]));
        match name {
            "unwrap" | "expect" | "unwrap_or" | "unwrap_or_else" | "unwrap_or_default" => payload,
            "map_err" | "or_else" | "or" | "inspect" | "take" | "filter" => Some(wrapped.clone()),
            "ok" => again("Option", payload),
            "ok_or" | "ok_or_else" => again("Result", payload),
            "map" => again(wrapped.name.written(), given),
            "and_then" | "map_or" | "map_or_else" => given,
            "as_ref" | "as_mut" => Some(wrapped.clone().referenced()),
            "clone" | "cloned" | "copied" => Some(self.type_of_wrapper_clone(name, wrapped)),
            _ => None,
        }
    }

    /// Whether this method of an `Option` or a `Result` in a field moves its value out, so that
    /// nothing linear is dropped in it.
    fn moves_out(&self, name: &str, wrapped: &Ty) -> bool {
        match name {
            "unwrap" | "expect" => true,
            "take" | "unwrap_or" | "unwrap_or_else" | "unwrap_or_default" | "map" | "and_then"
            | "map_or" | "map_or_else" | "ok" | "ok_or" | "ok_or_else" | "map_err" | "or_else"
            | "into_iter" => {
                wrapped.std_key() != "Result" || none_holds_linear(self.symbols, wrapped, &["Err"])
            }
            _ => false,
        }
    }

    /// The type of what `clone`, `cloned` or `copied` of an `Option` or a `Result` returns.
    fn type_of_wrapper_clone(&self, name: &str, wrapped: &Ty) -> Ty {
        if name == "clone" && clone_copies_reference(self.symbols, wrapped) {
            return wrapped.clone();
        }
        // A reference in it is copied.
        if name == "clone" {
            return wrapped.clone().owned();
        }
        Ty {
            args: wrapped.args.iter().cloned().map(Ty::owned).collect(),
            ..wrapped.clone().owned()
        }
    }

    /// The `Option` or `Result` of a variable, or of a field of one, that `expr` shows: `x`, `&x`
    /// or `x.as_ref()`.
    pub(super) fn viewed(&self, expr: &Expr) -> Option<Box<Shown>> {
        match expr {
            Expr::Paren(inner) => self.viewed(&inner.expr),
            Expr::Group(inner) => self.viewed(&inner.expr),
            Expr::Reference(inner) => self.viewed(&inner.expr),
            Expr::MethodCall(call)
                if call.args.is_empty()
                    && matches!(
                        Word::of(&call.method).key(),
                        "as_ref" | "as_mut" | "as_deref" | "as_deref_mut"
                    ) =>
            {
                self.viewed(&call.receiver)
            }
            _ => {
                let (var, path) = self.place_path(expr)?;
                let ty = self.type_in_place(expr)?;
                let is_std = ty.is_wrapper() && !self.symbols.is_program_type(&ty);
                (is_std && !ty.by_ref && self.can_move_from(expr) == Moves::Taken)
                    .then(|| Box::new(Shown { var, path, ty }))
            }
        }
    }

    /// Where the shown value is one of `variants` only.
    pub(super) fn lose_if_empty(&mut self, shown: &Shown, variants: &[&str]) {
        // A variable that a pattern has emptied as a whole needs no mark, and a later `&mut`
        // borrow must not bring its value back.
        let is_done = shown.path.is_empty() && self.state.vars[shown.var].holds == Holds::Nothing;
        if !is_done
            && !self.is_captured(shown.var)
            && self.is_linear(self.state.vars[shown.var].ty.as_ref())
            && none_holds_linear(self.symbols, &shown.ty, variants)
        {
            self.lose(shown.var, shown.path.clone());
        }
    }

    /// Whether the pattern matches every value.
    fn matches_all(&self, pat: &Pat) -> bool {
        match pat {
            Pat::Ident(name) => self.is_binding(name) && self.cannot_fail(pat),
            _ => self.cannot_fail(pat),
        }
    }

    /// Where `pat` matched the shown value, after the patterns in `earlier` did not.
    pub(super) fn matched(&mut self, shown: Option<&Shown>, pat: &Pat, earlier: &[&Pat]) {
        let Some(shown) = shown else { return };
        let all = variants_of(&shown.ty);
        let mut variants = may_match(pat, all);
        for earlier in earlier {
            let remain = may_remain(earlier, all, &|pat| self.matches_all(pat));
            variants.retain(|one| remain.contains(one));
        }
        self.lose_if_empty(shown, &variants);
    }

    /// Where `pat` did not match the shown value.
    pub(super) fn unmatched(&mut self, shown: Option<&Shown>, pat: &Pat) {
        let Some(shown) = shown else { return };
        let all = variants_of(&shown.ty);
        let variants = may_remain(pat, all, &|pat| self.matches_all(pat));
        self.lose_if_empty(shown, &variants);
    }

    /// A condition that tells the variant of an `Option` or a `Result`: the shown value, and the
    /// variants it may be of where the condition is true and where it is false.
    pub(super) fn variant_test(
        &self,
        expr: &Expr,
    ) -> Option<(Box<Shown>, Vec<&'static str>, Vec<&'static str>)> {
        match expr {
            Expr::Paren(inner) => self.variant_test(&inner.expr),
            Expr::MethodCall(call) if call.args.is_empty() => {
                let shown = self.viewed(&call.receiver)?;
                let (of, when_true, when_false) = match Word::of(&call.method).key() {
                    "is_none" => ("Option", "None", "Some"),
                    "is_some" => ("Option", "Some", "None"),
                    "is_ok" => ("Result", "Ok", "Err"),
                    "is_err" => ("Result", "Err", "Ok"),
                    _ => return None,
                };
                (shown.ty.std_key() == of).then(|| (shown, vec![when_true], vec![when_false]))
            }
            Expr::Macro(call) if is_name(&call.mac.path, "matches") => {
                let names = names_of(&call.mac.path);
                if !self.symbols.is_macro_of_std(&names, self.module) {
                    return None;
                }
                let matches = matches_args(&call.mac)?;
                let shown = self.viewed(&matches.value)?;
                let all = variants_of(&shown.ty);
                let when_true = may_match(&matches.pat, all);
                let when_false = match matches.guard {
                    Some(_) => all.to_vec(),
                    None => may_remain(&matches.pat, all, &|pat| self.matches_all(pat)),
                };
                Some((shown, when_true, when_false))
            }
            _ => None,
        }
    }
}

/// Whether `expr` is a path to a function of this name.
fn names_function(expr: &Expr, name: &str) -> bool {
    let Expr::Path(path) = expr else {
        return false;
    };
    let last = path.path.segments.last();
    last.is_some_and(|last| Word::of(&last.ident) == name)
}

/// Whether a method of this name on a value of `ty` certainly changes nothing in it.
fn only_reads(ty: Option<&Ty>, name: &str) -> bool {
    ty.is_some_and(|ty| ty.is_wrapper() || is_container(ty.std_key()))
        && matches!(
            name,
            "is_none" | "is_some" | "is_ok" | "is_err" | "as_ref" | "as_deref" | "len" | "is_empty"
        )
}

/// Whether an expression constructs an empty container (or `None`).
pub(super) fn makes_empty(expr: &Expr) -> bool {
    match expr {
        Expr::Paren(inner) => makes_empty(&inner.expr),
        Expr::Path(path) => is_name(&path.path, "None"),
        Expr::Array(array) => array.elems.is_empty(),
        Expr::Macro(call) => is_name(&call.mac.path, "vec") && call.mac.tokens.is_empty(),
        Expr::Call(call) => matches!(
            &*call.func,
            Expr::Path(path) if path.path.segments.last().is_some_and(|last| {
                Word::of(&last.ident) == "with_capacity" || (call.args.is_empty()     && (Word::of(&last.ident) == "new" || Word::of(&last.ident) == "default"))
            })
        ),
        _ => false,
    }
}

pub(super) fn may_be_empty(ty: &Ty) -> bool {
    !ty.by_ref && (ty.std_key() == "Option" || (is_container(ty.std_key()) && ty.name != ARRAY))
}
