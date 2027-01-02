//! In [`flow`](super): where paths join, end and leave a scope, and what is left unconsumed there.

use super::{Exit, Holds, Line, REST, State, Usage, Var, Walk, used};
use crate::domain::ast::Effect;
use crate::domain::code::RsfxCode;
use crate::domain::linear_parts::parts_left;
use crate::domain::symbols::Ty;
use crate::domain::word::Word;
use std::collections::BTreeSet;
use syn::Expr;

impl State {
    /// Whether the other path has every doubt of this one, and more: then it may not get to where the
    /// two join, and this one does, as far as its doubts are those from before the paths parted.
    pub(super) fn is_surer_than(&self, other: &BTreeSet<usize>) -> bool {
        self.doubts.is_subset(other) && self.doubts.len() < other.len()
    }
}

impl<'a> Walk<'a> {
    pub(super) fn report_unconsumed(&mut self, var: &Var, how: &str) {
        if var.holds == Holds::Nothing || !self.reported_vars.insert(var.id) {
            return;
        }
        let ty = var.ty.as_ref().map(Ty::to_string).unwrap_or_default();
        let message = if var.name.text == REST {
            format!(
                "function `{}` may exit a `for` over linear values (`{ty}`) before it consumes all of them; the rest is dropped",
                self.func.name.written()
            )
        } else {
            format!(
                "linear value `{}: {ty}` in function `{}` {how}{}",
                var.name.text.written(),
                self.func.name.written(),
                self.left_in(var)
            )
        };
        self.report(RsfxCode::E0201, message, var.line);
    }

    /// Drops the variables from `base` on.
    pub(super) fn leave_scope(&mut self, base: usize) {
        let dropped = self.state.vars.split_off(base.min(self.state.vars.len()));
        if self.state.reachable {
            for var in &dropped {
                self.report_unconsumed(
                    var,
                    if var.holds == Holds::Maybe {
                        "is not consumed on all branches"
                    } else {
                        "is dropped without being consumed"
                    },
                );
            }
        }
    }

    /// The function exits here with an error: the proofs it holds no longer have to be consumed.
    pub(super) fn release_proofs(&mut self) {
        let from = self.floor.unwrap_or(0);
        for idx in from..self.state.vars.len() {
            let var = &self.state.vars[idx];
            let kind = var.ty.as_ref().and_then(|ty| self.symbols.linear_kind(ty));
            if kind == Some(true) {
                self.state.vars[idx].holds = Holds::Nothing;
            }
        }
    }

    /// `return` or `?`: what the function (or the closure) still holds is dropped.
    pub(super) fn early_exit(&mut self, is_error: bool) {
        if !self.state.reachable {
            return;
        }
        // Destructurings on this path are still in effect where the closure ends.
        for (exited, var) in self.destructured_on_exit.iter_mut().zip(&self.state.vars) {
            exited.extend(var.destructured.iter().cloned());
        }
        // After `?` the function continues with what it holds.
        let vars = self.state.vars.clone();
        if is_error {
            self.release_proofs();
        }
        self.report_early_drops();
        self.state.vars = vars;
    }

    fn report_early_drops(&mut self) {
        let floor = self.floor.unwrap_or(0);
        for i in floor..self.state.vars.len() {
            let var = self.state.vars[i].clone();
            self.report_unconsumed(
                &var,
                "may be dropped on early return (`?`/`return`) before being consumed",
            );
        }
    }

    pub(super) fn exit(&mut self, is_error: bool) {
        if self.state.reachable && self.floor.is_none() {
            self.exits.push(Exit {
                usage: self.state.usage.clone(),
                index: self.state.index.clone(),
                is_error,
                doubts: self.state.doubts.clone(),
            });
        }
    }

    /// Records the effects that a path which does not count uses in another way than `counted`, the
    /// uses that do.
    pub(super) fn leave_uncounted(&mut self, path: &Usage, counted: &Usage) {
        let effects = path.keys().chain(counted.keys());
        let others = effects.filter(|effect| used(path, effect) != used(counted, effect));
        self.uncounted.extend(others.cloned());
    }

    pub(super) fn join(&mut self, a: State, b: State, line: Line) -> State {
        if !a.reachable {
            return b;
        }
        if !b.reachable {
            return a;
        }
        // The other one may have left before it gets here.
        if b.is_surer_than(&a.doubts) {
            self.leave_uncounted(&a.usage, &b.usage);
            return b;
        }
        if a.is_surer_than(&b.doubts) {
            self.leave_uncounted(&b.usage, &a.usage);
            return a;
        }
        let mut joined = a;
        joined.doubts.extend(&b.doubts);
        for (var, other) in joined.vars.iter_mut().zip(&b.vars) {
            let held_nothing = var.holds == Holds::Nothing;
            join_gone(var, other);
            if var.holds != other.holds {
                var.holds = Holds::Maybe;
            }
            if held_nothing && other.holds != Holds::Nothing {
                (var.id, var.line, var.ty) = (other.id, other.line, other.ty.clone());
            }
            if var.ty.is_none() {
                var.ty = other.ty.clone();
            }
            // Destructured on one path, so it must not be used after the join.
            var.destructured.extend(other.destructured.iter().cloned());
        }
        let effects: BTreeSet<Effect> =
            joined.usage.keys().chain(b.usage.keys()).cloned().collect();
        for effect in effects {
            let count = used(&joined.usage, &effect).or(used(&b.usage, &effect));
            joined.usage.insert(effect, count);
        }
        let states = std::mem::take(&mut joined.index);
        for (effect, state) in states {
            match b.index.get(&effect) {
                Some(other) if *other == state => {
                    joined.index.insert(effect, state);
                }
                Some(other) => {
                    let shown = self.shown(&effect);
                    let message = format!(
                        "has divergent `{shown}` states across branches (`{}` vs `{}`)",
                        state.written(),
                        other.written()
                    );
                    self.report_state_error(&effect, message, line);
                }
                None => {}
            }
        }
        joined
    }

    pub(super) fn join_all(&mut self, states: Vec<State>, line: Line) {
        let mut states = states.into_iter();
        match states.next() {
            Some(first) => {
                let joined = states.fold(first, |joined, state| self.join(joined, state, line));
                self.state = joined;
            }
            None => self.state.reachable = false,
        }
    }

    /// The branches of a tail expression are separate exits, checked one by one: their indices need
    /// not agree. `exits` is the number of exits before them. As where paths join, one does not
    /// count if another one is surer.
    pub(super) fn join_exits(
        &mut self,
        mut states: Vec<State>,
        tail: bool,
        exits: usize,
        line: Line,
    ) {
        if tail && self.floor.is_none() {
            for exit in self.exits.split_off(exits) {
                let mut reached = states.iter().filter(|state| state.reachable);
                match reached.find(|state| state.is_surer_than(&exit.doubts)) {
                    Some(surer) => self.leave_uncounted(&exit.usage, &surer.usage),
                    None => self.exits.push(exit),
                }
            }
            for state in &mut states {
                state.index.clear();
            }
        }
        self.join_all(states, line);
    }

    /// The linear values that are left in a variable of which some were moved out, for a message.
    fn left_in(&self, var: &Var) -> String {
        let Some(ty) = var.ty.as_ref().filter(|_| !var.gone.is_empty()) else {
            return String::new();
        };
        let left: Vec<String> = parts_left(self.symbols, ty, &var.gone)
            .iter()
            .filter(|path| !path.is_empty())
            .map(|path| {
                let fields: String = path
                    .iter()
                    .map(|field| format!(".{}", field.written()))
                    .collect();
                format!("`{}{fields}`", var.name.text.written())
            })
            .collect();
        match left.len() {
            0 => String::new(),
            1 => format!(": {} is not moved out of it", left[0]),
            _ => format!(": {} are not moved out of it", left.join(" and ")),
        }
    }
}

/// Joins the places without a value of `var` with those of `other`, before their states are joined.
pub(super) fn join_gone(var: &mut Var, other: &Var) {
    match (var.holds == Holds::Nothing, other.holds == Holds::Nothing) {
        (true, true) => var.gone.union(&other.gone),
        (true, false) => var.gone.replace(&other.gone),
        (false, true) => {}
        (false, false) => var.gone.join(&other.gone),
    }
}

/// `Err(..)`: an exit with an error.
pub(super) fn is_error(expr: &Expr) -> bool {
    match expr {
        Expr::Paren(inner) => is_error(&inner.expr),
        Expr::Call(call) => matches!(
            &*call.func,
            Expr::Path(path) if path.path.segments.last().is_some_and(|last| Word::of(&last.ident) == "Err")
        ),
        _ => false,
    }
}
