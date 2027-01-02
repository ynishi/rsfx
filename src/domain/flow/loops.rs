//! In [`flow`](super): code that may run any number of times, or later: loops, closures, `async`
//! blocks, jumps.

use super::effects::capability_param;
use super::exits::{is_error, join_gone};
use super::{
    ClosureHint, Frame, Holds, Line, LocalName, Loop, Place, REST, State, Var, Walk, used,
};
use crate::domain::ast::Effect;
use crate::domain::code::RsfxCode;
use crate::domain::edits::Spot;
use crate::domain::macros::Origin;
use crate::domain::symbols::Ty;
use crate::domain::types::{innermost_variable, iteration_item};
use crate::domain::word::Word;
use std::collections::{BTreeMap, BTreeSet};
use syn::spanned::Spanned;
use syn::{Expr, Pat};

#[derive(Clone, Copy)]
enum Head<'e> {
    Forever,
    While(&'e Expr),
    /// With the type of the linear values it iterates over.
    For(&'e Pat, Option<&'e Ty>),
}

impl<'a> Walk<'a> {
    /// `?`, `return`, `break` and `continue`.
    pub(super) fn leaving(&mut self, expr: &Expr) -> Option<Ty> {
        match expr {
            Expr::Try(inner) => {
                let ty = self.value(&inner.expr, false);
                self.early_exit(true);
                self.exit(true);
                return ty.and_then(|ty| ty.payload());
            }
            Expr::Return(ret) => {
                if let Some(value) = &ret.expr {
                    self.value(value, false);
                }
                let is_error = ret.expr.as_deref().is_some_and(is_error);
                self.early_exit(is_error);
                self.exit(is_error);
                self.state.reachable = false;
            }
            Expr::Break(leave) => {
                let ty = leave.expr.as_ref().and_then(|e| self.value(e, false));
                self.jump(leave.label.as_ref(), Some(ty));
            }
            Expr::Continue(next) => self.jump(next.label.as_ref(), None),
            _ => {}
        }
        None
    }

    pub(super) fn loop_of(&mut self, expr: &Expr) -> Option<Ty> {
        let line = self.line(expr.span());
        match expr {
            Expr::Loop(l) => self.repeat(l.label.as_ref(), Head::Forever, &l.body, line),
            Expr::While(l) => self.repeat(l.label.as_ref(), Head::While(&l.cond), &l.body, line),
            Expr::ForLoop(l) => {
                let over = self.value(&l.expr, false);
                self.use_io_method(&l.expr, over.as_ref(), "into_iter", "for", line);
                let over = over.filter(|ty| self.symbols.is_linear(ty));
                let head = Head::For(&l.pat, over.as_ref());
                self.repeat(l.label.as_ref(), head, &l.body, line)
            }
            _ => None,
        }
    }

    pub(super) fn labeled_block(
        &mut self,
        label: &syn::Label,
        block: &syn::Block,
        line: Line,
    ) -> Option<Ty> {
        self.enter_loop(Some(label), true);
        let ty = self.block(block, false);
        let frame = self.loops.pop();
        let mut states = vec![self.state.clone()];
        let mut broke = None;
        if let Some(frame) = frame {
            states.extend(frame.breaks);
            broke = frame.ty;
        }
        self.join_all(states, line);
        ty.or(broke).map(Ty::any)
    }

    /// Walks code that has its own `return` and `?` and may run any number of times.
    pub(super) fn walk_detached<T>(&mut self, walk: impl FnOnce(&mut Self) -> T) -> T {
        let base = self.state.vars.len();
        let before = self.state.clone();
        let floor = self.floor.replace(base);
        let loops = std::mem::take(&mut self.loops);
        let outer = std::mem::replace(&mut self.destructured_on_exit, vec![BTreeSet::new(); base]);
        let value = walk(self);
        self.leave_scope(base);
        // What was destructured on a path that exited through `return` or `?` still counts
        // afterwards, and so does what was destructured before: the assignment of a new value
        // inside may never run.
        let inner = std::mem::replace(&mut self.destructured_on_exit, outer);
        let pairs = inner.into_iter().zip(&before.vars);
        for (var, (exited, before)) in self.state.vars.iter_mut().zip(pairs) {
            var.destructured.extend(exited);
            var.destructured.extend(before.destructured.iter().cloned());
        }
        self.loops = loops;
        self.floor = floor;
        self.state.reachable = before.reachable;
        // What leaves this code does not leave the code around it.
        self.state.doubts = before.doubts;
        for (effect, count) in &mut self.state.usage {
            let was = used(&before.usage, effect);
            if *count != was {
                *count = was.unbounded();
            }
        }
        value
    }

    pub(super) fn closure(&mut self, closure: &syn::ExprClosure, hint: ClosureHint) -> Option<Ty> {
        let outer = (self.available.clone(), self.withheld.clone());
        let line = self.line(closure.or1_token.span());
        let bar = closure.or1_token.span().byte_range().start;
        let with = self.text.code().body.with_closures.get(&bar).copied();
        if let Some(with) = with {
            match hint.capabilities.filter(|given| !given.is_empty()) {
                Some(given) => {
                    let effect = &given[0].effect;
                    let header = Spot::UpTo {
                        start: with,
                        next: bar,
                    };
                    self.edit(header, String::new(), effect, None);
                    let params: Vec<String> = given
                        .iter()
                        .map(|given| match given.is_open {
                            // The call determines its type.
                            true if given.is_mut => format!("{}: &mut _", self.capability(&given.effect)),
                            true => format!("{}: &_", self.capability(&given.effect)),
                            false => capability_param(&given.effect, given.is_mut, self.symbols),
                        })
                        .collect();
                    let comma = if closure.inputs.is_empty() || closure.inputs.trailing_punct() {
                        ""
                    } else {
                        ", "
                    };
                    let end = Spot::Before(closure.or2_token.span().byte_range().start);
                    self.edit(end, format!("{comma}{}", params.join(", ")), effect, None);
                    for one in given.iter().filter(|one| one.is_mut) {
                        // The enclosing capability is borrowed by the caller of the closure.
                        let whole = self.held(&one.effect).filter(|held| *held != one.effect);
                        if let Some(whole) = whole {
                            self.available.remove(&whole);
                            self.available.insert_mut(one.effect.clone(), true);
                            self.withheld.insert(whole, one.effect.clone());
                        }
                    }
                }
                None if hint.is_ambiguous => {}
                None => self.report(
                    RsfxCode::E0108,
                    format!(
                        "function `{}` has a `with |..|` closure that is not passed directly to a function with effects",
                        self.func.name.written()
                    ),
                    line,
                ),
            }
        } else if let Some(given) = hint.capabilities.filter(|given| !given.is_empty()) {
            let params: Vec<String> = given
                .iter()
                .map(|given| match given.is_open {
                    true if given.is_mut => "_: &mut _".to_string(),
                    true => "_: &_".to_string(),
                    false => {
                        let ty = capability_param(&given.effect, given.is_mut, self.symbols);
                        let ty = ty.split_once(": ").map_or("_", |(_, ty)| ty);
                        format!("_: {ty}")
                    }
                })
                .collect();
            let comma = if closure.inputs.is_empty() || closure.inputs.trailing_punct() {
                ""
            } else {
                ", "
            };
            let end = Spot::Before(closure.or2_token.span().byte_range().start);
            let text = format!("{comma}{}", params.join(", "));
            self.edit(end, text, &given[0].effect, None);
        }
        let index = self.state.index.clone();
        let was_async = self.in_async;
        self.in_async |= closure.asyncness.is_some();
        let outer_frames = self.frames.len();
        self.frames.push(match &*closure.body {
            Expr::Block(_) => Frame::Again,
            _ => Frame::Bare,
        });
        let base = self.state.vars.len();
        self.frames.push(Frame::Scope {
            base,
            in_body: matches!(&*closure.body, Expr::Block(_)),
        });
        let value = self.walk_detached(|walk| {
            for (idx, param) in closure.inputs.iter().enumerate() {
                let ty = hint.param.as_ref().filter(|_| idx == 0);
                walk.bind_pat(param, ty, Place::Temp);
            }
            walk.value(&closure.body, false)
        });
        self.frames.truncate(outer_frames);
        self.in_async = was_async;
        (self.available, self.withheld) = outer;
        self.check_same_index(&index, "a closure", line);
        value
    }

    pub(super) fn async_block(&mut self, inner: &syn::ExprAsync) {
        let was_async = std::mem::replace(&mut self.in_async, true);
        self.walk_detached(|walk| {
            walk.frames.push(Frame::Again);
            walk.block(&inner.block, false);
            walk.frames.pop();
        });
        self.in_async = was_async;
    }

    /// Code that may run any number of times must leave every indexed effect in the state it
    /// found it.
    fn check_same_index(&mut self, before: &BTreeMap<Effect, Word>, within: &str, line: Line) {
        for (effect, state) in before {
            if self.state.index.get(effect).is_some_and(|now| now != state) {
                let shown = self.shown(effect);
                self.report_state_error(
                    effect,
                    format!("transitions `{shown}` out of state `{}` inside {within}, which may run any number of times", state.written()),
                    line,
                );
            }
        }
    }

    fn enter_loop(&mut self, label: Option<&syn::Label>, is_block: bool) {
        self.loops.push(Loop {
            label: label.map(|label| self.name(&label.name.ident)),
            is_block,
            base: self.state.vars.len(),
            breaks: Vec::new(),
            continues: Vec::new(),
            ty: None,
            rest: None,
        });
    }

    /// The loop or the block that a label refers to.
    fn labeled(&self, name: &LocalName) -> Option<usize> {
        let is_it = |at: usize, origin: &Origin| {
            let label = self.loops[at].label.as_ref();
            label.is_some_and(|label| label.text == name.text && label.origin == *origin)
        };
        let around = |_, outer: &Origin| Some(self.around_macro(name, outer)?.1);
        innermost_variable(self.loops.len(), &name.origin, is_it, around)
    }

    /// `break` (with the type of its value) or `continue` (`None`).
    fn jump(&mut self, label: Option<&syn::Lifetime>, breaks: Option<Option<Ty>>) {
        let target = match label {
            Some(label) => self.labeled(&self.name(&label.ident)),
            None => self.loops.iter().rposition(|frame| !frame.is_block),
        };
        let Some(target) = target else {
            self.state.reachable = false;
            return;
        };
        let whole = self.state.clone();
        if breaks.is_none()
            && let Some(rest) = self.loops[target].rest
        {
            self.take(Place::Var(rest));
        }
        self.leave_scope(self.loops[target].base);
        let at_target = std::mem::replace(&mut self.state, whole);
        self.state.reachable = false;
        let frame = &mut self.loops[target];
        match breaks {
            Some(ty) => {
                frame.breaks.push(at_target);
                frame.ty = ty.or(frame.ty.take());
            }
            None => frame.continues.push(at_target),
        }
    }

    /// A loop is walked twice: first with its diagnostics discarded, to see what an iteration does
    /// before the next one, and then from a state that allows for any number of such iterations.
    fn repeat(
        &mut self,
        label: Option<&syn::Label>,
        head: Head<'_>,
        body: &syn::Block,
        line: Line,
    ) -> Option<Ty> {
        let entry = self.state.clone();
        let diagnostic_count = self.diagnostics.len();
        let exits = self.exits.len();
        let reported_vars = self.reported_vars.clone();
        let reported_state_errors = self.reported_state_errors.clone();
        let reused_patterns = self.reused_patterns.clone();
        let (_, iterations, _) = self.walk_iteration(label, head, body);
        self.diagnostics.truncate(diagnostic_count);
        self.exits.truncate(exits);
        self.reported_vars = reported_vars;
        self.reported_state_errors = reported_state_errors;
        self.reused_patterns = reused_patterns;

        self.state = entry.clone();
        for iteration in iterations.iter().filter(|one| one.reachable) {
            // As where paths join, an iteration that may have left the loop does not count: if the
            // macro always leaves, there is no second one.
            if entry.is_surer_than(&iteration.doubts) {
                self.leave_uncounted(&iteration.usage, &entry.usage);
                continue;
            }
            for (var, after) in self.state.vars.iter_mut().zip(&iteration.vars) {
                // What an iteration destructured is still destructured where the next one starts.
                var.destructured.extend(after.destructured.iter().cloned());
                let was_empty = var.holds == Holds::Nothing;
                join_gone(var, after);
                if was_empty && after.holds != Holds::Nothing {
                    *var = Var {
                        holds: Holds::Maybe,
                        gone: std::mem::take(&mut var.gone),
                        destructured: std::mem::take(&mut var.destructured),
                        ..after.clone()
                    };
                }
            }
            for (effect, count) in &iteration.usage {
                let was = used(&self.state.usage, effect);
                if *count != used(&entry.usage, effect) {
                    self.state.usage.insert(effect.clone(), was.unbounded());
                }
            }
            for (effect, state) in &entry.index {
                if iteration.index.get(effect).is_some_and(|now| now != state) {
                    let shown = self.shown(effect);
                    self.report_state_error(
                        effect,
                        format!("transitions `{shown}` out of state `{}` inside a loop, which may run any number of times", state.written()),
                        line,
                    );
                }
            }
        }
        let start = self.state.vars.clone();
        let (not_entered, mut iterations, frame) = self.walk_iteration(label, head, body);
        if let Head::While(_) = head {
            // The loop exits through the condition: what the condition empties is empty on exit.
            for iteration in &mut iterations {
                for (idx, before) in start.iter().enumerate() {
                    if before.holds != Holds::Nothing
                        && not_entered.vars[idx].holds == Holds::Nothing
                    {
                        iteration.vars[idx].holds = Holds::Nothing;
                        iteration.vars[idx].gone = not_entered.vars[idx].gone.clone();
                    }
                }
            }
        }
        let mut states = frame.breaks;
        if !matches!(head, Head::Forever) {
            states.push(not_entered);
            states.extend(iterations);
        }
        self.state = entry;
        self.join_all(states, line);
        frame.ty
    }

    /// One iteration: the state where the loop's head exits, the states that continue to the next
    /// iteration, and the loop's frame.
    fn walk_iteration(
        &mut self,
        label: Option<&syn::Label>,
        head: Head<'_>,
        body: &syn::Block,
    ) -> (State, Vec<State>, Loop) {
        let base = self.state.vars.len();
        self.enter_loop(label, false);
        let outer_frames = self.frames.len();
        self.frames.push(Frame::Again);
        self.frames.push(Frame::Scope {
            base,
            in_body: false,
        });
        let mut ended = self.state.clone();
        match head {
            Head::Forever => {}
            Head::While(condition) => {
                self.frames.push(Frame::WhileHead);
                let (held, not) = self.condition(condition, None);
                self.frames.pop();
                ended = not;
                self.state = held;
            }
            Head::For(pat, over) => {
                if let Some(over) = over {
                    let line = self.line(pat.span());
                    self.bind(LocalName::plain(REST), Some(over.clone()), line);
                    if let Some(frame) = self.loops.last_mut() {
                        frame.rest = Some(base);
                    }
                }
                self.bind_pat(pat, over.and_then(iteration_item).as_ref(), Place::Temp);
            }
        }
        self.enter_body();
        let ty = self.block(body, false);
        self.frames.truncate(outer_frames);
        self.discard(ty.as_ref(), self.line(body.span()));
        if self.loops.last().is_some_and(|frame| frame.rest.is_some()) {
            self.take(Place::Var(base));
        }
        self.leave_scope(base);
        let Some(mut frame) = self.loops.pop() else {
            unreachable!("the frame of this iteration");
        };
        let mut iterations = std::mem::take(&mut frame.continues);
        iterations.push(self.state.clone());
        (ended, iterations, frame)
    }
}

/// Whether a parameter's type is a closure bound (`impl FnMut(..)`, `&mut dyn FnMut(..)`,
/// or a generic type parameter `F` bounded by `Fn` / `FnMut` / `FnOnce`).
pub(super) fn is_closure_type(ty: &syn::Type, closure_type_params: &BTreeSet<Word>) -> bool {
    let bounds = match ty {
        syn::Type::ImplTrait(ty) => &ty.bounds,
        syn::Type::TraitObject(ty) => &ty.bounds,
        syn::Type::Path(path) => {
            return path
                .path
                .get_ident()
                .is_some_and(|ident| closure_type_params.contains(&Word::of(ident)));
        }
        syn::Type::Reference(ty) => return is_closure_type(&ty.elem, closure_type_params),
        syn::Type::Paren(ty) => return is_closure_type(&ty.elem, closure_type_params),
        _ => return false,
    };
    bounds.iter().any(|bound| match bound {
        syn::TypeParamBound::Trait(bound) => {
            bound.path.segments.last().is_some_and(|last| {
                matches!(Word::of(&last.ident).key(), "Fn" | "FnMut" | "FnOnce")
            })
        }
        _ => false,
    })
}
