//! In [`flow`](super): conditions, `if` and `match`.

use super::destructure::partition;
use super::patterns::{binds_by_value, binds_ref_mut};
use super::{Frame, Holds, Line, Place, State, Var, Walk};
use crate::domain::pattern::is_irrefutable;
use crate::domain::spent::Use;
use crate::domain::symbols::Ty;
use crate::domain::word::{Word, is_name};
use syn::spanned::Spanned;
use syn::{Expr, Pat};

/// The code that runs if the condition of an `if` holds.
#[derive(Clone, Copy)]
pub(super) struct Then<'e> {
    body: &'e syn::Block,
    /// Whether more conditions follow the current one.
    more: bool,
}

impl<'a> Walk<'a> {
    /// Whether a value of `ty` that matched none of these patterns holds nothing linear.
    fn rest_holds_nothing_linear(&self, ty: Option<&Ty>, taken: &[&Pat]) -> bool {
        let Some(variants) = ty.and_then(|ty| self.symbols.variants_with_linearity(ty)) else {
            return false;
        };
        let mut linear = variants.iter().filter(|(_, is_linear)| *is_linear);
        linear.all(|(variant, _)| taken.iter().any(|pat| self.covers_variant(pat, variant)))
    }

    /// The path where `pat` did not match: a value that is an `Err` or a `None` there holds
    /// nothing linear any more.
    pub(super) fn not_matched(&mut self, pat: &Pat, ty: Option<&Ty>, place: Place, line: Line) {
        if self.matches_every_payload(pat) || self.rest_holds_nothing_linear(ty, &[pat]) {
            self.take_unmoved(place);
        } else {
            self.discard_temporary(ty, place, line);
        }
    }

    /// The states where a condition is true and where it is false. `then` is the code of an `if`
    /// that runs where it is true.
    pub(super) fn condition(&mut self, expr: &Expr, then: Option<Then<'_>>) -> (State, State) {
        let line = self.line(expr.span());
        match expr {
            Expr::Paren(inner) => self.condition(&inner.expr, then),
            Expr::Unary(syn::ExprUnary {
                op: syn::UnOp::Not(_),
                expr,
                ..
            }) => {
                let (held, not) = self.condition(expr, None);
                (not, held)
            }
            Expr::Lit(syn::ExprLit {
                lit: syn::Lit::Bool(lit),
                ..
            }) => {
                let mut never = self.state.clone();
                never.reachable = false;
                if lit.value {
                    (self.state.clone(), never)
                } else {
                    (never, self.state.clone())
                }
            }
            Expr::Let(guard) => {
                self.record_use(&guard.expr, &Use::By(&guard.pat));
                let (ty, place) = self.scrutinee(&guard.expr);
                if binds_ref_mut(&guard.pat) {
                    self.refill(&guard.expr);
                }
                let shown = self.viewed(&guard.expr);
                let before = self.state.clone();
                let keyword = guard.let_token.span();
                let moved = self.cannot_fail(&guard.pat)
                    && self.move_out(keyword, &[&guard.pat], &guard.expr, ty.as_ref());
                // An inner pattern in the guard of an arm or the condition of a `while` moves
                // nothing: the destructured locations are recorded, as when there is no `then` to
                // write into.
                let mut kept = Vec::new();
                if !moved {
                    let map = &self.text.code().map;
                    let then = then.and_then(|then| {
                        let at = match then.more {
                            true => map.written_range(&guard.expr.span().byte_range())?.end,
                            false => self.written_start_of(then.body)?,
                        };
                        Some((at, then.more))
                    });
                    let then =
                        then.filter(|_| self.can_write_moves(keyword, &[&guard.pat], &guard.expr));
                    let destructured = self.classify_destructures(
                        &guard.pat,
                        &guard.expr,
                        ty.as_ref(),
                        None,
                        then.is_some(),
                    );
                    let (parts, left) = partition(destructured);
                    if let Some((at, has_more)) = then {
                        self.destructure_in_condition(&parts, at, has_more);
                    }
                    kept = left;
                }
                self.not_matched(&guard.pat, ty.as_ref(), place, line);
                self.unmatched(shown.as_deref(), &guard.pat);
                self.check_exhausted(&guard.pat, &guard.expr);
                let not = std::mem::replace(&mut self.state, before);
                self.bind_pat(&guard.pat, ty.as_ref(), place);
                self.keep(kept, place);
                self.matched(shown.as_deref(), &guard.pat, &[]);
                (self.state.clone(), not)
            }
            Expr::Binary(both) if matches!(both.op, syn::BinOp::And(_) | syn::BinOp::Or(_)) => {
                let is_and = matches!(both.op, syn::BinOp::And(_));
                let base = self.state.vars.len();
                // A `let` cannot occur under `||`.
                let then = then.filter(|_| is_and);
                let first = then.map(|then| Then { more: true, ..then });
                let (held, not) = self.condition(&both.left, first);
                let (goes_on, settled) = if is_and { (held, not) } else { (not, held) };
                self.state = goes_on;
                let (held, not) = self.condition(&both.right, then);
                let (other, same) = if is_and { (held, not) } else { (not, held) };
                self.state = same;
                self.leave_scope(base);
                let same = self.state.clone();
                let same = self.join(settled, same, line);
                if is_and { (other, same) } else { (same, other) }
            }
            _ => {
                self.place(expr);
                let (mut held, mut not) = (self.state.clone(), self.state.clone());
                if let Some((idx, is_empty)) = self.emptiness_test(expr) {
                    let empty = if is_empty { &mut held } else { &mut not };
                    empty.vars[idx].holds = Holds::Nothing;
                }
                if let Some((shown, when_true, when_false)) = self.variant_test(expr) {
                    let current = std::mem::replace(&mut self.state, held);
                    self.lose_if_empty(&shown, &when_true);
                    held = std::mem::replace(&mut self.state, not);
                    self.lose_if_empty(&shown, &when_false);
                    not = std::mem::replace(&mut self.state, current);
                }
                (held, not)
            }
        }
    }

    pub(super) fn branch(&mut self, branch: &syn::ExprIf, tail: bool) -> Option<Ty> {
        let base = self.state.vars.len();
        let exits = self.exits.len();
        let line = self.line(branch.if_token.span);
        self.frames.push(Frame::Scope {
            base,
            in_body: false,
        });
        let then = Then {
            body: &branch.then_branch,
            more: false,
        };
        let (held, not) = self.condition(&branch.cond, Some(then));
        self.state = held;
        self.enter_body();
        let mut ty = self.block(&branch.then_branch, tail);
        self.frames.pop();
        self.leave_scope(base);
        let after_then = std::mem::replace(&mut self.state, not);
        match &branch.else_branch {
            Some((_, otherwise)) => ty = self.value(otherwise, tail).or(ty),
            None if tail => self.exit(false),
            None => {}
        }
        let after_else = self.state.clone();
        self.join_exits(vec![after_then, after_else], tail, exits, line);
        ty
    }

    pub(super) fn choice(&mut self, choice: &syn::ExprMatch, tail: bool) -> Option<Ty> {
        let base = self.state.vars.len();
        let exits = self.exits.len();
        // An arm may bind the name of the variable, so determine the variable before the arms.
        let held_in = self.place_path(&choice.expr);
        let (scrutinee, place) = self.scrutinee(&choice.expr);
        if choice.arms.iter().any(|arm| binds_ref_mut(&arm.pat)) {
            self.refill(&choice.expr);
        }
        let shown = self.viewed(&choice.expr);
        // If an arm moves nothing (`_`), the value is still there.
        let arms: Vec<&Pat> = choice.arms.iter().map(|arm| &arm.pat).collect();
        let takes = |pat: &&Pat| self.destructures(pat) || binds_by_value(pat);
        let keyword = choice.match_token.span();
        let moved = arms.iter().all(takes)
            && self.move_out(keyword, &arms, &choice.expr, scrutinee.as_ref());
        let mut before = self.state.clone();
        let mut after = Vec::new();
        let mut ty = None;
        let mut taken = Vec::new();
        for arm in &choice.arms {
            let at = arm.pat.span();
            let line = self.line(at);
            self.state = before.clone();
            // The guard of an earlier arm may have consumed what this pattern accesses.
            if let Some((var, steps)) = &held_in {
                self.record_use_of_var(*var, steps, &Use::By(&arm.pat), at, at.byte_range().start);
            }
            let mut kept = Vec::new();
            if !moved {
                let guard = arm.guard.as_ref().map(|(_, guard)| &**guard);
                let body = self
                    .matched_in_arm(&arm.body)
                    .filter(|_| self.can_write_moves(keyword, &[&arm.pat], &choice.expr));
                let destructured = self.classify_destructures(
                    &arm.pat,
                    &choice.expr,
                    scrutinee.as_ref(),
                    guard,
                    body.is_some(),
                );
                let (parts, left) = partition(destructured);
                if let Some(body) = &body {
                    self.destructure_in_arm(&parts, body);
                }
                kept = left;
            }
            self.frames.push(Frame::Scope {
                base,
                in_body: false,
            });
            // What earlier arms matched cannot reach this arm.
            if is_irrefutable(&arm.pat)
                && self.rest_holds_nothing_linear(scrutinee.as_ref(), &taken)
            {
                self.take_unmoved(place);
                let rest = scrutinee.clone().map(Ty::referenced);
                self.bind_pat(&arm.pat, rest.as_ref(), Place::Inside);
            } else {
                self.bind_pat(&arm.pat, scrutinee.as_ref(), place);
            }
            self.matched(shown.as_deref(), &arm.pat, &taken);
            let is_none = matches!(&arm.pat, Pat::Ident(name) if Word::of(&name.ident) == "None")
                || matches!(&arm.pat, Pat::Path(name) if is_name(&name.path, "None"));
            let some_taken = taken
                .iter()
                .any(|pat| !is_irrefutable(pat) && self.matches_every_payload(pat));
            if is_none || (is_irrefutable(&arm.pat) && some_taken) {
                self.mark_empty(&choice.expr);
            }
            if arm.guard.is_none() {
                taken.push(&arm.pat);
            }
            if let Some((_, guard)) = &arm.guard {
                let bound = self.state.vars.clone();
                self.frames.push(Frame::Guard {
                    from: base,
                    to: bound.len(),
                });
                let (held, mut not) = self.condition(guard, None);
                self.frames.pop();
                // What the pattern binds is moved only if the guard is true; the effects of the
                // guard itself apply on both paths.
                not.vars.truncate(before.vars.len());
                if let Some(idx) = self.variable_of(place) {
                    restore_unmoved(&mut not.vars[idx], &before.vars[idx], &bound[idx]);
                }
                before = self.join(before, not, line);
                self.state = held;
                // The pattern moves only now, and the guard may have consumed the same value.
                if let Some((var, steps)) = &held_in {
                    let end = guard.span().byte_range().end;
                    self.record_use_of_var(*var, steps, &Use::Bound(&arm.pat), at, end);
                }
            }
            self.keep(kept, place);
            if matches!(&*arm.body, Expr::Block(_)) {
                self.enter_body();
            }
            ty = self.value(&arm.body, tail).or(ty);
            self.frames.pop();
            self.leave_scope(base);
            after.push(self.state.clone());
        }
        self.join_exits(after, tail, exits, self.line(choice.match_token.span));
        ty
    }
}

/// Restores the scrutinee variable for the path where the guard of an arm is false: `after` is its
/// state after the guard, `bound` after the arm's pattern, and `before` before both. What the
/// pattern moved is present again; the effects of the guard remain. (The locations that the walk
/// records for the pattern apply only where the guard is true, so `after` has none of them.)
fn restore_unmoved(after: &mut Var, before: &Var, bound: &Var) {
    if after.holds == bound.holds && after.gone == bound.gone {
        *after = Var {
            destructured: std::mem::take(&mut after.destructured),
            ..before.clone()
        };
    }
}
