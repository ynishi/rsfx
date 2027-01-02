//! In [`flow`](super): what the names of a pattern are bound to.

use super::containers::{makes_empty, may_be_empty};
use super::destructure::partition;
use super::patterns::{binds_ref_mut, member_name};
use super::{Line, LocalName, Place, Walk};
use crate::domain::edits::Spot;
use crate::domain::spent::Use;
use crate::domain::symbols::{FieldsOf, Ty};
use crate::domain::word::Word;
use std::collections::BTreeSet;
use syn::Pat;
use syn::spanned::Spanned;

impl<'a> Walk<'a> {
    pub(super) fn local(&mut self, local: &syn::Local) {
        let start = local.let_token.span().byte_range().start;
        let line = self.line(local.let_token.span());
        let Some(init) = &local.init else {
            self.bind_pat(&local.pat, None, Place::Inside);
            return;
        };
        let using = self.text.code().body.usings.get(&start).cloned();
        if let Some(using) = using {
            self.value(&init.expr, false);
            let borrow = if using.is_mut { "&mut " } else { "&" };
            let effect = self.symbols.used_as(&using.name);
            let header = Spot::UpTo {
                start,
                next: init.expr.span().byte_range().start,
            };
            let text = format!("let {} = {borrow}(", effect.capability_param_name());
            self.edit(header, text, &effect, None);
            let semi = Spot::Before(local.semi_token.span().byte_range().start);
            match self.text.code().map.written_start(start) {
                Some(_) => self.edit(semi, ")".to_string(), &effect, None),
                // The first edit is reported already.
                None => {
                    let edits = &mut self.texts[self.text.number].edits;
                    edits.add(semi, ")".to_string(), None);
                }
            }
            return;
        }
        let base = self.state.vars.len();
        self.record_use(&init.expr, &Use::By(&local.pat));
        let (ty, place) = self.scrutinee(&init.expr);
        if binds_ref_mut(&local.pat) {
            self.refill(&init.expr);
        }
        let shown = self.viewed(&init.expr);
        if let Some((_, otherwise)) = &init.diverge {
            let bound = self.state.clone();
            self.not_matched(&local.pat, ty.as_ref(), place, line);
            self.unmatched(shown.as_deref(), &local.pat);
            self.check_exhausted(&local.pat, &init.expr);
            self.value(otherwise, false);
            self.state = bound;
        }
        let keyword = local.let_token.span();
        let moved = (init.diverge.is_none() || self.cannot_fail(&local.pat))
            && self.move_out(keyword, &[&local.pat], &init.expr, ty.as_ref());
        let mut kept = Vec::new();
        if !moved {
            let semi = local.semi_token.span().byte_range();
            let end = self
                .text
                .code()
                .map
                .written_range(&semi)
                .map(|semi| semi.end);
            let end = end.filter(|_| self.can_write_moves(keyword, &[&local.pat], &init.expr));
            let can_write = end.is_some();
            let destructured =
                self.classify_destructures(&local.pat, &init.expr, ty.as_ref(), None, can_write);
            let (parts, left) = partition(destructured);
            if let Some(end) = end {
                self.destructure_in_let(&parts, local, end);
            }
            kept = left;
        }
        self.bind_pat_at(&local.pat, ty.as_ref(), place, line);
        self.keep(kept, place);
        if init.diverge.is_some() {
            self.matched(shown.as_deref(), &local.pat, &[]);
        }
        if makes_empty(&init.expr) {
            for idx in base..self.state.vars.len() {
                if self.state.vars[idx].ty.as_ref().is_some_and(may_be_empty) {
                    self.take(Place::Var(idx));
                }
            }
        }
    }

    pub(super) fn bind_pat(&mut self, pat: &Pat, ty: Option<&Ty>, place: Place) {
        let line = self.line(pat.span());
        self.bind_pat_at(pat, ty, place, line);
    }

    /// Binds the names of a pattern that matched the value of type `ty` at `place`. A pattern that
    /// destructures a linear value consumes it; `_` moves nothing.
    pub(super) fn bind_pat_at(&mut self, pat: &Pat, ty: Option<&Ty>, place: Place, line: Line) {
        let read = self.text.types.pat(pat.span()).filter(|_| !self.behind_ref);
        let read = read.filter(|_| ty.is_none_or(|ty| !ty.by_ref));
        let ty = self.or_linear(ty.cloned(), read);
        let ty = ty.as_ref();
        match pat {
            Pat::Ident(ident) if Word::of(&ident.ident) == "None" => self.take_unmoved(place),
            Pat::Ident(ident)
                if ty.is_some_and(|ty| {
                    self.symbols
                        .has_variant(&ty.type_ref(), &Word::of(&ident.ident))
                }) =>
            {
                self.take_unmoved(place);
            }
            Pat::Ident(ident) if self.is_unit_struct(ident) => self.take_unmoved(place),
            Pat::Ident(ident) => {
                if let Some((_, inner)) = &ident.subpat {
                    self.bind_pat_at(inner, None, Place::Inside, line);
                }
                let ty = ty.cloned();
                // The parameters are not in the text.
                let name = match line {
                    Line::Head => LocalName::plain(Word::of(&ident.ident).written()),
                    Line::Of { .. } => self.name(&ident.ident),
                };
                if ident.by_ref.is_some() {
                    self.discard_temporary(ty.as_ref(), place, line);
                    self.bind(name, ty.map(Ty::referenced), line);
                } else {
                    self.take(place);
                    self.bind(name, ty, line);
                }
            }
            Pat::Type(typed) => {
                let annotated = self.ty(&typed.ty);
                let ty = if annotated.is_known() {
                    Some(&annotated)
                } else {
                    ty
                };
                self.bind_pat_at(&typed.pat, ty, place, line);
            }
            Pat::Paren(inner) => self.bind_pat_at(&inner.pat, ty, place, line),
            Pat::Reference(inner) => {
                let was = std::mem::replace(&mut self.behind_ref, true);
                self.bind_pat_at(&inner.pat, None, Place::Inside, line);
                self.behind_ref = was;
            }
            Pat::Wild(_) => self.discard_temporary(ty, place, line),
            Pat::TupleStruct(parts) => {
                let name = parts.path.segments.last().map(|s| Word::of(&s.ident));
                if matches!(name.as_ref().map(Word::key), Some("Ok" | "Some"))
                    && let Some(payload) = ty.and_then(Ty::payload)
                    && let Some(inner) = parts.elems.first()
                {
                    self.bind_pat_at(inner, Some(&payload), place, line);
                    return;
                }
                self.take_destructured(pat, place);
                let owner = self.owner_of(&parts.path, ty);
                let fields = self.symbols.fields_of(&owner);
                let count = parts.elems.len();
                let rest = parts
                    .elems
                    .iter()
                    .position(|part| matches!(part, Pat::Rest(_)));
                let mut named = BTreeSet::new();
                for (idx, part) in parts.elems.iter().enumerate() {
                    // The positions after `..` are counted from the end.
                    let at = match rest {
                        Some(rest) if idx == rest => continue,
                        Some(rest) if idx > rest => (fields.len() + idx).saturating_sub(count),
                        _ => idx,
                    };
                    named.insert(Word::from_source(&at.to_string()));
                    self.bind_field(part, &owner, &Word::from_source(&at.to_string()), ty, line);
                }
                self.drop_unnamed_fields(&owner, &named, ty, line);
            }
            Pat::Struct(parts) => {
                self.take_destructured(pat, place);
                let owner = self.owner_of(&parts.path, ty);
                let mut named = BTreeSet::new();
                for part in &parts.fields {
                    let member = member_name(&part.member);
                    self.bind_field(&part.pat, &owner, &member, ty, line);
                    named.insert(member);
                }
                self.drop_unnamed_fields(&owner, &named, ty, line);
            }
            Pat::Tuple(tuple) => {
                let whole = ty.filter(|ty| ty.is_tuple() && ty.args.len() == tuple.elems.len());
                if whole.is_some() {
                    self.take_destructured(pat, place);
                }
                for (idx, part) in tuple.elems.iter().enumerate() {
                    let part_ty = whole.map(|ty| {
                        let mut part = ty.args[idx].clone();
                        part.by_ref |= ty.by_ref;
                        part
                    });
                    self.bind_pat_at(part, part_ty.as_ref(), Place::Temp, line);
                }
            }
            Pat::Or(cases) => {
                let base = self.state.vars.len();
                for (idx, case) in cases.cases.iter().enumerate() {
                    let bound = self.state.vars.len();
                    self.bind_pat_at(case, ty, place, line);
                    if idx > 0 && bound > base {
                        self.state.vars.truncate(bound);
                    }
                }
            }
            Pat::Slice(slice) if self.is_linear(ty) => {
                self.take_destructured(pat, place);
                let part_ty = ty.and_then(|ty| ty.args.first());
                for part in &slice.elems {
                    match part {
                        Pat::Rest(_) => self.discard(ty, line),
                        // `rest @ ..`
                        Pat::Ident(name) if name.subpat.is_some() => {
                            self.bind(self.name(&name.ident), ty.cloned(), line);
                        }
                        _ => self.bind_pat_at(part, part_ty, Place::Temp, line),
                    }
                }
            }
            Pat::Slice(slice) => {
                for part in &slice.elems {
                    self.bind_pat_at(part, None, Place::Inside, line);
                }
            }
            Pat::Path(_) => self.take_unmoved(place),
            _ => {}
        }
    }

    fn bind_field(
        &mut self,
        pat: &Pat,
        owner: &FieldsOf,
        field: &Word,
        whole: Option<&Ty>,
        line: Line,
    ) {
        let ty = self.symbols.field(owner, field, whole);
        self.bind_pat_at(
            pat,
            ty.as_ref().filter(|ty| ty.is_known()),
            Place::Temp,
            line,
        );
    }

    /// The fields that a pattern leaves to `..`: a linear value among them is dropped.
    fn drop_unnamed_fields(
        &mut self,
        owner: &FieldsOf,
        named: &BTreeSet<Word>,
        whole: Option<&Ty>,
        line: Line,
    ) {
        // A struct's own fields are not linear values: a `#[linear]` struct is destructured as a
        // whole.
        for field in self.symbols.fields_of(owner) {
            if !named.contains(field) {
                let ty = self.symbols.field(owner, field, whole);
                self.discard(ty.as_ref(), line);
            }
        }
    }
}
