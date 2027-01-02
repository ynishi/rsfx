//! In [`flow`](super): a pattern that takes a linear struct apart: which structs, and how to write
//! the pattern.

use super::macro_calls::names_in_format;
use super::patterns::{binds_ref_mut, member_name, type_argument, written};
use super::{BoundName, Frame, Holds, Home, Meaning, Moves, Part, Place, Site, TAKEN, Walk};
use crate::domain::expanded_body::ident_tokens;
use crate::domain::macro_args::macro_args;
use crate::domain::pattern::{field_at, is_rest};
use crate::domain::scopes::Namespace;
#[cfg(doc)]
use crate::domain::spent::Use;
use crate::domain::spent::{Destructured, Step};
use crate::domain::symbols::{ARRAY, Ty, TypeRef, names_of};
use crate::domain::types::{Copies, copies};
use crate::domain::word::{Word, text_key};
use proc_macro2::Span;
use quote::ToTokens;
use std::collections::BTreeSet;
use std::ops::Range;
use syn::punctuated::Punctuated;
use syn::spanned::Spanned;
use syn::visit::Visit;
use syn::{Expr, Pat};

/// Which destructured structs count as linear.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Linear {
    /// Also a struct that only contains a linear value.
    Held,
    /// Only a struct that is marked `#[linear]` itself.
    Marked,
}

/// How a pattern that destructures a linear struct is handled.
pub(super) enum Destructure {
    /// The pattern receives the struct by a move, so rustc rejects a second use.
    Moved(Part),
    /// The move cannot be written in Rust: the location of the struct is recorded, and the walk
    /// reports a later use.
    Kept(Destructured),
}

/// An outermost linear struct of a pattern.
struct Outer<'p> {
    /// Its occurrences: one in each alternative of an or-pattern.
    sites: Vec<Site<'p>>,
    /// Whether the generated Rust can move it out of its place.
    can_move: bool,
}

impl<'a> Walk<'a> {
    /// An irrefutable `pat` destructures the value of `expr`: moves the value out, if it is a
    /// linear struct in a place that Rust can move out of. `keyword` is that of the construct. Returns
    /// whether it moved it.
    pub(super) fn move_out(
        &mut self,
        keyword: Span,
        pats: &[&Pat],
        expr: &Expr,
        ty: Option<&Ty>,
    ) -> bool {
        let read = self.text.types.expr(expr);
        let read = read.filter(|_| ty.is_none_or(|ty| !ty.by_ref));
        let ty = self.or_linear(ty.cloned(), read);
        // For a value of unknown type, the pattern determines the type. (The value may then be
        // behind a reference, so the generated code both moves it and borrows through it.)
        let ty = ty.filter(Ty::is_known);
        let ty = ty.or_else(|| pats.iter().find_map(|pat| self.struct_of(pat)));
        let is_struct = ty.is_some_and(|ty| {
            self.symbols.is_moved_whole(&ty) && !ty.by_ref && self.symbols.is_struct(&ty.type_ref())
        });
        if !is_struct
            || self.can_move_from(expr) == Moves::Refused
            || !pats.iter().any(|pat| self.destructures(pat))
            || !self.can_write_moves(keyword, pats, expr)
        {
            return false;
        }
        let shown = expr.span().byte_range();
        let Some(at) = self.text.code().map.written_range(&shown) else {
            return false;
        };
        let value = &self.func.body[at.clone()];
        let (held, taken) = match self.text.statements_of.get(&shown.start) {
            Some(&start) => {
                let is_mut = pats.iter().any(|pat| binds_ref_mut(pat));
                let word = if is_mut { "mut " } else { "" };
                let cfg = self.cfg_at(start);
                let held = format!("{cfg}let {word}{TAKEN} = {value}; ");
                (Some((start, held)), TAKEN.to_string())
            }
            None => (None, format!("{{ {value} }}")),
        };
        self.moves.insert((at.start, at.end, at.start), taken);
        if let Some((start, held)) = held {
            self.moves.insert((start, start, at.start), held);
        }
        true
    }

    /// Returns how to handle each outermost linear struct that `pat` destructures from the value
    /// of `expr`, on the control-flow path where `pat` matches and on no other. Each pattern
    /// receives its value by a move, except in these cases: there is no place to write the move
    /// (`can_write`, [`Self::can_write_moves`], the condition of a `while`, the guard of an arm),
    /// Rust would reject it or rsfx does not know that it would not, or [`Self::part`] returns
    /// `None`. Then the location
    /// of the struct is recorded. For a struct that only contains linear structs, the locations of
    /// those that the pattern destructures in it are recorded. Empty if `pat` destructures no
    /// linear struct, or if the value may be behind a reference.
    pub(super) fn classify_destructures(
        &self,
        pat: &Pat,
        expr: &Expr,
        ty: Option<&Ty>,
        guard: Option<&Expr>,
        can_write: bool,
    ) -> Vec<Destructure> {
        let moves_nothing = |frame: &Frame| matches!(frame, Frame::WhileHead | Frame::Guard { .. });
        let can_move = can_write
            && !self.frames.iter().any(moves_nothing)
            && self.can_move_from(expr) == Moves::Taken;
        let told = self.type_in_place(expr);
        let ty = told.as_ref().or(ty);
        if ty.is_some_and(|ty| ty.by_ref) {
            return Vec::new();
        }
        let used = guard.map(names_used).unwrap_or_default();
        let by = pat.span().byte_range().start;
        let line = self.text.place.location(by).line;
        let mut all = Vec::new();
        for one in self.outermost(pat, ty, Linear::Held) {
            let part = if can_move && one.can_move {
                self.part(&one.sites, &used, expr)
            } else {
                None
            };
            match part {
                Some(part) => all.push(Destructure::Moved(part)),
                None => {
                    let places = one.sites.iter().flat_map(|site| self.marked_in(site));
                    all.extend(places.map(|at| {
                        Destructure::Kept(Destructured {
                            at,
                            pattern_at: (self.text.number, by),
                            line,
                        })
                    }));
                }
            }
        }
        all
    }

    /// The steps to the outermost structs marked `#[linear]` among those destructured at `site`:
    /// the struct there, or the structs in it, if it only contains them and its other fields are
    /// used like the fields of any struct.
    fn marked_in(&self, site: &Site<'_>) -> Vec<Vec<Step>> {
        let inner = self.outermost(site.pat, Some(&site.ty), Linear::Marked);
        let inner = inner.into_iter().flat_map(|one| one.sites);
        inner
            .map(|one| site.at.iter().cloned().chain(one.at).collect())
            .collect()
    }

    /// The outermost patterns in `pat` of a struct that is `linear`, where `pat` is matched against
    /// a value of `ty`. Empty for a value of unknown type, which may be a reference.
    fn outermost<'p>(&self, pat: &'p Pat, ty: Option<&Ty>, linear: Linear) -> Vec<Outer<'p>> {
        let ty = ty.filter(|ty| ty.is_known()).cloned();
        let read = self.text.types.pat(pat.span());
        let read = read.filter(|_| ty.as_ref().is_none_or(|ty| !ty.by_ref));
        let ty = self.or_linear(ty, read).or_else(|| read.cloned());
        let ty = ty.as_ref();
        // A value behind a reference is not moved.
        if ty.is_some_and(|ty| ty.by_ref) {
            return Vec::new();
        }
        let of_each = |parts: &'p Punctuated<Pat, syn::Token![,]>,
                       type_of: &dyn Fn(usize) -> Option<Ty>,
                       fields: usize| {
            let rest = parts.iter().position(|part| matches!(part, Pat::Rest(_)));
            let count = parts.len();
            let all = parts.iter().enumerate();
            all.flat_map(|(idx, part)| {
                let at = field_at(idx, rest, count, fields);
                prepend_step(
                    self.outermost(part, type_of(at).as_ref(), linear),
                    &Word::from_source(&at.to_string()),
                    fields,
                )
            })
            .collect::<Vec<_>>()
        };
        // The linear struct that a path names, if it names one.
        let named = |path: &syn::Path| {
            let of = self.struct_named(path, ty)?;
            let is_linear = match linear {
                Linear::Held => self.is_linear_struct(&of, ty),
                Linear::Marked => self.symbols.is_marked(&of),
            };
            is_linear.then_some(of)
        };
        let site = |path: &syn::Path, of: TypeRef| match ty.filter(|ty| ty.name == of.name) {
            Some(ty) => vec![Outer {
                sites: vec![Site {
                    pat,
                    path: path.to_token_stream().to_string(),
                    of,
                    ty: ty.clone(),
                    at: Vec::new(),
                }],
                can_move: true,
            }],
            None => Vec::new(),
        };
        match pat {
            Pat::Paren(inner) => self.outermost(&inner.pat, ty, linear),
            Pat::Type(inner) => {
                let annotated = self.ty(&inner.ty);
                let ty = if annotated.is_known() {
                    Some(&annotated)
                } else {
                    ty
                };
                self.outermost(&inner.pat, ty, linear)
            }
            Pat::Ident(name) if self.is_unit_struct(name) => {
                let path = syn::Path::from(name.ident.clone());
                named(&path).map_or_else(Vec::new, |of| site(&path, of))
            }
            Pat::Path(one) => named(&one.path).map_or_else(Vec::new, |of| site(&one.path, of)),
            Pat::Struct(parts) => {
                if let Some(of) = named(&parts.path) {
                    return site(&parts.path, of);
                }
                let owner = self.shape_named(&parts.path, ty);
                let fields = parts.fields.iter();
                let all = fields
                    .flat_map(|part| {
                        let member = member_name(&part.member);
                        let of = self.symbols.full_field(&owner, &member, ty);
                        prepend_step(self.outermost(&part.pat, of.as_ref(), linear), &member, 0)
                    })
                    .collect();
                self.in_shape(all, &parts.path, ty)
            }
            Pat::TupleStruct(parts) => {
                if let Some(of) = named(&parts.path) {
                    return site(&parts.path, of);
                }
                let owner = self.shape_named(&parts.path, ty);
                let (count, part) = self.parts_of(&owner, ty);
                self.in_shape(of_each(&parts.elems, &part, count), &parts.path, ty)
            }
            Pat::Tuple(tuple) => {
                let whole = ty.filter(|ty| ty.is_tuple());
                let part = |at: usize| whole.and_then(|ty| ty.args.get(at).cloned());
                of_each(&tuple.elems, &part, whole.map_or(0, |ty| ty.args.len()))
            }
            Pat::Slice(slice) => {
                let item = ty.and_then(|ty| ty.args.first());
                let count = slice.elems.len();
                // With a `..`, the positions of the parts are unknown: then take the whole array.
                let is_open = slice.elems.iter().any(is_rest);
                let parts = slice.elems.iter().enumerate();
                parts
                    .flat_map(|(idx, part)| {
                        let all = self.outermost(part, item, linear);
                        if is_open {
                            all
                        } else {
                            prepend_step(all, &Word::from_source(&idx.to_string()), count)
                        }
                    })
                    .collect()
            }
            // All alternatives must bind the same struct for one body to destructure it. If they
            // do not, each is recorded separately.
            Pat::Or(cases) => {
                let mut all = cases
                    .cases
                    .iter()
                    .map(|case| self.outermost(case, ty, linear));
                let Some(mut merged) = all.next() else {
                    return Vec::new();
                };
                let others: Vec<_> = all.collect();
                let is_same = others.iter().all(|other| {
                    merged.len() == other.len()
                        && merged
                            .iter()
                            .zip(other)
                            .all(|(one, two)| self.binds_the_same(&one.sites[0], &two.sites[0]))
                });
                if is_same {
                    for other in others {
                        for (one, two) in merged.iter_mut().zip(other) {
                            one.can_move &= two.can_move;
                            one.sites.extend(two.sites);
                        }
                    }
                } else {
                    merged.extend(others.into_iter().flatten());
                    merged.iter_mut().for_each(|one| one.can_move = false);
                }
                merged
            }
            // An identifier (including what is inside `name @ ..`), and a pattern behind `&`.
            _ => Vec::new(),
        }
    }

    /// Turns the structs found in the parts of a struct or variant that `path` names into structs
    /// found in the whole pattern.
    fn in_shape<'p>(
        &self,
        mut all: Vec<Outer<'p>>,
        path: &syn::Path,
        ty: Option<&Ty>,
    ) -> Vec<Outer<'p>> {
        // Nothing is moved out of a type that has an `impl Drop`.
        if self.is_of_drop(&self.shape_named(path, ty).of) {
            all.iter_mut().for_each(|one| one.can_move = false);
        }
        // A variant adds a step to the path; a struct adds none.
        match self.struct_named(path, ty) {
            Some(_) => all,
            None => prepend_step(all, &self.variant_name(path, ty), 0),
        }
    }

    /// Whether two alternatives of an or-pattern have the same path and type, and bind the same
    /// names from it.
    fn binds_the_same(&self, one: &Site<'_>, other: &Site<'_>) -> bool {
        let again = |site: &Site<'_>| match self.bound_again(site.pat, Some(&site.ty)) {
            Some((again, _)) => text_key(&written(&again)),
            None => text_key(&written(site.pat)),
        };
        text_key(&one.path) == text_key(&other.path)
            && self.symbols.is_one_type(&one.ty, &other.ty)
            && again(one) == again(other)
    }

    /// Returns how to move the struct pattern at these positions. `None`: it is left unchanged,
    /// because Rust would reject it with the guard, a `ref mut` needs the variable itself, a
    /// literal in it contains a line break (an edit adds no line), a name in it may or may not be
    /// a binding, [`Self::bound_again`] returns `None`, or [`Self::home_of`] returns
    /// [`Home::Stays`].
    fn part(&self, sites: &[Site<'_>], used: &BTreeSet<Word>, expr: &Expr) -> Option<Part> {
        let first = sites.first()?;
        let written_start =
            |pat: &Pat| (self.text.code().map).written_start(pat.span().byte_range().start);
        let number = written_start(first.pat)?;
        let mut bound = Vec::new();
        for site in sites {
            self.bindings(site.pat, None, &mut bound);
        }
        let stays = |one: &BoundName<'_>| {
            !one.is_sure || (one.name.by_ref.is_some() && one.name.mutability.is_some())
        };
        if bound.iter().any(stays) || sites.iter().any(|site| written(site.pat).contains('\n')) {
            return None;
        }
        let home = self.home_of(expr, sites);
        if matches!(home, Home::Stays) {
            return None;
        }
        let in_guard = bound
            .iter()
            .any(|one| used.contains(&Word::of(&one.name.ident)));
        // The guard needs the names before the body, next to the binding of the whole value: Rust
        // allows that only if no binding is by reference and all bound values are `Copy`.
        if in_guard
            && (bound.iter().any(|one| one.name.by_ref.is_some())
                || !sites
                    .iter()
                    .all(|site| self.binds_only_copies(site.pat, None)))
        {
            return None;
        }
        let blanks = if in_guard {
            Vec::new()
        } else {
            let blanks = bound.iter().map(|one| self.blank(one));
            blanks.collect::<Option<Vec<_>>>()?
        };
        let (pattern, can_fail) = if in_guard || bound.is_empty() {
            (None, false)
        } else {
            let (pattern, can_fail) = self.bound_again(first.pat, Some(&first.ty))?;
            (Some(written(&pattern)), can_fail)
        };
        Some(Part {
            at: sites
                .iter()
                .map(|site| written_start(site.pat))
                .collect::<Option<Vec<_>>>()?,
            number,
            blanks,
            pattern,
            can_fail,
            home,
        })
    }

    /// Returns `pat` as it rebinds its names from a value of `ty` that it has already matched,
    /// with `_` for each part that binds nothing, and whether rustc considers the result
    /// refutable: rustc warns about an `else` that is never taken, and rejects a refutable pattern
    /// without one. `None`: rsfx does not know.
    fn bound_again(&self, pat: &Pat, ty: Option<&Ty>) -> Option<(Pat, bool)> {
        let mut bound = Vec::new();
        self.bindings(pat, None, &mut bound);
        if bound.is_empty() {
            let again = match pat {
                Pat::Rest(_) => pat.clone(),
                _ => Pat::Wild(syn::PatWild {
                    attrs: Vec::new(),
                    underscore_token: Default::default(),
                }),
            };
            return Some((again, false));
        }
        let all = |parts: &mut Punctuated<Pat, syn::Token![,]>,
                   type_of: &dyn Fn(usize) -> Option<Ty>,
                   fields: usize| {
            let rest = parts.iter().position(|part| matches!(part, Pat::Rest(_)));
            let count = parts.len();
            let mut can_fail = false;
            for (idx, part) in parts.iter_mut().enumerate() {
                let of = type_of(field_at(idx, rest, count, fields));
                let (again, fails) = self.bound_again(part, of.as_ref())?;
                *part = again;
                can_fail |= fails;
            }
            Some(can_fail)
        };
        match pat {
            Pat::Ident(name) => {
                let Some((at, inner)) = &name.subpat else {
                    return Some((pat.clone(), false));
                };
                let (inner, can_fail) = self.bound_again(inner, ty)?;
                let mut again = name.clone();
                again.subpat = None;
                // Without the `@`, a name with a capital could be that of a constant.
                if !matches!(inner, Pat::Wild(_)) || self.meaning(&again) != Meaning::Binds {
                    again.subpat = Some((*at, Box::new(inner)));
                }
                Some((Pat::Ident(again), can_fail))
            }
            Pat::Struct(parts) => {
                let mut can_fail = self.may_be_another_variant(&parts.path, ty)?;
                let owner = self.shape_named(&parts.path, ty);
                let mut again = parts.clone();
                for part in &mut again.fields {
                    let member = member_name(&part.member);
                    let of = self.symbols.full_field(&owner, &member, ty);
                    let (pat, fails) = self.bound_again(&part.pat, of.as_ref())?;
                    // `T { id }` is `T { id: _ }`.
                    if matches!(pat, Pat::Wild(_)) {
                        part.colon_token.get_or_insert_with(Default::default);
                    }
                    *part.pat = pat;
                    can_fail |= fails;
                }
                Some((Pat::Struct(again), can_fail))
            }
            Pat::TupleStruct(parts) => {
                let may_be_another_variant = self.may_be_another_variant(&parts.path, ty)?;
                let owner = self.shape_named(&parts.path, ty);
                let (count, part) = self.parts_of(&owner, ty);
                let mut again = parts.clone();
                let can_fail = all(&mut again.elems, &part, count)? || may_be_another_variant;
                Some((Pat::TupleStruct(again), can_fail))
            }
            Pat::Tuple(tuple) => {
                let whole = ty.filter(|ty| ty.is_tuple());
                let part = |at: usize| {
                    let whole = whole?;
                    let mut part = whole.args.get(at)?.clone();
                    part.by_ref |= whole.by_ref;
                    Some(part)
                };
                let count = whole.map_or(0, |ty| ty.args.len());
                let mut again = tuple.clone();
                let can_fail = all(&mut again.elems, &part, count)?;
                Some((Pat::Tuple(again), can_fail))
            }
            // An array has a known length: only its element patterns can make it refutable.
            Pat::Slice(slice) => {
                let whole = ty.filter(|ty| ty.name == ARRAY)?;
                let item = |_: usize| {
                    let mut item = whole.args.first()?.clone();
                    item.by_ref |= whole.by_ref;
                    Some(item)
                };
                let mut again = slice.clone();
                let can_fail = all(&mut again.elems, &item, 0)?;
                Some((Pat::Slice(again), can_fail))
            }
            Pat::Paren(inner) => {
                let mut again = inner.clone();
                let (pat, can_fail) = self.bound_again(&inner.pat, ty)?;
                *again.pat = pat;
                Some((Pat::Paren(again), can_fail))
            }
            Pat::Reference(inner) => {
                // The type stays that of the reference: see `sibling_variants`.
                let mut again = inner.clone();
                let (pat, can_fail) = self.bound_again(&inner.pat, ty)?;
                *again.pat = pat;
                Some((Pat::Reference(again), can_fail))
            }
            // The tests that distinguish the alternatives stay: with `_` in their place, another
            // alternative could match.
            Pat::Or(cases) => Some((pat.clone(), self.cases_can_fail(cases, ty)?)),
            _ => None,
        }
    }

    /// Whether every name `pat` binds is known to be copied, in a value of the type written as
    /// `ty`.
    fn binds_only_copies(&self, pat: &Pat, ty: Option<&syn::Type>) -> bool {
        // A pattern that matches through a reference binds by reference.
        if matches!(ty, Some(syn::Type::Reference(_)))
            && !matches!(pat, Pat::Ident(_) | Pat::Reference(_))
        {
            let mut bound = Vec::new();
            self.bindings(pat, None, &mut bound);
            return bound.is_empty();
        }
        let all = |parts: &Punctuated<Pat, syn::Token![,]>,
                   type_of: &dyn Fn(usize) -> Option<syn::Type>,
                   fields: usize| {
            let rest = parts.iter().position(|part| matches!(part, Pat::Rest(_)));
            let count = parts.len();
            parts.iter().enumerate().all(|(idx, part)| {
                let at = field_at(idx, rest, count, fields);
                self.binds_only_copies(part, type_of(at).as_ref())
            })
        };
        match pat {
            Pat::Ident(name) => {
                (!self.is_binding(name) || ty.is_some_and(|ty| copies(ty) == Copies::Yes))
                    && name
                        .subpat
                        .as_ref()
                        .is_none_or(|(_, inner)| self.binds_only_copies(inner, ty))
            }
            Pat::Paren(inner) => self.binds_only_copies(&inner.pat, ty),
            Pat::Type(inner) => self.binds_only_copies(&inner.pat, Some(&inner.ty)),
            Pat::Reference(inner) => {
                let of = match ty {
                    Some(syn::Type::Reference(of)) => Some(&*of.elem),
                    _ => None,
                };
                self.binds_only_copies(&inner.pat, of)
            }
            Pat::Or(cases) => cases
                .cases
                .iter()
                .all(|case| self.binds_only_copies(case, ty)),
            Pat::Struct(parts) => {
                let owner = self.shape_named(&parts.path, None);
                parts.fields.iter().all(|part| {
                    let member = member_name(&part.member);
                    let of = self.symbols.field_decl(&owner, &member);
                    self.binds_only_copies(&part.pat, of)
                })
            }
            Pat::TupleStruct(parts) => {
                let owner = self.shape_named(&parts.path, None);
                match owner.alone() {
                    "Some" | "Ok" => all(&parts.elems, &|_| type_argument(ty, 0), 1),
                    "Err" => all(&parts.elems, &|_| type_argument(ty, 1), 1),
                    _ => all(
                        &parts.elems,
                        &|at| {
                            let at = Word::from_source(&at.to_string());
                            self.symbols.field_decl(&owner, &at).cloned()
                        },
                        self.symbols.fields_of(&owner).len(),
                    ),
                }
            }
            Pat::Tuple(tuple) => {
                let whole = match ty {
                    Some(syn::Type::Tuple(whole)) => Some(&whole.elems),
                    _ => None,
                };
                let part = |at: usize| whole.and_then(|whole| whole.iter().nth(at).cloned());
                all(&tuple.elems, &part, whole.map_or(0, Punctuated::len))
            }
            Pat::Slice(slice) => {
                let item = match ty {
                    Some(syn::Type::Array(of)) => Some(&*of.elem),
                    Some(syn::Type::Slice(of)) => Some(&*of.elem),
                    _ => None,
                };
                let mut parts = slice.elems.iter();
                parts.all(|part| self.binds_only_copies(part, item))
            }
            Pat::Wild(_) | Pat::Rest(_) | Pat::Lit(_) | Pat::Range(_) | Pat::Path(_) => true,
            _ => false,
        }
    }

    /// The edit that removes a binding from a pattern of the body as written (`None`: it is not as
    /// written).
    fn blank(&self, binding: &BoundName<'_>) -> Option<(Range<usize>, String)> {
        let map = &self.text.code().map;
        let name = binding.name.span().byte_range();
        let (range, text) = match (&binding.name.subpat, &binding.field) {
            // `name @ sub` is `sub`.
            (Some((_, inner)), _) => {
                let inner = inner.span().byte_range().start;
                (map.written_up_to(name.start, inner)?, String::new())
            }
            (None, Some(field)) => (map.written_range(&name)?, format!("{}: _", field.written())),
            (None, None) => (map.written_range(&name)?, "_".to_string()),
        };
        // An edit neither adds nor removes lines.
        let lines = "\n".repeat(self.func.body[range.clone()].matches('\n').count());
        Some((range, text + &lines))
    }

    /// Records in the variable at `place` the structs that a pattern destructured with no move in
    /// the generated Rust.
    pub(super) fn keep(&mut self, kept: Vec<Destructured>, place: Place) {
        match place {
            Place::Var(var) => self.state.vars[var].destructured.extend(kept),
            // Moving the field out could use that value again, so no field consumes the variable
            // any more.
            Place::Part(part) if !kept.is_empty() => {
                let var = self.parts[part].0;
                self.state.vars[var].gone.overwrite();
                if self.state.vars[var].holds == Holds::Nothing {
                    self.state.vars[var].holds = Holds::Linear;
                }
            }
            Place::Part(_) | Place::Inside | Place::Temp => {}
        }
    }

    /// A value that patterns are matched against, without moving it. Each pattern's use of it is
    /// recorded when the walk reaches the pattern ([`Use::By`]). The guard of an arm only borrows
    /// the bindings of the arm.
    pub(super) fn scrutinee(&mut self, expr: &Expr) -> (Option<Ty>, Place) {
        match self.place_unchecked(expr) {
            (ty, Place::Var(var)) if self.is_guarded(var) => (ty, Place::Inside),
            answer => answer,
        }
    }

    /// The struct that a pattern destructures, by the name in the pattern.
    fn struct_of(&self, pat: &Pat) -> Option<Ty> {
        let path = match pat {
            Pat::Struct(parts) => &parts.path,
            Pat::TupleStruct(parts) => &parts.path,
            Pat::Path(path) => &path.path,
            Pat::Paren(inner) => return self.struct_of(&inner.pat),
            Pat::Or(cases) => return cases.cases.iter().find_map(|case| self.struct_of(case)),
            _ => return None,
        };
        self.type_named(&self.expand(&names_of(path), Namespace::Type))
    }

    /// Whether a struct pattern destructures the struct, not just binds the value or ignores it.
    pub(super) fn destructures(&self, pat: &Pat) -> bool {
        match pat {
            Pat::Struct(_) | Pat::TupleStruct(_) | Pat::Path(_) => true,
            Pat::Ident(name) => self.is_unit_struct(name),
            Pat::Paren(inner) => self.destructures(&inner.pat),
            Pat::Type(inner) => self.destructures(&inner.pat),
            Pat::Or(cases) => cases.cases.iter().any(|case| self.destructures(case)),
            _ => false,
        }
    }
}

/// Prepends to the path of each site a step into the field or variant `name`; `arity` is as in
/// [`Step`].
fn prepend_step<'p>(mut all: Vec<Outer<'p>>, name: &Word, arity: usize) -> Vec<Outer<'p>> {
    for site in all.iter_mut().flat_map(|one| &mut one.sites) {
        let name = name.clone();
        site.at.insert(0, Step { name, arity });
    }
    all
}

/// The parts that are bound by move, and the locations to record.
pub(super) fn partition(all: Vec<Destructure>) -> (Vec<Part>, Vec<Destructured>) {
    let mut parts = Vec::new();
    let mut kept = Vec::new();
    for one in all {
        match one {
            Destructure::Moved(part) => parts.push(part),
            Destructure::Kept(record) => kept.push(record),
        }
    }
    (parts, kept)
}

/// The names of variables that an expression may use; including too many is harmless.
fn names_used(expr: &Expr) -> BTreeSet<Word> {
    struct Names(BTreeSet<Word>);
    impl<'ast> Visit<'ast> for Names {
        fn visit_expr_path(&mut self, path: &'ast syn::ExprPath) {
            self.0.extend(path.path.get_ident().map(Word::of));
        }

        fn visit_lit_str(&mut self, text: &'ast syn::LitStr) {
            self.0.extend(names_in_format(&text.value()));
        }

        fn visit_macro(&mut self, mac: &'ast syn::Macro) {
            let name = names_of(&mac.path).pop().unwrap_or_default();
            match macro_args(name.key(), mac) {
                Some(args) => args.iter().for_each(|arg| self.visit_expr(arg)),
                None => {
                    let mut names = Vec::new();
                    ident_tokens(mac.tokens.clone(), &mut names);
                    self.0.extend(names.iter().map(Word::of));
                }
            }
        }
    }
    let mut names = Names(BTreeSet::new());
    names.visit_expr(expr);
    names.0
}
