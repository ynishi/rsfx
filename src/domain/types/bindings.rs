//! In [`types`](super): the variables of a body, and the types that a pattern gives them.

use proc_macro2::{Ident, Span};
use syn::Pat;
use syn::spanned::Spanned;

use crate::domain::macros::{Origin, Written};
use crate::domain::pattern::is_plain;
use crate::domain::scopes::{Namespace, Scopes};
use crate::domain::symbols::{FieldsOf, SLICE, Symbols, Ty, names_of};
use crate::domain::word::Word;

use super::merge::{fill_unknown, known};
use super::std_methods::element_type;
use super::{Binding, Certainty, Inferrer, NameUse, Returns, Var, arg, is_sequence};

impl Binding {
    /// What binds the variable that this token declares, in the text of these scopes.
    pub(crate) fn of(name: &Ident, scopes: &Scopes<'_>) -> Self {
        let at = name.span().byte_range().start;
        Self::Token(scopes.text().id(), at)
    }
}

pub(super) fn at(span: Span) -> (usize, usize) {
    let range = span.byte_range();
    (range.start, range.end)
}

/// The innermost of `count` variables in scope that a name of this origin refers to. `is_it` tells
/// whether the variable of a number has the name and an origin. Without one, a name in the rules of a
/// macro of the body refers to the variable that it refers to where the macro is defined:
///
/// ```text
/// let n = 1; macro_rules! g { () => { n } } let n = 2; g!()     the first `n`
/// ```
///
/// `around_macro` returns how many of the variables are in scope there, for the number of an
/// [expansion](Origin::expansion) of the macro and the origin of the name where it is defined (`None` for a macro of a module, whose rules see no
/// variable but their own). Labels are looked up in the same way, as in rustc.
pub(crate) fn innermost_variable(
    count: usize,
    origin: &Origin,
    is_it: impl Fn(usize, &Origin) -> bool,
    around_macro: impl Fn(usize, &Origin) -> Option<usize>,
) -> Option<usize> {
    let mut origin = origin;
    let mut in_scope = count;
    loop {
        if let Some(at) = (0..in_scope).rev().find(|at| is_it(*at, origin)) {
            return Some(at);
        }
        let (number, outer) = origin.expansion()?;
        in_scope = around_macro(number, outer).filter(|around| *around <= count)?;
        origin = outer;
    }
}

impl Inferrer<'_> {
    /// Where a name is written (`None`: it is not in a source text).
    fn written(&self, name: &Ident) -> Option<Written> {
        let at = name.span().byte_range().start;
        match self.map {
            Some(map) => map.written(at),
            None => Some(Written::at_call_site(at)),
        }
    }

    /// What binds a variable that this token declares.
    fn binding_of(&self, name: &Ident) -> Binding {
        Binding::of(name, &self.scopes)
    }

    pub(super) fn origin_of(&self, name: &Ident) -> Origin {
        let written = self.written(name);
        written.map(|written| written.origin).unwrap_or_default()
    }

    /// The variable a name refers to: the innermost of that name and origin, unless a scope of the
    /// body shadows it.
    pub(super) fn var_named(&self, name: &Ident) -> Option<usize> {
        self.var_from(&Word::of(name), &self.origin_of(name))
    }

    pub(super) fn var_from(&self, name: &Word, origin: &Origin) -> Option<usize> {
        let at = self.last_var(name, origin)?;
        (!self.scopes.hides_variable(name, at)).then_some(at)
    }

    /// Calls [`innermost_variable`].
    pub(super) fn last_var(&self, name: &Word, origin: &Origin) -> Option<usize> {
        let is_it = |at: usize, origin: &Origin| {
            let var = &self.vars[at];
            var.name == *name && var.origin == *origin
        };
        let around = |number, _: &Origin| self.macros.get(&self.map?.defined_at(number)?).copied();
        innermost_variable(self.vars.len(), origin, is_it, around)
    }

    /// Records a name that refers to no item.
    pub(super) fn record(&mut self, name: &syn::Ident, is: NameUse) {
        let at = name.span().byte_range().start;
        self.reading.names.insert(at, is);
    }

    /// Records a name that refers to this variable.
    pub(super) fn record_variable(&mut self, name: &syn::Ident, var: usize) {
        let var = &self.vars[var];
        let (certainty, binding) = (var.certainty, var.binding.clone());
        self.record(name, NameUse::Variable(certainty));
        let at = name.span().byte_range().start;
        match binding {
            Some(binding) => self.reading.bindings.insert(at, binding),
            None => self.reading.bindings.remove(&at),
        };
    }

    /// The variable that an expression of one name refers to, which is recorded.
    pub(super) fn variable(&mut self, path: &syn::ExprPath) -> Option<usize> {
        let name = path.path.get_ident()?;
        let at = self.var_named(name)?;
        self.record_variable(name, at);
        Some(at)
    }

    /// Adds a variable that a pattern binds.
    fn add_variable(&mut self, name: &syn::Ident, ty: Option<Ty>) {
        self.record(name, NameUse::Binding);
        self.vars.push(Var {
            name: Word::of(name),
            origin: self.origin_of(name),
            binding: Some(self.binding_of(name)),
            ty,
            certainty: Certainty::Certain,
        });
    }

    /// Adds the receiver of a function, which the token `receiver` declares (`None`: that of the
    /// function with the body).
    pub(super) fn bind_self(&mut self, by_ref: bool, receiver: Option<&syn::Token![self]>) {
        let ty = self.owner.clone();
        let ty = ty.map(|ty| if by_ref { ty.referenced() } else { ty });
        let receiver = receiver.map(|word| Ident::new("self", word.span));
        let origin = receiver.as_ref().map(|name| self.origin_of(name));
        let binding = receiver.map(|name| self.binding_of(&name));
        self.vars.push(Var {
            name: Word::from_source("self"),
            origin: origin.unwrap_or_default(),
            binding,
            ty,
            certainty: Certainty::Certain,
        });
    }

    pub(super) fn bind(&mut self, pat: &Pat, ty: Option<Ty>) {
        if let Some(ty) = ty.as_ref().filter(|ty| ty.is_known()) {
            self.reading.pats.insert(at(pat.span()), ty.clone());
        }
        let ty = known(ty);
        match pat {
            Pat::Ident(name) => {
                let is_value = Word::of(&name.ident) == "None"
                    || ty.as_ref().is_some_and(|ty| {
                        self.symbols
                            .has_variant(&ty.type_ref(), &Word::of(&name.ident))
                    })
                    || (is_plain(name)
                        && self.symbols.is_unit_struct(
                            &self.expand(&[Word::of(&name.ident)], Namespace::Value),
                        ));
                if is_value {
                    return;
                }
                if let Some((_, inner)) = &name.subpat {
                    self.bind(inner, ty.clone());
                }
                let ty = ty.map(|ty| {
                    if name.by_ref.is_some() {
                        ty.referenced()
                    } else {
                        ty
                    }
                });
                self.add_variable(&name.ident, ty);
            }
            Pat::Type(typed) => {
                let annotated = self
                    .annotated(&typed.ty)
                    .map(|named| fill_unknown(named, ty));
                self.bind(&typed.pat, annotated);
            }
            Pat::Paren(inner) => self.bind(&inner.pat, ty),
            Pat::Reference(inner) => self.bind(&inner.pat, ty.map(Ty::owned)),
            Pat::Or(cases) => cases
                .cases
                .iter()
                .for_each(|case| self.bind(case, ty.clone())),
            Pat::Tuple(parts) => {
                let whole = ty.filter(|ty| ty.is_tuple());
                let of = |at: usize| {
                    let whole = whole.as_ref()?;
                    let part = whole.args.get(at)?.clone();
                    Some(if whole.by_ref {
                        part.referenced()
                    } else {
                        part
                    })
                };
                let count = whole.as_ref().map_or(0, |whole| whole.args.len());
                self.bind_elements(parts.elems.iter().collect(), count, of);
            }
            Pat::TupleStruct(parts) => {
                let names = names_of(&parts.path);
                let last = names.last().map(Word::key);
                if matches!(last, Some("Ok" | "Some" | "Err")) {
                    if let Some(fields) = self.fields_of_own(ty.as_ref(), names.last()) {
                        let of = |at: usize| fields.get(at).cloned().flatten();
                        self.bind_elements(parts.elems.iter().collect(), fields.len(), of);
                        return;
                    }
                    let whole = ty.filter(Ty::is_wrapper);
                    let at = usize::from(last == Some("Err"));
                    let part = whole.and_then(|ty| {
                        let part = arg(&ty, at)?;
                        Some(if ty.by_ref { part.referenced() } else { part })
                    });
                    parts
                        .elems
                        .iter()
                        .for_each(|inner| self.bind(inner, part.clone()));
                    return;
                }
                let named = self.destructured(&names, Namespace::Value, ty.as_ref());
                let (shape, _) = named.unwrap_or_default();
                let symbols = self.symbols;
                let count = symbols.fields_of(&shape).len();
                let of = |at: usize| {
                    let at = Word::from_source(&at.to_string());
                    field_in_pattern(symbols, &shape, &at, ty.as_ref())
                };
                self.bind_elements(parts.elems.iter().collect(), count, of);
            }
            Pat::Struct(parts) => {
                let named = self.destructured(&names_of(&parts.path), Namespace::Type, ty.as_ref());
                let (shape, _) = named.unwrap_or_default();
                for part in &parts.fields {
                    let member = member(&part.member);
                    let field = field_in_pattern(self.symbols, &shape, &member, ty.as_ref());
                    self.bind(&part.pat, field);
                }
            }
            Pat::Slice(parts) => {
                let whole = ty.filter(|ty| is_sequence(ty.std_key()));
                let part = whole.as_ref().and_then(|ty| element_type(ty, ty.by_ref));
                for inner in &parts.elems {
                    match inner {
                        // `rest @ ..`
                        Pat::Ident(name) if name.subpat.is_some() => {
                            let rest = whole.clone().map(|ty| Ty {
                                name: Word::from_source(SLICE),
                                ..ty
                            });
                            self.add_variable(&name.ident, rest);
                        }
                        _ => self.bind(inner, part.clone()),
                    }
                }
            }
            _ => {}
        }
    }

    /// Binds positional sub-patterns; those after `..` are counted from the end.
    fn bind_elements(&mut self, parts: Vec<&Pat>, count: usize, of: impl Fn(usize) -> Option<Ty>) {
        let rest = parts.iter().position(|part| matches!(part, Pat::Rest(_)));
        for (idx, part) in parts.iter().enumerate() {
            let at = match rest {
                Some(rest) if idx > rest => (count + idx).saturating_sub(parts.len()),
                _ => idx,
            };
            self.bind(part, of(at));
        }
    }
}

/// Not inlined, as it is called in the recursion over a body: [`expressions`](super::expressions)
/// tells why.
impl Inferrer<'_> {
    /// The types of the fields of `variant` in a value of the type `ty`, if that is an `enum` of
    /// the program with a variant of this name: a pattern by a name of `Option` or `Result` may be
    /// one of it (`use Event::*`). A table of return types takes each call of such a name for one
    /// that makes an `Option` or a `Result`, and so a pattern.
    #[inline(never)]
    fn fields_of_own(&self, ty: Option<&Ty>, variant: Option<&Word>) -> Option<Vec<Option<Ty>>> {
        let (Returns::Callees(_), Some(ty), Some(variant)) = (self.returns, ty, variant) else {
            return None;
        };
        if ty.is_local() {
            return self.members().facts.fields_of_variant(ty, variant);
        }
        let of = ty.type_ref();
        if ty.is_wrapper() || !self.symbols.has_variant(&of, variant) {
            return None;
        }
        let of = FieldsOf::of_variant(&of, variant);
        let names = self.symbols.fields_of(&of).iter();
        let types = names.map(|name| field_in_pattern(self.symbols, &of, name, Some(ty)));
        Some(types.collect())
    }

    #[inline(never)]
    pub(super) fn bind_local(&mut self, local: &syn::Local, ty: Option<Ty>) {
        let base = self.vars.len();
        // Not `known`: the pattern may annotate what is collected.
        match &local.pat {
            Pat::Type(typed) => {
                let annotated = self
                    .annotated(&typed.ty)
                    .map(|named| fill_unknown(named, ty));
                self.bind(&typed.pat, annotated);
            }
            pat => self.bind(pat, ty),
        }
        self.expect_assignments(base, local.init.is_some());
    }
}

/// The type that a pattern gives to a field of a value of the type `whole`. A pattern on a reference
/// takes a reference to the field, also to one that is a reference itself, where the expression
/// `value.field` is the field.
fn field_in_pattern(
    symbols: &Symbols,
    owner: &FieldsOf,
    field: &Word,
    whole: Option<&Ty>,
) -> Option<Ty> {
    let mut ty = symbols.full_field(owner, field, whole)?;
    if let Some(whole) = whole.filter(|whole| whole.by_ref) {
        let value = whole.clone().owned();
        let held = symbols.full_field(owner, field, Some(&value));
        ty.hides_reference |= held.is_some_and(|held| held.by_ref);
    }
    Some(ty)
}

pub fn member(member: &syn::Member) -> Word {
    match member {
        syn::Member::Named(name) => Word::of(name),
        syn::Member::Unnamed(at) => Word::from_source(&at.index.to_string()),
    }
}
