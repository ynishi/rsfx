//! `Ty`: a type as rsfx knows it.

use std::fmt;

use syn::parse::{ParseStream, Parser};

use crate::domain::std_effects::is_prelude;
use crate::domain::types::{COLLECTED, ITERATOR, RANGE};
use crate::domain::word::{Word, path_key};

use super::{ARRAY, Home, LOCAL, Reference, SLICE, TUPLE, TraitRef, Ty, TypeKey, TypeRef};

impl TypeKey {
    pub fn home(&self) -> Home {
        Home::Own {
            module: self.module.clone(),
            name: self.name.clone(),
        }
    }
}

impl TypeRef {
    /// Whether it may name the type or trait of this name that is declared at `home`. Where one of
    /// the two places is not known, the names decide.
    pub fn may_be(&self, name: &Word, home: &Home) -> bool {
        self.name == *name
            && match (&self.home, home) {
                (Home::Own { .. }, Home::Own { .. }) => self.home == *home,
                (Home::Own { .. }, Home::Outside) | (Home::Outside, Home::Own { .. }) => false,
                _ => true,
            }
    }
}

const UNKNOWN: &str = "_";

impl PartialEq for Ty {
    fn eq(&self, other: &Self) -> bool {
        // Every field is named here, so that one that is added is thought of.
        let Self {
            name,
            args,
            by_ref,
            reference: _,
            also,
            hides_reference: _,
            is_constructed,
            home,
            of_std: _,
        } = self;
        *name == other.name
            && *by_ref == other.by_ref
            && *is_constructed == other.is_constructed
            && *home == other.home
            && *also == other.also
            && *args == other.args
    }
}

impl Eq for Ty {}

impl Ty {
    /// A type of this name, declared at `home`.
    pub fn placed(name: &str, args: Vec<Ty>, home: Home) -> Self {
        Self {
            name: Word::from_source(name),
            args,
            by_ref: false,
            reference: Reference::Unknown,
            also: Vec::new(),
            hides_reference: false,
            is_constructed: false,
            home,
            of_std: None,
        }
    }

    /// A type of which only the name is known, and not where it is declared. It is told from other
    /// types by its name alone, so a caller that knows the place gives it with [`Self::placed`] or
    /// one of the constructors built on it.
    pub fn unplaced(name: &str, args: Vec<Ty>) -> Self {
        Self::placed(name, args, Home::Unknown)
    }

    /// A type that no declaration makes, as a tuple, a slice or the unknown type: it has no place.
    pub fn built_in(name: &str, args: Vec<Ty>) -> Self {
        Self::placed(name, args, Home::Unknown)
    }

    /// A type of the standard library.
    pub fn std(name: &str, args: Vec<Ty>) -> Self {
        Self::placed(name, args, Home::Outside)
    }

    /// The name, if it may be that of the type of the standard library: a type that a module or a
    /// body of the program declares is another one.
    pub fn std_name(&self) -> Option<&str> {
        match self.home {
            Home::Own { .. } | Home::Body { .. } => None,
            _ => Some(self.name.key()),
        }
    }

    /// Whether it is known to be a type of the standard library. One of another crate may have the
    /// same name.
    pub fn is_of_std(&self) -> bool {
        match self.home {
            Home::Own { .. } | Home::Body { .. } => false,
            Home::Outside => self.of_std != Some(false),
            Home::Unknown | Home::Written(_) | Home::Bound(_) => {
                let is_built_in =
                    matches!(self.name.key(), SLICE | ARRAY | ITERATOR | RANGE | "str");
                is_built_in || self.of_std == Some(true)
            }
        }
    }

    /// The type that `of` names, without type arguments.
    pub fn from_ref(of: &TypeRef) -> Self {
        Self::placed(of.name.written(), Vec::new(), of.home.clone())
    }

    /// The type that the program declares as `key`.
    pub fn declared(key: &TypeKey, args: Vec<Ty>) -> Self {
        Self::placed(key.name.written(), args, key.home())
    }

    /// What it names, without its type arguments.
    pub fn type_ref(&self) -> TypeRef {
        TypeRef {
            name: self.name.clone(),
            home: self.home.clone(),
        }
    }

    /// Whether they are equal but for where each is declared.
    pub fn same_shape(&self, other: &Self) -> bool {
        self.name == other.name
            && self.by_ref == other.by_ref
            && self.also_names().eq(other.also_names())
            && self.is_constructed == other.is_constructed
            && self.args.len() == other.args.len()
            && self
                .args
                .iter()
                .zip(&other.args)
                .all(|(one, other)| one.same_shape(other))
    }

    pub(super) fn also_names(&self) -> impl Iterator<Item = &Word> {
        self.also.iter().map(|one| &one.name)
    }

    /// What it names, and the other traits that bound it.
    pub fn refs(&self) -> impl Iterator<Item = TypeRef> {
        std::iter::once(self.type_ref()).chain(self.also.iter().cloned())
    }

    /// For two types of one shape: a place stays where both have it, and is not known otherwise.
    pub fn common(&self, other: &Self) -> Ty {
        let mut ty = self.clone();
        if ty.home != other.home {
            ty.home = Home::Unknown;
        }
        let args = ty.args.iter().zip(&other.args);
        ty.args = args.map(|(one, other)| one.common(other)).collect();
        ty
    }

    /// [`Self::std_name`], empty for a type of the program.
    pub fn std_key(&self) -> &str {
        self.std_name().unwrap_or("")
    }

    /// The type as a path writes it, to resolve where it is written.
    pub fn written(path: Vec<Word>) -> Self {
        let name = path.last().map_or(UNKNOWN, Word::written).to_string();
        Self::placed(&name, Vec::new(), Home::Written(path))
    }

    pub fn at(mut self, home: Home) -> Self {
        self.home = home;
        self
    }

    pub fn tuple(parts: Vec<Option<Ty>>) -> Self {
        let unknown = Self::unknown;
        Self::built_in(
            TUPLE,
            parts
                .into_iter()
                .map(|p| p.unwrap_or_else(unknown))
                .collect(),
        )
    }

    pub fn unknown() -> Self {
        Self::built_in(UNKNOWN, Vec::new())
    }

    /// A type parameter in scope, under a name that no type has: a type of the program may be named
    /// as the parameter is.
    pub fn param(name: &str) -> Self {
        Self::built_in(&format!("<{name}>"), Vec::new())
    }

    /// The name of the parameter, if it is one ([`Self::param`]).
    pub fn param_name(&self) -> Option<&str> {
        self.name.key().strip_prefix('<')?.strip_suffix('>')
    }

    /// The type as written, with each of these type parameters in it as [`Self::param`]. So is an
    /// associated type of one, as `T::Item`: it is no type of the name `Item`.
    pub fn mark_params(mut self, params: &[Word]) -> Self {
        if let Home::Written(path) = &self.home
            && path.first().is_some_and(|first| params.contains(first))
        {
            let param = Self::param(&path_key(path));
            let mut param = if self.by_ref {
                param.referenced()
            } else {
                param
            };
            param.hides_reference = self.hides_reference;
            return param;
        }
        let args = self.args.into_iter();
        self.args = args.map(|arg| arg.mark_params(params)).collect();
        self
    }

    /// The type with the unknown type in the place of each type parameter in it ([`Self::param`])
    /// other than `kept`.
    pub fn keep_param(mut self, kept: &Self) -> Self {
        if self.param_name().is_some() && self.name != kept.name {
            return Self::unknown();
        }
        let args = self.args.into_iter();
        self.args = args.map(|arg| arg.keep_param(kept)).collect();
        self
    }

    /// The number of types that it is written with.
    pub fn parts(&self) -> usize {
        1 + self.args.iter().map(Self::parts).sum::<usize>()
    }

    /// For the path of a trait: one that nothing in scope declares or imports is the trait of the
    /// prelude, and so of another crate.
    pub fn or_of_prelude(self) -> Self {
        match self.home {
            Home::Unknown if is_prelude(self.name.key()) => self.at(Home::Outside),
            _ => self,
        }
    }

    /// Whether this trait, which a body names, is the one that a module names `name` and that is
    /// declared at `home`. Where one of the two homes is not known, the names decide.
    pub fn is_trait(&self, name: &Word, home: &Home) -> bool {
        match (&self.home, home) {
            (Home::Own { .. }, Home::Own { .. }) => self.home == *home,
            (Home::Own { .. }, Home::Outside) | (Home::Outside, Home::Own { .. }) => false,
            _ => self.name == *name,
        }
    }

    /// A type declared in a function body, with its type arguments: no type of a module or of the
    /// standard library, whatever its name. Its `home` is [`Home::Body`] if it is known which one
    /// it is.
    pub fn local(args: Vec<Ty>) -> Self {
        Self::built_in(LOCAL, args)
    }

    /// Whether it is a type declared in a function body ([`Self::local`]).
    pub fn is_local(&self) -> bool {
        self.name == LOCAL
    }

    pub fn is_tuple(&self) -> bool {
        self.name == TUPLE
    }

    pub fn is_known(&self) -> bool {
        self.name != UNKNOWN
    }

    pub fn referenced(mut self) -> Self {
        if !self.by_ref || self.reference == Reference::Field {
            self.reference = Reference::Unknown;
        } else {
            // `&&T` is told as `&T`.
            self.hides_reference = true;
        }
        self.by_ref = true;
        self
    }

    /// A reference to it, as it is written. One to a reference is as that reference.
    fn referenced_by(self, reference: Reference) -> Self {
        let held = self.by_ref.then_some(self.reference);
        let mut ty = self.referenced();
        ty.reference = held.unwrap_or(reference);
        ty
    }

    pub fn owned(mut self) -> Self {
        self.by_ref = false;
        self.reference = Reference::Unknown;
        self
    }

    /// Makes it a reference if `other` is one.
    pub(super) fn by_ref_of(&mut self, other: &Self) {
        if !other.by_ref {
            return;
        }
        // Two references are told as one.
        self.hides_reference |= self.by_ref || other.hides_reference;
        if !self.by_ref {
            self.by_ref = true;
            self.reference = match other.reference {
                // What is in a field is no field itself.
                Reference::Field => Reference::Unknown,
                known => known,
            };
        }
    }

    /// Whether the type is, or has as a type argument, an `#[effect] struct` constructed here.
    pub fn holds_constructed(&self) -> bool {
        self.is_constructed || self.args.iter().any(Self::holds_constructed)
    }

    /// Returns the type without `is_constructed`, for when it is not known which value of the type it
    /// is.
    pub fn any(mut self) -> Self {
        self.is_constructed = false;
        self.args = self.args.into_iter().map(Self::any).collect();
        self
    }

    pub fn is_wrapper(&self) -> bool {
        matches!(self.std_key(), "Result" | "Option")
    }

    /// The `T` of `Result<T, E>` or `Option<T>` (a reference to it, when this is one).
    pub fn payload(&self) -> Option<Ty> {
        if !self.is_wrapper() {
            return None;
        }
        let mut inner = self.args.first()?.clone();
        inner.by_ref_of(self);
        Some(inner)
    }

    /// Substitutes the type arguments for the type parameters. A parameter whose argument is
    /// unknown becomes the unknown type if `forget`, and stays as it is otherwise.
    pub fn with_args(mut self, params: &[Word], args: &[Ty], forget: bool) -> Self {
        if let Some(idx) = params.iter().position(|param| *param == self.name) {
            let mut given = match args.get(idx).filter(|arg| arg.is_known()) {
                Some(arg) => arg.clone(),
                None if forget => Self::unknown(),
                None => return self,
            };
            given.by_ref_of(&self);
            return given;
        }
        let inner = self.args.into_iter();
        self.args = inner
            .map(|arg| arg.with_args(params, args, forget))
            .collect();
        self
    }

    /// Puts the type of the `impl` or trait in the place of `Self`, with the place of that type.
    pub fn replace_self(mut self, owner: &Ty) -> Self {
        if self.name == "Self" {
            self.name = owner.name.clone();
            self.home = match &owner.home {
                Home::Unknown => Home::Written(vec![owner.name.clone()]),
                home => home.clone(),
            };
        }
        self.args = self
            .args
            .into_iter()
            .map(|arg| arg.replace_self(owner))
            .collect();
        self
    }

    pub fn of(ty: &syn::Type) -> Self {
        Self::read(ty, false)
    }

    /// The same as `of`, including the element types of slices, arrays and iterators. The checks
    /// of effects and linear values ignore those.
    pub fn full(ty: &syn::Type) -> Self {
        Self::read(ty, true)
    }

    fn read(ty: &syn::Type, full: bool) -> Self {
        match ty {
            syn::Type::Path(path) => {
                let Some(last) = path.path.segments.last() else {
                    return Self::unknown();
                };
                // An associated type of a type that a path names: its arguments are the type,
                // and the trait, to be resolved where they are written.
                if let Some(qualified) = &path.qself {
                    let of = Self::read(&qualified.ty, full);
                    let mut names = match &of.home {
                        Home::Written(names) => names.clone(),
                        _ => vec![of.name.clone()],
                    };
                    names.push(Word::of(&last.ident));
                    let mut param = Self::param(&path_key(&names)).at(Home::Written(names));
                    let of_trait = path.path.segments.iter().take(qualified.position);
                    let of_trait: Vec<&syn::PathSegment> = of_trait.collect();
                    param.args.push(of);
                    if let Some(last) = of_trait.last() {
                        let names = of_trait.iter().map(|one| Word::of(&one.ident)).collect();
                        let mut named = Self::written(names);
                        named.args = type_args(&last.arguments)
                            .map(|ty| Self::read(ty, full))
                            .collect();
                        param.args.push(named);
                    }
                    return param;
                }
                let args = match &last.arguments {
                    syn::PathArguments::AngleBracketed(args) => args
                        .args
                        .iter()
                        .filter_map(|arg| match arg {
                            syn::GenericArgument::Type(ty) => Some(Self::read(ty, full)),
                            _ => None,
                        })
                        .collect(),
                    _ => Vec::new(),
                };
                let home = Home::Written(names_of(&path.path));
                Self::placed(Word::of(&last.ident).written(), args, home)
            }
            syn::Type::Reference(inner) => {
                let reference = match inner.mutability {
                    Some(_) => Reference::Mut,
                    None => Reference::Shared,
                };
                Self::read(&inner.elem, full).referenced_by(reference)
            }
            syn::Type::Paren(inner) => Self::read(&inner.elem, full),
            syn::Type::Group(inner) => Self::read(&inner.elem, full),
            syn::Type::Tuple(tuple) => Self::built_in(
                TUPLE,
                tuple.elems.iter().map(|ty| Self::read(ty, full)).collect(),
            ),
            // The trait is all that is known of the value.
            syn::Type::TraitObject(ty) => Self::of_bounds(&ty.bounds).with_item(&ty.bounds, full),
            syn::Type::ImplTrait(ty) => Self::of_bounds(&ty.bounds).with_item(&ty.bounds, full),
            syn::Type::Slice(ty) if full => Self::built_in(SLICE, vec![Self::read(&ty.elem, full)]),
            syn::Type::Array(ty) if full => Self::built_in(ARRAY, vec![Self::read(&ty.elem, full)]),
            _ => Self::unknown(),
        }
    }

    /// Takes the `T` of `impl Iterator<Item = T>`.
    fn with_item<'a>(
        mut self,
        bounds: impl IntoIterator<Item = &'a syn::TypeParamBound>,
        full: bool,
    ) -> Self {
        for bound in bounds.into_iter().filter(|_| full) {
            if let syn::TypeParamBound::Trait(bound) = bound
                && let Some(last) = bound.path.segments.last()
                && Word::of(&last.ident).key().ends_with("Iterator")
                && let syn::PathArguments::AngleBracketed(args) = &last.arguments
            {
                self.name = Word::from_source("Iterator");
                self.args = args
                    .args
                    .iter()
                    .filter_map(|arg| match arg {
                        syn::GenericArgument::AssocType(item)
                            if Word::of(&item.ident) == "Item" =>
                        {
                            Some(Self::read(&item.ty, full))
                        }
                        _ => None,
                    })
                    .collect();
            }
        }
        self
    }

    pub(super) fn of_bounds<'a>(bounds: impl IntoIterator<Item = &'a syn::TypeParamBound>) -> Self {
        let mut paths = bounds.into_iter().filter_map(|bound| match bound {
            syn::TypeParamBound::Trait(bound) => {
                let path = names_of(&bound.path);
                let marks = ["Send", "Sync", "Sized", "Unpin"];
                (!marks.contains(&path.last()?.key())).then_some(path)
            }
            _ => None,
        });
        let first = paths
            .next()
            .unwrap_or_else(|| vec![Word::from_source(UNKNOWN)]);
        let name = first.last().map_or(UNKNOWN, Word::written).to_string();
        Self {
            also: paths
                .filter_map(|path| {
                    let name = path.last()?.clone();
                    Some(TraitRef {
                        name,
                        home: Home::Bound(path),
                    })
                })
                .collect(),
            ..Self::placed(&name, Vec::new(), Home::Bound(first))
        }
    }

    /// The type a method call auto-derefs to through `Box`, `Rc` and `Arc`.
    pub fn pointee(&self) -> &Self {
        match self.args.first() {
            Some(inner) if matches!(self.std_key(), "Box" | "Rc" | "Arc") => inner.pointee(),
            _ => self,
        }
    }

    /// Parses the type at the start of a text (a `where` clause may follow it).
    pub(super) fn parse(text: &str) -> Option<Self> {
        Self::parse_as(text, false)
    }

    pub fn parse_full(text: &str) -> Option<Self> {
        Self::parse_as(text, true)
    }

    fn parse_as(text: &str, full: bool) -> Option<Self> {
        let leading_type = |input: ParseStream<'_>| {
            let ty: syn::Type = input.parse()?;
            input.parse::<proc_macro2::TokenStream>()?;
            Ok(ty)
        };
        leading_type
            .parse_str(text)
            .ok()
            .map(|ty| Self::read(&ty, full))
    }
}

impl fmt::Display for Ty {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let args: Vec<String> = self.args.iter().map(Ty::to_string).collect();
        if self.name == SLICE || self.name == ARRAY {
            let more = if self.name == ARRAY { "; _" } else { "" };
            return write!(f, "[{}{more}]", args.join(", "));
        }
        if self.is_tuple() {
            return write!(f, "({})", args.join(", "));
        }
        f.write_str(match self.name.key() {
            ITERATOR => "Iterator",
            COLLECTED => "_",
            LOCAL => match &self.home {
                Home::Body { name, .. } => name.written(),
                _ => "_",
            },
            _ => self.param_name().unwrap_or(self.name.written()),
        })?;
        if !args.is_empty() {
            write!(f, "<{}>", args.join(", "))?;
        }
        Ok(())
    }
}

/// Whether the two are the same but for where each type in them is declared.
pub fn same_shape(one: &Option<Ty>, other: &Option<Ty>) -> bool {
    match (one, other) {
        (Some(one), Some(other)) => one.same_shape(other),
        (one, other) => one.is_none() && other.is_none(),
    }
}

/// The types among the arguments of a segment of a path.
pub(super) fn type_args(arguments: &syn::PathArguments) -> impl Iterator<Item = &syn::Type> {
    let all = match arguments {
        syn::PathArguments::AngleBracketed(all) => Some(&all.args),
        _ => None,
    };
    all.into_iter().flatten().filter_map(|arg| match arg {
        syn::GenericArgument::Type(ty) => Some(ty),
        _ => None,
    })
}

pub fn names_of(path: &syn::Path) -> Vec<Word> {
    path.segments.iter().map(|s| Word::of(&s.ident)).collect()
}

/// The type without the parentheses around it, and the groups without a delimiter that the arguments
/// of a macro are in.
fn without_parens(mut ty: &syn::Type) -> &syn::Type {
    loop {
        match ty {
            syn::Type::Paren(inner) => ty = &inner.elem,
            syn::Type::Group(inner) => ty = &inner.elem,
            _ => return ty,
        }
    }
}

/// The segments of a path in an expression, with its type: `<a::T<U> as Trait>::c` is `T::c` with
/// its modules, and a type without a name is `_`.
pub(crate) fn names_with_type(path: &syn::ExprPath) -> Vec<Word> {
    names_with_qself(path.qself.as_ref(), &path.path)
}

/// [`names_with_type`] of a path in parts, as that of a struct literal is.
pub(crate) fn names_with_qself(qself: Option<&syn::QSelf>, path: &syn::Path) -> Vec<Word> {
    let names = names_of(path);
    let Some(of) = qself else {
        return names;
    };
    let mut all = names_of_type(&of.ty);
    all.extend(names.into_iter().skip(of.position));
    all
}

fn names_of_type(ty: &syn::Type) -> Vec<Word> {
    match without_parens(ty) {
        syn::Type::Path(path) => match &path.qself {
            Some(of) => names_of_type(&of.ty),
            None => names_of(&path.path),
        },
        syn::Type::Reference(inner) => names_of_type(&inner.elem),
        _ => vec![Word::from_source("_")],
    }
}

/// The segments of a path in an expression: `<Type>::name` is `Type::name`.
pub fn names_of_expr(path: &syn::ExprPath) -> Vec<Word> {
    let mut names = names_of(&path.path);
    if let Some(on) = &path.qself
        && on.position == 0
        && let syn::Type::Path(ty) = without_parens(&on.ty)
    {
        names.splice(..0, names_of(&ty.path));
    }
    names
}
