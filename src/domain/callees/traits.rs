//! In [`callees`](super): what a trait gives a type by a name, without an `impl` of a module that
//! writes the function for the type.
//!
//! `rustc` goes on to what a type dereferences to only if the type has no method of the name. So
//! that it has none is to be certain, and each question here has three answers ([`Holds`]):
//!
//! ```text
//! the trait of a method --> sees:       in scope, by its name or by a `use` under any name?
//!                      \--> implements: by an `impl` in a module or a body, by a derive, or by an
//!                                       `impl<T> Trait for T` whose bounds hold?
//!
//! both hold              --> the type has the method
//! one of them does not   --> it does not have it from this trait
//! otherwise              --> not known: the call leads to `Target::MayHave`, with the functions
//!                            that the type may have
//! ```
//!
//! With [`Site::only_certain`](super::Site::only_certain), a method that another crate may give the
//! type without a trait that is seen leads to `Target::MayHave` as well.

use std::rc::Rc;

use crate::domain::members::{Member, Members};
use crate::domain::scopes::Scopes;
use crate::domain::std_effects::{
    TRAITS_OF_EVERY_TYPE, is_by_impl_only, is_of_pointers, is_prelude, known_std_trait_methods,
    std_trait_methods,
};
use crate::domain::symbols::{FnId, FnSig, Home, Receiver, Ty};
use crate::domain::type_facts::{Blanket, Declared, TraitImpl, written};
use crate::domain::word::Word;

use super::{Lookup, Target, Why, fits, may_have};

/// Whether something holds, as far as the program shows it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Holds {
    Yes,
    No,
    Unknown,
}

impl Holds {
    fn of(holds: bool) -> Self {
        match holds {
            true => Self::Yes,
            false => Self::No,
        }
    }

    fn and(self, other: Self) -> Self {
        match (self, other) {
            (Self::No, _) | (_, Self::No) => Self::No,
            (Self::Yes, Self::Yes) => Self::Yes,
            _ => Self::Unknown,
        }
    }

    fn or(self, other: Self) -> Self {
        match (self, other) {
            (Self::Yes, _) | (_, Self::Yes) => Self::Yes,
            (Self::No, Self::No) => Self::No,
            _ => Self::Unknown,
        }
    }
}

/// The functions of one name that the traits of the modules provide for a type: default methods, and
/// the members of an `impl<T> Trait for T`.
#[derive(Default)]
pub(super) struct Provided {
    /// Those that the type has.
    pub(super) sure: Vec<FnId>,
    /// Those of which it is not known.
    unsure: Vec<FnId>,
}

impl Provided {
    fn add(&mut self, id: FnId, holds: Holds) {
        match holds {
            Holds::Yes => self.sure.push(id),
            Holds::Unknown => self.unsure.push(id),
            Holds::No => {}
        }
    }

    /// What a call on a value of the type `on` leads to (`None`: to none of these). If the type has
    /// one of them, one of which that is not known may still be the one that is called. `is_before`:
    /// whether a return type is taken from them with [`Known::AsBefore`](super::Known::AsBefore).
    pub(super) fn target(
        self,
        on: &Ty,
        why: impl FnOnce(usize) -> Why,
        is_before: bool,
    ) -> Option<Target> {
        let Self { sure, unsure } = self;
        if sure.is_empty() {
            return (!unsure.is_empty()).then(|| may_have(on, unsure, None));
        }
        let all = [sure, unsure].concat();
        Some(Target::Functions {
            why: match all.len() {
                1 => why(1),
                _ => Why::NotSure,
            },
            on: Some(Box::new(on.clone())),
            before: match is_before {
                true => all.clone(),
                false => Vec::new(),
            },
            all,
            is_behind: false,
        })
    }
}

/// The trait that a function which a trait provides is of.
fn trait_of(sig: &FnSig) -> Option<Ty> {
    let (name, home) = match &sig.trait_ref {
        Some(of) => (&of.name, of.home.clone()),
        // A default method is in the declaration of the trait.
        None => {
            let name = sig.owner.as_ref()?;
            let home = Home::Own {
                module: sig.module.clone(),
                name: name.clone(),
            };
            (name, home)
        }
    };
    Some(Ty::placed(name.written(), Vec::new(), home))
}

fn is_outside(of_trait: &Ty) -> bool {
    !matches!(of_trait.home, Home::Own { .. } | Home::Body { .. })
}

/// Whether what is declared for a type has an `impl` of the trait. `may_deref`: whether the type
/// dereferences to another one. If it does not, an `impl` for some of its values is the one that is
/// meant, as `rustc` accepts the call.
fn is_written(declared: &Declared, of_trait: &Ty, may_deref: bool) -> Holds {
    let is_it = |one: &Ty| of_trait.is_trait(&one.name, &one.home);
    let is_derived = is_outside(of_trait) && declared.derived_traits.contains(&of_trait.name);
    if is_derived || declared.traits_of_each.iter().any(is_it) {
        return Holds::Yes;
    }
    match declared.traits.iter().any(is_it) {
        true if may_deref => Holds::Unknown,
        is_there => Holds::of(is_there),
    }
}

/// Whether the `impl` may be for the type, or for a reference to it.
fn is_impl_for(one: &TraitImpl, on: &Ty) -> bool {
    let is_named = match (&one.of.home, &on.home) {
        (Home::Body { .. }, _) | (_, Home::Body { .. }) => one.of.home == on.home,
        _ => one.of.type_ref().may_be(&on.name, &on.home),
    };
    one.of.param_name().is_some() || (is_named && fits(&one.of, on))
}

impl Lookup<'_, '_> {
    /// The functions with code of this name that a type may have without an `impl` for it.
    fn of_traits(&self, name: &Word, takes_self: bool) -> impl Iterator<Item = (FnId, &FnSig)> {
        self.symbols.sigs().filter(move |(_, sig)| {
            sig.name == *name
                && sig.is_provided
                && !sig.handles
                && (!takes_self || sig.receiver != Receiver::None)
        })
    }

    /// What the traits provide for a type of a module by this name: a trait that is in scope, or the
    /// one that the path names.
    pub(super) fn provided(
        &self,
        ty: &Ty,
        name: &Word,
        takes_self: bool,
        by_path: Option<&Ty>,
    ) -> Provided {
        let mut found = Provided::default();
        if !matches!(ty.home, Home::Own { .. }) || !self.symbols.is_program_type(ty) {
            return found;
        }
        for (id, sig) in self.of_traits(name, takes_self) {
            let Some(of) = trait_of(sig) else {
                continue;
            };
            let has = match &sig.trait_ref {
                Some(_) => self.has_blanket(ty, &of, &mut Vec::new()),
                None => self.implements(ty, &of),
            };
            if has == Holds::No {
                continue;
            }
            let is_reached = match by_path {
                Some(path) => {
                    let mut path = path.refs();
                    Holds::of(path.any(|path| path.may_be(&of.name, &of.home)))
                }
                // It may have a method that is not known.
                None if self.facts.has_unexpanded => Holds::Unknown,
                None => self.sees(&of),
            };
            // An `impl` in a body may have another one in the place of a default method.
            let is_the_one = match self.is_written_in_a_body(ty, name) {
                true => Holds::Unknown,
                false => Holds::Yes,
            };
            found.add(id, has.and(is_reached).and(is_the_one));
        }
        found
    }

    /// The same for a type `ty` of the body that implements these traits of the modules, or for a
    /// trait of the body with these supertraits (`None`: nothing).
    pub(super) fn provided_to_body(
        &self,
        ty: &Ty,
        traits: &[Ty],
        is_trait: bool,
        name: &Word,
        takes_self: bool,
    ) -> Option<Provided> {
        // `Self` in a trait is any type that implements it, and so its supertraits.
        if is_trait {
            let is_of = |of: &Ty| traits.iter().any(|one| one.is_trait(&of.name, &of.home));
            let all = self.symbols.sigs().filter(|(_, sig)| {
                sig.name == *name
                    && !sig.handles
                    && (!takes_self || sig.receiver != Receiver::None)
                    && trait_of(sig).is_some_and(|of| is_of(&of))
            });
            let sure: Vec<FnId> = all.map(|(id, _)| id).collect();
            if !sure.is_empty() {
                return Some(Provided {
                    sure,
                    unsure: Vec::new(),
                });
            }
        }
        let mut found = Provided::default();
        for (id, sig) in self.of_traits(name, takes_self) {
            let Some(of) = trait_of(sig) else {
                continue;
            };
            let is_implemented = || traits.iter().any(|one| one.is_trait(&of.name, &of.home));
            let has = match sig.trait_ref.is_none() && is_implemented() {
                true => Holds::Yes,
                false => self.has_blanket(ty, &of, &mut Vec::new()),
            };
            if has != Holds::No {
                found.add(id, has.and(self.sees(&of)));
            }
        }
        let is_empty = found.sure.is_empty() && found.unsure.is_empty();
        (!is_empty).then_some(found)
    }

    /// Whether an `impl` in the body at hand gives a type of a module a method of this name.
    pub(super) fn has_in_body(&self, ty: &Ty, name: &Word) -> bool {
        let own = matches!(ty.home, Home::Own { .. });
        let members = self.members.filter(|_| own);
        members.is_some_and(|members| {
            let found = members.find(&ty.home, name, true, |_, _| None::<()>);
            matches!(found, Member::InBody)
        })
    }

    /// What the bodies of the program declare for a type of a module.
    fn added_in_bodies(&self, ty: &Ty) -> Option<&Declared> {
        match &ty.home {
            Home::Own { .. } => self.callees.in_bodies().of.get(&ty.home),
            _ => None,
        }
    }

    /// Whether an `impl` in a body of the program has a function of this name for a type of a module.
    pub(super) fn is_written_in_a_body(&self, ty: &Ty, name: &Word) -> bool {
        let added = self.added_in_bodies(ty);
        added.is_some_and(|added| added.functions.contains_key(name))
    }

    /// Whether a macro call that is not expanded may give a type of a module what is not known.
    fn may_have_more(&self, ty: &Ty) -> bool {
        matches!(ty.home, Home::Own { .. })
            && (self.facts.has_unexpanded || self.callees.in_bodies().has_unexpanded)
    }

    /// Whether the modules have an `impl` of the trait for the type, or it derives the trait.
    pub(super) fn has_impl(&self, ty: &Ty, of_trait: &Ty) -> bool {
        let declared = self.declared(ty);
        declared.is_some_and(|declared| is_written(declared, of_trait, false) == Holds::Yes)
    }

    /// Each `impl` of the trait that the modules and the bodies of the program have, also those of
    /// the body at hand for its own types.
    fn impls_of<'f>(&'f self, of_trait: &'f Ty) -> impl Iterator<Item = &'f TraitImpl> {
        let of_bodies = self.callees.in_bodies().impls.iter();
        let members = self.members.into_iter();
        let of_body = members.flat_map(|members| &members.facts.impls);
        let of_body = of_body.filter(|one| one.of.is_local());
        let all = self.facts.impls.iter().chain(of_bodies).chain(of_body);
        all.filter(move |one| {
            let found = &one.of_trait;
            of_trait
                .refs()
                .any(|of_trait| of_trait.may_be(&found.name, &found.home))
        })
    }

    /// Whether the type may have several `impl`s of the trait, which its type arguments tell apart.
    /// A call does not show them, and the functions of one `impl` are not those of another.
    pub(super) fn has_impls_by_args(&self, on: &Ty, of_trait: &Ty) -> bool {
        let fitting = self.impls_of(of_trait).filter(|one| is_impl_for(one, on));
        let (mut count, mut has_args) = (0, false);
        for one in fitting {
            count += 1;
            has_args |= one.has_args;
        }
        count > 1 && has_args
    }

    /// Whether the program has an `impl` of the trait for a reference.
    pub(super) fn is_implemented_for_reference(&self, of_trait: &Ty) -> bool {
        self.impls_of(of_trait).any(|one| one.of.by_ref)
    }

    /// Whether an `impl` for a type of the program has a macro call that could not be expanded.
    pub(super) fn has_unexpanded_members(&self, on: &Ty) -> bool {
        let mut all = self
            .declared(on)
            .into_iter()
            .chain(self.added_in_bodies(on));
        all.any(|one| one.has_unexpanded_members)
    }

    /// Whether a trait of the program may give a type outside of it a method of this name, by an
    /// `impl` with the default method or by an `impl<T> Trait for T`.
    pub(super) fn may_be_provided_to_outside(&self, on: &Ty, name: &Word) -> bool {
        let has_impl = |of: Ty| self.impls_of(&of).any(|one| is_impl_for(one, on));
        self.of_traits(name, true)
            .any(|(_, sig)| sig.trait_ref.is_some() || trait_of(sig).is_some_and(has_impl))
    }

    /// Whether the type, or a reference to it, implements the trait.
    pub(super) fn implements(&self, ty: &Ty, of_trait: &Ty) -> Holds {
        self.implements_within(ty, of_trait, &mut Vec::new())
    }

    /// `asked` are the traits whose `impl<T> .. for T` lead here.
    fn implements_within(&self, ty: &Ty, of_trait: &Ty, asked: &mut Vec<Ty>) -> Holds {
        let Some(declared) = self.declared(ty) else {
            return Holds::Unknown;
        };
        let may_deref = !declared.targets.is_empty();
        let by_module = is_written(declared, of_trait, may_deref);
        if by_module == Holds::Yes {
            return Holds::Yes;
        }
        let added = self.added_in_bodies(ty);
        let in_bodies = added.map_or(Holds::No, |added| is_written(added, of_trait, may_deref));
        let holds = by_module.or(in_bodies);
        let holds = match holds {
            Holds::Yes => Holds::Yes,
            _ => holds.or(self.has_blanket(ty, of_trait, asked)),
        };
        if holds != Holds::No {
            return holds;
        }
        // A derive macro of another crate gives its own trait, or one of the standard library.
        let may_be_given =
            is_outside(of_trait) && (declared.may_deref || !is_by_impl_only(of_trait.name.key()));
        // The type behind a trait may have any other.
        match declared.is_trait || may_be_given || self.may_have_more(ty) {
            true => Holds::Unknown,
            false => Holds::No,
        }
    }

    /// Whether an `impl<T> Trait for T` of the program gives the type this trait.
    fn has_blanket(&self, ty: &Ty, of_trait: &Ty, asked: &mut Vec<Ty>) -> Holds {
        let is_it = |one: &Ty| one.is_trait(&of_trait.name, &of_trait.home);
        // An `impl` that asks for the trait that it gives tells nothing more.
        if asked.iter().any(is_it) {
            return Holds::No;
        }
        asked.push(of_trait.clone());
        let mut holds = Holds::No;
        for blanket in self
            .facts
            .blankets
            .iter()
            .filter(|one| is_it(&one.of_trait))
        {
            holds = holds.or(self.bounds_hold(ty, blanket, asked));
        }
        if holds != Holds::Yes {
            let in_bodies = self.callees.in_bodies().blankets.iter();
            for blanket in in_bodies.filter(|one| is_it(&one.of_trait)) {
                holds = holds.or(self.bounds_hold(ty, blanket, asked));
            }
        }
        asked.pop();
        holds
    }

    fn bounds_hold(&self, ty: &Ty, blanket: &Blanket, asked: &mut Vec<Ty>) -> Holds {
        let mut holds = match blanket.is_whole {
            true => Holds::Yes,
            false => Holds::Unknown,
        };
        for bound in &blanket.bounds {
            let has = match self.implements_within(ty, bound, asked) {
                // `T` may be the reference to the type, or the pointer, that the method is called on.
                Holds::No if is_outside(bound) && is_of_pointers(bound.name.key()) => {
                    Holds::Unknown
                }
                has => has,
            };
            holds = holds.and(has);
        }
        holds
    }

    /// Whether a trait of a module is in scope here.
    fn sees(&self, of_trait: &Ty) -> Holds {
        let Some(scopes) = self.scopes else {
            return Holds::Unknown;
        };
        let by_name = scopes.resolve_type(written(vec![of_trait.name.clone()]), self.owner);
        if by_name.home == of_trait.home {
            return Holds::Yes;
        }
        self.is_imported(scopes, false, &|ty| ty.home == of_trait.home)
    }

    /// Whether a trait of the standard library, or of another crate, with this name is in scope here.
    fn sees_outside(&self, name: &str) -> Holds {
        let Some(scopes) = self.scopes else {
            return Holds::Unknown;
        };
        let by_name = scopes.resolve_type(written(vec![Word::from_source(name)]), self.owner);
        if is_outside(&by_name) && (is_prelude(name) || by_name.of_std == Some(true)) {
            return Holds::Yes;
        }
        self.is_imported(scopes, true, &|ty| ty.name.key() == name && is_outside(ty))
    }

    /// Whether a `use` brings such a trait into scope, under any name. `is_from_outside`: whether it
    /// is none of the program.
    fn is_imported(
        &self,
        scopes: &Scopes<'_>,
        is_from_outside: bool,
        is_it: &dyn Fn(&Ty) -> bool,
    ) -> Holds {
        let here = scopes.imported();
        if here.types.iter().any(is_it) {
            return Holds::Yes;
        }
        let globs = here.globs.iter();
        let by_globs = globs.map(|glob| Rc::new(self.symbols.imported_by_glob(glob, self.module)));
        let by_module = (!here.is_in_mod).then(|| self.callees.imported(self.module));
        let mut is_unsure = here.from_unknown;
        for all in by_globs.chain(by_module) {
            if all.types.iter().any(|(_, ty)| is_it(ty)) {
                return Holds::Yes;
            }
            is_unsure |= all.from_unknown || (is_from_outside && all.from_std);
        }
        match is_unsure {
            true => Holds::Unknown,
            false => Holds::No,
        }
    }

    /// Whether another crate may give the type a method `name` that is not seen, which `rustc`
    /// would call before a default method of a trait, or before a method of what the type
    /// dereferences to. Asked only with [`Site::only_certain`](super::Site::only_certain), and not
    /// for `clone`: of a trait with a method of that name, only the `Clone` of the standard library
    /// is known.
    pub(super) fn may_have_unseen(&self, on: &Ty, name: &Word) -> bool {
        if !self.only_certain || name == "clone" {
            return false;
        }
        let declared = self.declared(on).filter(|declared| !declared.is_trait);
        let Some(declared) = declared else {
            return false;
        };
        // A macro call that is not expanded may give a type of the body an `impl`.
        let by_macro =
            || matches!(on.home, Home::Body { .. }) && self.members.is_some_and(Members::may_deref);
        // A handler has the default operation of its effect.
        let is_operation = |of: &Ty| {
            let effect = self.symbols.effect_of(&of.type_ref());
            effect.is_some_and(|effect| self.symbols.op(effect, name).is_some())
        };
        declared.may_be_extended
            || self.has_unexpanded_members(on)
            || by_macro()
            || self.sees_unknown_trait()
            || declared.traits.iter().any(is_operation)
    }

    /// Whether a `use` may bring into scope a trait of another crate that is not known.
    fn sees_unknown_trait(&self) -> bool {
        let Some(scopes) = self.scopes else {
            return true;
        };
        // By convention, the name of a trait starts in upper case, and that of a module does not.
        let may_be_trait = |ty: &Ty| {
            let name = ty.name.key();
            is_outside(ty) && ty.of_std != Some(true) && name.starts_with(char::is_uppercase)
        };
        self.is_imported(scopes, false, &may_be_trait) != Holds::No
    }

    /// What a method call leads to on a type of the program that declares no method of the name, if
    /// not to what the type dereferences to: a method of a trait of another crate, or one that is
    /// not known (`None`: the type has none).
    pub(super) fn before_deref(&self, on: &Ty, name: &Word) -> Option<Target> {
        let declared = self.declared(on).filter(|declared| !declared.is_trait)?;
        if self.is_written_in_a_body(on, name) || self.may_have_more(on) {
            return Some(may_have(on, Vec::new(), None));
        }
        // What the methods of a trait of another crate are is not known, and of them, `clone` is
        // doubted by nothing else.
        if self.only_certain && name == "clone" {
            return None;
        }
        let all = || std::iter::once(declared).chain(self.added_in_bodies(on));
        let traits = all().flat_map(|one| &one.traits);
        let traits = traits.filter(|one| is_outside(one));
        // Each with its methods, if it is taken for one of the standard library.
        let traits = traits.map(|one| {
            let name = one.name.key();
            let methods = match one.of_std == Some(true) {
                true => std_trait_methods(name).or_else(|| known_std_trait_methods(name)),
                false if self.std_traits_by_path => None,
                false => std_trait_methods(name),
            };
            (name, methods)
        });
        let derived = all().flat_map(|one| &one.derived_traits);
        let others = derived.map(Word::key).chain(TRAITS_OF_EVERY_TYPE);
        let others = others.map(|name| (name, std_trait_methods(name)));
        let mut is_unsure = false;
        for (of, methods) in traits.chain(others) {
            let has = match methods {
                Some(methods) if !methods.contains(&name.key()) => continue,
                Some(_) if TRAITS_OF_EVERY_TYPE.contains(&of) => Holds::Yes,
                Some(_) => self.implements(on, &Ty::std(of, Vec::new())),
                // It is not known which methods the trait has.
                None => Holds::Unknown,
            };
            match has.and(self.sees_outside(of)) {
                Holds::Yes => {
                    return Some(Target::Outside {
                        path: vec![Word::from_source(of), name.clone()],
                        on: Some(Box::new(on.clone())),
                    });
                }
                Holds::Unknown => is_unsure = true,
                Holds::No => {}
            }
        }
        is_unsure.then(|| may_have(on, Vec::new(), None))
    }
}
