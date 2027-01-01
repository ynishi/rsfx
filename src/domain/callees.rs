//! Which function a call leads to: the one place that decides it, for a path ([`of_path`]) and for
//! a method of a receiver ([`of_method`]). The one who asks gives the types: none is inferred
//! here.
//!
//! ```text
//! a path ------> in the body? --> what the body declares
//!           \--> `Effect::op` --> the operation
//!            \-> free: the functions of the module
//!             \-> through a type: its own, otherwise what a trait provides for it
//!              \-> through a trait: what `Self` is, then its `impl` or the default
//!
//! a receiver --> the methods that its declarations have            (first)
//!           \--> what a trait provides for it, its `Deref` target  (if it has none)
//! ```
//!
//! A function that is found only by the second kind of lookup is one that `rustc` certainly calls;
//! where that cannot be told, the answer is what the declarations of the receiver have.
#![allow(dead_code)]

use std::collections::HashMap;
use std::rc::Rc;

use crate::domain::ast::Effect;
use crate::domain::members::{MAX_DEREFS, Member, Members, Method};
use crate::domain::scopes::{Construction, LocalItem, Namespace, Resolved, Scopes};
use crate::domain::std_effects::{is_method_of_pointer, std_effect, std_trait_self};
use crate::domain::symbols::{
    FnId, FnSig, Found, Home, Meant, Open, Receiver, Symbols, Ty, same_shape,
};
use crate::domain::type_facts::{Declared, TypeFacts, written};
use crate::domain::word::{Word, joined};

/// What a call leads to, or a path that is used as a value.
#[derive(Debug)]
pub(crate) enum Target {
    /// Functions and methods of the program.
    Functions {
        all: Vec<FnId>,
        why: Why,
        /// What `Self` is for this call (`None`: not known).
        on: Option<Box<Ty>>,
        /// Those of them, or beside them, that a return type is taken from with
        /// [`Known::AsBefore`].
        before: Vec<FnId>,
    },
    /// An operation of an effect, which may be a type parameter of the function.
    Operation {
        effect: Effect,
        op: FnId,
    },
    /// A function that the body declares: its code is checked where it is written. One of an
    /// `extern` block has none.
    OfBody {
        ret: Option<Box<Ty>>,
        foreign: Option<Box<FnSig>>,
    },
    /// A function of the standard library or of another crate, by its path, with the type whose
    /// method it is.
    Outside {
        path: Vec<Word>,
        on: Option<Box<Ty>>,
    },
    /// The derived `clone` of this type.
    DerivedClone(Box<Ty>),
    /// A struct or a variant.
    Makes(Box<Ty>, Construction),
    Static {
        is_state: bool,
    },
    Unknown,
}

/// Why there are the functions that there are.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Why {
    /// There is only one.
    One,
    /// A trait bound or a `#[cfg(..)]`: each of them may be called.
    AnyOf,
    /// The type of the receiver is not known, and only the name fits.
    ByName,
    /// It is not known what `Self` of this path through a trait is.
    SelfUnknown,
    /// It is not known which of the types with this name it is.
    SameName { or_outside: bool },
}

/// A path that names what is called, or that is passed on as a value.
pub(crate) struct PathUse<'a> {
    pub(crate) names: &'a [Word],
    /// The `X` of `<X as Trait>::name`.
    pub(crate) qualified: Option<&'a Ty>,
    /// The types of the arguments of the call, the receiver first.
    pub(crate) args: &'a [Option<&'a Ty>],
    /// The annotation that the value of the call is bound under.
    pub(crate) expected: Option<&'a Ty>,
}

/// Where a call is written. A caller without scopes gives `None`, and no function is then found
/// for which it would have to be known what is in scope.
pub(crate) struct Site<'a, 's> {
    pub(crate) symbols: &'a Symbols,
    pub(crate) facts: &'a TypeFacts,
    pub(crate) module: &'a str,
    pub(crate) scopes: Option<&'a Scopes<'s>>,
    pub(crate) members: Option<&'a Members>,
    pub(crate) owner: Option<&'a Ty>,
    pub(crate) bounds: &'a HashMap<Word, Ty>,
    /// The effect type parameters of the function.
    pub(crate) open: &'a Open,
}

/// Which calls give a return type.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Known {
    /// Those that the walk over linear values takes one for: a free function, a method or path of
    /// the type's own, a default method named through its trait, what the modules provide for a
    /// type of the body, an operation, a function of the body, a lookup by name.
    AsBefore,
    All,
}

/// What the path of `path` leads to.
pub(crate) fn of_path(site: &Site<'_, '_>, path: &PathUse<'_>) -> Rc<Target> {
    Rc::new(site.path(path))
}

/// What a method call of `name` on a value of type `on` leads to (`None`: the type is not known).
pub(crate) fn of_method(site: &Site<'_, '_>, on: Option<&Ty>, name: &Word) -> Rc<Target> {
    Rc::new(site.method(on, name, 0))
}

/// The methods of this name, for a receiver of which no type is known.
pub(crate) fn by_name(symbols: &Symbols, name: &Word) -> Rc<Target> {
    Rc::new(named(symbols, name))
}

fn named(symbols: &Symbols, name: &Word) -> Target {
    let all = symbols
        .sigs()
        .filter(|(_, sig)| sig.receiver != Receiver::None && sig.name == *name);
    let all: Vec<FnId> = all.map(|(id, _)| id).collect();
    if all.is_empty() {
        return Target::Unknown;
    }
    Target::Functions {
        before: all.clone(),
        all,
        why: Why::ByName,
        on: None,
    }
}

/// The return type of a call that leads to `target`, if all that it may call give the same one.
/// `args` are the types of the arguments, for a function with type parameters.
pub(crate) fn return_type(
    symbols: &Symbols,
    target: &Target,
    known: Known,
    _args: &[Option<&Ty>],
) -> Option<Ty> {
    match target {
        Target::Functions {
            all,
            why,
            on,
            before,
        } => {
            let all = match known {
                Known::AsBefore => before,
                Known::All if *why == Why::SelfUnknown => return None,
                Known::All => all,
            };
            common_return(symbols, all, on.as_deref(), known)
        }
        Target::Operation { op, .. } => symbols.sig(*op).full_ret.clone(),
        Target::OfBody { ret, .. } => ret.as_deref().cloned(),
        Target::Makes(ty, _) => Some((**ty).clone()),
        Target::DerivedClone(ty) => Some((**ty).clone().owned()),
        Target::Outside { .. } | Target::Static { .. } | Target::Unknown => None,
    }
}

/// The return type that these functions share, with the type arguments of `on` in the place of the
/// type parameters of the type.
fn common_return(symbols: &Symbols, all: &[FnId], on: Option<&Ty>, known: Known) -> Option<Ty> {
    let (first, rest) = all.split_first()?;
    let first = symbols.sig(*first);
    let mut ret = first.full_ret.clone()?;
    for other in rest {
        let other = symbols.sig(*other);
        // Functions that are not called alike give no type to the walk over linear values.
        let is_alike = other.effects == first.effects
            && same_shape(&other.ret, &first.ret)
            && other.receiver == first.receiver;
        if known == Known::AsBefore && !is_alike {
            return None;
        }
        let other = other.full_ret.as_ref()?;
        if !ret.same_shape(other) {
            return None;
        }
        ret = ret.common(other);
    }
    let Some(on) = on else {
        return Some(ret);
    };
    let params = first.owner_ty.as_ref();
    let params = params.map(|of| symbols.params_of_type(&of.type_ref()));
    let forget = known == Known::All;
    Some(ret.with_args(params.unwrap_or_default(), &on.args, forget))
}

/// Whether the type arguments that an `impl` is written for can be those of the type: not if both
/// are known and differ.
fn fits_args(sig: &FnSig, on: &Ty) -> bool {
    fn differ(one: &Ty, other: &Ty) -> bool {
        if !one.is_known() || !other.is_known() {
            return false;
        }
        if one.param_name().is_some() || other.param_name().is_some() {
            return false;
        }
        // A name of one of the two may stand for the other (`type`, an associated type).
        if one.home == Home::Unknown || other.home == Home::Unknown {
            return false;
        }
        one.name != other.name
            || one.by_ref != other.by_ref
            || (one.args.len() == other.args.len()
                && one.args.iter().zip(&other.args).any(|(a, b)| differ(a, b)))
    }
    let Some(of) = &sig.owner_ty else {
        return true;
    };
    of.args.len() != on.args.len() || !of.args.iter().zip(&on.args).any(|(a, b)| differ(a, b))
}

fn why_of(meant: Meant<'_>, count: usize) -> Why {
    match meant {
        Meant::Any { or_outside, .. } => Why::SameName { or_outside },
        _ if count > 1 => Why::AnyOf,
        _ => Why::One,
    }
}

impl Site<'_, '_> {
    fn path(&self, path: &PathUse<'_>) -> Target {
        let names = path.names;
        let resolved = match self.scopes {
            Some(scopes) => scopes.resolve(names, Namespace::Value),
            None => Resolved::Outside(self.symbols.expand(names, self.module)),
        };
        let found = match resolved {
            Resolved::Local(item) => return self.local_item(names, item),
            Resolved::Outside(found) => found,
        };
        let is_of_self = matches!(names, [first, _, ..] if first == "Self");
        if is_of_self && self.owner.is_some_and(Ty::is_local) {
            return self.through_body_type(names);
        }
        if let Some(operation) = self.operation(names, &found) {
            return operation;
        }
        // A `use ..::*` may give several resolutions, of which a later one names the function.
        let mut outside = None;
        for place in &found {
            if std_effect(&place.path).is_some() {
                return Target::Outside {
                    path: place.path.clone(),
                    on: None,
                };
            }
            match self.at(path, place) {
                Target::Unknown => {}
                target @ Target::Outside { .. } => {
                    outside.get_or_insert(target);
                }
                target => return target,
            }
        }
        if let Some(outside) = outside {
            return outside;
        }
        if let Some(scopes) = self.scopes
            && let Some(made) = scopes.constructed(names, Construction::Call, self.owner)
        {
            return Target::Makes(Box::new(made), Construction::Call);
        }
        match found.first() {
            Some(place) if place.path.len() > 1 => Target::Outside {
                path: place.path.clone(),
                on: None,
            },
            _ => Target::Unknown,
        }
    }

    fn local_item(&self, names: &[Word], item: LocalItem) -> Target {
        match item {
            LocalItem::Function(ret) => Target::OfBody {
                ret: ret.map(Box::new),
                foreign: None,
            },
            LocalItem::Foreign => {
                let name = Word::from_source(&joined(names));
                let sig = Symbols::foreign_sig(self.module, &name);
                Target::OfBody {
                    ret: None,
                    foreign: Some(Box::new(sig)),
                }
            }
            LocalItem::Static { is_state } => Target::Static { is_state },
            LocalItem::Type => self.through_body_type(names),
            LocalItem::Const | LocalItem::Module => Target::Unknown,
        }
    }

    /// `Type::name` where the type is one of the body.
    fn through_body_type(&self, names: &[Word]) -> Target {
        let [of @ .., name] = names else {
            return Target::Unknown;
        };
        let Some(scopes) = self.scopes else {
            return Target::Unknown;
        };
        if of.is_empty() {
            let made = scopes.constructed(names, Construction::Call, self.owner);
            return made.map_or(Target::Unknown, |made| {
                Target::Makes(Box::new(made), Construction::Call)
            });
        }
        let ty = match self.owner {
            Some(owner) if owner.is_local() && of.len() == 1 && of[0] == "Self" => owner.clone(),
            _ => scopes.resolve_type(written(of.to_vec()), None),
        };
        let Some(members) = self.members else {
            return Target::Unknown;
        };
        let clone = || match name == "clone" && members.derives_clone(&ty) {
            true => Target::DerivedClone(Box::new(ty.clone())),
            false => Target::Unknown,
        };
        let found = if matches!(ty.home, Home::Body { .. }) {
            members.find(&ty.home, name, false, |traits, is_trait| {
                self.provided_to_body(traits, is_trait, name, false)
            })
        } else if members.facts.names.contains(name) {
            Member::InBody
        } else {
            let all = self.provided_to_body(&[], false, name, false);
            all.map_or(Member::Unknown, Member::Provided)
        };
        match found {
            Member::InBody => Target::OfBody {
                ret: None,
                foreign: None,
            },
            Member::Provided(all) => Target::Functions {
                why: why_of(Meant::Outside, all.len()),
                before: all.clone(),
                all,
                on: Some(Box::new(ty)),
            },
            Member::Unknown => clone(),
        }
    }

    /// The functions of this name that the modules provide for a type of the body that implements
    /// these traits of theirs, or for a trait of the body with these supertraits.
    fn provided_to_body(
        &self,
        traits: &[Ty],
        is_trait: bool,
        name: &Word,
        takes_self: bool,
    ) -> Option<Vec<FnId>> {
        let code = |sig: &FnSig| !sig.handles && (!takes_self || sig.receiver != Receiver::None);
        let all = self.symbols.sigs();
        let all = all.filter(|(_, sig)| sig.name == *name && code(sig));
        let all: Vec<(FnId, &FnSig)> = all.collect();
        let is_default_of = |sig: &FnSig, of: &Ty| {
            let owner = sig.owner.as_ref().filter(|_| sig.trait_ref.is_none());
            owner.is_some_and(|owner| {
                let home = Home::Own {
                    module: sig.module.clone(),
                    name: owner.clone(),
                };
                of.is_trait(owner, &home)
            })
        };
        let is_in_impl_of = |sig: &FnSig, of: &Ty| {
            let implemented = sig.trait_ref.as_ref();
            implemented.is_some_and(|one| of.is_trait(&one.name, &one.home))
        };
        let pick = |fits: &dyn Fn(&FnSig) -> bool| {
            let of = all.iter().filter(|(_, sig)| fits(sig));
            let of: Vec<FnId> = of.map(|(id, _)| *id).collect();
            (!of.is_empty()).then_some(of)
        };
        // `Self` in a trait is any type that implements it, and so its supertraits.
        let of_supertraits = is_trait.then(|| {
            pick(&|sig| {
                let mut all = traits.iter();
                all.any(|of| is_default_of(sig, of) || is_in_impl_of(sig, of))
            })
        });
        of_supertraits.flatten().or_else(|| {
            pick(&|sig| {
                sig.is_provided
                    && (sig.trait_ref.is_some() || traits.iter().any(|of| is_default_of(sig, of)))
            })
        })
    }

    /// `Effect::op`, if the path is one.
    fn operation(&self, names: &[Word], found: &[Found]) -> Option<Target> {
        if names.len() < 2 {
            return None;
        }
        let name = names.last()?;
        let effect = found.iter().find_map(|found| {
            let qualifier = found.path.iter().rev().nth(1)?;
            let mut open = self.open.keys();
            let param = open.find(|effect| Word::from_source(&effect.to_string()) == *qualifier);
            param.or_else(|| self.symbols.effect_at(&found.module, qualifier))
        })?;
        let op = if self.symbols.is_port_struct(effect) {
            let of_struct = self.symbols.sigs().find(|(_, sig)| {
                let of = sig.owner_ty.as_ref().map(Ty::type_ref);
                sig.name == *name
                    && sig.receiver != Receiver::None
                    && of.and_then(|of| self.symbols.effect_of(&of)) == Some(effect)
            });
            of_struct.map(|(id, _)| id)
        } else {
            let bounds = self.open.get(effect).into_iter().flatten();
            let mut all = std::iter::once(effect).chain(bounds);
            all.find_map(|effect| self.symbols.op_id(effect, name))
        }?;
        Some(Target::Operation {
            effect: effect.clone(),
            op,
        })
    }

    /// One resolution of a path.
    fn at(&self, path: &PathUse<'_>, place: &Found) -> Target {
        let Some((name, qualifiers)) = place.path.split_last() else {
            return Target::Unknown;
        };
        let Some(last) = qualifiers.last() else {
            let all = self.symbols.path_candidates(place, self.owner);
            if all.is_empty() {
                return Target::Unknown;
            }
            return Target::Functions {
                why: why_of(Meant::Outside, all.len()),
                before: all.clone(),
                all,
                on: None,
            };
        };
        let bound = self.bounds.get(last).filter(|_| qualifiers.len() == 1);
        let of = match (self.owner, bound) {
            (Some(owner), _) if last == "Self" => owner.clone(),
            (_, Some(bound)) => self.symbols.resolve_type(bound.clone(), &place.module),
            _ => {
                let of = Ty::written(qualifiers.to_vec());
                self.symbols.resolve_type(of, &place.module)
            }
        };
        // A trait of the standard library that the program has no `impl` of is no item here.
        let of_std = !self.symbols.is_program_type(&of)
            && of
                .std_name()
                .and_then(|of| std_trait_self(of, name.key()))
                .is_some();
        if of_std || self.is_trait(&of) {
            match self.through_trait(path, place, &of, name) {
                // `Self` is the type parameter: each of them may be called.
                Target::Functions {
                    all,
                    why: Why::SelfUnknown,
                    on,
                    before,
                } if bound.is_some() => Target::Functions {
                    all,
                    why: Why::AnyOf,
                    on,
                    before,
                },
                other => other,
            }
        } else {
            self.through_type(place, &of, name)
        }
    }

    /// `Type::name`.
    fn through_type(&self, place: &Found, of: &Ty, name: &Word) -> Target {
        if of.is_local() {
            return Target::Unknown;
        }
        let meant = self.symbols.declarations(of);
        let own = self.symbols.sigs().filter(|(_, sig)| {
            sig.name == *name && of.refs().any(|of| sig.may_be_of(&of)) && fits_args(sig, of)
        });
        let own: Vec<(FnId, &FnSig)> = own.collect();
        // Through a type, an inherent function comes before one of a trait.
        let has_inherent = own.iter().any(|(_, sig)| sig.trait_ref.is_none());
        let own = own.iter();
        let own = own.filter(|(_, sig)| !has_inherent || sig.trait_ref.is_none());
        let own: Vec<FnId> = own.map(|(id, _)| *id).collect();
        if !own.is_empty() {
            return Target::Functions {
                why: why_of(meant, own.len()),
                before: own.clone(),
                all: own,
                on: Some(Box::new(of.clone())),
            };
        }
        let provided = self.provided(of, name, false);
        if !provided.is_empty() {
            return Target::Functions {
                why: why_of(meant, provided.len()),
                before: Vec::new(),
                all: provided,
                on: Some(Box::new(of.clone())),
            };
        }
        if name == "clone" && self.derives_clone(of) {
            return Target::DerivedClone(Box::new(of.clone()));
        }
        if meant == Meant::Outside && !self.symbols.has_variant(&of.type_ref(), name) {
            return Target::Outside {
                path: place.path.clone(),
                on: Some(Box::new(of.clone())),
            };
        }
        Target::Unknown
    }

    /// `Trait::name`, `<X as Trait>::name` and `T::name` of a bound.
    fn through_trait(&self, path: &PathUse<'_>, place: &Found, of: &Ty, name: &Word) -> Target {
        let on = self.self_of(path, of, name);
        let of_ref = of.type_ref();
        let sigs = || self.symbols.sigs().filter(|(_, sig)| sig.name == *name);
        let impls = sigs().filter(|(_, sig)| {
            let implemented = sig.trait_ref.as_ref();
            !sig.handles && implemented.is_some_and(|one| of_ref.may_be(&one.name, &one.home))
        });
        let impls: Vec<(FnId, &FnSig)> = impls.collect();
        // The default methods and, for an effect, the operations, with those of its other bounds.
        let defaults = sigs()
            .filter(|(_, sig)| sig.trait_ref.is_none() && of.refs().any(|of| sig.may_be_of(&of)));
        let defaults: Vec<FnId> = defaults.map(|(id, _)| id).collect();
        let on_type = on.as_ref().filter(|on| {
            !self.is_trait(on) && on.param_name().is_none() && !on.is_local() && on.is_known()
        });
        let found: Option<Vec<FnId>> = on_type.and_then(|on| {
            let own = impls.iter().filter(|(_, sig)| {
                on.refs().any(|on| sig.may_be_of(&on)) && fits_args(sig, on) && !sig.is_provided
            });
            let own: Vec<FnId> = own.map(|(id, _)| *id).collect();
            if !own.is_empty() {
                return Some(own);
            }
            (self.implements(on, of) && !defaults.is_empty()).then(|| defaults.clone())
        });
        // The derived `clone` is the one of its type, whatever other types write.
        if name == "clone"
            && found.is_none()
            && let Some(on) = on.as_ref().filter(|on| self.derives_clone(on))
        {
            return Target::DerivedClone(Box::new(on.clone()));
        }
        let (all, why, on) = match (found, on) {
            (Some(found), on) => {
                let meant = on.as_ref().map(|on| self.symbols.declarations(on));
                let why = why_of(meant.unwrap_or(Meant::Outside), found.len());
                (found, why, on)
            }
            (None, on) => {
                let all = impls.iter().map(|(id, _)| *id);
                let all: Vec<FnId> = all.chain(defaults.iter().copied()).collect();
                let why = match &on {
                    // The `impl` of a type of the body is not in the list, and its return type is
                    // that of the trait.
                    Some(on) if self.is_trait(on) || on.param_name().is_some() || on.is_local() => {
                        Why::AnyOf
                    }
                    _ => Why::SelfUnknown,
                };
                (all, why, None)
            }
        };
        if all.is_empty() {
            return match on {
                on if !self.symbols.is_program_type(of) => Target::Outside {
                    path: place.path.clone(),
                    on: on.map(Box::new),
                },
                _ => Target::Unknown,
            };
        }
        Target::Functions {
            all,
            why,
            on: on.map(Box::new),
            before: self.symbols.path_candidates(place, self.owner),
        }
    }

    /// What `Self` is in a call of `of::name` (`None`: not known).
    fn self_of(&self, path: &PathUse<'_>, of: &Ty, name: &Word) -> Option<Ty> {
        if let Some(qualified) = path.qualified {
            let on = self.symbols.resolve_type(qualified.clone(), self.module);
            return Some(on).filter(Ty::is_known);
        }
        let declared = self.facts.of.get(&of.home);
        let (params, returns): (Vec<(usize, usize)>, bool) =
            match declared.and_then(|declared| declared.signatures.get(name)) {
                Some(signature) => (signature.params.clone(), signature.returns),
                None => {
                    let signature = std_trait_self(of.std_name()?, name.key())?;
                    (signature.param.into_iter().collect(), signature.returns)
                }
            };
        let from_args = params.iter().find_map(|(at, references)| {
            let arg = path.args.get(*at).copied().flatten()?;
            match references {
                0 => Some(arg.clone()),
                _ => arg.by_ref.then(|| arg.clone().owned()),
            }
        });
        let expected = || {
            let expected = path.expected.filter(|_| returns)?;
            let is_named = expected.is_known() && !expected.by_ref && !self.is_trait(expected);
            is_named.then(|| expected.clone())
        };
        from_args.or_else(expected).filter(Ty::is_known)
    }

    /// Whether the type is a trait: that of a bound, of a `dyn` or an `impl`, or of a qualifier.
    fn is_trait(&self, ty: &Ty) -> bool {
        if ty.is_local() || ty.is_tuple() || self.symbols.is_program_type(ty) {
            return false;
        }
        let declared = self.facts.of.get(&ty.home);
        if declared.is_some_and(|declared| declared.is_trait) || !ty.also.is_empty() {
            return true;
        }
        let effect = self.symbols.effect_of(&ty.type_ref());
        if effect.is_some_and(|effect| !self.symbols.is_port_struct(effect)) {
            return true;
        }
        let of = ty.type_ref();
        let mut implemented = self
            .symbols
            .sigs()
            .filter_map(|(_, sig)| sig.trait_ref.as_ref());
        implemented.any(|one| of.may_be(&one.name, &one.home))
    }

    fn declared(&self, ty: &Ty) -> Option<&Declared> {
        match &ty.home {
            Home::Own { .. } => self.facts.of.get(&ty.home),
            _ => None,
        }
    }

    fn derives_clone(&self, ty: &Ty) -> bool {
        self.declared(ty)
            .is_some_and(|declared| declared.derives_clone)
    }

    /// Whether the type of a module is known to implement the trait: by an `impl` written for it,
    /// or by a derive of a trait of another crate.
    fn implements(&self, ty: &Ty, of_trait: &Ty) -> bool {
        let Some(declared) = self.declared(ty) else {
            return false;
        };
        let written = declared.traits.iter();
        let mut written = written.map(|one| (&one.name, &one.home));
        written.any(|(name, home)| of_trait.is_trait(name, home))
            || (!matches!(of_trait.home, Home::Own { .. })
                && declared.derived_traits.contains(&of_trait.name))
    }

    /// Whether a method of the trait at `home` can be called here: it is in scope by its name.
    fn sees(&self, name: &Word, home: &Home) -> bool {
        self.scopes.is_some_and(|scopes| {
            let of = scopes.resolve_type(written(vec![name.clone()]), self.owner);
            of.home == *home
        })
    }

    /// The default methods and the members of `impl<T> Trait for T` that a type of a module
    /// certainly has by this name.
    fn provided(&self, ty: &Ty, name: &Word, takes_self: bool) -> Vec<FnId> {
        let program = matches!(ty.home, Home::Own { .. }) && self.symbols.is_program_type(ty);
        if !program || self.facts.has_unexpanded {
            return Vec::new();
        }
        let all = self.symbols.sigs().filter(|(_, sig)| {
            sig.name == *name
                && !sig.handles
                && (!takes_self || sig.receiver != Receiver::None)
                && match &sig.trait_ref {
                    // A default method of a trait of a module.
                    None => sig.is_provided && self.has_default(ty, sig),
                    Some(of) => sig.is_provided && self.has_blanket(ty, &of.name, &of.home),
                }
        });
        all.map(|(id, _)| id).collect()
    }

    fn has_default(&self, ty: &Ty, sig: &FnSig) -> bool {
        let Some(owner) = &sig.owner else {
            return false;
        };
        let home = Home::Own {
            module: sig.module.clone(),
            name: owner.clone(),
        };
        let mut of_trait = Ty::unplaced(owner.written(), Vec::new());
        of_trait.home = home.clone();
        // Also through an `impl<T> Trait for T` that leaves the method to the trait.
        self.implements(ty, &of_trait) && self.sees(owner, &home)
            || self.has_blanket(ty, owner, &home)
    }

    fn has_blanket(&self, ty: &Ty, name: &Word, home: &Home) -> bool {
        let mut blankets = self.facts.blankets.iter().filter(|blanket| {
            let of = &blanket.of_trait;
            of.is_trait(name, home)
        });
        self.sees(name, home)
            && blankets.any(|blanket| blanket.bounds.iter().all(|one| self.implements(ty, one)))
    }

    fn method(&self, on: Option<&Ty>, name: &Word, depth: usize) -> Target {
        let Some(on) = on.filter(|ty| ty.is_known()) else {
            return named(self.symbols, name);
        };
        let bound = on.param_name().and_then(|param| {
            let bound = self.bounds.get(&Word::from_source(param))?;
            Some(self.symbols.resolve_type(bound.clone(), self.module))
        });
        let on = bound.as_ref().unwrap_or(on);
        // An `impl` of the program for a pointer comes before the methods of the pointer, and
        // those before what it points to.
        let is_std =
            !self.symbols.is_implemented_for_pointer(on, name) && !self.symbols.is_program_type(on);
        if is_std && is_method_of_pointer(on.std_key(), name.key()) == Some(true) {
            return Target::Outside {
                path: vec![on.name.clone(), name.clone()],
                on: Some(Box::new(on.clone())),
            };
        }
        let on = self.symbols.method_receiver(on, name);
        if !on.is_known() {
            return named(self.symbols, name);
        }
        if on.is_local() {
            return self.of_body_type(on, name, depth);
        }
        self.of_module_type(on, name, depth)
    }

    fn of_body_type(&self, on: &Ty, name: &Word, depth: usize) -> Target {
        let Some(members) = self.members else {
            return Target::Unknown;
        };
        let found = members.method(on, name, |traits, is_trait| {
            self.provided_to_body(traits, is_trait, name, true)
        });
        match found {
            Method::OfBody => Target::OfBody {
                ret: None,
                foreign: None,
            },
            Method::Provided(all) => Target::Functions {
                why: why_of(Meant::Outside, all.len()),
                before: all.clone(),
                all,
                on: Some(Box::new(on.clone())),
            },
            Method::Of(target) if depth < MAX_DEREFS && target.is_known() => {
                self.method(Some(&target), name, depth + 1)
            }
            Method::Of(_) => named(self.symbols, name),
        }
    }

    /// A receiver of a type of a module, of another crate, or a trait.
    fn of_module_type(&self, on: &Ty, name: &Word, depth: usize) -> Target {
        let meant = self.symbols.declarations(on);
        let is_trait = self.is_trait(on);
        let today = self.symbols.method_candidates(Some(on), name);
        let mut all = today.clone();
        if is_trait {
            // Each `impl` of the traits may be the one that is called.
            let impls = self.symbols.sigs().filter(|(_, sig)| {
                let of = sig.trait_ref.as_ref();
                sig.name == *name
                    && sig.receiver != Receiver::None
                    && !sig.handles
                    && of.is_some_and(|of| on.refs().any(|on| on.may_be(&of.name, &of.home)))
            });
            let impls: Vec<FnId> = impls.map(|(id, _)| id).collect();
            all.extend(impls.into_iter().filter(|id| !today.contains(id)));
        }
        let fitting: Vec<FnId> = all
            .iter()
            .copied()
            .filter(|id| fits_args(self.symbols.sig(*id), on))
            .collect();
        let found = |all: Vec<FnId>, before: Vec<FnId>| {
            let why = match why_of(meant, all.len()) {
                Why::One if is_trait => Why::AnyOf,
                why => why,
            };
            Target::Functions {
                all,
                why,
                on: Some(Box::new(on.clone())),
                before,
            }
        };
        if !fitting.is_empty() {
            let before = today.into_iter().filter(|id| fitting.contains(id));
            let before = before.collect();
            return found(fitting, before);
        }
        // Nothing of the type's own fits: its `Deref` target comes before an `impl` for other
        // type arguments.
        match self.behind(on, name, is_trait, depth) {
            Target::Unknown | Target::Outside { .. } if !all.is_empty() => found(all, today),
            behind => behind,
        }
    }

    /// What a method call leads to if the declarations of the type have no method of the name.
    fn behind(&self, on: &Ty, name: &Word, is_trait: bool, depth: usize) -> Target {
        let provided = self.provided(on, name, true);
        if !provided.is_empty() {
            return Target::Functions {
                why: why_of(self.symbols.declarations(on), provided.len()),
                before: Vec::new(),
                all: provided,
                on: Some(Box::new(on.clone())),
            };
        }
        if name == "clone" && self.derives_clone(on) {
            return Target::DerivedClone(Box::new(on.clone()));
        }
        let derived = self.declared(on);
        let is_derived = derived.is_some_and(|declared| declared.derived.contains(name.key()));
        let outside = || Target::Outside {
            path: vec![on.name.clone(), name.clone()],
            on: Some(Box::new(on.clone())),
        };
        if is_derived {
            return outside();
        }
        let target = if self.symbols.is_program_type(on) {
            self.declared(on).and_then(|_| self.facts.target_of(on))
        } else if is_method_of_pointer(on.std_key(), name.key()) == Some(false) {
            on.args.last().cloned()
        } else {
            None
        };
        if let Some(target) = target.filter(Ty::is_known)
            && depth < MAX_DEREFS
        {
            return match self.method(Some(&target), name, depth + 1) {
                // A way that is new gives no type to the walk over linear values.
                Target::Functions { all, why, on, .. } => Target::Functions {
                    all,
                    why,
                    on,
                    before: Vec::new(),
                },
                other => other,
            };
        }
        if self.symbols.is_program_type(on) || is_trait {
            return Target::Unknown;
        }
        outside()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::generated_items::CodeText;
    use crate::domain::macros::Configured;
    use crate::domain::parser::parse_program;
    use crate::domain::symbols::Source;

    fn program(source: &str) -> (Symbols, TypeFacts) {
        let parsed = parse_program(source).expect("it parses");
        let configured = Configured::of(&parsed, None);
        let symbols = Symbols::of(&configured);
        let facts = TypeFacts::of_program(&configured.expanded, &symbols);
        (symbols, facts)
    }

    /// What `of_method` and `of_path` find in a function of the root module.
    fn ask<T>(source: &str, ask: impl FnOnce(&Site<'_, '_>) -> T) -> T {
        let (symbols, facts) = program(source);
        let scopes = Scopes::new(&symbols, "", CodeText::Body(Default::default()));
        let (bounds, open) = (HashMap::new(), Open::new());
        let site = Site {
            symbols: &symbols,
            facts: &facts,
            module: "",
            scopes: Some(&scopes),
            members: None,
            owner: None,
            bounds: &bounds,
            open: &open,
        };
        ask(&site)
    }

    fn of_type(site: &Site<'_, '_>, name: &str) -> Ty {
        let written = Ty::written(vec![Word::from_source(name)]);
        site.symbols.resolve_type(written, "")
    }

    fn returns(site: &Site<'_, '_>, target: &Target, known: Known) -> Option<String> {
        let ty = return_type(site.symbols, target, known, &[]);
        ty.map(|ty| ty.name.written().to_string())
    }

    const PROGRAM: &str = "
        #[effect]
        trait Store {
            fn get(&self) -> u32;
        }
        unsafe extern \"C\" {
            fn abs(x: i32) -> i32;
        }
        struct W;
        struct Own;
        impl Own {
            fn make(&self) -> u32 { 1 }
        }
        trait Tr {
            fn make(&self) -> u32 { 1 }
        }
        impl Tr for W {}
        fn main() {}
    ";

    #[test]
    fn the_list_has_the_code_then_the_operations_then_the_foreign_functions() {
        let (symbols, _) = program(PROGRAM);
        let sources: Vec<Source> = symbols.sigs().map(|(_, sig)| sig.source).collect();
        let rank = |source: &Source| match source {
            Source::Code => 0,
            Source::Operation => 1,
            Source::Foreign => 2,
        };
        assert!(sources.windows(2).all(|two| rank(&two[0]) <= rank(&two[1])));
        let count = |of| sources.iter().filter(|source| **source == of).count();
        assert_eq!((count(Source::Operation), count(Source::Foreign)), (1, 1));
    }

    #[test]
    fn a_default_method_of_a_type_gives_no_type_as_before() {
        ask(PROGRAM, |site| {
            let name = Word::from_source("make");
            let own = of_method(site, Some(&of_type(site, "Own")), &name);
            assert_eq!(returns(site, &own, Known::AsBefore).as_deref(), Some("u32"));
            let default = of_method(site, Some(&of_type(site, "W")), &name);
            assert_eq!(returns(site, &default, Known::AsBefore), None);
            assert_eq!(returns(site, &default, Known::All).as_deref(), Some("u32"));
        });
    }

    #[test]
    fn a_path_through_a_trait_with_an_unknown_self_gives_no_type() {
        ask(PROGRAM, |site| {
            let names = [Word::from_source("Tr"), Word::from_source("make")];
            let path = PathUse {
                names: &names,
                qualified: None,
                args: &[],
                expected: None,
            };
            let target = of_path(site, &path);
            assert!(matches!(
                &*target,
                Target::Functions {
                    why: Why::SelfUnknown,
                    ..
                }
            ));
            assert_eq!(returns(site, &target, Known::All), None);
        });
    }

    #[test]
    fn an_impl_for_other_type_arguments_is_not_called() {
        let source = "
            struct Wide<T>(T);
            impl Wide<u8> {
                fn width(&self) -> u8 { 1 }
            }
            impl Wide<u16> {
                fn width(&self) -> u16 { 2 }
            }
            fn main() {}
        ";
        ask(source, |site| {
            let mut wide = of_type(site, "Wide");
            wide.args = vec![Ty::std("u16", Vec::new())];
            let target = of_method(site, Some(&wide), &Word::from_source("width"));
            assert_eq!(returns(site, &target, Known::All).as_deref(), Some("u16"));
        });
    }

    #[test]
    fn an_impl_for_a_pointer_comes_before_what_it_points_to() {
        let source = "
            struct W;
            impl W {
                fn tick(&self) -> u8 { 1 }
            }
            trait Tick {
                fn tick(&self) -> u16;
            }
            impl Tick for Box<W> {
                fn tick(&self) -> u16 { 2 }
            }
            fn main() {}
        ";
        ask(source, |site| {
            let name = Word::from_source("tick");
            let boxed = Ty::std("Box", vec![of_type(site, "W")]);
            let target = of_method(site, Some(&boxed), &name);
            assert_eq!(returns(site, &target, Known::All).as_deref(), Some("u16"));
            let counted = Ty::std("Rc", vec![of_type(site, "W")]);
            let target = of_method(site, Some(&counted), &name);
            assert_eq!(returns(site, &target, Known::All).as_deref(), Some("u8"));
        });
    }

    #[test]
    fn a_method_of_the_standard_library_on_a_pointer_is_not_that_of_the_program() {
        let source = "
            struct W;
            impl W {
                fn clone(&self) -> u32 { 1 }
                fn tick(&self) -> u32 { 1 }
            }
            fn main() {}
        ";
        ask(source, |site| {
            let rc = Ty::std("Rc", vec![of_type(site, "W")]);
            let clone = of_method(site, Some(&rc), &Word::from_source("clone"));
            assert!(matches!(&*clone, Target::Outside { .. }));
            let tick = of_method(site, Some(&rc), &Word::from_source("tick"));
            assert!(matches!(&*tick, Target::Functions { .. }));
        });
    }
}
