//! The functions that a name or a method may lead to.

use std::borrow::Cow;
use std::collections::HashMap;

use crate::domain::ast::Effect;
use crate::domain::std_effects::{outside_effect, std_effect, std_method_effect};
use crate::domain::types::ReturnTypes;
use crate::domain::word::Word;

use super::ty::same_shape;
use super::{
    Callee, Declaration, FnId, FnSig, Form, Found, Home, OpSig, Receiver, Source, Symbols, Ty,
    TypeRef,
};

impl FnSig {
    /// Whether the function may be one of the type or trait that `of` names.
    pub fn may_be_of(&self, of: &TypeRef) -> bool {
        self.owner.as_ref().is_some_and(|owner| {
            let home = self.owner_ty.as_ref().map_or(&Home::Unknown, |ty| &ty.home);
            of.may_be(owner, home)
        })
    }
}

impl Symbols {
    /// The function at `id`.
    pub fn sig(&self, id: FnId) -> &FnSig {
        &self.fns[id.0]
    }

    /// The list of the functions that a call may lead to.
    pub fn sigs(&self) -> impl Iterator<Item = (FnId, &FnSig)> {
        self.fns.iter().enumerate().map(|(at, sig)| (FnId(at), sig))
    }

    /// Whether it is a method that takes `&mut self`.
    pub fn takes_mut_self(&self, id: FnId) -> bool {
        self.takes_mut_self.contains(&id)
    }

    /// Whether a macro call generates the function.
    pub fn is_from_macro(&self, id: FnId) -> bool {
        self.from_macros.contains(&id)
    }

    /// The slice or the array that the `impl` with the function is for (`None`: it is for another
    /// type, or there is none).
    pub fn built_in_owner(&self, id: FnId) -> Option<&Ty> {
        self.built_in_owners.get(&id)
    }

    /// The return type of a function that a trait provides ([`FnSig::is_provided`]), for every type
    /// that has it: [`Ty::param`] of `Self` is in the place of the type, without the reference that
    /// an `impl<T> Trait for &T` is for. What only the `impl` of the trait tells is not known: an
    /// associated type of `Self` or a type parameter of the trait, as well as one of the function.
    /// `None`: no trait provides the function, or it has no return type.
    pub fn provided_return(&self, id: FnId) -> Option<&Ty> {
        self.provided_returns.get(&id)
    }

    /// The function that a path names, from the candidates the path may resolve to. `owner` is
    /// the type that `Self` refers to there.
    pub fn function(&self, found: &[Found], owner: Option<&Ty>) -> Callee<'_> {
        for place in found {
            if let Some(effect) = std_effect(&place.path) {
                return Callee::Std(effect);
            }
            match self.function_at(place, owner) {
                Callee::Unknown => {}
                callee => return callee,
            }
        }
        Callee::Unknown
    }

    fn function_at(&self, place: &Found, owner: Option<&Ty>) -> Callee<'_> {
        choose(self.sigs_of(&self.path_candidates(place, owner)))
    }

    fn sigs_of(&self, all: &[FnId]) -> Vec<&FnSig> {
        all.iter().map(|id| self.sig(*id)).collect()
    }

    /// The functions that one resolution of a path names by its last segment and what is before
    /// it.
    pub fn path_candidates(&self, place: &Found, owner: Option<&Ty>) -> Vec<FnId> {
        let Some((name, qualifiers)) = place.path.split_last() else {
            return Vec::new();
        };
        let of = self.qualifier_of(qualifiers, &place.module, owner);
        self.sigs()
            .filter(|(_, sig)| sig.name == *name)
            .filter(|(_, sig)| match &of {
                Some(of) => sig.may_be_of(of),
                None => sig.owner.is_none() && sig.module == place.module,
            })
            .map(|(id, _)| id)
            .collect()
    }

    /// Whether `name(..)` in `module` calls an item of the program with that name: a function, a
    /// `struct Name(..);`, a variant of an enum, a `const` or a `static` that holds one, or what a
    /// `use` names. A name that only a `use krate::*;` may import from another crate is unknown,
    /// and not counted.
    pub fn is_called(&self, name: &Word, module: &str) -> bool {
        let found = self.expand(std::slice::from_ref(name), module);
        found.iter().any(|found| match found.path.as_slice() {
            _ if found.by_use() => true,
            [name] => {
                let is_function = |sig: &FnSig| {
                    sig.owner.is_none() && sig.module == found.module && sig.name == *name
                };
                let key = (found.module.clone(), name.clone());
                let is_tuple = matches!(
                    self.declared.get(&key),
                    Some(Declaration::Struct(fields)) if fields.form == Form::Tuple
                );
                is_tuple
                    || self.fns.iter().any(is_function)
                    || self.is_constant(std::slice::from_ref(found))
                    || self.foreign.contains(&key)
            }
            _ => self
                .variant_among(std::slice::from_ref(found), None)
                .is_some(),
        })
    }

    /// The type whose method `name` a value of type `ty` calls: what a `Box`, an `Rc` or an `Arc`
    /// points to, unless an `impl` for the pointer itself has the method.
    pub fn method_receiver<'t>(&self, ty: &'t Ty, name: &Word) -> &'t Ty {
        match ty.args.first() {
            Some(inner)
                if matches!(ty.std_key(), "Box" | "Rc" | "Arc")
                    && !self.is_implemented_for_pointer(ty, name) =>
            {
                self.method_receiver(inner, name)
            }
            _ => ty,
        }
    }

    /// Whether an `impl` for this `Box`, `Rc` or `Arc` itself has the method `name`.
    pub fn is_implemented_for_pointer(&self, ty: &Ty, name: &Word) -> bool {
        matches!(ty.std_key(), "Box" | "Rc" | "Arc")
            && self.fns.iter().any(|sig| {
                let of = sig.owner_ty.as_ref();
                sig.name == *name
                    && sig.receiver != Receiver::None
                    && sig.may_be_of(&ty.type_ref())
                    && of.is_some_and(|of| fits_args(&of.args, &ty.args))
            })
    }

    /// The method `name` of a value of type `ty` (`None`: the type is not known here).
    pub fn method(&self, ty: Option<&Ty>, name: &Word) -> Callee<'_> {
        let ty = ty.map(|ty| self.method_receiver(ty, name));
        let ty = ty.filter(|ty| ty.is_known());
        let callee = choose(self.sigs_of(&self.method_candidates(ty, name)));
        let outside = || {
            let ty = ty.filter(|ty| !self.is_program_type(ty))?;
            outside_effect(ty, name.key())
        };
        match (callee, std_method_effect(ty, name.key()).or_else(outside)) {
            (Callee::Unknown, Some(effect)) => Callee::Std(effect),
            (callee, _) => callee,
        }
    }

    /// The methods `name` that the declarations of `ty` have, and those of the supertraits of an
    /// effect (`None`: each method of the name that is not of a handler).
    pub fn method_candidates(&self, ty: Option<&Ty>, name: &Word) -> Vec<FnId> {
        // A method of a trait may be one of its supertraits.
        let through: Vec<&Effect> = ty
            .into_iter()
            .flat_map(Ty::refs)
            .filter_map(|of| self.effect_of(&of))
            .filter_map(|effect| self.supers.get(effect))
            .flatten()
            .collect();
        let owned_by = |sig: &FnSig, ty: &Ty| {
            ty.refs().any(|of| sig.may_be_of(&of))
                || (sig.handler
                    && sig.owner_ty.as_ref().is_some_and(|owner| {
                        let effect = self.effect_of(&owner.type_ref());
                        effect.is_some_and(|effect| through.contains(&effect))
                    }))
        };
        self.sigs()
            .filter(|(_, sig)| sig.receiver != Receiver::None && sig.name == *name)
            .filter(|(_, sig)| match ty {
                Some(ty) => owned_by(sig, ty),
                // Names like `len` and `get` are operations of many effects.
                None => !sig.handler,
            })
            .map(|(id, _)| id)
            .collect()
    }

    /// An operation of an effect, or of a supertrait of it.
    pub fn op(&self, effect: &Effect, name: &Word) -> Option<&OpSig> {
        std::iter::once(effect)
            .chain(self.supers.get(effect).into_iter().flatten())
            .find_map(|effect| self.ops.get(&(effect.clone(), name.clone())))
    }

    /// A method of an `#[effect] struct`, called on the capability for it.
    pub fn struct_op(&self, effect: &Effect, name: &Word) -> Option<OpSig> {
        let sig = self.fns.iter().find(|sig| {
            let owner = sig.owner_ty.as_ref();
            let owner = owner.and_then(|owner| self.port_struct(&owner.type_ref()));
            sig.name == *name && sig.receiver != Receiver::None && owner == Some(effect)
        })?;
        Some(OpSig {
            module: sig.module.clone(),
            takes_mut: sig.effects.get(effect).is_some_and(|spec| spec.is_mut),
            ret: sig.ret.clone(),
            transition: None,
            given: sig.given.clone(),
            // A method of a struct is checked where it is declared.
            given_is_whole: true,
        })
    }

    /// The operation `name` of an effect or of a supertrait of it, in the list.
    pub fn op_id(&self, effect: &Effect, name: &Word) -> Option<FnId> {
        let mut all = std::iter::once(effect).chain(self.supers.get(effect).into_iter().flatten());
        all.find_map(|effect| {
            let is_it = |sig: &FnSig| {
                let of = sig.owner_ty.as_ref().map(Ty::type_ref);
                sig.source == Source::Operation
                    && sig.name == *name
                    && of.and_then(|of| self.effect_of(&of)) == Some(effect)
            };
            self.sigs().find(|(_, sig)| is_it(sig)).map(|(id, _)| id)
        })
    }

    /// The method `name` that the modules provide for a type declared in a body (`None`: they
    /// provide none): a default method of one of the traits of the modules that it implements, or a
    /// member of an `impl<T> Trait for T`. If `is_trait`, the type is a trait with these
    /// supertraits, and its value may be of any type that implements them. The methods of the
    /// handlers of an effect are not included.
    pub fn method_of_traits(
        &self,
        traits: &[Ty],
        is_trait: bool,
        name: &Word,
    ) -> Option<Callee<'_>> {
        let methods = self.fns.iter().filter(|sig| sig.name == *name);
        let methods = methods.filter(|sig| sig.receiver != Receiver::None && !sig.handler);
        let methods: Vec<&FnSig> = methods.collect();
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
        let of_supertraits = methods.iter().copied().filter(|sig| {
            let is_of = |of: &Ty| is_default_of(sig, of) || is_in_impl_of(sig, of);
            is_trait && traits.iter().any(is_of)
        });
        let of_supertraits: Vec<&FnSig> = of_supertraits.collect();
        if !of_supertraits.is_empty() {
            return Some(choose(of_supertraits));
        }
        let provided = methods.iter().copied().filter(|sig| {
            let is_for_any = sig.trait_ref.is_some();
            sig.is_provided && (is_for_any || traits.iter().any(|of| is_default_of(sig, of)))
        });
        let provided: Vec<&FnSig> = provided.collect();
        (!provided.is_empty()).then(|| choose(provided))
    }
}

impl ReturnTypes for Symbols {
    fn of_path(&self, found: &[Found], owner: Option<&Ty>, _: &HashMap<Word, Ty>) -> Option<Ty> {
        match self.function(found, owner) {
            Callee::Known(sig) => sig.full_ret.clone(),
            _ => None,
        }
    }

    fn of_method(&self, on: &Ty, name: &Word) -> Option<Ty> {
        let Callee::Known(sig) = self.method(Some(on), name) else {
            return None;
        };
        let params = sig
            .owner_ty
            .as_ref()
            .map(|of| self.params_of_type(&of.type_ref()));
        let ty = sig.full_ret.clone()?;
        Some(ty.with_args(params.unwrap_or_default(), &on.args, false))
    }
}

fn choose(candidates: Vec<&FnSig>) -> Callee<'_> {
    match candidates.split_first() {
        None => Callee::Unknown,
        Some((first, rest)) => {
            let same = |sig: &&FnSig| {
                sig.effects == first.effects
                    && same_shape(&sig.ret, &first.ret)
                    && sig.receiver == first.receiver
            };
            if rest.iter().all(same) {
                Callee::Known(Box::new(common_of(first, rest)))
            } else if candidates.iter().all(|sig| sig.effects.is_empty()) {
                // Every candidate has no effect.
                Callee::Unknown
            } else {
                Callee::Ambiguous
            }
        }
    }
}

/// Whether the type arguments that an `impl` writes, where a type parameter of it is marked, may
/// be these.
fn fits_args(patterns: &[Ty], args: &[Ty]) -> bool {
    patterns.len() == args.len()
        && patterns.iter().zip(args).all(|(pattern, arg)| {
            pattern.param_name().is_some()
                || (pattern.name == arg.name && fits_args(&pattern.args, &arg.args))
        })
}

/// The signature that stands for candidates that are called alike: where their return types are
/// declared in different places, the place is not known.
fn common_of<'a>(first: &'a FnSig, rest: &[&FnSig]) -> Cow<'a, FnSig> {
    let mut sig = Cow::Borrowed(first);
    for other in rest {
        let ret = common_ty(&sig.ret, &other.ret);
        let full_ret = common_ty(&sig.full_ret, &other.full_ret);
        if ret != sig.ret || full_ret != sig.full_ret {
            let sig = sig.to_mut();
            sig.ret = ret;
            sig.full_ret = full_ret;
        }
    }
    sig
}

fn common_ty(one: &Option<Ty>, other: &Option<Ty>) -> Option<Ty> {
    match (one, other) {
        (Some(one), Some(other)) if one.same_shape(other) => Some(one.common(other)),
        _ => one.clone(),
    }
}
