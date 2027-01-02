//! Effects, their supertraits and operations, the names that stand for them, and ports.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use syn::spanned::Spanned;

use crate::domain::ast::{Effect, EffectSet, FnDecl, Item, Program};
use crate::domain::effect_names::declared_as;
use crate::domain::word::Word;

use super::code::{bounds_of, head_of, idents_of, params_of};
use super::paths::submodule;
use super::ty::names_of;
use super::{Home, Open, Placed, PortStruct, Receiver, Shadowing, Symbols, Ty, TypeKey, TypeRef};

impl Symbols {
    /// The same as [`Self::parameter_effects`], with whether the port is received mutably (`&mut dyn Store`,
    /// or `&mut S` where `S: Store`).
    pub fn parameter_ports(&self, placed: &Placed<'_>) -> EffectSet {
        let (func, module) = (&*placed.func, &*placed.module);
        let mut ports = EffectSet::empty();
        for effect in self.parameter_effects(placed) {
            ports.insert_mut(effect, false);
        }
        if ports.is_empty() {
            return ports;
        }
        let text = head_of(func);
        let Ok(head) = syn::parse_str::<syn::ItemFn>(&text) else {
            return ports;
        };
        let bounds = bounds_of(&head.sig.generics);
        for input in &head.sig.inputs {
            let syn::FnArg::Typed(param) = input else {
                continue;
            };
            let mut names = Vec::new();
            if let Ok(tokens) = text[param.ty.span().byte_range()].parse() {
                idents_of(tokens, &mut names);
            }
            if !may_change(&param.ty, &names) {
                continue;
            }
            for effect in self.ports_named(&names, &bounds, module) {
                if self.can_change(&effect) {
                    ports.insert_mut(effect, true);
                }
            }
        }
        ports
    }

    /// The type parameters among the effects of a function.
    pub fn open_effects(&self, func: &FnDecl, module: &str) -> Open {
        if func.generics.is_empty() || func.effects.is_empty() {
            return Open::new();
        }
        let Ok(head) = syn::parse_str::<syn::ItemFn>(&head_of(func)) else {
            return Open::new();
        };
        let bounds = bounds_of(&head.sig.generics);
        let params = func.type_params().into_iter();
        params
            .map(|name| (Effect::Custom(name.clone()), name))
            .filter(|(effect, _)| func.effects.contains(effect))
            .map(|(effect, name)| {
                let bound = bounds.get(&name).into_iter();
                let bound = bound.flat_map(|ty| std::iter::once(&ty.name).chain(ty.also_names()));
                let bound =
                    bound.filter_map(|name| self.effect_named(std::slice::from_ref(name), module));
                (effect, bound.cloned().collect())
            })
            .collect()
    }

    pub(super) fn collect_supers(&mut self, program: &Program, module: &str) {
        for item in &program.items {
            match item {
                Item::EffectTrait(decl) => {
                    let Ok(read) = syn::parse_str::<syn::ItemTrait>(&decl.raw_trait) else {
                        continue;
                    };
                    let supers = read.supertraits.iter().filter_map(|bound| match bound {
                        syn::TypeParamBound::Trait(bound) => {
                            self.effect_named(&names_of(&bound.path), module).cloned()
                        }
                        _ => None,
                    });
                    let supers = supers.collect();
                    self.supers.insert(decl.effect.clone(), supers);
                }
                Item::ModInline { name, program, .. } => {
                    self.collect_supers(program, &submodule(module, name.key()));
                }
                _ => {}
            }
        }
    }

    /// Collects the ports of every `#[effect] struct`.
    pub(super) fn collect_port_fields(&mut self, program: &Program, module: &str) {
        for item in &program.items {
            match item {
                Item::EffectStruct(decl) => {
                    let Ok(read) = syn::parse_str::<syn::ItemStruct>(&decl.raw_struct) else {
                        continue;
                    };
                    let bounds = bounds_of(&read.generics);
                    let mut holds = EffectSet::empty();
                    for field in &read.fields {
                        let mut names = Vec::new();
                        let text = &decl.raw_struct[field.ty.span().byte_range()];
                        if let Ok(tokens) = text.parse() {
                            idents_of(tokens, &mut names);
                        }
                        for effect in self.ports_named(&names, &bounds, module) {
                            let is_mut = may_change(&field.ty, &names) && self.can_change(&effect);
                            holds.insert_mut(effect, is_mut);
                        }
                    }
                    let known = PortStruct {
                        holds,
                        lifetimes: read.generics.lifetimes().count(),
                        is_generic: read.generics.type_params().next().is_some()
                            || read.generics.const_params().next().is_some(),
                    };
                    self.port_structs
                        .insert(Effect::Custom(decl.name.clone()), known);
                }
                Item::ModInline { name, program, .. } => {
                    self.collect_port_fields(program, &submodule(module, name.key()));
                }
                _ => {}
            }
        }
    }

    /// The effects that the names in a type refer to, including those of the bounds of its type
    /// parameters.
    fn ports_named(
        &self,
        names: &[Word],
        bounds: &HashMap<Word, Ty>,
        module: &str,
    ) -> BTreeSet<Effect> {
        let bound = names.iter().filter_map(|name| bounds.get(name));
        let bound = bound.flat_map(|ty| std::iter::once(&ty.name).chain(ty.also_names()));
        names
            .iter()
            .chain(bound)
            .filter_map(|name| {
                self.effect_named(std::slice::from_ref(name), module)
                    .cloned()
            })
            .collect()
    }

    /// The effect that a type or a trait is: one with the name of an effect that is declared
    /// elsewhere is not. Where the place is not known, it is the effect only if no other module
    /// declares that name.
    pub fn effect_of(&self, of: &TypeRef) -> Option<&Effect> {
        let effect = self.effects.get(&of.name)?;
        let Some(key) = self.effect_homes.get(effect) else {
            return Some(effect);
        };
        let is_it = match &of.home {
            Home::Own { module, name } => *module == key.module && *name == key.name,
            Home::Body { .. } | Home::Outside => false,
            Home::Unknown | Home::Written(_) | Home::Bound(_) => self
                .declarations_of_name
                .get(&of.name)
                .is_none_or(|count| *count == 1),
        };
        is_it.then_some(effect)
    }

    /// The effect that `name` is in `module`: what the module declares by the name decides, and
    /// where it declares nothing by it, the name does.
    pub fn effect_at(&self, module: &str, name: &Word) -> Option<&Effect> {
        let effect = self.effects.get(name)?;
        if !self.declares_at(module, name) {
            return Some(effect);
        }
        let key = self.effect_homes.get(effect)?;
        (key.module == module && key.name == *name).then_some(effect)
    }

    /// Whether the module declares a type or a trait of this name.
    pub fn declares_at(&self, module: &str, name: &Word) -> bool {
        self.declared
            .contains_key(&(module.to_string(), name.clone()))
    }

    /// The type or trait that is the effect, under the name that declares it.
    pub fn type_of_effect(&self, effect: &Effect, name: &Word) -> Ty {
        let home = self.effect_homes.get(effect);
        let home = home.map_or(Home::Unknown, TypeKey::home);
        Ty::placed(name.written(), Vec::new(), home)
    }

    /// The effect of the `#[effect] struct` that the type is.
    pub(super) fn port_struct(&self, of: &TypeRef) -> Option<&Effect> {
        let effect = self.effect_of(of)?;
        self.is_port_struct(effect).then_some(effect)
    }

    pub fn is_port_struct(&self, effect: &Effect) -> bool {
        self.port_structs.contains_key(effect)
    }

    pub fn port_structs(&self) -> &BTreeMap<Effect, PortStruct> {
        &self.port_structs
    }

    /// The effects of the ports of an `#[effect] struct`, including those of nested ones.
    pub fn held_in(&self, effect: &Effect) -> EffectSet {
        let mut all = EffectSet::empty();
        let mut seen = BTreeSet::new();
        let mut open = vec![effect.clone()];
        while let Some(one) = open.pop() {
            if !seen.insert(one.clone()) {
                continue;
            }
            for spec in self
                .port_structs
                .get(&one)
                .iter()
                .flat_map(|it| it.holds.specs())
            {
                if self.is_port_struct(&spec.effect) {
                    open.push(spec.effect.clone());
                } else {
                    all.insert_mut(spec.effect.clone(), spec.is_mut);
                }
            }
        }
        all
    }

    /// Whether an `#[effect] struct` holds a port for `effect`, and if so, whether mutably. The
    /// holder of the struct may use the port through it, but has no capability for the effect.
    pub fn port_within(&self, held: &Effect, effect: &Effect) -> Option<bool> {
        let within = self.held_in(held);
        let ports = within
            .specs()
            .filter(|spec| self.covers(&spec.effect, effect));
        let ports: Vec<bool> = ports.map(|spec| spec.is_mut).collect();
        // A nested `#[effect] struct` is not itself a port.
        let nested =
            self.is_port_struct(effect) && held != effect && self.contains_nested(held, effect);
        (!ports.is_empty() || nested).then(|| nested || ports.contains(&true))
    }

    fn contains_nested(&self, held: &Effect, effect: &Effect) -> bool {
        let mut seen = BTreeSet::new();
        let mut open = vec![held];
        while let Some(one) = open.pop() {
            if one == effect && one != held {
                return true;
            }
            if seen.insert(one)
                && let Some(known) = self.port_structs.get(one)
            {
                open.extend(known.holds.iter().filter(|one| self.is_port_struct(one)));
            }
        }
        false
    }

    /// The type of the parameter that holds a capability, without its `&`.
    pub fn capability_type(&self, effect: &Effect) -> String {
        let declared = self
            .effects
            .iter()
            .find(|(_, declared)| *declared == effect);
        match (declared, self.port_structs.get(effect)) {
            // What is not an effect of the program is a type parameter.
            (None, _) => effect.to_string(),
            (Some((name, _)), None) => format!("dyn {}", name.written()),
            (Some((name, _)), Some(known)) if known.lifetimes == 0 => name.written().to_string(),
            (Some((name, _)), Some(known)) => {
                format!(
                    "{}<{}>",
                    name.written(),
                    vec!["'_"; known.lifetimes].join(", ")
                )
            }
        }
    }

    /// Adds the transitive supertraits.
    pub(super) fn close_supers(&mut self) {
        loop {
            let mut more = Vec::new();
            for (effect, supers) in &self.supers {
                for beyond in supers
                    .iter()
                    .filter_map(|one| self.supers.get(one))
                    .flatten()
                {
                    if !supers.contains(beyond) {
                        more.push((effect.clone(), beyond.clone()));
                    }
                }
            }
            if more.is_empty() {
                return;
            }
            for (effect, beyond) in more {
                self.supers.entry(effect).or_default().insert(beyond);
            }
        }
    }

    /// Whether holding `held` gives `effect`: it is the same effect, or a supertrait of `held`.
    pub fn covers(&self, held: &Effect, effect: &Effect) -> bool {
        held == effect
            || self
                .supers
                .get(held)
                .is_some_and(|supers| supers.contains(effect))
    }

    /// Whether an effect, or a supertrait of it, has an operation that takes `&mut self`.
    fn can_change(&self, effect: &Effect) -> bool {
        self.ops
            .iter()
            .any(|((of, _), op)| op.takes_mut && self.covers(effect, of))
    }

    /// The effects a value of this type carries, when all that is known of it is its traits.
    pub fn ports(&self, ty: &Ty) -> Vec<Effect> {
        let ty = ty.pointee();
        if ty.is_constructed {
            return Vec::new();
        }
        ty.refs()
            .filter_map(|of| self.effect_of(&of).cloned())
            .chain(ty.args.iter().flat_map(|arg| self.ports(arg)))
            .collect()
    }

    /// The effects a function receives through its parameters when it has no `with` and takes
    /// ports as ordinary arguments.
    pub fn parameter_effects(&self, placed: &Placed<'_>) -> BTreeSet<Effect> {
        let (func, module) = (&*placed.func, &*placed.module);
        if func.declares {
            if let Some(owner) = placed.owner_type()
                && let Some(effect) = self.effect_of(&owner.type_ref())
                && params_of(func).receiver != Receiver::None
            {
                return BTreeSet::from([effect.clone()]);
            }
            return BTreeSet::new();
        }
        // A `where` clause follows the return type.
        let bounds = func
            .return_type
            .as_deref()
            .and_then(|text| text.split_once("where"))
            .map_or("", |(_, bounds)| bounds);
        let mut names = Vec::new();
        for text in [&*func.generics, &*func.params, bounds] {
            if let Ok(tokens) = text.parse() {
                idents_of(tokens, &mut names);
            }
        }
        if params_of(func).receiver != Receiver::None {
            let owner = placed.owner_type();
            let owner = owner.filter(|owner| self.port_struct(&owner.type_ref()).is_some());
            names.extend(owner.map(|owner| owner.name));
        }
        names
            .into_iter()
            .filter_map(|name| self.effect_named(&[name], module).cloned())
            .collect()
    }

    /// The effect a path to a trait names.
    pub(super) fn effect_named(&self, path: &[Word], module: &str) -> Option<&Effect> {
        self.expand(path, module)
            .iter()
            .find_map(|found| self.effect_at(&found.module, found.path.last()?))
    }

    /// The effect a handler's method has when it is called on the handler itself.
    pub(super) fn handler_effects(&self, effect: &Effect, method: &Word) -> EffectSet {
        let mut effects = EffectSet::empty();
        let op = self.ops.get(&(effect.clone(), method.clone()));
        effects.insert_mut(effect.clone(), op.is_some_and(|op| op.takes_mut));
        if let Some(op) = op {
            effects.extend_from(&op.given);
        }
        effects
    }

    pub fn is_capability(&self, effect: &Effect, open: &Open) -> bool {
        open.contains_key(effect) || self.effects.values().any(|known| known == effect)
    }

    /// The effect for which `using <name> = ..` supplies a handler: an effect of the program,
    /// resolved from the name as in a `with`, and never an rsfx effect.
    pub fn used_as(&self, name: &Word) -> Effect {
        let name = name.written();
        let here = declared_as(name, self.effects.keys().map(Word::written));
        // A `with` is resolved against the whole program. Where a `#[cfg(..)]` removes the
        // declaration in this configuration, the name still refers to the same effect.
        let anywhere = || declared_as(name, self.shadowed_effects.values().map(Word::written));
        let declared = here.or_else(anywhere).unwrap_or(name);
        Effect::Custom(Word::from_source(declared))
    }

    /// What shadows the name of this rsfx effect in a function with these type parameters in its
    /// `with`, so that the plain name does not refer to it.
    pub fn shadowing<'a>(&'a self, effect: &Effect, open: &'a Open) -> Option<Shadowing<'a>> {
        if matches!(effect, Effect::Custom(_)) {
            return None;
        }
        let mut params = open.keys();
        let param = params.find(|param| Effect::of_rsfx(param.key()).as_ref() == Some(effect));
        match param {
            Some(param) => Some(Shadowing::TypeParam(param.name())),
            None => self
                .shadowed_effects
                .get(effect)
                .map(|name| Shadowing::Declared(name.written())),
        }
    }

    /// The display name of an effect: `std::Clock` for an rsfx effect whose name is shadowed.
    pub fn shown(&self, effect: &Effect, open: &Open) -> String {
        match self.shadowing(effect, open) {
            Some(_) => format!("std::{effect}"),
            None => effect.to_string(),
        }
    }

    /// The effects of a set that are passed as capabilities, with whether they are `mut`.
    pub fn capabilities(&self, effects: &EffectSet, open: &Open) -> Vec<(Effect, bool)> {
        effects
            .specs()
            .filter(|spec| self.is_capability(&spec.effect, open))
            .map(|spec| (spec.effect.clone(), spec.is_mut))
            .collect()
    }
}

/// Whether a port of this type may be mutated: it is owned, or behind `&mut`.
fn may_change(ty: &syn::Type, names: &[Word]) -> bool {
    let shared = matches!(ty, syn::Type::Reference(ty) if ty.mutability.is_none());
    !shared || names.iter().any(|name| name == "mut")
}
