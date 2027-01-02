//! In [`flow`](super): what a call of a function needs, from its signature alone; no state of the
//! walk.

use super::{Needs, NeedsInCode, OtherName};
use crate::domain::ast::Effect;
use crate::domain::expanded_body::Location;
use crate::domain::members::Method;
use crate::domain::names::{Context, Name};
use crate::domain::std_effects::{static_effect, std_method_effect};
use crate::domain::symbols::{Callee, Found, Symbols, Ty};
use crate::domain::word::{Word, joined};

impl Needs {
    fn is_empty(&self) -> bool {
        self.effects.is_empty() && self.capability.is_none()
    }

    fn add(&mut self, other: Self) {
        self.effects.extend(other.effects);
        self.capability = self.capability.take().or(other.capability);
    }

    /// What a call of `callee` needs. `shown` is its name in a message.
    fn of_callee(callee: &Callee<'_>, is_method: bool, shown: &str, symbols: &Symbols) -> Self {
        let mut needs = Self::default();
        let needs_capability = match callee {
            Callee::Std(effect) => {
                needs.effects.insert(effect.clone());
                false
            }
            // The value is a port, which its owner may use.
            Callee::Known(sig) if sig.handler && is_method => false,
            Callee::Known(sig) => {
                let is_own = |effect: &Effect| symbols.effects.values().any(|own| own == effect);
                let effects = sig.effects.iter().filter(|effect| !is_own(effect));
                needs.effects.extend(effects.cloned());
                !symbols.capabilities(&sig.effects, &sig.open).is_empty()
            }
            Callee::Ambiguous => !is_method,
            Callee::Unknown => false,
        };
        needs.capability = needs_capability.then(|| shown.to_string());
        needs
    }

    fn of_name(name: Name<'_>, context: &Context<'_, '_>, symbols: &Symbols) -> Self {
        match name {
            Name::Path { path, resolved, .. } => {
                let value = context.scopes.value_of(path, resolved);
                let shown = joined(path);
                let mut needs = Self::of_callee(&value.callee(None), false, &shown, symbols);
                if value.is_state() {
                    needs.effects.insert(static_effect());
                }
                let is_effect = |found: &Found| {
                    let mut names = found.path.iter();
                    names.any(|name| symbols.effect_at(&found.module, name).is_some())
                };
                if value.found.iter().any(is_effect) {
                    needs.capability = Some(shown);
                }
                needs
            }
            Name::Method { name, ty, .. } => Self::of_method(name, ty.as_ref(), context, symbols),
            Name::Macro { path, .. } => Self {
                effects: (context.scopes)
                    .is_console(path)
                    .then_some(Effect::Console)
                    .into_iter()
                    .collect(),
                capability: None,
            },
        }
    }

    fn of_method(
        name: &Word,
        ty: Option<&Ty>,
        context: &Context<'_, '_>,
        symbols: &Symbols,
    ) -> Self {
        let shown = format!(".{}()", name.written());
        let local = ty.map(Ty::pointee).filter(|ty| ty.is_local());
        let of_body = local.map(|ty| context.members.callee(symbols, ty, name));
        let target = match of_body {
            Some(Method::OfBody | Method::NotFound) => return Self::default(),
            Some(Method::Provided(callee)) => {
                return Self::of_callee(&callee, true, &shown, symbols);
            }
            Some(Method::Of(target)) => Some(target),
            None => ty.cloned(),
        };
        let Some(target) = target.filter(Ty::is_known) else {
            return Self {
                effects: std_method_effect(None, name.key()).into_iter().collect(),
                capability: None,
            };
        };
        let callee = symbols.method(Some(&target), name);
        let mut needs = Self::of_callee(&callee, true, &shown, symbols);
        // It may dereference to another type.
        let pointee = target.pointee();
        if matches!(callee, Callee::Unknown)
            && !pointee.is_local()
            && !symbols.is_program_type(pointee)
        {
            needs.effects.extend(std_method_effect(None, name.key()));
        }
        needs
    }
}

impl NeedsInCode {
    pub(super) fn add(
        &mut self,
        name: Name<'_>,
        context: &Context<'_, '_>,
        location: &Location,
        is_walked: bool,
        symbols: &Symbols,
    ) {
        let is_known = !matches!(name, Name::Method { ty: None, .. });
        let needs = Needs::of_name(name, context, symbols);
        let place = location.place;
        match is_walked {
            true => self.walked.entry(place).or_default().add(needs),
            false => self.others.push(OtherName {
                place,
                is_known,
                needs,
            }),
        }
    }

    /// Whether the arguments need anything, and the code has each of those that do.
    pub(super) fn has_arguments(&self) -> bool {
        let needs = self.walked.iter();
        let mut places = needs.filter(|(_, one)| !one.is_empty()).peekable();
        places.peek().is_some()
            && places.all(|(place, _)| self.others.iter().any(|one| one.place == *place))
    }

    /// What all the names in the code need.
    pub(super) fn all(self) -> Needs {
        let mut all = Needs::default();
        self.others.into_iter().for_each(|one| all.add(one.needs));
        all
    }

    /// What the walk does not see. Another copy of an argument adds only what the walked one does not
    /// need.
    pub(super) fn rest(self) -> Needs {
        let mut rest = Needs::default();
        for one in self.others {
            let mut needs = one.needs;
            if let Some(walked) = self.walked.get(&one.place) {
                // Without a type, nothing tells that it is another method.
                if !one.is_known {
                    continue;
                }
                needs.effects.retain(|one| !walked.effects.contains(one));
                needs.capability = needs.capability.filter(|_| walked.capability.is_none());
            }
            rest.add(needs);
        }
        rest
    }
}
