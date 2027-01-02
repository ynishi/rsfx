//! In [`flow`](super): what a use of an effect requires and changes: capabilities, states, grades,
//! the standard library and extern code.

use super::{ArgsEnd, CapabilityArg, Count, Line, OPERATION, Walk, used};
use crate::domain::ast::{About, Effect, EffectGrade, EffectSet, EffectSpec, StateTransition};
use crate::domain::body::Using;
use crate::domain::code::RsfxCode;
use crate::domain::edits::Spot;
use crate::domain::expanded_body::ExpandedBody;
use crate::domain::scopes::Namespace;
use crate::domain::std_effects::{outside, outside_effect, static_effect};
use crate::domain::symbols::{FnSig, Shadowing, Symbols, Ty, names_of_expr};
use crate::domain::word::Word;
use anyhow::Result;
use proc_macro2::Ident;
use std::collections::BTreeMap;
use syn::Expr;
use syn::punctuated::Punctuated;
use syn::spanned::Spanned;

/// The verb `require` uses in its message when a capability is borrowed, not called.
const LOAN: &str = "lends";

/// The verb when the callee is a function that is passed the capability.
const GIVEN: &str = "given";

/// The verb when a port held as a value is passed to someone else.
const PASS_ON: &str = "passes on";

/// The verb when a mutable `static` is used.
const STATIC: &str = "static";

impl<'a> Walk<'a> {
    /// The effects of the `using`s in some code are available in the whole function.
    pub(super) fn add_usings<'u>(&mut self, usings: impl Iterator<Item = &'u Using>) {
        for using in usings {
            let effect = self.symbols.used_as(&using.name);
            self.available.insert_mut(effect, using.is_mut);
        }
    }

    pub(super) fn check_usings(&mut self, code: &ExpandedBody) {
        let symbols = self.symbols;
        for using in code.usings() {
            let effect = symbols.used_as(&using.name);
            if !symbols.effects.values().any(|e| *e == effect) {
                let message = format!(
                    "`using {}` names no `#[effect]` trait or struct",
                    using.name.written()
                );
                let (one, place) =
                    self.located(RsfxCode::E0106, message, self.line_at(using.header.start));
                self.add((one.about(About::Name), place));
            }
        }
    }

    /// Checks every exit against the grades. No exit may exceed a grade. Every exit except an
    /// error exit must use an effect exactly as often as its grade says, and must leave an indexed
    /// effect in its final state.
    pub(super) fn check_exits(&mut self) {
        let func = self.func;
        let exits = std::mem::take(&mut self.exits);
        for spec in func.effects.specs() {
            let effect = &spec.effect;
            if let EffectGrade::Exact(n) = spec.grade {
                let broken = exits
                    .iter()
                    .map(|exit| (used(&exit.usage, effect), exit.is_error))
                    .find(|(count, is_error)| !count.at_most(n) || (!is_error && count.min != n));
                if let Some((count, _)) = broken {
                    let uncounted = match self.uncounted.contains(effect) {
                        true => {
                            ", not counting its uses on a path with a macro call that may leave the function or a loop"
                        }
                        false => "",
                    };
                    let effect = self.shown(effect);
                    self.report(
                        RsfxCode::E0301,
                        format!(
                            "function `{}` declares `{effect}[{n}]`, but invokes `{effect}` {}{uncounted}",
                            func.name.written(),
                            count.describe()
                        ),
                        Line::Head,
                    );
                }
            }
            if let Some(StateTransition { to, .. }) = &spec.transition
                && !self.reported_state_errors.contains(effect)
                && let Some(end) = exits
                    .iter()
                    .filter(|exit| !exit.is_error)
                    .filter_map(|exit| exit.index.get(effect))
                    .find(|end| *end != to)
            {
                let effect = self.shown(effect);
                self.report(
                    RsfxCode::E0302,
                    format!(
                        "function `{}` must end `{effect}` in state `{}`, but ended in `{}`",
                        func.name.written(),
                        to.written(),
                        end.written()
                    ),
                    Line::Head,
                );
            }
        }
    }

    pub(super) fn require(
        &mut self,
        effect: &Effect,
        needs_mut: bool,
        kind: &str,
        callee: &str,
        line: Line,
    ) {
        let needs_param = self.lowered && matches!(kind, OPERATION | LOAN | GIVEN);
        if self.unrestricted && !needs_param {
            return;
        }
        let func = self.func.name.written();
        if self.in_async && effect.has_name_of(&Effect::Blocking) {
            let shown = self.shown(effect);
            self.report(
                RsfxCode::E0204,
                format!(
                    "function `{func}` calls `{callee}`, which has the effect `{shown}`, in `async` code; offload blocking work via a dedicated handler"
                ),
                line,
            );
            return;
        }
        let (does, kind) = match kind {
            LOAN | PASS_ON => (kind, String::new()),
            GIVEN => ("calls", "function ".to_string()),
            STATIC => ("uses", "static ".to_string()),
            _ => ("calls", format!("{kind} ")),
        };
        // A port taken out of an available struct: a value, not a capability.
        let within = if needs_param {
            None
        } else {
            self.port_within(effect)
        };
        let instead = self
            .withheld
            .iter()
            .find(|(held, _)| self.covers(held, effect));
        match self.held(effect).and_then(|held| self.available.get(&held)) {
            None if within == Some(true) || (within.is_some() && !needs_mut) => {}
            None if let Some((held, given)) = instead => {
                let (held, given) = (self.shown(held), self.shown(given));
                self.report(
                    RsfxCode::E0111,
                    format!(
                        "function `{func}` uses `{callee}` in a closure that is passed only `{given}` of its `{held}`; let the function that takes the closure take a type parameter (`S: {given}`, `with {{ mut S }}`)"
                    ),
                    line,
                );
            }
            None if within.is_none() => {
                let (shown, missing_hint) = (self.shown(effect), self.missing_hint(effect));
                self.report_missing(
                    RsfxCode::E0101,
                    effect,
                    format!(
                        "function `{func}` {does} {kind}`{callee}` requiring effect `{shown}`, {missing_hint}"
                    ),
                    line,
                );
            }
            Some(spec) if !needs_mut || spec.is_mut || within == Some(true) => {}
            _ => {
                let shown = self.shown(effect);
                self.report_missing(
                    RsfxCode::E0104,
                    effect,
                    format!(
                        "function `{func}` {does} `{callee}` requiring mutable effect `mut {shown}`, but only immutable `{shown}` is available"
                    ),
                    line,
                );
            }
        }
    }

    /// The end of the [`E0101`](crate::domain::code::RsfxCode::E0101) message: how to provide the
    /// effect, or why the item with its name does not provide it.
    fn missing_hint(&self, effect: &Effect) -> String {
        let (name, what) = match self.symbols.shadowing(effect, &self.open) {
            None => {
                return format!(
                    "which is neither declared in `with {{ ... }}` nor provided by `using {effect} = ...`"
                );
            }
            Some(Shadowing::Declared(name)) => (name, "an `#[effect]` of the program"),
            Some(Shadowing::TypeParam(name)) => (name, "a type parameter of the function"),
        };
        format!("which is not declared in `with {{ ... }}`; `{name}` is {what}, not this effect")
    }

    /// Whether an available struct holds a port for `effect`, and if so, whether it may mutate it.
    fn port_within(&self, effect: &Effect) -> Option<bool> {
        let held = self.available.iter();
        let within = held
            .filter_map(|held| self.symbols.port_within(held, effect))
            .max();
        // A struct that holds ports provides, as a value, the effects of its ports.
        within.or_else(|| {
            let ports = self.symbols.held_in(effect);
            let has = |port: &EffectSpec| {
                let held = self
                    .held(&port.effect)
                    .and_then(|held| self.available.get(&held));
                held.is_some_and(|held| held.is_mut || !port.is_mut)
                    || self
                        .port_within(&port.effect)
                        .is_some_and(|is_mut| is_mut || !port.is_mut)
            };
            (!ports.is_empty() && ports.specs().all(has)).then_some(true)
        })
    }

    /// The available effect that provides `effect`: itself, or an effect of which it is a
    /// supertrait.
    pub(super) fn held(&self, effect: &Effect) -> Option<Effect> {
        if self.available.get(effect).is_some() {
            return Some(effect.clone());
        }
        let mut specs = self.available.specs();
        specs
            .find(|spec| self.covers(&spec.effect, effect))
            .map(|spec| spec.effect.clone())
    }

    /// Whether having `held` provides `effect`: a type parameter provides its bounds.
    pub(super) fn covers(&self, held: &Effect, effect: &Effect) -> bool {
        self.symbols.covers(held, effect)
            || self.open.get(held).is_some_and(|bounds| {
                bounds
                    .iter()
                    .any(|bound| self.symbols.covers(bound, effect))
            })
    }

    /// The effect that a name refers to: a type parameter of the function, or an effect of the
    /// program.
    pub(super) fn effect_named(&self, module: &str, name: &Word) -> Option<&Effect> {
        let mut open = self.open.keys();
        open.find(|effect| Word::from_source(&effect.to_string()) == *name)
            .or_else(|| self.symbols.effect_at(module, name))
    }

    /// The callee's signature as instantiated at this call: each of its type parameters is replaced
    /// by the available effect that satisfies its bounds. The capabilities are in the order the
    /// function takes them.
    pub(super) fn as_called(&self, sig: &FnSig) -> Result<(FnSig, Vec<CapabilityArg>), String> {
        let mut called = sig.clone();
        let mut given = Vec::new();
        if !sig.open.is_empty() {
            called.effects = EffectSet::empty();
            called.given = EffectSet::empty();
        }
        for spec in sig.effects.specs() {
            let bounds = sig.open.get(&spec.effect);
            let mut spec = spec.clone();
            if let Some(bounds) = bounds {
                spec.effect = self.effect_for(&spec.effect, bounds, sig.name.written())?;
            }
            let is_given = bounds.is_some() || sig.given.contains(&spec.effect);
            if is_given && self.symbols.is_capability(&spec.effect, &self.open) {
                given.push(CapabilityArg {
                    effect: spec.effect.clone(),
                    is_mut: spec.is_mut,
                    is_open: bounds.is_some(),
                });
            }
            if !sig.open.is_empty() {
                if is_given {
                    called.given.insert_spec(spec.clone());
                }
                called.effects.insert_spec(spec);
            }
        }
        Ok((called, given))
    }

    fn effect_for(
        &self,
        param: &Effect,
        bounds: &[Effect],
        callee: &str,
    ) -> Result<Effect, String> {
        // If nothing bounds it (reported at its declaration), or no available effect satisfies the
        // bounds, the missing bound is reported.
        let Some(first) = bounds.first() else {
            return Ok(param.clone());
        };
        let holds = |held: &Effect| bounds.iter().all(|bound| self.covers(held, bound));
        if self.available.get(first).is_some() && holds(first) {
            return Ok(first.clone());
        }
        let all: Vec<&Effect> = self
            .available
            .iter()
            .filter(|held| self.symbols.is_capability(held, &self.open) && holds(held))
            .collect();
        match all.as_slice() {
            [] => Ok(first.clone()),
            [one] => Ok((*one).clone()),
            [one, other, ..] => {
                let [param, one, other] = [param, *one, *other].map(|effect| self.shown(effect));
                Err(format!(
                    "function `{}` calls `{callee}`, whose type parameter `{param}` is ambiguous here: both `{one}` and `{other}` satisfy its bounds",
                    self.func.name.written()
                ))
            }
        }
    }

    /// Whether the function receives a port with `effect` as an argument.
    fn is_port_argument(&self, effect: &Effect) -> bool {
        let is_among = |effect: &Effect| {
            self.port_effects.iter().any(|port| {
                self.symbols.covers(port, effect)
                    || self.symbols.port_within(port, effect).is_some()
            })
        };
        let ports = self.symbols.held_in(effect);
        is_among(effect) || (!ports.is_empty() && ports.iter().all(is_among))
    }

    /// A port passed on as a value: the receiver may use it, so this function needs its effect.
    pub(super) fn pass_port(&mut self, ty: Option<&Ty>, line: Line) {
        let ports = ty.map_or_else(Vec::new, |ty| self.symbols.ports(ty));
        for effect in ports {
            if !self.is_port_argument(&effect) {
                let port = self.symbols.capability_type(&effect);
                self.require(&effect, false, PASS_ON, &port, line);
            }
        }
    }

    /// `&Effect` or `&mut Effect`: a borrow of the capability itself, as a value.
    pub(super) fn borrow_capability(&mut self, loan: &syn::ExprReference) -> Option<Ty> {
        let Expr::Path(path) = &*loan.expr else {
            return None;
        };
        let (name, effect) = self.capability_named(path)?;
        let is_mut = loan.mutability.is_some();
        let borrow = if is_mut { "&mut " } else { "&" };
        let line = self.line(loan.span());
        self.require(
            &effect,
            is_mut,
            LOAN,
            &format!("{borrow}{}", name.written()),
            line,
        );
        // The borrower may use it any number of times.
        self.use_effect(&effect, Count { min: 0, max: None });
        let at = loan.and_token.span().byte_range().start..path.span().byte_range().end;
        let text = format!("{borrow}*{}", self.capability(&effect));
        self.edit(Spot::tokens(at), text, &effect, None);
        Some(self.symbols.type_of_effect(&effect, &name).referenced())
    }

    /// `*Struct`: a copy of the value that is the capability for an `#[effect] struct`.
    pub(super) fn copied(&mut self, unary: &syn::ExprUnary) -> Option<Ty> {
        let Expr::Path(path) = &*unary.expr else {
            return None;
        };
        let (name, effect) = self.capability_named(path)?;
        if !self.symbols.is_port_struct(&effect) {
            return None;
        }
        self.require(
            &effect,
            false,
            LOAN,
            &format!("*{}", name.written()),
            self.line(unary.span()),
        );
        self.use_effect(&effect, Count { min: 0, max: None });
        let text = format!("*{}", self.capability(&effect));
        self.edit(Spot::tokens(unary.span().byte_range()), text, &effect, None);
        Some(self.symbols.type_of_effect(&effect, &name))
    }

    /// The effect that a path in value position names.
    fn capability_named(&self, path: &syn::ExprPath) -> Option<(Word, Effect)> {
        let names = names_of_expr(path);
        let is_variable = |name: &Ident| self.root(name).is_some();
        if names.len() == 1
            && (path.path.get_ident().is_some_and(is_variable)
                || self.text.scopes.value(&names).local.is_some())
        {
            return None;
        }
        // An effect is a trait or a struct.
        self.expand(&names, Namespace::Type)
            .iter()
            .find_map(|found| {
                let name = found.path.last()?;
                let effect = self.effect_named(&found.module, name)?;
                let is_type = !self.symbols.declares_at(&found.module, name)
                    && self.symbols.declares_type(name);
                (!is_type || self.symbols.is_port_struct(effect))
                    .then(|| (name.clone(), effect.clone()))
            })
    }

    /// The name of the parameter that holds the capability for `effect`.
    pub(super) fn capability(&self, effect: &Effect) -> String {
        let held = self.held(effect);
        held.as_ref().unwrap_or(effect).capability_param_name()
    }

    pub(super) fn use_effect(&mut self, effect: &Effect, count: Count) {
        let held = self.held(effect);
        let effect = held.as_ref().unwrap_or(effect);
        let usage = used(&self.state.usage, effect).plus(count);
        self.state.usage.insert(effect.clone(), usage);
    }

    pub(super) fn transition_state(
        &mut self,
        effect: &Effect,
        step: &StateTransition,
        callee: &str,
        line: Line,
    ) {
        let Some(current) = self.state.index.get(effect).cloned() else {
            return;
        };
        if !self.state.reachable {
            return;
        }
        if current != step.from {
            let shown = self.shown(effect);
            self.report_state_error(
                effect,
                format!(
                    "calls `{callee}` requiring `{shown}` state `{}`, but current state is `{}`",
                    step.from.written(),
                    current.written()
                ),
                line,
            );
            return;
        }
        self.state.index.insert(effect.clone(), step.to.clone());
    }

    /// Reports E0302, once per effect. The state of the indexed effect is unknown from here on.
    pub(super) fn report_state_error(&mut self, effect: &Effect, message: String, line: Line) {
        self.state.index.remove(effect);
        if self.reported_state_errors.insert(effect.clone()) {
            self.report(
                RsfxCode::E0302,
                format!("function `{}` {message}", self.func.name.written()),
                line,
            );
        }
    }

    /// A call to a function of the program: the effects it requires, and the capabilities it is
    /// passed. `line` is that of the name of the function.
    pub(super) fn call_known(
        &mut self,
        sig: &FnSig,
        callee: &str,
        line: Line,
        paren: syn::token::Paren,
        has_args: ArgsEnd,
    ) {
        match self.as_called(sig) {
            Ok((sig, given)) => {
                self.require_all(&sig.effects, &sig, callee, line);
                self.pass_capabilities(&given, callee, line, paren, has_args);
            }
            Err(message) => self.report(RsfxCode::E0111, message, line),
        }
    }

    /// Requires each effect of a call, counts its use and applies its state transition.
    fn require_all(&mut self, effects: &EffectSet, sig: &FnSig, callee: &str, line: Line) {
        for spec in effects.specs() {
            let is_given = sig.given.contains(&spec.effect)
                && self.symbols.is_capability(&spec.effect, &self.open);
            // A method call on a port that is an argument: the signature declares the effect.
            if is_given || !(sig.handler && self.is_port_argument(&spec.effect)) {
                let kind = if is_given { GIVEN } else { "function" };
                self.require(&spec.effect, spec.is_mut, kind, callee, line);
            }
            self.use_effect(
                &spec.effect,
                match spec.grade {
                    EffectGrade::Exact(n) => Count {
                        min: n,
                        max: Some(n),
                    },
                    EffectGrade::Any => Count { min: 0, max: None },
                },
            );
            if let Some(step) = &spec.transition {
                self.transition_state(&spec.effect, step, callee, line);
            }
        }
    }

    pub(super) fn pass_capabilities(
        &mut self,
        capabilities: &[CapabilityArg],
        callee: &str,
        line: Line,
        paren: syn::token::Paren,
        args: ArgsEnd,
    ) {
        // One that the function lacks is the one to report.
        let lacks = |one: &&CapabilityArg| self.held(&one.effect).is_none();
        let lacking = capabilities.iter().find(lacks);
        let Some(effect) = lacking.or(capabilities.first()).map(|one| &one.effect) else {
            return;
        };
        self.check_shared_providers(capabilities, line);
        let given: Vec<String> = capabilities
            .iter()
            .map(|given| {
                let name = self.capability(&given.effect);
                if given.is_mut {
                    format!("&mut *{name}")
                } else {
                    format!("&*{name}")
                }
            })
            .collect();
        let comma = if matches!(args, ArgsEnd::Value) {
            ", "
        } else {
            ""
        };
        let end = Spot::EndOf {
            open: paren.span.open().byte_range().start,
            close: paren.span.close().byte_range().start,
        };
        let text = format!("{comma}{}", given.join(", "));
        self.edit(end, text, effect, Some(callee));
    }

    /// Two capabilities of one call may come from one provider that covers both, unless one of
    /// them is `mut`.
    fn check_shared_providers(&mut self, capabilities: &[CapabilityArg], line: Line) {
        let mut from: BTreeMap<Effect, (Effect, bool)> = BTreeMap::new();
        for CapabilityArg { effect, is_mut, .. } in capabilities {
            let Some(held) = self.held(effect) else {
                continue;
            };
            let Some((other, other_mut)) = from.get(&held).cloned() else {
                from.insert(held, (effect.clone(), *is_mut));
                continue;
            };
            if *is_mut || other_mut {
                let (other, effect, held) =
                    (self.shown(&other), self.shown(effect), self.shown(&held));
                self.report(
                    RsfxCode::E0110,
                    format!(
                        "function `{}` makes a call that takes both `{other}` and `{effect}`, but here the same `{held}` provides both, and one of them is `mut`; let the callee take one effect that covers both",
                        self.func.name.written()
                    ),
                    line,
                );
                return;
            }
        }
    }

    pub(super) fn call_std(&mut self, effect: &Effect, callee: &str, line: Line) {
        self.require(effect, false, "function", callee, line);
        self.use_effect(
            effect,
            Count {
                min: 1,
                max: Some(1),
            },
        );
    }

    pub(super) fn use_static(&mut self, name: &str, line: Line) {
        let effect = static_effect();
        self.require(&effect, false, STATIC, name, line);
        self.use_effect(
            &effect,
            Count {
                min: 1,
                max: Some(1),
            },
        );
    }

    /// A method that reads from or writes to a value: uses the effect of the std I/O type, if the
    /// value has one.
    pub(super) fn use_io_method(
        &mut self,
        value: &Expr,
        ty: Option<&Ty>,
        method: &str,
        callee: &str,
        line: Line,
    ) {
        let ty = ty.filter(|ty| ty.is_known()).cloned();
        let ty = ty.or_else(|| self.text.types.expr(value).cloned());
        let ty = ty.filter(|ty| !self.symbols.is_program_type(ty.pointee()));
        if let Some(effect) = ty.and_then(|ty| outside_effect(&ty, method)) {
            self.call_std(&effect, callee, line);
        }
    }

    /// Passing a tracked std I/O resource (e.g. `&mut File`, `&mut TcpStream`, `&mut Command`)
    /// into an unknown/external function requires the corresponding effect.
    pub(super) fn check_external_io_args(
        &mut self,
        args: &Punctuated<Expr, syn::Token![,]>,
        given: &[Option<Ty>],
        callee: &str,
        line: Line,
    ) {
        for (arg, ty) in args.iter().zip(given) {
            let ty = ty
                .as_ref()
                .filter(|ty| ty.is_known())
                .cloned()
                .or_else(|| self.text.types.expr(arg).cloned());
            let ty = ty.filter(|ty| !self.symbols.is_program_type(ty.pointee()));
            if let Some(effect) = ty.as_ref().and_then(outside) {
                self.call_std(&effect, callee, line);
            }
        }
    }

    pub(super) fn ambiguous(&mut self, callee: &str, line: Line) {
        self.report(
            RsfxCode::E0105,
            format!(
                "function `{}` calls `{callee}`, which is ambiguous: functions of that name have different effects; name its module, or give the receiver a type",
                self.func.name.written()
            ),
            line,
        );
    }
}

/// `__eff_Store: &mut dyn Store`
pub fn capability_param(effect: &Effect, is_mut: bool, symbols: &Symbols) -> String {
    let name = symbols.capability_type(effect);
    let borrow = if is_mut { "&mut" } else { "&" };
    let space = if is_mut { " " } else { "" };
    format!("{}: {borrow}{space}{name}", effect.capability_param_name())
}
