//! The questions about macro calls that are passed on to `macros` and `expanded_body`.

use std::collections::BTreeSet;
use std::rc::Rc;

use proc_macro2::TokenStream;

use crate::domain::expanded_body::{Code, ExpandedBody, macros_behind_calls};
use crate::domain::macros::{BodyCall, BodyCalls, Definition, MacroKind};
use crate::domain::scopes::{Namespace, Presence};
use crate::domain::word::Word;

use super::ty::names_of;
use super::{Found, Placed, Symbols};

impl Symbols {
    /// Whether it is a call of a `macro_rules!` of the program.
    pub(super) fn is_own_macro(&self, call: &syn::Macro, module: &str) -> bool {
        self.macros.rules(&names_of(&call.path), module).is_some()
    }

    /// Calls [`Macros::expanded_in_bodies`].
    ///
    /// [`Macros::expanded_in_bodies`]: crate::domain::macros::Macros::expanded_in_bodies
    #[cfg(test)]
    pub fn expanded_in_bodies(&self) -> usize {
        self.macros.expanded_in_bodies()
    }

    /// Calls [`Macros::definition_of`].
    ///
    /// [`Macros::definition_of`]: crate::domain::macros::Macros::definition_of
    pub fn definition_of(&self, call: &BodyCall<'_>) -> Option<Rc<Definition>> {
        self.macros.definition_of(call)
    }

    /// Calls [`Macros::kind_of`], for a call of which `call.local` are all the macros around it.
    ///
    /// [`Macros::kind_of`]: crate::domain::macros::Macros::kind_of
    pub fn kind_of_macro(&self, call: &BodyCall<'_>) -> MacroKind {
        self.macros.kind_of(call, &BTreeSet::new())
    }

    /// Calls [`Macros::is_of_std`].
    ///
    /// [`Macros::is_of_std`]: crate::domain::macros::Macros::is_of_std
    pub fn is_macro_of_std(&self, path: &[Word], module: &str) -> bool {
        self.macros.is_of_std(path, module)
    }

    /// Whether what a `use` names is a macro that does not have the name of one that writes to the
    /// console: one of the program, or something of which `rsfx` finds no other item.
    pub fn is_other_than_console(&self, found: &Found) -> bool {
        let one = std::slice::from_ref(found);
        let is_item = [Namespace::Value, Namespace::Type]
            .map(|namespace| self.presence(one, namespace, &found.module))
            .contains(&Presence::Declared);
        found.path.last().is_some_and(|name| {
            !is_console_macro(name.key()) && (self.macros.defines(name) || !is_item)
        })
    }

    /// The macro calls in the body of a function, in the value of a `const` or a `static`, or in a
    /// contract.
    pub fn calls_of_code(&self, placed: &Placed<'_>) -> Rc<BodyCalls> {
        let body = &placed.func.body;
        let key = (body.clone(), placed.module.clone(), placed.unexpanded);
        if let Some(known) = self.calls_cache.borrow().get(&key) {
            return Rc::clone(known);
        }
        // A body that cannot be parsed is reported elsewhere.
        let tokens = body.parse().unwrap_or_default();
        let calls = Rc::new(self.calls_of_body(tokens, &placed.module, placed.unexpanded));
        self.calls_cache.borrow_mut().insert(key, Rc::clone(&calls));
        calls
    }

    /// The same code with that of its macro calls in their place (`None`: it cannot be parsed, which
    /// is reported elsewhere). Functions of one text share it: it has no line of the file.
    pub fn expanded_body(&self, placed: &Placed<'_>) -> Option<Rc<ExpandedBody>> {
        let body = &placed.func.body;
        let key = (body.clone(), placed.module.clone(), placed.unexpanded);
        if let Some(known) = self.expanded_cache.borrow().get(&key) {
            return known.clone();
        }
        let calls = self.calls_of_code(placed);
        let expanded = ExpandedBody::of(&Code::of(placed), &self.macros, &calls);
        let expanded = expanded.map(Rc::new);
        let mut cache = self.expanded_cache.borrow_mut();
        cache.insert(key, expanded.clone());
        expanded
    }

    /// The same for code that is no body and no contract, such as the length of an array in a
    /// signature.
    pub fn expanded_code(&self, code: &Code<'_>) -> Option<Rc<ExpandedBody>> {
        // `None` as below.
        let tokens = code.text.parse().ok()?;
        let calls = Rc::new(self.calls_of_body(tokens, code.module, code.unexpanded));
        ExpandedBody::of(code, &self.macros, &calls).map(Rc::new)
    }

    /// Calls [`ExpandedBody::of_call`].
    pub fn text_of_call(
        &self,
        code: &Rc<ExpandedBody>,
        bang: usize,
        most: usize,
        module: &str,
    ) -> Option<Rc<ExpandedBody>> {
        let text = code.of_call(bang, most, &self.macros, module);
        text.map(Rc::new)
    }

    /// Calls [`ExpandedBody::macros_of_calls`].
    pub fn macros_of_calls(&self, code: &ExpandedBody, module: &str) -> Vec<Rc<Definition>> {
        code.macros_of_calls(&self.macros, module)
    }

    /// Calls [`ExpandedBody::macros_of_call`].
    pub fn macros_of_call(
        &self,
        code: &ExpandedBody,
        call: &syn::Macro,
        module: &str,
    ) -> Vec<Rc<Definition>> {
        code.macros_of_call(call, &self.macros, module)
    }

    /// The same for tokens that are no body and no contract, such as an expression in a type
    /// ([`macros_behind_calls`]).
    pub fn macros_of_tokens(&self, tokens: TokenStream, module: &str) -> Vec<Rc<Definition>> {
        let calls = self.calls_of_body(tokens.clone(), module, None);
        macros_behind_calls(tokens, &calls, &self.macros, module)
    }

    /// Calls [`Macros::definitions_at`].
    ///
    /// [`Macros::definitions_at`]: crate::domain::macros::Macros::definitions_at
    pub fn definitions_at(
        &self,
        module: &str,
        name: &Word,
        rules: &TokenStream,
    ) -> Vec<Rc<Definition>> {
        self.macros.definitions_at(module, name, rules)
    }

    /// Calls [`Macros::calls_of_body`].
    ///
    /// [`Macros::calls_of_body`]: crate::domain::macros::Macros::calls_of_body
    pub fn calls_of_body(
        &self,
        tokens: TokenStream,
        module: &str,
        unexpanded: Option<usize>,
    ) -> BodyCalls {
        self.macros.calls_of_body(tokens, module, unexpanded)
    }
}

pub fn is_console_macro(name: &str) -> bool {
    matches!(name, "println" | "print" | "eprintln" | "eprint" | "dbg")
}
