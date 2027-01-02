//! The code that the rules check (`Placed`) and what its head says, also of the Rust passed
//! through.

use std::borrow::Cow;
use std::collections::hash_map::Entry;
use std::collections::{BTreeSet, HashMap};

use proc_macro2::{TokenStream, TokenTree};
use quote::ToTokens;
use syn::parse::{ParseStream, Parser};
use syn::spanned::Spanned;

use crate::domain::ast::{
    Attr, Contract, ContractKind, Diagnostic, EffectMethod, EffectSet, EffectTraitDecl, FnDecl,
    ImplBlock, Item, MemberExpansion, Program, Qualifiers, Span, UnresolvedEffect, Visibility, Why,
};
use crate::domain::code::RsfxCode;
use crate::domain::macros::{Configured, visibility_of};
use crate::domain::opt_out::is_opt_out;
use crate::domain::parser::parses_function;
use crate::domain::word::Word;

use super::collect::{read_items, type_params};
use super::impls::is_for_any_type;
use super::paths::submodule;
use super::ty::names_of;
use super::{ARRAY, CodeOfFns, Home, Lines, Params, Placed, Receiver, SLICE, Symbols, Ty};

impl Placed<'_> {
    /// The type that `Self` refers to, under the name that the `impl` has for it.
    pub fn owner_type(&self) -> Option<Ty> {
        let name = self.owner.as_ref()?;
        // Under the name that declares it, where the `impl` has another one for it.
        let name = match &self.owner_home {
            Home::Own { name, .. } => name,
            _ => name,
        };
        let home = self.owner_home.clone();
        Some(Ty::placed(name.written(), Vec::new(), home))
    }

    /// Makes it the body of an operation: it gets the `with` that the operation declares.
    fn adopt_operation(&mut self, method: &EffectMethod) {
        let func = self.func.to_mut();
        func.effects = method.effects.clone();
        // Reported at the operation; here the `with` is only marked as incomplete.
        let elsewhere = method.unresolved.iter().map(|one| UnresolvedEffect {
            name: one.name.clone(),
            why: Why::ReportedElsewhere,
        });
        func.unresolved = elsewhere.collect();
        func.declares = true;
        self.lowered = true;
        self.handles = None;
    }
}

impl Lines {
    pub fn has(&self, diagnostic: &Diagnostic) -> bool {
        self.has_line(diagnostic.file.as_deref(), diagnostic.line)
    }

    /// Whether this line of this file is one of them.
    pub fn has_line(&self, file: Option<&str>, line: usize) -> bool {
        self.file.as_deref() == file && self.lines.contains(&line)
    }
}

/// Returns the line range of every function of a program.
pub fn lines_of_functions(program: &Program) -> Vec<Lines> {
    let symbols = Symbols::of(&Configured::of(program, None));
    let (code, _) = symbols.code_of(program);
    let of = |placed: &Placed<'_>| {
        let func = &placed.func;
        let end = func.body_span.line + func.body.matches('\n').count();
        Lines {
            file: symbols.file_of(&placed.module).map(str::to_string),
            lines: func.span.line..=end,
        }
    };
    code.iter()
        .filter(|placed| !placed.nameless)
        .map(of)
        .collect()
}

impl<'a> Placed<'a> {
    pub fn function(func: &'a FnDecl, module: &str) -> Self {
        Self {
            func: Cow::Borrowed(func),
            module: module.to_string(),
            owner: None,
            owner_home: Home::Unknown,
            owner_args: Vec::new(),
            owner_by_ref: false,
            built_in_owner: None,
            type_params: Vec::new(),
            bounds: HashMap::new(),
            handles: None,
            of_trait: false,
            trait_name: None,
            trait_home: Home::Unknown,
            is_provided: false,
            lowered: true,
            nameless: false,
            is_contract: false,
            with_args: None,
            is_parsed_function: true,
            raw_at: None,
            expanded_from: None,
            unexpanded: None,
        }
    }
}

impl Symbols {
    /// The methods of an `impl` that rsfx lowers.
    pub fn methods_of<'a>(&self, block: &'a ImplBlock, module: &str) -> Vec<Placed<'a>> {
        let methods = block.methods.iter();
        let mut methods: Vec<Placed<'a>> =
            methods.map(|func| Placed::function(func, module)).collect();
        self.apply_impl_header(block, module, &mut methods);
        methods
    }

    /// Copies the information of an `impl` header to the items of the block.
    fn apply_impl_header(&self, block: &ImplBlock, module: &str, code: &mut [Placed<'_>]) {
        let header = syn::parse_str::<syn::ItemImpl>(&format!("{} {{}}", block.header)).ok();
        let owner = header.as_ref().map(|header| Ty::of(&header.self_ty));
        let generics = header.as_ref().map(|header| type_params(&header.generics));
        let generics = generics.unwrap_or_default();
        let resolved = owner.map(|owner| self.owner_of(owner, &generics, module));
        let (owner, resolved) = resolved.unzip();
        let owner_by_ref = resolved.as_ref().is_some_and(|resolved| resolved.by_ref);
        let (owner_home, owner_args) = resolved.map_or_else(
            || (Home::Unknown, Vec::new()),
            |resolved| (resolved.home, resolved.args),
        );
        let built_in = header
            .as_ref()
            .and_then(|header| self.built_in(&header.self_ty, &generics, module));
        let of_trait = header.as_ref().and_then(|header| header.trait_.as_ref());
        let handles = of_trait.and_then(|(_, path, _)| self.effect_named(&names_of(path), module));
        let trait_name = of_trait.and_then(|(_, path, _)| names_of(path).pop());
        let trait_home =
            of_trait.map_or(Home::Unknown, |(_, path, _)| self.trait_home(path, module));
        let of_trait = of_trait.is_some();
        let is_provided = header.as_ref().is_some_and(is_for_any_type);
        let bounds = header.map_or_else(HashMap::new, |header| bounds_of(&header.generics));
        for placed in code {
            placed.owner.clone_from(&owner);
            placed.owner_home.clone_from(&owner_home);
            placed.owner_args.clone_from(&owner_args);
            placed.owner_by_ref = owner_by_ref;
            placed.built_in_owner.clone_from(&built_in);
            placed.type_params.clone_from(&generics);
            placed.bounds.clone_from(&bounds);
            placed.handles = handles.cloned();
            placed.of_trait = of_trait;
            placed.trait_name.clone_from(&trait_name);
            placed.trait_home.clone_from(&trait_home);
            placed.is_provided = is_provided;
        }
    }

    /// The self type of an `impl` with these type parameters, resolved, and the name that the
    /// functions of the `impl` are looked up by: as written, or that of the type an alias leads to.
    fn owner_of(&self, mut owner: Ty, generics: &[Word], module: &str) -> (Word, Ty) {
        let args = owner.args.into_iter();
        owner.args = args.map(|arg| arg.mark_params(generics)).collect();
        let is_alias = match &owner.home {
            Home::Written(path) => self.alias_at(path, module).is_some(),
            _ => false,
        };
        let written = owner.name.clone();
        let resolved = self.resolve_type(owner, module);
        let name = if is_alias && resolved.is_known() {
            resolved.name.clone()
        } else {
            written
        };
        (name, resolved)
    }

    /// The self type of an `impl` with these type parameters, if it is a slice or an array: as
    /// [`Ty::full`] has it, resolved.
    fn built_in(&self, of: &syn::Type, generics: &[Word], module: &str) -> Option<Ty> {
        let of = Ty::full(of);
        let is_built_in = matches!(of.name.key(), SLICE | ARRAY);
        is_built_in.then(|| self.resolve_type(of.mark_params(generics), module))
    }

    /// All the code of a program: what rsfx parses itself, and the bodies and initializers in the
    /// Rust it passes through. Also returns diagnostics for the Rust it cannot parse and the files
    /// it did not find.
    pub fn code_of<'a>(&self, program: &'a Program) -> (Vec<Placed<'a>>, Vec<Diagnostic>) {
        let mut code = Vec::new();
        let mut unreadable = Vec::new();
        self.collect_code(program, "", &mut code, &mut unreadable);
        (code, unreadable)
    }

    /// The code of the functions of the list ([`Symbols::sigs`]): [`Self::code_of`] without what
    /// has no name that a call could use.
    pub fn code_of_fns<'a>(&self, program: &'a Program) -> CodeOfFns<'a> {
        let (code, _) = self.code_of(program);
        CodeOfFns(code.into_iter().filter(|placed| !placed.nameless).collect())
    }

    fn collect_code<'a>(
        &self,
        program: &'a Program,
        module: &str,
        code: &mut Vec<Placed<'a>>,
        unreadable: &mut Vec<Diagnostic>,
    ) {
        for item in &program.items {
            let from = code.len();
            match item {
                Item::Function(func) => code.push(Placed::function(func, module)),
                Item::ImplBlock(block) => {
                    code.extend(self.methods_of(block, module));
                    for member in &block.raw_items {
                        let start = code.len();
                        let text = format!("impl T {{ {} }}", member.text);
                        let raw = RawCode {
                            text: &text,
                            line: member.span.line,
                            module,
                            members_from: &[],
                        };
                        self.collect_raw_code(&raw, code, unreadable);
                        // A member is in the same place as the methods: `Self` is the type of
                        // the `impl`, and in a handler it is one of the handler's.
                        self.apply_impl_header(block, module, &mut code[start..]);
                        for placed in &mut code[start..] {
                            placed.expanded_from.clone_from(&member.expanded_from);
                        }
                    }
                }
                Item::RawRust {
                    text,
                    span,
                    expanded_from,
                    members_from,
                    ..
                } => {
                    let raw = RawCode {
                        text,
                        line: span.line,
                        module,
                        members_from,
                    };
                    self.collect_raw_code(&raw, code, unreadable);
                    if expanded_from.is_some() {
                        for placed in &mut code[from..] {
                            placed.expanded_from.clone_from(expanded_from);
                        }
                    }
                }
                Item::EffectTrait(decl) => {
                    let start = code.len();
                    self.collect_raw_code(&RawCode::of_trait(decl, module), code, unreadable);
                    // An item without a name, such as a macro call, is not an operation.
                    for placed in code[start..].iter_mut().filter(|placed| !placed.nameless) {
                        if let Some(method) = decl.methods.iter().find(|m| {
                            m.declares && m.body_range.is_some() && m.name == placed.func.name
                        }) {
                            placed.adopt_operation(method);
                        }
                    }
                }
                Item::ModDecl {
                    name,
                    missing: Some(missing),
                    span,
                    ..
                } => {
                    let message = format!(
                        "rsfx cannot check the module `{}`: {missing}",
                        name.written()
                    );
                    // rsfx emits the `rustc` code for this error in place of `rustc`.
                    let diagnostic = Diagnostic::other("E0583", message, span.line);
                    unreadable.push(diagnostic.in_file(self.file_of(module)));
                }
                Item::ModInline { name, program, .. } => {
                    self.collect_code(program, &submodule(module, name.key()), code, unreadable);
                }
                _ => {}
            }
            // What a macro generates has no opt-out: `rustc` would reject the attribute in the
            // `macro_rules!`.
            for placed in &mut code[from..] {
                if placed.expanded_from.is_some() && !placed.func.attrs.is_empty() {
                    placed.func.to_mut().attrs.clear();
                }
            }
            // The contracts of a module's items were added by the recursion.
            if !matches!(item, Item::ModInline { .. }) {
                let contracts: Vec<Placed<'a>> =
                    code[from..].iter().flat_map(contracts_of).collect();
                code.extend(contracts);
            }
        }
    }

    fn collect_raw_code(
        &self,
        raw: &RawCode<'_>,
        code: &mut Vec<Placed<'_>>,
        unreadable: &mut Vec<Diagnostic>,
    ) {
        let RawCode {
            text, line, module, ..
        } = *raw;
        let items = match read_items(text) {
            Ok(items) => items,
            Err(error) => {
                let diagnostic = Diagnostic::new(
                    RsfxCode::E0001,
                    format!("rsfx cannot parse this item, so it cannot check it: {error}"),
                    line + error.span().start().line - 1,
                );
                unreadable.push(diagnostic.in_file(self.file_of(module)));
                return;
            }
        };
        for item in &items {
            match item {
                syn::Item::Fn(item) => {
                    let mut placed = raw.method(&item.attrs, &item.vis, &item.sig, &item.block);
                    placed.is_parsed_function = parses_function(&item.sig, None);
                    code.push(placed);
                }
                syn::Item::Const(item) => code.push(raw.value(&item.ident, &item.expr)),
                syn::Item::Static(item) => code.push(raw.value(&item.ident, &item.expr)),
                syn::Item::Macro(item) if item.ident.is_none() => {
                    code.push(raw.call(&item.mac, item));
                }
                syn::Item::Impl(block) => {
                    let owner = Ty::of(&block.self_ty);
                    let generics = type_params(&block.generics);
                    let (owner, resolved) = self.owner_of(owner, &generics, module);
                    let owner_by_ref = resolved.by_ref;
                    let built_in = self.built_in(&block.self_ty, &generics, module);
                    let (owner_home, owner_args) = (resolved.home, resolved.args);
                    let handles = block
                        .trait_
                        .as_ref()
                        .and_then(|(_, path, _)| self.effect_named(&names_of(path), module));
                    for item in &block.items {
                        let mut placed = match item {
                            syn::ImplItem::Fn(item) => {
                                let mut placed =
                                    raw.method(&item.attrs, &item.vis, &item.sig, &item.block);
                                placed.is_parsed_function = parses_function(&item.sig, Some(block));
                                placed
                            }
                            syn::ImplItem::Const(item) => raw.value(&item.ident, &item.expr),
                            syn::ImplItem::Macro(item) if self.is_own_macro(&item.mac, module) => {
                                raw.call(&item.mac, item)
                            }
                            _ => continue,
                        };
                        placed.owner = Some(owner.clone());
                        placed.owner_home = owner_home.clone();
                        placed.owner_args = owner_args.clone();
                        placed.owner_by_ref = owner_by_ref;
                        placed.built_in_owner.clone_from(&built_in);
                        placed.type_params = type_params(&block.generics);
                        placed.bounds = bounds_of(&block.generics);
                        placed.handles = handles.cloned();
                        placed.of_trait = block.trait_.is_some();
                        let of_trait = block.trait_.as_ref();
                        placed.trait_name = of_trait.and_then(|(_, path, _)| names_of(path).pop());
                        if let Some((_, path, _)) = of_trait {
                            placed.trait_home = self.trait_home(path, module);
                        }
                        placed.is_provided = is_for_any_type(block);
                        code.push(placed);
                    }
                }
                syn::Item::Trait(decl) => {
                    let name = Word::of(&decl.ident);
                    let handles = self.effect_at(module, &name);
                    for item in &decl.items {
                        let mut placed = match item {
                            syn::TraitItem::Fn(item) => match &item.default {
                                Some(block) => {
                                    let inherited = &syn::Visibility::Inherited;
                                    raw.method(&item.attrs, inherited, &item.sig, block)
                                }
                                None => continue,
                            },
                            syn::TraitItem::Const(item) => match &item.default {
                                Some((_, value)) => raw.value(&item.ident, value),
                                None => continue,
                            },
                            syn::TraitItem::Macro(item) if self.is_own_macro(&item.mac, module) => {
                                raw.call(&item.mac, item)
                            }
                            _ => continue,
                        };
                        placed.owner = Some(name.clone());
                        placed.owner_home = Home::Own {
                            module: module.to_string(),
                            name: name.clone(),
                        };
                        placed.type_params = type_params(&decl.generics);
                        placed.handles = handles.cloned();
                        placed.is_provided = true;
                        code.push(placed);
                    }
                }
                _ => {}
            }
        }
    }

    /// The functions in the Rust that rsfx passes through.
    pub fn functions_in_raw(&self, text: &str, line: usize, module: &str) -> Vec<Placed<'_>> {
        let mut code = Vec::new();
        let raw = RawCode {
            text,
            line,
            module,
            members_from: &[],
        };
        // The check reports what cannot be parsed.
        self.collect_raw_code(&raw, &mut code, &mut Vec::new());
        code
    }

    /// Builds a `Placed` for a default method with `with { .. }` inside an `#[effect] trait`.
    pub fn default_method_placed<'a>(
        &self,
        decl: &EffectTraitDecl,
        method: &EffectMethod,
        module: &str,
    ) -> Option<Placed<'a>> {
        let mut code = Vec::new();
        let mut unreadable = Vec::new();
        self.collect_raw_code(&RawCode::of_trait(decl, module), &mut code, &mut unreadable);
        for mut placed in code {
            if !placed.nameless && placed.func.name == method.name {
                placed.adopt_operation(method);
                return Some(placed);
            }
        }
        None
    }
}

/// The code of an item that rsfx passes through unchanged.
struct RawCode<'t> {
    text: &'t str,
    /// The line the text starts on.
    line: usize,
    module: &'t str,
    /// The parts of the text that macro calls among the members of a block expanded to.
    members_from: &'t [MemberExpansion],
}

impl<'t> RawCode<'t> {
    fn of_trait(decl: &'t EffectTraitDecl, module: &'t str) -> Self {
        Self {
            text: &decl.raw_trait,
            line: decl.span.line,
            module,
            members_from: &decl.members_from,
        }
    }

    fn slice(&self, span: proc_macro2::Span) -> String {
        self.text[span.byte_range()].to_string()
    }

    fn code(&self, name: Word, body: String, body_at: proc_macro2::Span) -> Placed<'static> {
        let span = Span::new(self.line + body_at.start().line - 1);
        let expanded_from = macro_at(self.members_from, body_at);
        Placed {
            func: Cow::Owned(FnDecl {
                docs: Vec::new(),
                inner_docs: Vec::new(),
                attrs: Vec::new(),
                visibility: Visibility::default(),
                qualifiers: Qualifiers::default(),
                name,
                generics: String::new(),
                params: "()".to_string(),
                return_type: None,
                effects: EffectSet::empty(),
                declares: false,
                effect_aliases: Vec::new(),
                unresolved: Vec::new(),
                alias_uses: Vec::new(),
                contracts: Vec::new(),
                body,
                body_at: 0,
                params_span: span,
                return_span: span,
                where_span: None,
                body_span: span,
                head_span: span,
                span,
            }),
            module: self.module.to_string(),
            owner: None,
            owner_home: Home::Unknown,
            owner_args: Vec::new(),
            owner_by_ref: false,
            built_in_owner: None,
            type_params: Vec::new(),
            bounds: HashMap::new(),
            handles: None,
            of_trait: false,
            trait_name: None,
            trait_home: Home::Unknown,
            is_provided: false,
            lowered: false,
            nameless: true,
            is_contract: false,
            with_args: None,
            is_parsed_function: false,
            raw_at: None,
            expanded_from: expanded_from.cloned(),
            unexpanded: None,
        }
    }

    fn value(&self, name: &impl Spanned, value: &impl Spanned) -> Placed<'static> {
        let body = format!("{{ {} }}", self.slice(value.span()));
        let name = Word::from_source(&self.slice(name.span()));
        let mut placed = self.code(name, body, value.span());
        // The `{ ` added above is not in the source text.
        placed.raw_at = value.span().byte_range().start.checked_sub(2);
        placed
    }

    /// A macro call that is the whole `item`.
    fn call(&self, call: &syn::Macro, item: &impl Spanned) -> Placed<'static> {
        let mut placed = self.value(&call.path, item);
        let bang = call.bang_token.span.byte_range().start;
        // After the `{ ` added above.
        placed.unexpanded = Some(bang + 2 - item.span().byte_range().start);
        placed
    }

    /// A function. Of its attributes it keeps the [opt-outs](crate::domain::opt_out): the other
    /// rules of attributes do not apply to Rust that rsfx passes through.
    fn method(
        &self,
        attrs: &[syn::Attribute],
        vis: &syn::Visibility,
        sig: &syn::Signature,
        block: &syn::Block,
    ) -> Placed<'static> {
        let body = block.brace_token.span.join();
        let mut placed = self.code(Word::of(&sig.ident), self.slice(body), body);
        placed.nameless = false;
        placed.raw_at = Some(body.byte_range().start);
        let func = placed.func.to_mut();
        let opt_outs = attrs.iter().filter(|attr| is_opt_out(attr));
        func.attrs = opt_outs
            .map(|attr| Attr {
                text: self.slice(attr.span()),
                span: Span::new(self.line + attr.span().start().line - 1),
                is_inner: false,
            })
            .collect();
        func.visibility = visibility_of(vis);
        func.span = Span::new(self.line + sig.ident.span().start().line - 1);
        func.head_span = func.span;
        func.params = self.slice(sig.paren_token.span.join());
        if let (Some(lt), Some(gt)) = (&sig.generics.lt_token, &sig.generics.gt_token) {
            let (start, end) = (lt.span().byte_range().start, gt.span().byte_range().end);
            func.generics = self.text[start..end].to_string();
        }
        if let syn::ReturnType::Type(_, ty) = &sig.output {
            let bounds = sig.generics.where_clause.as_ref();
            let bounds = bounds.map_or_else(String::new, |bounds| self.slice(bounds.span()));
            func.return_type = Some(format!("{} {bounds}", self.slice(ty.span())));
        }
        placed
    }
}

/// The macro whose expansion contains the code at `span` in the text of a block.
pub fn macro_at(members_from: &[MemberExpansion], span: proc_macro2::Span) -> Option<&Word> {
    let mut all = members_from.iter();
    let found = all.find(|one| one.range.contains(&span.byte_range().start));
    found.map(|one| &one.name)
}

/// The contracts of a function, as code. They run when it is called and when it returns, and have
/// no effect.
fn contracts_of<'a>(placed: &Placed<'a>) -> Vec<Placed<'a>> {
    let contracts = placed.func.contracts.iter();
    contracts
        .zip(contracts_with_args(placed))
        .map(|(contract, with_args)| {
            let raw = RawCode {
                text: "",
                line: contract.span.line,
                module: &placed.module,
                members_from: &[],
            };
            let body = format!("{{ {} }}", contract.expr_without_old());
            let mut code = raw.code(
                placed.func.name.clone(),
                body,
                proc_macro2::Span::call_site(),
            );
            code.func.to_mut().span = contract.span;
            code.func.to_mut().body_span = contract.span;
            code.is_contract = true;
            let calls_macro = code.func.body.contains('!');
            code.with_args = calls_macro.then(|| Box::new(with_args));
            code
        })
        .collect()
}

/// The contracts of a function as code that takes the function's parameters, and `result`.
pub fn contracts_with_args<'a>(placed: &Placed<'a>) -> Vec<Placed<'a>> {
    let func = &*placed.func;
    // A `where` clause may follow the type.
    let given = func.return_type.as_deref().and_then(|text| {
        let first = |input: ParseStream<'_>| {
            let ty: syn::Type = input.parse()?;
            input.parse::<TokenStream>()?;
            Ok(ty)
        };
        first.parse_str(text).ok()
    });
    let given = given.map_or_else(|| "()".to_string(), |ty| ty.to_token_stream().to_string());
    let params = func.params.trim();
    let params = params.strip_suffix(')').unwrap_or(params).trim_end();
    let comma = if params.ends_with(['(', ',']) {
        ""
    } else {
        ","
    };
    let of = |contract: &Contract| {
        let mut code = placed.clone();
        code.is_contract = true;
        let func = code.func.to_mut();
        // `requires` cannot refer to `result`, which does not exist yet.
        if contract.kind != ContractKind::Requires {
            func.params = format!("{params}{comma} result: {given})");
        }
        func.body = format!("{{ {} }}", contract.expr_without_old());
        (func.span, func.body_span) = (contract.span, contract.span);
        func.contracts.clear();
        code
    };
    func.contracts.iter().map(of).collect()
}

/// Collects every identifier among some tokens.
pub fn idents_of(tokens: TokenStream, names: &mut Vec<Word>) {
    for token in tokens {
        match token {
            TokenTree::Group(group) => idents_of(group.stream(), names),
            TokenTree::Ident(ident) => names.push(Word::of(&ident)),
            _ => {}
        }
    }
}

/// The trait bounding each type parameter, inline or in the `where` clause.
pub fn bounds_of(generics: &syn::Generics) -> HashMap<Word, Ty> {
    let mut bounds = HashMap::new();
    // A parameter may have bounds inline and in the `where` clause.
    let mut add = |name: Word, ty: Ty| {
        if ty.is_known() {
            match bounds.entry(name) {
                Entry::Vacant(place) => {
                    place.insert(ty);
                }
                Entry::Occupied(mut place) => {
                    let known: &mut Ty = place.get_mut();
                    known.also.push(ty.type_ref());
                    known.also.extend(ty.also);
                }
            }
        }
    };
    for param in generics.type_params() {
        add(Word::of(&param.ident), Ty::of_bounds(&param.bounds));
    }
    for predicate in generics.where_clause.iter().flat_map(|w| &w.predicates) {
        if let syn::WherePredicate::Type(predicate) = predicate {
            let name = Ty::of(&predicate.bounded_ty).name;
            add(name, Ty::of_bounds(&predicate.bounds));
        }
    }
    bounds
}

/// The head of a function as Rust (a `where` clause follows the return type).
pub fn head_of(func: &FnDecl) -> String {
    let ret = func.return_type.as_deref().unwrap_or("()");
    format!("fn f{}{} -> {ret} {{}}", func.generics, func.params)
}

fn has_fn_trait_bound<'a>(bounds: impl IntoIterator<Item = &'a syn::TypeParamBound>) -> bool {
    bounds.into_iter().any(|bound| match bound {
        syn::TypeParamBound::Trait(bound) => {
            bound.path.segments.last().is_some_and(|last| {
                matches!(Word::of(&last.ident).key(), "Fn" | "FnMut" | "FnOnce")
            })
        }
        _ => false,
    })
}

fn closure_type_params_of(generics: &syn::Generics) -> BTreeSet<Word> {
    let mut set = BTreeSet::new();
    for param in generics.type_params() {
        if has_fn_trait_bound(&param.bounds) {
            set.insert(Word::of(&param.ident));
        }
    }
    for predicate in generics.where_clause.iter().flat_map(|w| &w.predicates) {
        if let syn::WherePredicate::Type(predicate) = predicate
            && let syn::Type::Path(path) = &predicate.bounded_ty
            && let Some(ident) = path.path.get_ident()
            && has_fn_trait_bound(&predicate.bounds)
        {
            set.insert(Word::of(ident));
        }
    }
    set
}

pub fn params_of(func: &FnDecl) -> Params {
    let text = head_of(func);
    let mut params = Params {
        receiver: Receiver::None,
        changes_self: false,
        typed: Vec::new(),
        type_params: Vec::new(),
        bounds: HashMap::new(),
        closure_type_params: BTreeSet::new(),
    };
    if let Ok(parsed) = syn::parse_str::<syn::ItemFn>(&text) {
        params.type_params = type_params(&parsed.sig.generics);
        params.bounds = bounds_of(&parsed.sig.generics);
        params.closure_type_params = closure_type_params_of(&parsed.sig.generics);
        for input in parsed.sig.inputs {
            match input {
                syn::FnArg::Receiver(this) => {
                    params.changes_self = match &*this.ty {
                        syn::Type::Reference(ty) => ty.mutability.is_some(),
                        _ => false,
                    };
                    let by_ref = this.reference.is_some() || Ty::of(&this.ty).by_ref;
                    params.receiver = if by_ref {
                        Receiver::Ref
                    } else {
                        Receiver::Value
                    };
                }
                syn::FnArg::Typed(param) => params.typed.push(param),
            }
        }
    }
    params
}
