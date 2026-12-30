//! Expansion of the program's own `macro_rules!` into items: `id!(Key);` may expand to a type and
//! its `impl`s.
//!
//! [`expanded`] returns the program with each call replaced by its expansion, and the [`Macros`]
//! of the program. [`Symbols::of`](crate::domain::symbols::Symbols::of) reads its names from the
//! expanded program. The effect check, `#[no_alloc]`, the proofs
//! ([`verus_lower`](crate::domain::verus_lower)) and the value generators of `rsfx test`
//! ([`own_types`](crate::domain::own_types)) analyze the expanded code too.
//!
//! A call is expanded in item position in a module, and in member position in an `impl`, a `trait`
//! or an `extern` block.
//!
//! ## Name resolution
//!
//! ```text
//! the items, in order --> `macro_rules! m` --> `m` enters textual scope
//!                     --> `mod { .. }` ----> its macros leave scope at its `}`,
//!                     |                      except those of a `#[macro_use] mod`
//!                     --> `m!(..);` -------> the last `m` in scope; the items of the
//!                                            expansion are processed in the same way
//!                     --> `a::m!(..);` ----> the last `m` that the module `a` defines
//! ```
//!
//! The module of a path is resolved from the module of the call. If that module defines no `m` and
//! the path starts with none of `crate`, `self` and `super`, a `use` may have imported the module:
//! the result is the last `m` of the modules whose paths end with the path.
//!
//! If none of these finds a macro (`#[macro_export]`, a `use` of the macro), the result is the last
//! `m` defined anywhere. All of this also applies to a macro that another macro expands to: the
//! program is expanded again as long as that finds more macros (at most `MAX_ROUNDS` times), so a
//! call may precede the call that defines its macro.
//!
//! A call in a function body is resolved with the names in scope at the end of its module. A call
//! inside a macro is resolved with the names in scope where that macro is called, as in rustc.
//!
//! ## What is not expanded
//!
//! A call nested deeper than `MAX_DEPTH`, as in a recursive macro, stays unexpanded. If one call
//! written in the program leads to more than `MAX_CALLS` calls, none of it is expanded.
//!
//! ## Differences from rustc
//!
//! * A macro that a `use` renames (`use a::say as shout;`) is not found by the new name.
//! * If a module redefines a macro after a function, a call in the body of that function resolves
//!   to the later definition.
//! * A `#[cfg(..)]` inside an expansion is not evaluated: every item it gates is treated as
//!   present. Put the attribute on the call.
//! * Macro hygiene is not implemented: a local of the rule and an identifier passed in by the call
//!   are the same name here if they are spelled alike (`h!(t)` for a rule that has a `let t`). A
//!   correct program may be rejected for it. Rename the local in the rule.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::ops::Range;

use proc_macro2::{Delimiter, Group, Ident, Literal, TokenStream, TokenTree};
use quote::ToTokens;
use syn::parse::{Parse, ParseStream, Parser};
use syn::spanned::Spanned;

use crate::domain::ast::{
    EffectTraitDecl, Item, ModuleContract, Program, RawMember, Span, Visibility,
};
use crate::domain::symbols::{module_at, names_of, submodule};

/// The maximum depth of nested macro expansion.
const MAX_DEPTH: usize = 8;

/// The maximum number of calls expanded for one call written in the program, that one included: a
/// macro that calls itself more than once multiplies the calls at each level of recursion.
const MAX_CALLS: usize = 10_000;

/// The maximum number of times a program is expanded to find the macros that macros define.
const MAX_ROUNDS: usize = 8;

/// Whether the macro quotes its input tokens: they are not code of this program.
pub fn is_quote(name: &str) -> bool {
    matches!(
        name,
        "quote" | "quote_spanned" | "parse_quote" | "parse_quote_spanned" | "stringify"
    )
}

/// The result of [`expanded`].
pub struct Expanded<'a> {
    /// The program with each macro call replaced by the items it expands to.
    pub program: Cow<'a, Program>,
    /// The macros of the program, to resolve a call in a function body.
    pub macros: Macros,
}

/// The `macro_rules!` of a program, and the one each name resolves to in each module.
#[derive(Default)]
pub struct Macros {
    /// The rules of each name in scope at the end of each module.
    at_end: HashMap<String, BTreeMap<String, TokenStream>>,
    /// Every definition of each name, with its module, in program order.
    all: BTreeMap<String, Vec<(String, TokenStream)>>,
}

/// A `macro_rules!`, from the source or from an expansion, with its module.
struct MacroDef {
    module: String,
    name: String,
    rules: TokenStream,
}

impl Macros {
    fn new(at_end: HashMap<String, BTreeMap<String, TokenStream>>, found: Vec<MacroDef>) -> Self {
        let mut all: BTreeMap<String, Vec<(String, TokenStream)>> = BTreeMap::new();
        for one in found {
            all.entry(one.name)
                .or_default()
                .push((one.module, one.rules));
        }
        Self { at_end, all }
    }

    /// Returns the rules of the macro that `path` resolves to in a function body of `module`
    /// (`None`: the program defines no macro of its last name). `$crate` is written as `crate`.
    pub fn rules(&self, path: &[String], module: &str) -> Option<&TokenStream> {
        self.look_up(path, module, |name| self.at_end.get(module)?.get(name))
    }

    /// Like [`Self::rules`], where `in_scope` looks up a name in the textual scope of the call.
    fn look_up<'a>(
        &'a self,
        path: &[String],
        module: &str,
        in_scope: impl FnOnce(&str) -> Option<&'a TokenStream>,
    ) -> Option<&'a TokenStream> {
        let (name, modules) = path.split_last()?;
        let found = match modules.first() {
            None => in_scope(name),
            Some(first) => {
                let target = module_at(modules, module);
                let in_target = self.last(name, |of| of == target);
                match first.as_str() {
                    "crate" | "self" | "super" => in_target,
                    _ => in_target.or_else(|| {
                        let suffix = format!("::{}", modules.join("::"));
                        self.last(name, |of| format!("::{of}").ends_with(&suffix))
                    }),
                }
            }
        };
        found.or_else(|| self.last(name, |_| true))
    }

    /// Returns the last macro named `name` among the modules that `accepts` accepts.
    fn last(&self, name: &str, accepts: impl Fn(&str) -> bool) -> Option<&TokenStream> {
        let mut all = self.all.get(name)?.iter().rev();
        let found = all.find(|(module, _)| accepts(module));
        found.map(|(_, rules)| rules)
    }
}

/// Collects the macros defined in the source, before any call is expanded.
fn collect_source_macros(program: &Program, module: &str, found: &mut Vec<MacroDef>) {
    for item in &program.items {
        match item {
            Item::ModInline { name, program, .. } => {
                collect_source_macros(program, &submodule(module, name), found);
            }
            Item::RawRust { text, .. } => {
                let items = items_in(text);
                found.extend(items.iter().filter_map(|item| macro_def(item, module)));
            }
            _ => {}
        }
    }
}

/// Returns the macro that an item defines, if it is a `macro_rules!`.
fn macro_def(item: &syn::Item, module: &str) -> Option<MacroDef> {
    let syn::Item::Macro(item) = item else {
        return None;
    };
    Some(MacroDef {
        module: module.to_string(),
        name: item.ident.as_ref()?.to_string(),
        rules: item.mac.tokens.clone(),
    })
}

/// Parses the items of raw Rust that may contain a macro. The check of the code reports a parse
/// error.
fn items_in(text: &str) -> Vec<syn::Item> {
    if !text.contains('!') {
        return Vec::new();
    }
    let parsed = syn::parse_str::<syn::File>(text);
    parsed.map(|file| file.items).unwrap_or_default()
}

/// Returns the program with its macro calls expanded, and its macros. A call that cannot be
/// expanded stays. Expanded code is attributed to the line of the call.
pub fn expanded(program: &Program) -> Expanded<'_> {
    let mut known = Vec::new();
    collect_source_macros(program, "", &mut known);
    if known.is_empty() {
        return Expanded {
            program: Cow::Borrowed(program),
            macros: Macros::default(),
        };
    }
    let mut round = 1;
    loop {
        let count = known.len();
        let mut walk = Walk {
            names: Vec::new(),
            known: Macros::new(HashMap::new(), known),
            found: Vec::new(),
            ends: Vec::new(),
            calls: 0,
        };
        let result = walk.program(program, "");
        walk.leave(String::new(), 0, "");
        // If a macro defined another one, a call that precedes it was expanded without that one.
        if walk.found.len() <= count || round == MAX_ROUNDS {
            return Expanded {
                program: Cow::Owned(result),
                macros: Macros::new(walk.ends.into_iter().collect(), walk.found),
            };
        }
        known = walk.found;
        round += 1;
    }
}

/// Traverses a program in source order, which is how rustc scopes `macro_rules!` textually.
struct Walk {
    /// The macros in textual scope: a later one shadows an earlier one of the same name.
    names: Vec<(String, TokenStream)>,
    /// The macros known before this pass.
    known: Macros,
    /// The definitions found so far, in the source and in expansions.
    found: Vec<MacroDef>,
    /// The names in scope at the end of each module traversed so far.
    ends: Vec<(String, BTreeMap<String, TokenStream>)>,
    /// The number of calls expanded for the current call written in the program.
    calls: usize,
}

/// A member of an `impl`, a `trait` or an `extern` block.
trait Member: Parse + ToTokens {
    /// Returns the macro call, if this member is one (`None`: it is an ordinary member).
    fn call(&self) -> Option<&syn::Macro>;
}

impl Member for syn::ImplItem {
    fn call(&self) -> Option<&syn::Macro> {
        match self {
            Self::Macro(item) => Some(&item.mac),
            _ => None,
        }
    }
}

impl Member for syn::TraitItem {
    fn call(&self) -> Option<&syn::Macro> {
        match self {
            Self::Macro(item) => Some(&item.mac),
            _ => None,
        }
    }
}

impl Member for syn::ForeignItem {
    fn call(&self) -> Option<&syn::Macro> {
        match self {
            Self::Macro(item) => Some(&item.mac),
            _ => None,
        }
    }
}

/// A byte range of a text, and its replacement.
type Edit = (Range<usize>, String);

/// The call site that an expansion is attributed to.
#[derive(Clone, Copy)]
struct CallSite<'a> {
    module: &'a str,
    /// The name of the macro of the outermost call.
    outermost: &'a str,
    span: Span,
}

impl Walk {
    fn program(&mut self, program: &Program, module: &str) -> Program {
        let mut items = Vec::new();
        for item in &program.items {
            match item {
                Item::ModInline {
                    docs,
                    attrs,
                    visibility,
                    name,
                    contract,
                    program,
                    span,
                } => {
                    let inner = submodule(module, name);
                    let mark = self.names.len();
                    let program = self.program(program, &inner);
                    self.leave(inner, mark, attrs);
                    items.push(Item::ModInline {
                        docs: docs.clone(),
                        attrs: attrs.clone(),
                        visibility: visibility.clone(),
                        name: name.clone(),
                        contract: contract.clone(),
                        program,
                        span: *span,
                    });
                }
                Item::RawRust { text, span, .. } => {
                    let read = items_in(text);
                    if let [syn::Item::Macro(call)] = read.as_slice()
                        && let Some(mut expansion) = self.expand_item_call(call, module, *span)
                    {
                        items.append(&mut expansion);
                        continue;
                    }
                    read.iter().for_each(|one| self.define(one, module));
                    let mut item = item.clone();
                    if let Item::RawRust { text, .. } = &mut item {
                        self.expand_in_blocks(text, &read, module);
                    }
                    items.push(item);
                }
                Item::ImplBlock(block) => {
                    let mut block = block.clone();
                    let members = block.raw_items.into_iter();
                    block.raw_items = members.map(|one| self.member(one, module)).collect();
                    items.push(Item::ImplBlock(block));
                }
                Item::EffectTrait(decl) => {
                    items.push(Item::EffectTrait(self.effect_trait(decl.clone(), module)));
                }
                _ => items.push(item.clone()),
            }
        }
        Program {
            file: program.file.clone(),
            items,
            mocks: program.mocks.clone(),
            shadowed_effects: program.shadowed_effects.clone(),
        }
    }

    /// Records the names in scope at the end of a module. The macros it defined go out of scope,
    /// unless it is a `#[macro_use] mod`.
    fn leave(&mut self, module: String, mark: usize, attrs: &str) {
        let names = self.names.iter().cloned().collect();
        self.ends.push((module, names));
        if !is_macro_use(attrs) {
            self.names.truncate(mark);
        }
    }

    /// Adds the macro that an item defines, if it is a `macro_rules!`.
    fn define(&mut self, item: &syn::Item, module: &str) {
        if let Some(one) = macro_def(item, module) {
            self.names.push((one.name.clone(), one.rules.clone()));
            self.found.push(one);
        }
    }

    /// Runs the expansion of a call written in the program. If it leads to too many calls, it is
    /// rejected, and everything recorded during it is discarded.
    fn expand_outermost<T>(
        &mut self,
        expand_call: impl FnOnce(&mut Self) -> Option<T>,
    ) -> Option<T> {
        let (names, found, ends) = (self.names.len(), self.found.len(), self.ends.len());
        self.calls = 0;
        let result = expand_call(self).filter(|_| self.calls <= MAX_CALLS);
        if result.is_none() {
            self.names.truncate(names);
            self.found.truncate(found);
            self.ends.truncate(ends);
        }
        result
    }

    /// Expands a call (`None`: it calls no macro of the program, or cannot be expanded).
    fn expansion(&mut self, call: &syn::Macro, module: &str, depth: usize) -> Option<TokenStream> {
        if depth >= MAX_DEPTH {
            return None;
        }
        let in_scope = |name: &str| {
            let mut names = self.names.iter().rev();
            names.find(|(of, _)| of == name).map(|(_, rules)| rules)
        };
        let rules = self
            .known
            .look_up(&names_of(&call.path), module, in_scope)?;
        let rules = rules.clone();
        self.calls += 1;
        if self.calls > MAX_CALLS {
            return None;
        }
        expand(rules, call.tokens.clone())
    }

    /// Expands a call in item position into items, as [`Walk::expansion`].
    fn expand_items(
        &mut self,
        call: &syn::ItemMacro,
        module: &str,
        depth: usize,
    ) -> Option<Vec<syn::Item>> {
        if call.ident.is_some() {
            return None;
        }
        let tokens = self.expansion(&call.mac, module, depth)?;
        Some(syn::parse2::<syn::File>(tokens).ok()?.items)
    }

    /// Expands a call written in item position in a module into the items of the program.
    fn expand_item_call(
        &mut self,
        call: &syn::ItemMacro,
        module: &str,
        span: Span,
    ) -> Option<Vec<Item>> {
        let outermost = name_of(&call.mac);
        let site = CallSite {
            module,
            outermost: &outermost,
            span,
        };
        self.expand_outermost(|walk| {
            let expansion = walk.expand_items(call, module, 0)?;
            let mut items = Vec::new();
            walk.add_expansion(expansion, site, 1, &mut items);
            Some(items)
        })
    }

    /// Expands a call in member position into members, as [`Walk::expansion`].
    fn expand_members<T: Member>(
        &mut self,
        call: &syn::Macro,
        module: &str,
        depth: usize,
    ) -> Option<Vec<T>> {
        let tokens = self.expansion(call, module, depth)?;
        let all = |input: ParseStream<'_>| -> syn::Result<Vec<T>> {
            let mut all = Vec::new();
            while !input.is_empty() {
                all.push(input.parse::<T>()?);
            }
            Ok(all)
        };
        let expansion = all.parse2(tokens).ok()?;
        Some(self.members(expansion, module, depth + 1))
    }

    /// Returns the members with each macro call replaced by its expansion.
    fn members<T: Member>(&mut self, members: Vec<T>, module: &str, depth: usize) -> Vec<T> {
        let mut all = Vec::new();
        for member in members {
            let call = member.call();
            match call.and_then(|call| self.expand_members::<T>(call, module, depth)) {
                Some(expansion) => all.extend(expansion),
                None => all.push(member),
            }
        }
        all
    }

    /// Expands the calls among the members of an item that comes from an expansion.
    fn expand_member_calls(&mut self, item: syn::Item, module: &str, depth: usize) -> syn::Item {
        match item {
            syn::Item::Impl(mut block) => {
                block.items = self.members(block.items, module, depth);
                syn::Item::Impl(block)
            }
            syn::Item::Trait(mut decl) => {
                decl.items = self.members(decl.items, module, depth);
                syn::Item::Trait(decl)
            }
            syn::Item::ForeignMod(mut block) => {
                block.items = self.members(block.items, module, depth);
                syn::Item::ForeignMod(block)
            }
            item => item,
        }
    }

    /// Returns a raw member of an `impl`, or its expansion if it is a macro call.
    fn member(&mut self, member: RawMember, module: &str) -> RawMember {
        let Ok(call) = syn::parse_str::<syn::ImplItemMacro>(&member.text) else {
            return member;
        };
        let expansion = self
            .expand_outermost(|walk| walk.expand_members::<syn::ImplItem>(&call.mac, module, 0));
        match expansion {
            Some(members) => RawMember {
                docs: Vec::new(),
                text: one_line_text(&members),
                expanded_from: Some(name_of(&call.mac)),
                span: member.span,
            },
            None => member,
        }
    }

    /// Replaces the calls among the members of the blocks in a text with their expansions. The
    /// text after each call stays on its line.
    fn expand_in_blocks(
        &mut self,
        text: &mut String,
        items: &[syn::Item],
        module: &str,
    ) -> Vec<Edit> {
        let mut edits = Vec::new();
        for item in items {
            match item {
                syn::Item::Impl(block) => {
                    self.expand_in_block(&block.items, text, module, &mut edits);
                }
                syn::Item::Trait(decl) => {
                    self.expand_in_block(&decl.items, text, module, &mut edits)
                }
                syn::Item::ForeignMod(block) => {
                    self.expand_in_block(&block.items, text, module, &mut edits);
                }
                _ => {}
            }
        }
        // Apply the last edit first, so that the ranges of the others stay valid.
        for (at, replacement) in edits.iter().rev() {
            text.replace_range(at.clone(), replacement);
        }
        edits
    }

    fn expand_in_block<T: Member>(
        &mut self,
        members: &[T],
        text: &str,
        module: &str,
        edits: &mut Vec<Edit>,
    ) {
        for member in members {
            let Some(call) = member.call() else { continue };
            let expansion = self.expand_outermost(|walk| walk.expand_members::<T>(call, module, 0));
            if let Some(expansion) = expansion {
                let at = member.span().byte_range();
                let breaks = text[at.clone()].matches('\n').count();
                edits.push((at, one_line_text(&expansion) + &"\n".repeat(breaks)));
            }
        }
    }

    /// Expands the calls among the members of the trait of an effect.
    fn effect_trait(&mut self, mut decl: EffectTraitDecl, module: &str) -> EffectTraitDecl {
        let read = items_in(&decl.raw_trait);
        let edits = self.expand_in_blocks(&mut decl.raw_trait, &read, module);
        let moved = |at: usize| {
            let before = edits.iter().filter(|(range, _)| range.end <= at);
            before.fold(at, |at, (range, replacement)| {
                at + replacement.len() - range.len()
            })
        };
        for method in &mut decl.methods {
            method.params_end = moved(method.params_end);
            if let Some(body) = &mut method.body_range {
                *body = moved(body.start)..moved(body.end);
            }
        }
        decl
    }

    /// Adds the items of an expansion to `items`.
    fn add_expansion(
        &mut self,
        expansion: Vec<syn::Item>,
        site: CallSite<'_>,
        depth: usize,
        items: &mut Vec<Item>,
    ) {
        let mut rest = TokenStream::new();
        self.add_expanded_items(expansion, site, depth, &mut rest, items);
        push_raw_rust(rest, site, items);
    }

    /// An expanded `mod` becomes a module of the program. The other items are raw Rust, collected
    /// in `rest`.
    fn add_expanded_items(
        &mut self,
        expansion: Vec<syn::Item>,
        site: CallSite<'_>,
        depth: usize,
        rest: &mut TokenStream,
        items: &mut Vec<Item>,
    ) {
        for item in expansion {
            match item {
                syn::Item::Mod(syn::ItemMod {
                    attrs,
                    vis,
                    ident,
                    content: Some((_, inner)),
                    ..
                }) => {
                    push_raw_rust(std::mem::take(rest), site, items);
                    let name = ident.to_string();
                    let module = submodule(site.module, &name);
                    let attrs = outer_text(&attrs);
                    let mark = self.names.len();
                    let mut within = Vec::new();
                    let inside = CallSite {
                        module: &module,
                        outermost: site.outermost,
                        span: site.span,
                    };
                    self.add_expansion(inner, inside, depth, &mut within);
                    self.leave(module, mark, &attrs);
                    items.push(Item::ModInline {
                        docs: Vec::new(),
                        attrs,
                        visibility: visibility_of(&vis),
                        name,
                        contract: ModuleContract::default(),
                        program: Program {
                            file: None,
                            items: within,
                            mocks: Vec::new(),
                            shadowed_effects: BTreeMap::new(),
                        },
                        span: site.span,
                    });
                }
                syn::Item::Macro(inner) => match self.expand_items(&inner, site.module, depth) {
                    Some(nested) => {
                        self.add_expanded_items(nested, site, depth + 1, rest, items);
                    }
                    None => {
                        let inner = syn::Item::Macro(inner);
                        self.define(&inner, site.module);
                        inner.to_tokens(rest);
                    }
                },
                item => self
                    .expand_member_calls(item, site.module, depth)
                    .to_tokens(rest),
            }
        }
    }
}

/// The last segment of the path of a call.
fn name_of(call: &syn::Macro) -> String {
    names_of(&call.path).pop().unwrap_or_default()
}

/// Returns expanded members as one line of text.
fn one_line_text<T: Member>(members: &[T]) -> String {
    let mut tokens = TokenStream::new();
    members.iter().for_each(|one| one.to_tokens(&mut tokens));
    on_one_line(tokens).to_string()
}

/// Adds expanded raw Rust to `items`, on the line of its call.
fn push_raw_rust(tokens: TokenStream, site: CallSite<'_>, items: &mut Vec<Item>) {
    if tokens.is_empty() {
        return;
    }
    items.push(Item::RawRust {
        docs: Vec::new(),
        text: on_one_line(tokens).to_string(),
        blanked: BTreeSet::new(),
        expanded_from: Some(site.outermost.to_string()),
        span: site.span,
    });
}

/// Returns the tokens without line breaks: a literal that contains one is written with `\n`, which
/// keeps its value.
fn on_one_line(tokens: TokenStream) -> TokenStream {
    tokens
        .into_iter()
        .map(|token| match token {
            TokenTree::Group(group) => {
                let inside = on_one_line(group.stream());
                TokenTree::Group(Group::new(group.delimiter(), inside))
            }
            TokenTree::Literal(literal) if literal.to_string().contains('\n') => {
                TokenTree::Literal(escaped(literal))
            }
            token => token,
        })
        .collect()
}

fn escaped(literal: Literal) -> Literal {
    match syn::Lit::new(literal.clone()) {
        syn::Lit::Str(text) => Literal::string(&text.value()),
        syn::Lit::ByteStr(bytes) => Literal::byte_string(&bytes.value()),
        syn::Lit::CStr(text) => Literal::c_string(&text.value()),
        // No other kind of literal contains a line break.
        _ => literal,
    }
}

/// The outer attributes of an item, as [`Item::ModInline`] stores them.
fn outer_text(attrs: &[syn::Attribute]) -> String {
    let outer = attrs
        .iter()
        .filter(|attr| matches!(attr.style, syn::AttrStyle::Outer));
    let texts: Vec<String> = outer
        .map(|attr| on_one_line(attr.to_token_stream()).to_string())
        .collect();
    texts.join("\n")
}

fn is_macro_use(attrs: &str) -> bool {
    let read = syn::Attribute::parse_outer.parse_str(attrs);
    read.is_ok_and(|all| all.iter().any(|attr| attr.path().is_ident("macro_use")))
}

fn visibility_of(vis: &syn::Visibility) -> Visibility {
    match vis {
        syn::Visibility::Inherited => Visibility::Private,
        syn::Visibility::Public(_) => Visibility::Public,
        syn::Visibility::Restricted(vis) => {
            let text = vis.to_token_stream().to_string();
            Visibility::Restricted(text.trim_start_matches("pub").trim().to_string())
        }
    }
}

/// Expands `input` with the rules of a `macro_rules!`: the first rule whose matcher matches all of
/// it is used.
fn expand(rules: TokenStream, input: TokenStream) -> Option<TokenStream> {
    let rules: Vec<TokenTree> = rules.into_iter().collect();
    let input: Vec<TokenTree> = input.into_iter().collect();
    for rule in rules.split(|token| is_punct(Some(token), ';')) {
        let [
            TokenTree::Group(matcher),
            arrow,
            end,
            TokenTree::Group(transcriber),
        ] = rule
        else {
            continue;
        };
        if !is_punct(Some(arrow), '=') || !is_punct(Some(end), '>') {
            continue;
        }
        let mut bindings = Bindings::new();
        if match_parts(&parts(matcher.stream())?, &input, &mut bindings) == Some(input.len()) {
            return transcribe(&parts(transcriber.stream())?, &bindings);
        }
    }
    None
}

/// A piece of the matcher or the transcriber of a rule.
enum Part {
    Token(TokenTree),
    Group(Delimiter, Vec<Part>),
    /// `$name:kind` in a matcher, and `$name` in a transcriber (the kind is empty).
    Name(String, String),
    /// `$( .. ) , *`
    Repeat {
        inner: Vec<Part>,
        separator: Option<TokenTree>,
        operator: char,
    },
}

/// The binding of a metavariable: one fragment, or one binding per repetition of the enclosing
/// `$( .. )`.
#[derive(Clone)]
enum Value {
    One(TokenStream),
    Each(Vec<Value>),
}

type Bindings = BTreeMap<String, Value>;

fn is_punct(token: Option<&TokenTree>, ch: char) -> bool {
    matches!(token, Some(TokenTree::Punct(p)) if p.as_char() == ch)
}

fn parts(tokens: TokenStream) -> Option<Vec<Part>> {
    let tokens: Vec<TokenTree> = tokens.into_iter().collect();
    let mut all = Vec::new();
    let mut at = 0;
    while let Some(token) = tokens.get(at) {
        at += 1;
        match token {
            TokenTree::Group(group) => {
                all.push(Part::Group(group.delimiter(), parts(group.stream())?))
            }
            TokenTree::Punct(p) if p.as_char() == '$' => match tokens.get(at)? {
                TokenTree::Ident(name) => {
                    at += 1;
                    let kind = match (tokens.get(at), tokens.get(at + 1)) {
                        (Some(TokenTree::Punct(p)), Some(TokenTree::Ident(kind)))
                            if p.as_char() == ':' && is_kind(kind) =>
                        {
                            at += 2;
                            kind.to_string()
                        }
                        _ => String::new(),
                    };
                    if name == "crate" {
                        all.push(Part::Token(TokenTree::Ident(name.clone())));
                    } else {
                        all.push(Part::Name(name.to_string(), kind));
                    }
                }
                TokenTree::Group(group) => {
                    let inner = parts(group.stream())?;
                    at += 1;
                    let operator_of = |token: Option<&TokenTree>| match token {
                        Some(TokenTree::Punct(p)) if matches!(p.as_char(), '*' | '+' | '?') => {
                            Some(p.as_char())
                        }
                        _ => None,
                    };
                    let (separator, operator) = match operator_of(tokens.get(at + 1)) {
                        // `$( .. ),*`, and not `$( .. )* *`
                        Some(after)
                            if operator_of(tokens.get(at + 2)).is_some()
                                || operator_of(tokens.get(at)).is_none() =>
                        {
                            at += 2;
                            (tokens.get(at - 2).cloned(), after)
                        }
                        _ => {
                            at += 1;
                            (None, operator_of(tokens.get(at - 1))?)
                        }
                    };
                    all.push(Part::Repeat {
                        inner,
                        separator,
                        operator,
                    });
                }
                // `${count(..)}` and the like
                _ => return None,
            },
            _ => all.push(Part::Token(token.clone())),
        }
    }
    Some(all)
}

/// Whether `name` is a fragment specifier. A transcriber may have a literal `:` after a
/// metavariable (`$field: u64`).
fn is_kind(name: &Ident) -> bool {
    matches!(
        name.to_string().as_str(),
        "block"
            | "expr"
            | "ident"
            | "item"
            | "lifetime"
            | "literal"
            | "meta"
            | "pat"
            | "pat_param"
            | "path"
            | "stmt"
            | "tt"
            | "ty"
            | "vis"
    )
}

/// Matches the parts against a prefix of `tokens`, and records the bindings. Returns the number of
/// tokens matched.
fn match_parts(parts: &[Part], tokens: &[TokenTree], bindings: &mut Bindings) -> Option<usize> {
    let mut at = 0;
    for part in parts {
        let rest = &tokens[at..];
        at += match part {
            Part::Token(token) => (rest.first()?.to_string() == token.to_string()).then_some(1)?,
            Part::Group(delimiter, inner) => {
                let TokenTree::Group(group) = rest.first()? else {
                    return None;
                };
                let within: Vec<TokenTree> = group.stream().into_iter().collect();
                let all = group.delimiter() == *delimiter
                    && match_parts(inner, &within, bindings)? == within.len();
                all.then_some(1)?
            }
            Part::Name(name, kind) => {
                let count = fragment(kind, rest)?;
                bindings.insert(
                    name.clone(),
                    Value::One(rest[..count].iter().cloned().collect()),
                );
                count
            }
            Part::Repeat {
                inner,
                separator,
                operator,
            } => {
                let mut matched = 0;
                let mut repetitions = Vec::new();
                loop {
                    let skip = usize::from(separator.is_some() && !repetitions.is_empty());
                    let separated = skip == 0 || is_separator(part, rest.get(matched));
                    let mut repetition = Bindings::new();
                    let next = rest.get(matched + skip..).filter(|_| separated);
                    match next.and_then(|next| match_parts(inner, next, &mut repetition)) {
                        Some(count) if count > 0 => matched += skip + count,
                        _ => break,
                    }
                    repetitions.push(repetition);
                    if *operator == '?' {
                        break;
                    }
                }
                if *operator == '+' && repetitions.is_empty() {
                    return None;
                }
                let mut names = Vec::new();
                names_in(inner, &mut names);
                for name in names {
                    let each = repetitions
                        .iter()
                        .filter_map(|repetition| repetition.get(&name).cloned())
                        .collect();
                    bindings.insert(name, Value::Each(each));
                }
                matched
            }
        };
    }
    Some(at)
}

fn is_separator(repeat: &Part, token: Option<&TokenTree>) -> bool {
    match (repeat, token) {
        (
            Part::Repeat {
                separator: Some(separator),
                ..
            },
            Some(token),
        ) => separator.to_string() == token.to_string(),
        _ => false,
    }
}

fn names_in(parts: &[Part], names: &mut Vec<String>) {
    for part in parts {
        match part {
            Part::Token(_) => {}
            Part::Name(name, _) => names.push(name.clone()),
            Part::Group(_, inner) | Part::Repeat { inner, .. } => names_in(inner, names),
        }
    }
}

/// Returns the number of tokens that a fragment of this specifier matches.
fn fragment(kind: &str, tokens: &[TokenTree]) -> Option<usize> {
    fn one<T: Parse>(input: ParseStream<'_>) -> syn::Result<()> {
        input.parse::<T>().map(drop)
    }
    let parse: fn(ParseStream<'_>) -> syn::Result<()> = match kind {
        "tt" => return tokens.first().map(|_| 1),
        // Any identifier or keyword except `_`.
        "ident" => {
            return matches!(tokens.first(), Some(TokenTree::Ident(name)) if name != "_")
                .then_some(1);
        }
        "ty" => one::<syn::Type>,
        "expr" => one::<syn::Expr>,
        "literal" => one::<syn::Lit>,
        "lifetime" => one::<syn::Lifetime>,
        "vis" => one::<syn::Visibility>,
        "path" => one::<syn::TypePath>,
        "meta" => one::<syn::Meta>,
        "block" => one::<syn::Block>,
        "item" => one::<syn::Item>,
        "stmt" => one::<syn::Stmt>,
        "pat" => |input| syn::Pat::parse_multi_with_leading_vert(input).map(drop),
        "pat_param" => |input| syn::Pat::parse_single(input).map(drop),
        _ => return None,
    };
    let parser = |input: ParseStream<'_>| {
        parse(input)?;
        input.parse::<TokenStream>()
    };
    let left = parser.parse2(tokens.iter().cloned().collect()).ok()?;
    let count = tokens.len().checked_sub(left.into_iter().count())?;
    (count > 0 || kind == "vis").then_some(count)
}

/// Transcribes the parts, replacing each metavariable with its binding.
fn transcribe(parts: &[Part], bindings: &Bindings) -> Option<TokenStream> {
    let mut out = TokenStream::new();
    for part in parts {
        match part {
            Part::Token(token) => out.extend([token.clone()]),
            Part::Group(delimiter, inner) => {
                out.extend([TokenTree::Group(Group::new(
                    *delimiter,
                    transcribe(inner, bindings)?,
                ))]);
            }
            Part::Name(name, _) => match bindings.get(name)? {
                Value::One(tokens) => out.extend(tokens.clone()),
                Value::Each(_) => return None,
            },
            Part::Repeat {
                inner, separator, ..
            } => {
                let mut names = Vec::new();
                names_in(inner, &mut names);
                let each: Vec<(&String, &Vec<Value>)> = names
                    .iter()
                    .filter_map(|name| match bindings.get(name) {
                        Some(Value::Each(each)) => Some((name, each)),
                        _ => None,
                    })
                    .collect();
                let count = each.first()?.1.len();
                for repetition in 0..count {
                    let mut here = bindings.clone();
                    for (name, each) in &each {
                        here.insert((*name).clone(), each.get(repetition)?.clone());
                    }
                    if repetition > 0 {
                        out.extend(separator.clone());
                    }
                    out.extend(transcribe(inner, &here)?);
                }
            }
        }
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::parser::parse_program;

    fn rules_of(macros: &Macros, path: &str, module: &str) -> Option<String> {
        let path: Vec<String> = path.split("::").map(str::to_string).collect();
        let rules = macros.rules(&path, module)?;
        Some(rules.to_string().replace(' ', ""))
    }

    /// The raw Rust items at the root, each with the macro it was expanded from.
    fn raw_rust(program: &Program) -> Vec<(&str, Option<&str>)> {
        let items = program.items.iter();
        items
            .filter_map(|item| match item {
                Item::RawRust {
                    text,
                    expanded_from,
                    ..
                } => Some((text.as_str(), expanded_from.as_deref())),
                _ => None,
            })
            .collect()
    }

    #[test]
    fn a_name_is_known_from_its_definition_to_the_end_of_its_module() {
        let program = parse_program(
            "macro_rules! a { () => { struct Root; }; }\n\
             macro_rules! b { () => { struct Before; }; }\n\
             macro_rules! c { () => { struct Around; }; }\n\
             mod one { macro_rules! a { () => { struct One; }; } }\n\
             mod two {}\n\
             #[macro_use]\n\
             mod three { macro_rules! b { () => { struct Used; }; } }\n\
             mod five { macro_rules! b { () => { struct Elsewhere; }; } }\n\
             mod four {\n\
             macro_rules! c { () => { struct Inside; }; }\n\
             macro_rules! d { () => { struct Only; }; }\n\
             }\n\
             macro_rules! outer { () => { macro_rules! made { () => { struct Made; }; } }; }\n\
             outer!();\n",
        )
        .unwrap();
        let macros = expanded(&program).macros;
        let is = |name: &str, module: &str, of: &str| {
            let rules = rules_of(&macros, name, module).unwrap_or_default();
            assert!(rules.contains(of), "{name} in `{module}`: {rules}");
        };
        is("a", "one", "One");
        is("a", "two", "Root");
        is("a", "", "Root");
        is("b", "", "Used");
        is("c", "", "Around");
        is("c", "four", "Inside");
        is("made", "", "Made");
        is("d", "", "Only");
        assert_eq!(rules_of(&macros, "none", ""), None);
    }

    #[test]
    fn a_path_resolves_to_the_macro_of_its_module() {
        let program = parse_program(
            "macro_rules! m { () => { struct Root; }; }\n\
             mod a {\n\
             macro_rules! m { () => { struct A; }; }\n\
             mod low { macro_rules! m { () => { struct LowOfA; }; } }\n\
             }\n\
             mod b {\n\
             macro_rules! outer { () => { macro_rules! made { () => { struct Made; }; } }; }\n\
             outer!();\n\
             macro_rules! m { () => { struct B; }; }\n\
             }\n\
             mod last { macro_rules! m { () => { struct Last; }; } }\n",
        )
        .unwrap();
        let macros = expanded(&program).macros;
        for (path, module, of) in [
            ("m", "b", "B"),
            ("crate::m", "b", "Root"),
            ("crate::a::m", "b", "A"),
            ("self::m", "b", "B"),
            ("super::m", "b", "Root"),
            ("super::a::m", "b", "A"),
            ("super::m", "a::low", "A"),
            // A submodule of the calling module, or else a module that a `use` may have imported.
            ("low::m", "a", "LowOfA"),
            ("a::m", "b", "A"),
            ("low::m", "b", "LowOfA"),
            ("crate::b::made", "a", "Made"),
            // A call of a `#[macro_export]` macro: the named module does not define it.
            ("crate::made", "a", "Made"),
            ("crate::a::low::none::m", "b", "Last"),
        ] {
            let rules = rules_of(&macros, path, module).unwrap_or_default();
            let of = format!("struct{of};");
            assert!(rules.contains(&of), "{path} in `{module}`: {rules}");
        }
        assert_eq!(rules_of(&macros, "crate::a::none", "a"), None);
    }

    #[test]
    fn a_call_may_precede_the_expansion_that_defines_its_macro() {
        let program = parse_program(
            "mod b { crate::a::inner!(); }\n\
             mod a {\n\
             macro_rules! outer { () => { macro_rules! inner { () => { struct T; }; } }; }\n\
             outer!();\n\
             }\n",
        )
        .unwrap();
        let result = expanded(&program).program;
        let Item::ModInline { program: b, .. } = &result.items[0] else {
            panic!("{result:?}");
        };
        assert_eq!(raw_rust(b), [("struct T ;", Some("inner"))]);
    }

    #[test]
    fn a_recursive_macro_is_expanded_only_to_the_maximum_depth() {
        let program = parse_program(
            "macro_rules! m { () => {}; ($n:ident $($r:tt)*) => { struct $n; m!($($r)*); }; }\n\
             m!(A B C D E F G H I J);\n",
        )
        .unwrap();
        let result = expanded(&program).program;
        let (text, by) = raw_rust(&result).last().copied().unwrap();
        assert_eq!(by, Some("m"));
        assert!(text.contains("struct H ;"), "{text}");
        assert!(!text.contains("struct I ;"), "{text}");
    }

    #[test]
    fn a_call_that_leads_to_too_many_calls_is_not_expanded() {
        // Each level of recursion expands to `calls` calls of the next.
        let of = |calls: usize| {
            let calls = "m!($($t)* a);".repeat(calls);
            parse_program(&format!(
                "macro_rules! m {{ ($($t:tt)*) => {{ {calls} }}; }}\n\
                 macro_rules! all {{ () => {{\n\
                 macro_rules! inside {{ () => {{}}; }}\n\
                 mod made {{}}\n\
                 m!();\n\
                 }}; }}\n\
                 all!();\n\
                 struct Behind;\n"
            ))
            .unwrap()
        };
        let program = of(6);
        let Expanded {
            program: result,
            macros,
        } = expanded(&program);
        // The program is unchanged, and nothing found during the expansion is kept.
        assert_eq!(*result, program);
        assert_eq!(rules_of(&macros, "inside", ""), None);
        assert_eq!(macros.at_end.len(), 1);

        let program = of(2);
        let Expanded {
            program: result,
            macros,
        } = expanded(&program);
        assert!(result.items.len() > program.items.len());
        assert!(rules_of(&macros, "inside", "").is_some());
    }

    #[test]
    fn a_call_in_member_position_is_replaced_by_its_expansion_and_moves_no_line() {
        let program = parse_program(
            "macro_rules! one { ($n:ident) => { fn $n() {} }; }\n\
             macro_rules! two { ($a:ident $b:ident) => { one!($a); one!($b); }; }\n\
             macro_rules! foreign { () => { safe fn abs(n: i32) -> i32; }; }\n\
             macro_rules! block { () => { impl T { one!(e); } }; }\n\
             trait S {\n\
             two!(\n\
             a\n\
             b\n\
             );\n\
             fn c();\n\
             }\n\
             unsafe extern \"C\" { foreign!(); }\n\
             block!();\n\
             impl T { two!(f g); other::three!(h); }\n",
        )
        .unwrap();
        let result = expanded(&program).program;
        let passed = raw_rust(&result);
        let texts: Vec<(&str, Option<&str>)> = passed[passed.len() - 3..].to_vec();
        assert_eq!(
            texts,
            [
                ("trait S {\nfn a () { } fn b () { }\n\n\n\nfn c();\n}", None,),
                (
                    "unsafe extern \"C\" { safe fn abs (n : i32) -> i32 ; }",
                    None,
                ),
                ("impl T { fn e () { } }", Some("block")),
            ]
        );
        let members = result.items.iter().find_map(|item| match item {
            Item::ImplBlock(block) => Some(&block.raw_items),
            _ => None,
        });
        let members: Vec<(&str, Option<&str>, usize)> = members
            .unwrap()
            .iter()
            .map(|one| {
                (
                    one.text.as_str(),
                    one.expanded_from.as_deref(),
                    one.span.line,
                )
            })
            .collect();
        assert_eq!(
            members,
            [
                ("fn f () { } fn g () { }", Some("two"), 14),
                ("other::three!(h);", None, 14),
            ]
        );
    }

    #[test]
    fn the_ranges_in_the_trait_of_an_effect_stay_valid_after_a_call() {
        let program = parse_program(
            "macro_rules! m { () => { fn first(&self) -> u32 { 1 } }; }\n\
             #[effect]\n\
             trait T {\n\
             fn before(&self) -> u32 { 2 }\n\
             m!();\n\
             fn behind(&self) -> u32 { 3 }\n\
             }\n",
        )
        .unwrap();
        let result = expanded(&program).program;
        let decl = result.items.iter().find_map(|item| match item {
            Item::EffectTrait(decl) => Some(decl),
            _ => None,
        });
        let decl = decl.unwrap();
        assert!(decl.raw_trait.contains("fn first"), "{}", decl.raw_trait);
        let bodies: Vec<&str> = decl
            .methods
            .iter()
            .map(|method| {
                assert_eq!(&decl.raw_trait[method.params_end..=method.params_end], ")");
                &decl.raw_trait[method.body_range.clone().unwrap()]
            })
            .collect();
        assert_eq!(bodies, ["{ 2 }", "{ 3 }"]);
    }

    #[test]
    fn a_call_is_resolved_in_its_textual_scope() {
        let program = parse_program(
            "macro_rules! m { () => { struct First; }; }\n\
             m!();\n\
             macro_rules! m { () => { struct Second; }; }\n\
             m!();\n",
        )
        .unwrap();
        let result = expanded(&program).program;
        let texts: Vec<&str> = raw_rust(&result)
            .into_iter()
            .filter(|(_, by)| by.is_some())
            .map(|(text, _)| text)
            .collect();
        assert_eq!(texts, ["struct First ;", "struct Second ;"]);
    }

    #[test]
    fn an_expansion_belongs_to_the_outermost_call_and_an_expanded_mod_is_a_module() {
        let program = parse_program(
            "macro_rules! inner { ($n:ident) => { pub(crate) mod $n { pub struct T; } struct After; }; }\n\
             macro_rules! outer { () => { inner!(m); }; }\n\
             outer!();\n",
        )
        .unwrap();
        let result = expanded(&program).program;
        let found = result.items.iter().find_map(|item| match item {
            Item::ModInline {
                name,
                visibility,
                program,
                span,
                ..
            } => Some((name.as_str(), visibility, program, span.line)),
            _ => None,
        });
        let (name, visibility, within, line) = found.unwrap();
        assert_eq!((name, line), ("m", 3));
        assert_eq!(*visibility, Visibility::Restricted("(crate)".to_string()));
        assert_eq!(raw_rust(within), [("pub struct T ;", Some("outer"))]);
        assert_eq!(
            raw_rust(&result).last(),
            Some(&("struct After ;", Some("outer")))
        );
    }

    #[test]
    fn an_expansion_is_on_one_line_and_keeps_its_values() {
        let program = parse_program(
            "macro_rules! text { () => {\n\
             /** one\n\
             two */\n\
             const S: (&str, &[u8]) = (\"a\n\
             b\", br\"c\n\
             d\");\n\
             }; }\n\
             text!();\n",
        )
        .unwrap();
        let result = expanded(&program).program;
        let passed = raw_rust(&result);
        let (text, _) = passed.last().copied().unwrap();
        assert!(!text.contains('\n'), "{text}");
        let file = syn::parse_file(text).unwrap();
        let [syn::Item::Const(item)] = file.items.as_slice() else {
            panic!("{text}");
        };
        let syn::Expr::Tuple(tuple) = &*item.expr else {
            panic!("{text}");
        };
        let values: Vec<String> = tuple
            .elems
            .iter()
            .filter_map(|elem| match elem {
                syn::Expr::Lit(lit) => match &lit.lit {
                    syn::Lit::Str(text) => Some(text.value()),
                    syn::Lit::ByteStr(bytes) => String::from_utf8(bytes.value()).ok(),
                    _ => None,
                },
                _ => None,
            })
            .collect();
        assert_eq!(values, ["a\nb", "c\nd"]);
        let doc = match &item.attrs[0].meta {
            syn::Meta::NameValue(doc) => match &doc.value {
                syn::Expr::Lit(lit) => match &lit.lit {
                    syn::Lit::Str(text) => text.value(),
                    _ => panic!("{text}"),
                },
                _ => panic!("{text}"),
            },
            _ => panic!("{text}"),
        };
        assert_eq!(doc, " one\ntwo ");
    }

    fn expand_str(rules: &str, input: &str) -> Option<String> {
        let tokens = expand(rules.parse().unwrap(), input.parse().unwrap())?;
        Some(tokens.to_string())
    }

    fn assert_expands(rules: &str, input: &str, want: &str) {
        let close = |text: String| text.replace(' ', "");
        assert_eq!(
            expand_str(rules, input).map(close),
            Some(close(want.to_string())),
            "{rules}"
        );
    }

    #[test]
    fn a_rule_is_transcribed_with_its_bindings() {
        assert_expands(
            "($n:ident) => { struct $n(String); }",
            "Key",
            "struct Key(String);",
        );
        assert_expands(
            "($(#[$m:meta])* $v:vis $n:ident) => { $(#[$m])* $v struct $n { at: u64 } };",
            "#[doc = \"a\"] #[derive(Clone)] pub(crate) Key",
            "#[doc = \"a\"] #[derive(Clone)] pub(crate) struct Key { at: u64 }",
        );
        assert_expands("($n:ident) => { struct $n; }", "Key", "struct Key;");
        assert_expands(
            "($n:ident { $($f:ident: $t:ty),* $(,)? }) => { struct $n { $($f: Vec<$t>),* } }",
            "Row { a: u64, b: Option<(u8, u8)>, }",
            "struct Row { a: Vec<u64>, b: Vec<Option<(u8, u8)>> }",
        );
        assert_expands(
            "($($n:ident => [$($t:ty)|+]);* ) => { $(enum $n { $(A($t)),+ })* }",
            "A => [u8 | u16]; B => [String]",
            "enum A { A(u8), A(u16) } enum B { A(String) }",
        );
        assert_expands(
            "($($a:expr),+) => { [$($a),+] }",
            "1 + 2, f(3)",
            "[1 + 2, f(3)]",
        );
        assert_expands(
            "($t:ty) => { impl $crate::T for $t {} }",
            "a::B<C>",
            "impl crate::T for a::B<C> {}",
        );
    }

    #[test]
    fn the_first_matching_rule_is_used() {
        let rules = "(one $n:ident) => { struct $n(u64); }; ($n:ident) => { struct $n(String); };";
        assert_expands(rules, "one Key", "struct Key(u64);");
        assert_expands(rules, "Key", "struct Key(String);");
        assert_eq!(expand_str(rules, "Key + 1"), None);
        assert_eq!(expand_str("($($n:ident)+) => { }", ""), None);
    }
}
