//! The items that the program's own `macro_rules!` make, written out: `id!(Key);` may stand for
//! a type and its `impl`s.
//!
//! [`expanded`] gives the program with those items where the calls stand, and the [`Macros`] of
//! it. The names that [`Symbols::of`](crate::domain::symbols::Symbols::of) knows are read from
//! that program, and so is the code that is looked at by the check of effects, by `#[no_alloc]`,
//! by the proofs ([`verus_lower`](crate::domain::verus_lower)) and for the values of `rsfx test`
//! ([`own_types`](crate::domain::own_types)).
//!
//! A call is followed where it stands for items of a module, and where it stands for members of an
//! `impl`, a `trait` or an `extern` block.
//!
//! ## Which macro a name is
//!
//! ```text
//! the items, in their order --> `macro_rules! m` --> `m` is added to the names
//!                           --> `mod { .. }` ----> what it adds is gone behind its `}`,
//!                           |                      but for a `#[macro_use] mod`
//!                           --> `m!(..);` -------> the last `m` of the names; its items are
//!                                                  read in the same way
//!                           --> `a::m!(..);` ----> the last `m` that the module `a` defines
//! ```
//!
//! The module of a path is the one it leads to from where the call stands. Where that has no `m`
//! and the path starts with none of `crate`, `self` and `super`, a `use` may have brought the
//! module: it is the last `m` of the modules whose paths end with that one.
//!
//! Where this finds none (`#[macro_export]`, a `use` of the macro), it is the last `m` that is
//! defined anywhere. All of this holds for a macro that a macro makes, too: a program is read again
//! for as long as more of them are found (`MOST_ROUNDS` at most), so that a call may stand in front
//! of what makes its macro.
//!
//! A call in a body is looked up with the names at the end of its module, and a call inside of a
//! macro with those of where that macro is called, as rustc does.
//!
//! ## What is not followed
//!
//! Calls that go too deep, as of a macro that calls itself (`MOST_DEPTH`), and a call that leads
//! to too many others (`MOST_CALLS`): of that one, nothing is written out.
//!
//! ## Where this is not as rustc has it
//!
//! * A macro that a `use` gives another name (`use a::say as shout;`) is not found by that name.
//! * Where a module defines a macro again behind a function, a call in the body of that function
//!   is taken for the later one.
//! * No `#[cfg(..)]` inside of what is made is looked at: what it asks for is taken to be there.
//!   Put it on the call.
//! * A name that the rules give a local and one that the call hands in are one name here, where
//!   rustc keeps them apart: `h!(t)` of rules that have a `let t`. A correct program may be
//!   refused for it. Give the local of the rules another name.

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

/// How deep a macro may make calls of macros.
const MOST_DEPTH: usize = 8;

/// How many calls are followed for one that the program writes, that one included: a macro that
/// calls itself more than once makes more of them with each step down.
const MOST_CALLS: usize = 10_000;

/// How often a program is read to find the macros that macros make.
const MOST_ROUNDS: usize = 8;

/// The macros that give tokens back as they are: what stands in them is no code here.
pub fn is_quote(name: &str) -> bool {
    matches!(
        name,
        "quote" | "quote_spanned" | "parse_quote" | "parse_quote_spanned" | "stringify"
    )
}

/// What [`expanded`] gives.
pub struct Expanded<'a> {
    /// The program with the items its macros make in place of the calls.
    pub program: Cow<'a, Program>,
    /// The macros of the program, to look up a call in a body.
    pub macros: Macros,
}

/// The `macro_rules!` of a program, and which of them a name is in each module.
#[derive(Default)]
pub struct Macros {
    /// Those that the names stand for at the end of each module.
    at_end: HashMap<String, BTreeMap<String, TokenStream>>,
    /// All of each name, with the module each is defined in, in the order of the program.
    all: BTreeMap<String, Vec<(String, TokenStream)>>,
}

/// A `macro_rules!`, written or made, with the module it stands in.
struct Defined {
    module: String,
    name: String,
    rules: TokenStream,
}

impl Macros {
    fn new(at_end: HashMap<String, BTreeMap<String, TokenStream>>, found: Vec<Defined>) -> Self {
        let mut all: BTreeMap<String, Vec<(String, TokenStream)>> = BTreeMap::new();
        for one in found {
            all.entry(one.name)
                .or_default()
                .push((one.module, one.rules));
        }
        Self { at_end, all }
    }

    /// The rules of the macro that a path names in a body of `module` (`None`: the program has
    /// none of its last name). A `$crate` is written as `crate`.
    pub fn rules(&self, path: &[String], module: &str) -> Option<&TokenStream> {
        self.look_up(path, module, |name| self.at_end.get(module)?.get(name))
    }

    /// The same, where `near` knows the names that hold where the call stands.
    fn look_up<'a>(
        &'a self,
        path: &[String],
        module: &str,
        near: impl FnOnce(&str) -> Option<&'a TokenStream>,
    ) -> Option<&'a TokenStream> {
        let (name, modules) = path.split_last()?;
        let found = match modules.first() {
            None => near(name),
            Some(first) => {
                let led_to = module_at(modules, module);
                let there = self.last(name, |of| of == led_to);
                match first.as_str() {
                    "crate" | "self" | "super" => there,
                    _ => there.or_else(|| {
                        let end = format!("::{}", modules.join("::"));
                        self.last(name, |of| format!("::{of}").ends_with(&end))
                    }),
                }
            }
        };
        found.or_else(|| self.last(name, |_| true))
    }

    /// The last macro of a name in the modules that `is_there` takes.
    fn last(&self, name: &str, is_there: impl Fn(&str) -> bool) -> Option<&TokenStream> {
        let mut all = self.all.get(name)?.iter().rev();
        let found = all.find(|(module, _)| is_there(module));
        found.map(|(_, rules)| rules)
    }
}

/// Note the macros that the program writes, before any call is followed.
fn written(program: &Program, module: &str, found: &mut Vec<Defined>) {
    for item in &program.items {
        match item {
            Item::ModInline { name, program, .. } => {
                written(program, &submodule(module, name), found);
            }
            Item::RawRust { text, .. } => {
                let items = items_in(text);
                found.extend(items.iter().filter_map(|item| defined(item, module)));
            }
            _ => {}
        }
    }
}

/// The macro that an item defines, if it is a `macro_rules!`.
fn defined(item: &syn::Item, module: &str) -> Option<Defined> {
    let syn::Item::Macro(item) = item else {
        return None;
    };
    Some(Defined {
        module: module.to_string(),
        name: item.ident.as_ref()?.to_string(),
        rules: item.mac.tokens.clone(),
    })
}

/// The items of Rust that is passed on, where a macro may stand in it. What cannot be read is said
/// by the check of its code.
fn items_in(text: &str) -> Vec<syn::Item> {
    if !text.contains('!') {
        return Vec::new();
    }
    let read = syn::parse_str::<syn::File>(text);
    read.map(|file| file.items).unwrap_or_default()
}

/// The program with what its macros make in place of the calls, with those macros. A call that
/// cannot be followed stays. What is made counts as on the line of the call.
pub fn expanded(program: &Program) -> Expanded<'_> {
    let mut known = Vec::new();
    written(program, "", &mut known);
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
            followed: 0,
        };
        let made = walk.program(program, "");
        walk.leave(String::new(), 0, "");
        // Where a macro made another, a call in front of it was read without that one.
        if walk.found.len() <= count || round == MOST_ROUNDS {
            return Expanded {
                program: Cow::Owned(made),
                macros: Macros::new(walk.ends.into_iter().collect(), walk.found),
            };
        }
        known = walk.found;
        round += 1;
    }
}

/// Reads a program in its order, which is how rustc gives names to macros.
struct Walk {
    /// The macros that have a name here: of two with one name, the later is meant.
    names: Vec<(String, TokenStream)>,
    /// The macros known before this reading.
    known: Macros,
    /// Those met so far, written and made.
    found: Vec<Defined>,
    /// The names at the end of each module that was left.
    ends: Vec<(String, BTreeMap<String, TokenStream>)>,
    /// How many calls were followed for the one that the program writes.
    followed: usize,
}

/// What may stand among the members of an `impl`, a `trait` or an `extern` block.
trait Member: Parse + ToTokens {
    /// The call that stands for members (`None`: it is a member itself).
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

/// A piece of a text, and what is put in its place.
type Edit = (Range<usize>, String);

/// Where what a call makes stands.
#[derive(Clone, Copy)]
struct Call<'a> {
    module: &'a str,
    /// The name of the outermost call.
    by: &'a str,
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
                        && let Some(mut made) = self.items_of(call, module, *span)
                    {
                        items.append(&mut made);
                        continue;
                    }
                    read.iter().for_each(|one| self.define(one, module));
                    let mut item = item.clone();
                    if let Item::RawRust { text, .. } = &mut item {
                        self.in_blocks(text, &read, module);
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
            taken: program.taken.clone(),
        }
    }

    /// Note the names at the end of a module. Those it added are gone behind it, but for those of
    /// a `#[macro_use] mod`.
    fn leave(&mut self, module: String, mark: usize, attrs: &str) {
        let names = self.names.iter().cloned().collect();
        self.ends.push((module, names));
        if !is_macro_use(attrs) {
            self.names.truncate(mark);
        }
    }

    /// Add the macro that an item defines, if it is a `macro_rules!`.
    fn define(&mut self, item: &syn::Item, module: &str) {
        if let Some(one) = defined(item, module) {
            self.names.push((one.name.clone(), one.rules.clone()));
            self.found.push(one);
        }
    }

    /// Follow a call that the program writes. One that takes too many others is not followed, and
    /// nothing that was met in it stays.
    fn follow<T>(&mut self, made: impl FnOnce(&mut Self) -> Option<T>) -> Option<T> {
        let (names, found, ends) = (self.names.len(), self.found.len(), self.ends.len());
        self.followed = 0;
        let made = made(self).filter(|_| self.followed <= MOST_CALLS);
        if made.is_none() {
            self.names.truncate(names);
            self.found.truncate(found);
            self.ends.truncate(ends);
        }
        made
    }

    /// What a call makes (`None`: it is of no macro of the program, or cannot be followed).
    fn expansion(&mut self, call: &syn::Macro, module: &str, depth: usize) -> Option<TokenStream> {
        if depth >= MOST_DEPTH {
            return None;
        }
        let near = |name: &str| {
            let mut names = self.names.iter().rev();
            names.find(|(of, _)| of == name).map(|(_, rules)| rules)
        };
        let rules = self.known.look_up(&names_of(&call.path), module, near)?;
        let rules = rules.clone();
        self.followed += 1;
        if self.followed > MOST_CALLS {
            return None;
        }
        expand(rules, call.tokens.clone())
    }

    /// The items that a call in a module makes, as [`Walk::expansion`].
    fn made_items(
        &mut self,
        call: &syn::ItemMacro,
        module: &str,
        depth: usize,
    ) -> Option<Vec<syn::Item>> {
        if call.ident.is_some() {
            return None;
        }
        let made = self.expansion(&call.mac, module, depth)?;
        Some(syn::parse2::<syn::File>(made).ok()?.items)
    }

    /// What a call that the program writes in a module stands for.
    fn items_of(&mut self, call: &syn::ItemMacro, module: &str, span: Span) -> Option<Vec<Item>> {
        let by = name_of(&call.mac);
        let place = Call {
            module,
            by: &by,
            span,
        };
        self.follow(|walk| {
            let made = walk.made_items(call, module, 0)?;
            let mut items = Vec::new();
            walk.made(made, place, 1, &mut items);
            Some(items)
        })
    }

    /// The members that a call among such members makes, as [`Walk::expansion`].
    fn made_members<T: Member>(
        &mut self,
        call: &syn::Macro,
        module: &str,
        depth: usize,
    ) -> Option<Vec<T>> {
        let made = self.expansion(call, module, depth)?;
        let all = |input: ParseStream<'_>| -> syn::Result<Vec<T>> {
            let mut all = Vec::new();
            while !input.is_empty() {
                all.push(input.parse::<T>()?);
            }
            Ok(all)
        };
        let made = all.parse2(made).ok()?;
        Some(self.members(made, module, depth + 1))
    }

    /// The members, with those that the calls among them make in place of these.
    fn members<T: Member>(&mut self, members: Vec<T>, module: &str, depth: usize) -> Vec<T> {
        let mut all = Vec::new();
        for member in members {
            let call = member.call();
            match call.and_then(|call| self.made_members::<T>(call, module, depth)) {
                Some(made) => all.extend(made),
                None => all.push(member),
            }
        }
        all
    }

    /// An item that is made, with what the calls among its members make.
    fn with_members(&mut self, item: syn::Item, module: &str, depth: usize) -> syn::Item {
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

    /// A member of an `impl` that rsfx reads, or the members it makes if it is a call.
    fn member(&mut self, member: RawMember, module: &str) -> RawMember {
        let Ok(call) = syn::parse_str::<syn::ImplItemMacro>(&member.text) else {
            return member;
        };
        let made = self.follow(|walk| walk.made_members::<syn::ImplItem>(&call.mac, module, 0));
        match made {
            Some(made) => RawMember {
                docs: Vec::new(),
                text: line_of(&made),
                made_by: Some(name_of(&call.mac)),
                span: member.span,
            },
            None => member,
        }
    }

    /// Put what the calls among the members of the blocks in a text make in place of these. All
    /// that is behind them stays on its line.
    fn in_blocks(&mut self, text: &mut String, items: &[syn::Item], module: &str) -> Vec<Edit> {
        let mut edits = Vec::new();
        for item in items {
            match item {
                syn::Item::Impl(block) => self.in_block(&block.items, text, module, &mut edits),
                syn::Item::Trait(decl) => self.in_block(&decl.items, text, module, &mut edits),
                syn::Item::ForeignMod(block) => {
                    self.in_block(&block.items, text, module, &mut edits);
                }
                _ => {}
            }
        }
        // From the last on, so that the places of the others hold.
        for (at, made) in edits.iter().rev() {
            text.replace_range(at.clone(), made);
        }
        edits
    }

    fn in_block<T: Member>(
        &mut self,
        members: &[T],
        text: &str,
        module: &str,
        edits: &mut Vec<Edit>,
    ) {
        for member in members {
            let Some(call) = member.call() else { continue };
            let made = self.follow(|walk| walk.made_members::<T>(call, module, 0));
            if let Some(made) = made {
                let at = member.span().byte_range();
                let breaks = text[at.clone()].matches('\n').count();
                edits.push((at, line_of(&made) + &"\n".repeat(breaks)));
            }
        }
    }

    /// The trait of an effect, with what the calls among its members make.
    fn effect_trait(&mut self, mut decl: EffectTraitDecl, module: &str) -> EffectTraitDecl {
        let read = items_in(&decl.raw_trait);
        let edits = self.in_blocks(&mut decl.raw_trait, &read, module);
        let moved = |at: usize| {
            let before = edits.iter().filter(|(range, _)| range.end <= at);
            before.fold(at, |at, (range, made)| at + made.len() - range.len())
        };
        for method in &mut decl.methods {
            method.params_end = moved(method.params_end);
            if let Some(body) = &mut method.body_range {
                *body = moved(body.start)..moved(body.end);
            }
        }
        decl
    }

    /// Read what a call makes where it stands.
    fn made(&mut self, made: Vec<syn::Item>, call: Call<'_>, depth: usize, items: &mut Vec<Item>) {
        let mut rest = TokenStream::new();
        self.read_made(made, call, depth, &mut rest, items);
        pass_on(rest, call, items);
    }

    /// A `mod` that is made is one of the program, and the rest is Rust that is passed on, which
    /// is gathered in `rest`.
    fn read_made(
        &mut self,
        made: Vec<syn::Item>,
        call: Call<'_>,
        depth: usize,
        rest: &mut TokenStream,
        items: &mut Vec<Item>,
    ) {
        for item in made {
            match item {
                syn::Item::Mod(syn::ItemMod {
                    attrs,
                    vis,
                    ident,
                    content: Some((_, inner)),
                    ..
                }) => {
                    pass_on(std::mem::take(rest), call, items);
                    let name = ident.to_string();
                    let module = submodule(call.module, &name);
                    let attrs = outer_text(&attrs);
                    let mark = self.names.len();
                    let mut within = Vec::new();
                    let inside = Call {
                        module: &module,
                        by: call.by,
                        span: call.span,
                    };
                    self.made(inner, inside, depth, &mut within);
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
                            taken: BTreeMap::new(),
                        },
                        span: call.span,
                    });
                }
                syn::Item::Macro(inner) => match self.made_items(&inner, call.module, depth) {
                    Some(made) => self.read_made(made, call, depth + 1, rest, items),
                    None => {
                        let inner = syn::Item::Macro(inner);
                        self.define(&inner, call.module);
                        inner.to_tokens(rest);
                    }
                },
                item => self.with_members(item, call.module, depth).to_tokens(rest),
            }
        }
    }
}

/// The last name of the path of a call.
fn name_of(call: &syn::Macro) -> String {
    names_of(&call.path).pop().unwrap_or_default()
}

/// Members that are made, as text of one line.
fn line_of<T: Member>(made: &[T]) -> String {
    let mut tokens = TokenStream::new();
    made.iter().for_each(|one| one.to_tokens(&mut tokens));
    on_one_line(tokens).to_string()
}

/// Put Rust that is made and passed on into `items`, on the line of its call.
fn pass_on(made: TokenStream, call: Call<'_>, items: &mut Vec<Item>) {
    if made.is_empty() {
        return;
    }
    items.push(Item::RawRust {
        docs: Vec::new(),
        text: on_one_line(made).to_string(),
        blanked: BTreeSet::new(),
        made_by: Some(call.by.to_string()),
        span: call.span,
    });
}

/// The tokens with no line break among them: a literal that has one is written with `\n`, and has
/// the same value.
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
        // No other literal is written with a line break.
        _ => literal,
    }
}

/// The attributes that stand before an item, as [`Item::ModInline`] keeps them.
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
            let said = vis.to_token_stream().to_string();
            Visibility::Limited(said.trim_start_matches("pub").trim().to_string())
        }
    }
}

/// What the rules of a `macro_rules!` make of these tokens: the first rule that takes them all.
fn expand(rules: TokenStream, given: TokenStream) -> Option<TokenStream> {
    let rules: Vec<TokenTree> = rules.into_iter().collect();
    let given: Vec<TokenTree> = given.into_iter().collect();
    for rule in rules.split(|token| is_punct(Some(token), ';')) {
        let [
            TokenTree::Group(pattern),
            arrow,
            end,
            TokenTree::Group(makes),
        ] = rule
        else {
            continue;
        };
        if !is_punct(Some(arrow), '=') || !is_punct(Some(end), '>') {
            continue;
        }
        let mut bound = Bound::new();
        if take(&parts(pattern.stream())?, &given, &mut bound) == Some(given.len()) {
            return fill(&parts(makes.stream())?, &bound);
        }
    }
    None
}

/// A piece of a rule, on either side of its `=>`.
enum Part {
    Token(TokenTree),
    Group(Delimiter, Vec<Part>),
    /// `$name:kind`, and `$name` where it is put (the kind is empty).
    Name(String, String),
    /// `$( .. ) , *`
    Repeat {
        inner: Vec<Part>,
        between: Option<TokenTree>,
        how: char,
    },
}

/// What stands for a name: once, or once for each round of the `$( .. )` it is in.
#[derive(Clone)]
enum Value {
    One(TokenStream),
    Each(Vec<Value>),
}

type Bound = BTreeMap<String, Value>;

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
                    let how = |token: Option<&TokenTree>| match token {
                        Some(TokenTree::Punct(p)) if matches!(p.as_char(), '*' | '+' | '?') => {
                            Some(p.as_char())
                        }
                        _ => None,
                    };
                    let (between, how) = match how(tokens.get(at + 1)) {
                        // `$( .. ),*`, and not `$( .. )* *`
                        Some(after)
                            if how(tokens.get(at + 2)).is_some()
                                || how(tokens.get(at)).is_none() =>
                        {
                            at += 2;
                            (tokens.get(at - 2).cloned(), after)
                        }
                        _ => {
                            at += 1;
                            (None, how(tokens.get(at - 1))?)
                        }
                    };
                    all.push(Part::Repeat {
                        inner,
                        between,
                        how,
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

/// `$name:kind`; what makes may have a `:` of its own behind a name (`$field: u64`).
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

/// How many of the tokens the parts take, with what they give a name to.
fn take(parts: &[Part], tokens: &[TokenTree], bound: &mut Bound) -> Option<usize> {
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
                let all =
                    group.delimiter() == *delimiter && take(inner, &within, bound)? == within.len();
                all.then_some(1)?
            }
            Part::Name(name, kind) => {
                let count = fragment(kind, rest)?;
                bound.insert(
                    name.clone(),
                    Value::One(rest[..count].iter().cloned().collect()),
                );
                count
            }
            Part::Repeat {
                inner,
                between,
                how,
            } => {
                let mut taken = 0;
                let mut rounds = Vec::new();
                loop {
                    let between = usize::from(between.is_some() && !rounds.is_empty());
                    let separated = between == 0 || separates(part, rest.get(taken));
                    let mut round = Bound::new();
                    let next = rest.get(taken + between..).filter(|_| separated);
                    match next.and_then(|next| take(inner, next, &mut round)) {
                        Some(count) if count > 0 => taken += between + count,
                        _ => break,
                    }
                    rounds.push(round);
                    if *how == '?' {
                        break;
                    }
                }
                if *how == '+' && rounds.is_empty() {
                    return None;
                }
                let mut names = Vec::new();
                names_in(inner, &mut names);
                for name in names {
                    let each = rounds
                        .iter()
                        .filter_map(|round| round.get(&name).cloned())
                        .collect();
                    bound.insert(name, Value::Each(each));
                }
                taken
            }
        };
    }
    Some(at)
}

fn separates(repeat: &Part, token: Option<&TokenTree>) -> bool {
    match (repeat, token) {
        (
            Part::Repeat {
                between: Some(between),
                ..
            },
            Some(token),
        ) => between.to_string() == token.to_string(),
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

/// How many tokens a fragment of this kind takes.
fn fragment(kind: &str, tokens: &[TokenTree]) -> Option<usize> {
    fn one<T: Parse>(input: ParseStream<'_>) -> syn::Result<()> {
        input.parse::<T>().map(drop)
    }
    let parse: fn(ParseStream<'_>) -> syn::Result<()> = match kind {
        "tt" => return tokens.first().map(|_| 1),
        // Any word but `_`, one of the language too.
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

/// The parts with each name replaced by what stands for it.
fn fill(parts: &[Part], bound: &Bound) -> Option<TokenStream> {
    let mut out = TokenStream::new();
    for part in parts {
        match part {
            Part::Token(token) => out.extend([token.clone()]),
            Part::Group(delimiter, inner) => {
                out.extend([TokenTree::Group(Group::new(
                    *delimiter,
                    fill(inner, bound)?,
                ))]);
            }
            Part::Name(name, _) => match bound.get(name)? {
                Value::One(tokens) => out.extend(tokens.clone()),
                Value::Each(_) => return None,
            },
            Part::Repeat { inner, between, .. } => {
                let mut names = Vec::new();
                names_in(inner, &mut names);
                let each: Vec<(&String, &Vec<Value>)> = names
                    .iter()
                    .filter_map(|name| match bound.get(name) {
                        Some(Value::Each(each)) => Some((name, each)),
                        _ => None,
                    })
                    .collect();
                let rounds = each.first()?.1.len();
                for round in 0..rounds {
                    let mut here = bound.clone();
                    for (name, each) in &each {
                        here.insert((*name).clone(), each.get(round)?.clone());
                    }
                    if round > 0 {
                        out.extend(between.clone());
                    }
                    out.extend(fill(inner, &here)?);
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

    /// The Rust that is passed on at the root, with who made it.
    fn passed_on(program: &Program) -> Vec<(&str, Option<&str>)> {
        let items = program.items.iter();
        items
            .filter_map(|item| match item {
                Item::RawRust { text, made_by, .. } => Some((text.as_str(), made_by.as_deref())),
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
    fn a_path_leads_to_the_macro_of_its_module() {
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
            // The module in the one that calls, and else one that a `use` may have brought.
            ("low::m", "a", "LowOfA"),
            ("a::m", "b", "A"),
            ("low::m", "b", "LowOfA"),
            ("crate::b::made", "a", "Made"),
            // As a `#[macro_export]` is called: it is not in the module that is named.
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
    fn a_call_may_stand_in_front_of_what_makes_its_macro() {
        let program = parse_program(
            "mod b { crate::a::inner!(); }\n\
             mod a {\n\
             macro_rules! outer { () => { macro_rules! inner { () => { struct T; }; } }; }\n\
             outer!();\n\
             }\n",
        )
        .unwrap();
        let made = expanded(&program).program;
        let Item::ModInline { program: b, .. } = &made.items[0] else {
            panic!("{made:?}");
        };
        assert_eq!(passed_on(b), [("struct T ;", Some("inner"))]);
    }

    #[test]
    fn a_macro_that_calls_itself_is_followed_so_deep_and_no_deeper() {
        let program = parse_program(
            "macro_rules! m { () => {}; ($n:ident $($r:tt)*) => { struct $n; m!($($r)*); }; }\n\
             m!(A B C D E F G H I J);\n",
        )
        .unwrap();
        let made = expanded(&program).program;
        let (text, by) = passed_on(&made).last().copied().unwrap();
        assert_eq!(by, Some("m"));
        assert!(text.contains("struct H ;"), "{text}");
        assert!(!text.contains("struct I ;"), "{text}");
    }

    #[test]
    fn a_call_that_leads_to_too_many_others_is_not_followed() {
        // Each step down makes so many calls of the next.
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
            program: made,
            macros,
        } = expanded(&program);
        // As it was written, and nothing is known of what was met on the way.
        assert_eq!(*made, program);
        assert_eq!(rules_of(&macros, "inside", ""), None);
        assert_eq!(macros.at_end.len(), 1);

        let program = of(2);
        let Expanded {
            program: made,
            macros,
        } = expanded(&program);
        assert!(made.items.len() > program.items.len());
        assert!(rules_of(&macros, "inside", "").is_some());
    }

    #[test]
    fn what_a_call_among_members_makes_is_put_in_its_place_and_moves_no_line() {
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
        let made = expanded(&program).program;
        let passed = passed_on(&made);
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
        let members = made.items.iter().find_map(|item| match item {
            Item::ImplBlock(block) => Some(&block.raw_items),
            _ => None,
        });
        let members: Vec<(&str, Option<&str>, usize)> = members
            .unwrap()
            .iter()
            .map(|one| (one.text.as_str(), one.made_by.as_deref(), one.span.line))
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
    fn the_places_in_the_trait_of_an_effect_hold_behind_a_call() {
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
        let made = expanded(&program).program;
        let decl = made.items.iter().find_map(|item| match item {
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
    fn a_call_is_followed_with_the_names_where_it_stands() {
        let program = parse_program(
            "macro_rules! m { () => { struct First; }; }\n\
             m!();\n\
             macro_rules! m { () => { struct Second; }; }\n\
             m!();\n",
        )
        .unwrap();
        let made = expanded(&program).program;
        let texts: Vec<&str> = passed_on(&made)
            .into_iter()
            .filter(|(_, by)| by.is_some())
            .map(|(text, _)| text)
            .collect();
        assert_eq!(texts, ["struct First ;", "struct Second ;"]);
    }

    #[test]
    fn what_is_made_is_of_the_outermost_call_and_a_made_mod_is_one_of_the_program() {
        let program = parse_program(
            "macro_rules! inner { ($n:ident) => { pub(crate) mod $n { pub struct T; } struct After; }; }\n\
             macro_rules! outer { () => { inner!(m); }; }\n\
             outer!();\n",
        )
        .unwrap();
        let made = expanded(&program).program;
        let found = made.items.iter().find_map(|item| match item {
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
        assert_eq!(*visibility, Visibility::Limited("(crate)".to_string()));
        assert_eq!(passed_on(within), [("pub struct T ;", Some("outer"))]);
        assert_eq!(
            passed_on(&made).last(),
            Some(&("struct After ;", Some("outer")))
        );
    }

    #[test]
    fn what_is_made_stands_on_one_line_and_has_the_same_values() {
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
        let made = expanded(&program).program;
        let passed = passed_on(&made);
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

    fn made(rules: &str, given: &str) -> Option<String> {
        let made = expand(rules.parse().unwrap(), given.parse().unwrap())?;
        Some(made.to_string())
    }

    fn same(rules: &str, given: &str, want: &str) {
        let close = |text: String| text.replace(' ', "");
        assert_eq!(
            made(rules, given).map(close),
            Some(close(want.to_string())),
            "{rules}"
        );
    }

    #[test]
    fn a_rule_is_filled_with_what_it_took() {
        same(
            "($n:ident) => { struct $n(String); }",
            "Key",
            "struct Key(String);",
        );
        same(
            "($(#[$m:meta])* $v:vis $n:ident) => { $(#[$m])* $v struct $n { at: u64 } };",
            "#[doc = \"a\"] #[derive(Clone)] pub(crate) Key",
            "#[doc = \"a\"] #[derive(Clone)] pub(crate) struct Key { at: u64 }",
        );
        same("($n:ident) => { struct $n; }", "Key", "struct Key;");
        same(
            "($n:ident { $($f:ident: $t:ty),* $(,)? }) => { struct $n { $($f: Vec<$t>),* } }",
            "Row { a: u64, b: Option<(u8, u8)>, }",
            "struct Row { a: Vec<u64>, b: Vec<Option<(u8, u8)>> }",
        );
        same(
            "($($n:ident => [$($t:ty)|+]);* ) => { $(enum $n { $(A($t)),+ })* }",
            "A => [u8 | u16]; B => [String]",
            "enum A { A(u8), A(u16) } enum B { A(String) }",
        );
        same(
            "($($a:expr),+) => { [$($a),+] }",
            "1 + 2, f(3)",
            "[1 + 2, f(3)]",
        );
        same(
            "($t:ty) => { impl $crate::T for $t {} }",
            "a::B<C>",
            "impl crate::T for a::B<C> {}",
        );
    }

    #[test]
    fn the_first_rule_that_fits_is_taken() {
        let rules = "(one $n:ident) => { struct $n(u64); }; ($n:ident) => { struct $n(String); };";
        same(rules, "one Key", "struct Key(u64);");
        same(rules, "Key", "struct Key(String);");
        assert_eq!(made(rules, "Key + 1"), None);
        assert_eq!(made("($($n:ident)+) => { }", ""), None);
    }
}
