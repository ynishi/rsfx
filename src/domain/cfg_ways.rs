//! The programs that one text is: which `#[cfg(..)]`s can hold together somewhere.
//!
//! ```text
//! the targets of rustc    unix           windows        neither       those that differ in what
//!                                                                      the program asks for
//!         x               with and without each other predicate: `feature = "a"`, `test`, ..
//!         =               the ways its `#[cfg(..)]`s can go
//! ```
//!
//! Left out is only what rustc is known to refuse from the text alone: a `compile_error!` that is
//! there, one name that is there twice in one namespace, and a feature without those that the
//! manifest switches on with it. Where a name is there twice, and rsfx does not know the namespace
//! of one, there is a [`Doubt`]: `use log::Entry;` beside a `struct Entry;`.
//!
//! Where there are more ways than are asked for, those are given that have the values of every
//! three predicates together, wherever a way has them, and every piece of code at least once. That
//! there is no such way is known, and not guessed from a search that found none: see
//! [`crate::domain::cfg_solve`]. Where that would take too long, it is said ([`Part`]).

use std::collections::{BTreeMap, BTreeSet};

use quote::{ToTokens, quote};
use serde::Serialize;
use syn::spanned::Spanned;
use syn::visit::{self, Visit};

use crate::domain::ast::{FnDecl, Item, Program, Visibility};
use crate::domain::body::parse_body;
use crate::domain::cfg::{Atom, On, Pred};
use crate::domain::cfg_solve::{Found, Lit, Solver};
use crate::domain::cfg_strip::{self, Marked};
use crate::domain::std_effects::std_effect;
use crate::domain::symbols::{Imports, is_std, is_within, parent, seen_in, submodule};
use crate::domain::targets::{TARGETS, Target};

/// What the manifest of a package says of a program in it.
#[derive(Debug, Clone, Default)]
pub struct Package {
    /// The features that each feature switches on, however many steps away.
    pub implies: BTreeMap<String, BTreeSet<String>>,
    /// The names its dependencies have in the code (`None`: there is no manifest).
    pub crates: Option<BTreeSet<String>>,
}

/// The ways the `#[cfg(..)]`s of a program can go.
#[derive(Debug, Default)]
pub struct Ways {
    /// None where rustc takes none of them.
    pub all: Vec<OneWay>,
    /// Said where `all` has not every one.
    pub part: Option<Part>,
    /// Why others were left out.
    pub twice: Vec<Twice>,
    /// The first `compile_error!`, with its file.
    pub refused: Option<(Option<String>, usize)>,
}

/// One program that a text is.
#[derive(Debug, Clone)]
pub struct OneWay {
    /// What holds there. More than one where every `#[cfg(..)]` says the same in them.
    pub on: Vec<On>,
    pub doubt: Option<Doubt>,
}

/// How many of the ways were chosen.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Part {
    /// There are no more than so many (`None`: more than can be counted).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub of_at_most: Option<u64>,
    /// Whether every three predicates are there together in each way they can be, and every piece of
    /// code that some way has.
    pub every_three: bool,
}

/// Why a way is likely to be no program. rustc knows, and rsfx does not.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Doubt {
    pub name: String,
    pub why: Why,
    pub file: Option<String>,
    pub line: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Why {
    /// It is there twice.
    Twice,
    /// It is not there, as it is in another way.
    Missing,
}

/// A name that some ways have twice, so that they are no program.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Twice {
    pub name: String,
    pub file: Option<String>,
    pub line: usize,
    /// Where it is there twice (`None`: wherever the program is compiled).
    pub place: Option<String>,
}

/// The ways of a program: all of them, or a choice where there are more than `most`. In a package,
/// no feature is there without those it switches on. `None`: it has no `#[cfg(..)]`.
pub fn ways(program: &Program, package: &Package, most: usize) -> Option<Ways> {
    let mut names = Names::default();
    names.read(program, "", None, &Pred::All(Vec::new()));
    let mut said = Said::default();
    read(program, "", None, &Pred::All(Vec::new()), &mut said);
    for (module, (file, all)) in &names.0 {
        said.note_among(all, module, file.as_deref());
    }
    if said.preds.iter().all(Pred::is_none) {
        return None;
    }
    let choice = Choice::new(&said, &names, package);
    let (all, part) = choice.ways(most);
    let doubt = |on: &[On]| on.first().and_then(|on| choice.doubt(on));
    let all: Vec<OneWay> = all
        .into_iter()
        .map(|on| OneWay {
            doubt: doubt(&on),
            on,
        })
        .collect();
    Some(Ways {
        twice: choice.twice(&all),
        refused: said
            .never
            .into_iter()
            .next()
            .map(|(_, file, line)| (file, line)),
        all,
        part,
    })
}

/// Whether a program has a `#[cfg(..)]` at all.
pub fn has_cfg(program: &Program) -> bool {
    let mut said = Said::default();
    read(program, "", None, &Pred::All(Vec::new()), &mut said);
    !said.preds.iter().all(Pred::is_none) || !said.never.is_empty()
}

/// What tells these ways from those: one predicate, or two, that all of these have and none of
/// those does; else all that the first of these has. `None`: there are no others.
pub fn apart(these: &[&On], those: &[&On]) -> Option<String> {
    let first = these.first().filter(|_| !those.is_empty())?;
    let atoms: BTreeSet<&Atom> = these.iter().chain(those).flat_map(|on| on.iter()).collect();
    let all: Vec<(&Atom, bool)> = [true, false]
        .into_iter()
        .flat_map(|is| atoms.iter().map(move |atom| (*atom, is)))
        .collect();
    let has = |on: &On, (atom, is): (&Atom, bool)| on.has(atom) == is;
    let of_these = |one: &(&Atom, bool)| these.iter().all(|on| has(on, *one));
    let write = |(atom, is): (&Atom, bool)| match is {
        true => format!("`{atom}`"),
        false => format!("`not({atom})`"),
    };
    let none_of_those = |parts: &[(&Atom, bool)]| {
        !those
            .iter()
            .any(|on| parts.iter().all(|part| has(on, *part)))
    };
    let common: Vec<(&Atom, bool)> = all.iter().copied().filter(of_these).collect();
    if let Some(one) = common.iter().find(|one| none_of_those(&[**one])) {
        return Some(format!("where {}", write(*one)));
    }
    for (at, one) in common.iter().enumerate() {
        let other = common[at + 1..]
            .iter()
            .find(|other| none_of_those(&[*one, **other]));
        if let Some(other) = other {
            return Some(format!("where {} and {}", write(*one), write(*other)));
        }
    }
    let first: Vec<String> = all
        .into_iter()
        .filter(|one| has(first, *one))
        .map(write)
        .collect();
    Some(format!("for one, where {}", first.join(" and ")))
}

// ---- what the program says ----

/// The `#[cfg(..)]`s of a program, each with those around it, and what cannot be there together.
#[derive(Default)]
struct Said {
    preds: BTreeSet<Pred>,
    pairs: Vec<Pair>,
    /// Where a `compile_error!` stands: in which ways, in which file and on which line.
    never: Vec<(Pred, Option<String>, usize)>,
}

/// Two things with one name in one place.
struct Pair {
    name: String,
    both: [(Pred, Stands); 2],
    module: String,
    file: Option<String>,
    line: usize,
}

impl Said {
    /// Names of which one place has each once.
    fn note_among(&mut self, all: &[Def], module: &str, file: Option<&str>) {
        let mut by_name: BTreeMap<&str, Vec<&Def>> = BTreeMap::new();
        for def in all {
            by_name.entry(&def.name).or_default().push(def);
        }
        for (name, all) in by_name {
            for (at, one) in all.iter().enumerate() {
                // Without a `#[cfg(..)]` it is for rustc to say.
                let others = all[at + 1..].iter().filter(|other| other.cfg != one.cfg);
                self.pairs.extend(others.map(|other| Pair {
                    name: name.to_string(),
                    both: [one, other].map(|def| (def.cfg.clone(), def.stands.clone())),
                    module: module.to_string(),
                    file: file.map(str::to_string),
                    line: other.line,
                }));
            }
        }
    }
}

/// The `#[cfg(..)]`s in some Rust, with where it stands.
struct Text<'a> {
    marked: Marked,
    around: &'a Pred,
    module: &'a str,
    file: Option<&'a str>,
    /// The line it starts on.
    first: usize,
}

impl Text<'_> {
    /// What is asked for at a node, with what is around it.
    fn pred(&self, node: &impl Spanned) -> Pred {
        let at = node.span().byte_range();
        let within = self
            .marked
            .iter()
            .filter(|(range, _)| range.start <= at.start && at.end <= range.end);
        within.fold(self.around.clone(), |all, (_, pred)| all.and(pred))
    }

    fn line(&self, node: &impl Spanned) -> usize {
        self.first + node.span().start().line - 1
    }

    /// Note every `#[cfg(..)]` in it.
    fn note(&self, said: &mut Said) {
        for (range, _) in &self.marked {
            let within = self
                .marked
                .iter()
                .filter(|(other, _)| other.start <= range.start && range.end <= other.end);
            let all = within.fold(self.around.clone(), |all, (_, pred)| all.and(pred));
            said.preds.insert(all);
        }
    }
}

fn read(program: &Program, module: &str, within: Option<&str>, around: &Pred, said: &mut Said) {
    let file = program.file.as_deref().or(within);
    let around = &around.and(&cfg_strip::of_module(program));
    for item in &program.items {
        let own = &around.and(&cfg_strip::of_item(item));
        said.preds.insert(own.clone());
        let mut raw = |raw: &str, first: usize| {
            let text = Text {
                marked: cfg_strip::in_items(raw),
                around,
                module,
                file,
                first,
            };
            text.note(said);
            if let Ok(file) = syn::parse_file(raw) {
                Inner { text: &text, said }.visit_file(&file);
            }
        };
        match item {
            Item::Function(func) => read_fn(func, own, module, file, said),
            Item::ModInline { name, program, .. } => {
                read(program, &submodule(module, name), file, own, said);
            }
            Item::LinearStruct(decl, _) | Item::EffectStruct(decl) => {
                raw(&decl.raw_struct, decl.span.line);
            }
            Item::EffectTrait(decl) => raw(&decl.raw_trait, decl.span.line),
            Item::RawRust { text, span, .. } => raw(text, span.line),
            Item::ImplBlock(block) => {
                for method in &block.methods {
                    let own = &own.and(&Pred::of_text(&method.attr_text()));
                    said.preds.insert(own.clone());
                    read_fn(method, own, module, file, said);
                }
                for member in &block.raw_items {
                    let text = Text {
                        marked: cfg_strip::in_member(&member.text),
                        around: own,
                        module,
                        file,
                        first: member.span.line,
                    };
                    text.note(said);
                }
            }
            Item::EffectAlias(_) | Item::ModDecl { .. } => {}
        }
    }
}

fn read_fn(func: &FnDecl, around: &Pred, module: &str, file: Option<&str>, said: &mut Said) {
    let text = |marked, first| Text {
        marked,
        around,
        module,
        file,
        first,
    };
    for marked in cfg_strip::in_head(func) {
        text(marked, func.head_span.line).note(said);
    }
    let text = text(cfg_strip::in_body(&func.body), func.body_span.line);
    text.note(said);
    let may_say = |word: &str| func.body.contains(word);
    if (may_say("cfg") || may_say("compile_error"))
        && let Ok(body) = parse_body(&func.body, 1)
    {
        Inner { text: &text, said }.visit_block(&body.block);
    }
}

/// Goes through some Rust for what cannot be there.
struct Inner<'a> {
    text: &'a Text<'a>,
    said: &'a mut Said,
}

impl Inner<'_> {
    fn once(&mut self, all: &[Def]) {
        self.said.note_among(all, self.text.module, self.text.file);
    }
}

impl<'ast> Visit<'ast> for Inner<'_> {
    fn visit_macro(&mut self, mac: &'ast syn::Macro) {
        if mac.path.is_ident("compile_error") {
            let (pred, line) = (self.text.pred(mac), self.text.line(mac));
            let file = self.text.file.map(str::to_string);
            self.said.never.push((pred, file, line));
        }
    }

    fn visit_block(&mut self, block: &'ast syn::Block) {
        let items = block.stmts.iter().filter_map(|stmt| match stmt {
            syn::Stmt::Item(item) => Some(item),
            _ => None,
        });
        let all: Vec<Def> = items.flat_map(|item| defs(item, self.text)).collect();
        self.once(&all);
        visit::visit_block(self, block);
    }

    fn visit_fields_named(&mut self, fields: &'ast syn::FieldsNamed) {
        let all = fields.named.iter().filter_map(|field| {
            Some(Def {
                name: field.ident.as_ref()?.to_string(),
                stands: Stands::For(VALUE),
                seen_in: String::new(),
                cfg: self.text.pred(field),
                line: self.text.line(field),
            })
        });
        self.once(&all.collect::<Vec<_>>());
        visit::visit_fields_named(self, fields);
    }

    fn visit_item_enum(&mut self, item: &'ast syn::ItemEnum) {
        let all = item.variants.iter().map(|variant| Def {
            name: variant.ident.to_string(),
            stands: Stands::For(TYPE),
            seen_in: String::new(),
            cfg: self.text.pred(variant),
            line: self.text.line(variant),
        });
        self.once(&all.collect::<Vec<_>>());
        visit::visit_item_enum(self, item);
    }
}

// ---- names ----

/// Namespaces.
const TYPE: u8 = 1;
const VALUE: u8 = 2;

/// What a name stands for.
#[derive(Debug, Clone)]
enum Stands {
    /// Something in these namespaces.
    For(u8),
    /// What a `use` of this path brings.
    Use(Vec<String>),
}

/// One thing that has a name in a module, a block, a struct or an `impl`.
struct Def {
    name: String,
    stands: Stands,
    /// The module that it can be seen in, with all inside of it.
    seen_in: String,
    cfg: Pred,
    line: usize,
}

/// The names each module declares, with its file.
#[derive(Default)]
struct Names(BTreeMap<String, (Option<String>, Vec<Def>)>);

impl Names {
    fn read(&mut self, program: &Program, module: &str, within: Option<&str>, around: &Pred) {
        let file = program.file.as_deref().or(within);
        let around = &around.and(&cfg_strip::of_module(program));
        let mut all = Vec::new();
        for item in &program.items {
            let own = &around.and(&cfg_strip::of_item(item));
            let mut raw = |raw: &str, first: usize| {
                let text = Text {
                    marked: cfg_strip::in_items(raw),
                    around,
                    module,
                    file,
                    first,
                };
                // One that cannot be read is said elsewhere.
                let items = syn::parse_file(raw).map(|file| file.items);
                all.extend(items.iter().flatten().flat_map(|item| defs(item, &text)));
            };
            match item {
                Item::LinearStruct(decl, _) | Item::EffectStruct(decl) => {
                    raw(&decl.raw_struct, decl.span.line);
                }
                Item::EffectTrait(decl) => raw(&decl.raw_trait, decl.span.line),
                Item::RawRust { text, span, .. } => raw(text, span.line),
                Item::Function(func) => all.push(Def {
                    name: func.name.clone(),
                    stands: Stands::For(VALUE),
                    seen_in: seen_of(&func.visibility, module),
                    cfg: own.clone(),
                    line: func.span.line,
                }),
                Item::ModInline {
                    name,
                    span,
                    program,
                    visibility,
                    ..
                } => {
                    all.push(Def {
                        name: name.clone(),
                        stands: Stands::For(TYPE),
                        seen_in: seen_of(visibility, module),
                        cfg: own.clone(),
                        line: span.line,
                    });
                    self.read(program, &submodule(module, name), file, own);
                }
                Item::ModDecl {
                    name,
                    span,
                    visibility,
                    ..
                } => all.push(Def {
                    name: name.clone(),
                    stands: Stands::For(TYPE),
                    seen_in: seen_of(visibility, module),
                    cfg: own.clone(),
                    line: span.line,
                }),
                Item::ImplBlock(block) => {
                    let head = syn::parse_str::<syn::ItemImpl>(&format!("{} {{}}", block.header));
                    let methods = block.methods.iter().map(|method| {
                        let own = own.and(&Pred::of_text(&method.attr_text()));
                        (method.name.clone(), own, method.span.line)
                    });
                    if let Ok(head) = head {
                        all.extend(of_impl(&head, methods, own, block.span.line));
                    }
                }
                Item::EffectAlias(_) => {}
            }
        }
        // Two modules of one path are two only where both are there, which is said above them.
        let known = self.0.entry(module.to_string()).or_default();
        known.0 = file.map(str::to_string);
        known.1.append(&mut all);
    }

    /// Where the two are there together in one namespace: surely, and by the way they are written.
    fn meet(&self, pair: &Pair) -> (Pred, Pred) {
        const STEPS: usize = 8;
        let [one, other] = &pair.both;
        let within = |kind: u8| {
            [one, other].map(|(_, stands)| self.space(stands, &pair.module, kind, STEPS))
        };
        let kinds = [TYPE, VALUE].map(within);
        let both = |parts: Vec<Pred>| {
            all_of([vec![one.0.clone(), other.0.clone(), any_of(parts)]].concat())
        };
        let known = kinds
            .iter()
            .map(|[one, other]| all_of(vec![one.known.clone(), other.known.clone()]));
        let surely = both(known.collect());
        let likely = kinds.iter().map(|two| {
            let one = |space: &Space| any_of(vec![space.known.clone(), space.likely.clone()]);
            all_of(two.iter().map(one).collect())
        });
        let likely = both(likely.collect());
        (
            surely.clone(),
            all_of(vec![likely, Pred::Not(Box::new(surely))]),
        )
    }

    /// Where what a name stands for in `module` is in a namespace.
    fn space(&self, stands: &Stands, module: &str, kind: u8, steps: usize) -> Space {
        let path = match stands {
            Stands::For(kinds) => return Space::known(kinds & kind != 0),
            Stands::Use(path) => path,
        };
        let from = module;
        let mut module = module.to_string();
        let mut rest = path.as_slice();
        while let [first, behind @ ..] = rest
            && !behind.is_empty()
        {
            module = match first.as_str() {
                "crate" => String::new(),
                "self" => module,
                "super" => parent(&module).to_string(),
                _ => submodule(&module, first),
            };
            rest = behind;
        }
        let ([name], Some((_, all))) = (rest, self.0.get(&module)) else {
            return Space::of_outside(path, kind);
        };
        // What cannot be seen from here is not what the `use` brings.
        let is_it = |def: &&Def| def.name == *name && is_within(from, &def.seen_in);
        let mut all = all.iter().filter(is_it).peekable();
        // A `use ..::*` or a macro brings it.
        if all.peek().is_none() || steps == 0 {
            return Space::of_outside(path, kind);
        }
        let (known, likely) = all
            .map(|def| {
                let one = self.space(&def.stands, &module, kind, steps - 1);
                let there = |pred| all_of(vec![def.cfg.clone(), pred]);
                (there(one.known), there(one.likely))
            })
            .unzip();
        Space {
            known: any_of(known),
            likely: any_of(likely),
        }
    }
}

/// All of these, without what says nothing.
fn all_of(parts: Vec<Pred>) -> Pred {
    if parts.iter().any(Pred::is_never) {
        return Pred::Any(Vec::new());
    }
    Pred::All(parts.into_iter().filter(|one| !one.is_none()).collect())
}

/// One of these, without what never holds.
fn any_of(parts: Vec<Pred>) -> Pred {
    if parts.iter().any(Pred::is_none) {
        return Pred::All(Vec::new());
    }
    Pred::Any(parts.into_iter().filter(|one| !one.is_never()).collect())
}

/// Where something is in a namespace.
struct Space {
    known: Pred,
    /// By the way names are written.
    likely: Pred,
}

impl Space {
    fn known(is: bool) -> Self {
        Self::both(is, false)
    }

    fn both(known: bool, likely: bool) -> Self {
        let always = |is| match is {
            true => Pred::All(Vec::new()),
            false => Pred::Any(Vec::new()),
        };
        Self {
            known: always(known),
            likely: always(likely),
        }
    }

    /// Of what is not of the program.
    fn of_outside(path: &[String], kind: u8) -> Self {
        let starts_large = |name: &String| name.starts_with(char::is_uppercase);
        let Some((name, before)) = path.split_last() else {
            return Self::known(false);
        };
        let known = |kinds: u8| Self::known(kinds & kind != 0);
        let likely = |kinds: u8| Self::both(false, kinds & kind != 0);
        let is_of_std = path.first().is_some_and(|first| is_std(first));
        // `std::f64::consts::E` is one, too.
        let is_shouted = !name.contains(char::is_lowercase) && (name.len() > 1 || is_of_std);
        match (starts_large(name), before.last().is_some_and(starts_large)) {
            // A variant.
            (true, true) => likely(TYPE | VALUE),
            (true, false) if is_shouted => likely(VALUE),
            (true, false) if is_of_std => known(TYPE),
            (true, false) => likely(TYPE),
            // A function that rsfx knows an effect of. `std::os::unix` is a module.
            (false, _) if before.len() > 1 && before[1] != "os" && std_effect(path).is_some() => {
                known(VALUE)
            }
            // `std::fs`.
            (false, _) if is_of_std && before.len() == 1 => likely(TYPE),
            (false, _) => likely(VALUE),
        }
    }
}

/// The module that what is written so in `module` can be seen in.
fn seen_of(visibility: &Visibility, module: &str) -> String {
    let public = || syn::Visibility::Public(Default::default());
    let vis = match visibility {
        Visibility::Private => syn::Visibility::Inherited,
        Visibility::Public => public(),
        // What syn cannot read (`pub(a::b)`) is refused by rustc, and counts as `pub`.
        Visibility::Limited(_) => {
            syn::parse_str(&visibility.to_string()).unwrap_or_else(|_| public())
        }
    };
    seen_in(&vis, module)
}

fn vis_of(item: &syn::Item) -> &syn::Visibility {
    match item {
        syn::Item::Const(item) => &item.vis,
        syn::Item::Enum(item) => &item.vis,
        syn::Item::ExternCrate(item) => &item.vis,
        syn::Item::Fn(item) => &item.vis,
        syn::Item::Mod(item) => &item.vis,
        syn::Item::Static(item) => &item.vis,
        syn::Item::Struct(item) => &item.vis,
        syn::Item::Trait(item) => &item.vis,
        syn::Item::TraitAlias(item) => &item.vis,
        syn::Item::Type(item) => &item.vis,
        syn::Item::Union(item) => &item.vis,
        syn::Item::Use(item) => &item.vis,
        _ => &syn::Visibility::Inherited,
    }
}

/// What an item declares in the place it stands in. `_` is no name, and one `macro_rules!` may
/// stand behind another.
fn defs(item: &syn::Item, text: &Text<'_>) -> Vec<Def> {
    let cfg = text.pred(item);
    let line = text.line(item);
    let seen_in = seen_in(vis_of(item), text.module);
    let one = |name: &syn::Ident, stands: Stands| {
        vec![Def {
            name: name.to_string(),
            stands,
            seen_in: seen_in.clone(),
            cfg: cfg.clone(),
            line,
        }]
    };
    let mut all = match item {
        syn::Item::Use(item) => {
            let mut uses = Imports::default();
            uses.add(&item.tree, &mut Vec::new());
            let names: BTreeMap<String, Vec<String>> = uses.names.into_iter().collect();
            let names = names.into_iter().map(|(name, path)| Def {
                name,
                stands: Stands::Use(path),
                seen_in: seen_in.clone(),
                cfg: cfg.clone(),
                line,
            });
            names.collect()
        }
        syn::Item::ExternCrate(item) => {
            let name = item.rename.as_ref().map_or(&item.ident, |(_, name)| name);
            one(name, Stands::For(TYPE))
        }
        syn::Item::Struct(item) => {
            let kinds = match item.fields {
                syn::Fields::Named(_) => TYPE,
                _ => TYPE | VALUE,
            };
            one(&item.ident, Stands::For(kinds))
        }
        syn::Item::Enum(item) => one(&item.ident, Stands::For(TYPE)),
        syn::Item::Union(item) => one(&item.ident, Stands::For(TYPE)),
        syn::Item::Trait(item) => one(&item.ident, Stands::For(TYPE)),
        syn::Item::TraitAlias(item) => one(&item.ident, Stands::For(TYPE)),
        syn::Item::Type(item) => one(&item.ident, Stands::For(TYPE)),
        syn::Item::Mod(item) => one(&item.ident, Stands::For(TYPE)),
        syn::Item::Const(item) => one(&item.ident, Stands::For(VALUE)),
        syn::Item::Static(item) => one(&item.ident, Stands::For(VALUE)),
        syn::Item::Fn(item) => one(&item.sig.ident, Stands::For(VALUE)),
        syn::Item::Impl(item) => {
            let methods = item.items.iter().filter_map(|one| match one {
                syn::ImplItem::Fn(method) => {
                    Some((method.sig.ident.to_string(), text.pred(one), text.line(one)))
                }
                _ => None,
            });
            of_impl(item, methods, &cfg, line)
        }
        _ => Vec::new(),
    };
    all.retain(|def| def.name != "_");
    all
}

/// An `impl` of a trait is there once, and each method of the others is: of the blocks that are
/// written the same.
fn of_impl(
    head: &syn::ItemImpl,
    methods: impl Iterator<Item = (String, Pred, usize)>,
    cfg: &Pred,
    line: usize,
) -> Vec<Def> {
    let (generics, behind) = (&head.generics, &head.generics.where_clause);
    let ty = &head.self_ty;
    if let Some((not, of, _)) = &head.trait_ {
        return vec![Def {
            name: quote!(impl #generics #not #of for #ty #behind).to_string(),
            stands: Stands::For(TYPE),
            seen_in: String::new(),
            cfg: cfg.clone(),
            line,
        }];
    }
    let head = quote!(#generics #ty #behind).to_token_stream().to_string();
    let methods = methods.map(|(name, cfg, line)| Def {
        name: format!("{head}::{name}"),
        stands: Stands::For(VALUE),
        seen_in: String::new(),
        cfg,
        line,
    });
    methods.collect()
}

// ---- which to look at ----

/// What there is to choose from.
struct Choice<'a> {
    said: &'a Said,
    /// The predicates that a target settles, then those that are free.
    atoms: Vec<Atom>,
    /// The targets that differ in the first of these, by their values.
    rows: Vec<Vec<bool>>,
    /// Knows the targets, what the author rules out, and which features go together.
    solver: Solver,
    /// What each `#[cfg(..)]` says.
    preds: Vec<Lit>,
    /// For each pair, that it is no program, and that it is likely to be none.
    pairs: Vec<(Lit, Lit)>,
    likely: Vec<Pred>,
    /// That no name is there twice.
    fine: Lit,
    /// That none is likely to be.
    sure: Lit,
}

impl<'a> Choice<'a> {
    fn new(said: &'a Said, names: &Names, package: &Package) -> Self {
        let mut atoms = BTreeSet::new();
        said.preds.iter().for_each(|pred| pred.atoms(&mut atoms));
        let has = |target: &Target, atom: &Atom| target.has(atom.key(), atom.value());
        let is_of_target = |atom: &Atom| TARGETS.iter().any(|target| has(target, atom));
        let (of_target, free): (Vec<Atom>, Vec<Atom>) = atoms.into_iter().partition(is_of_target);
        let mut rows: Vec<Vec<bool>> = Vec::new();
        for target in TARGETS {
            let row = of_target.iter().map(|atom| has(target, atom)).collect();
            if !rows.contains(&row) {
                rows.push(row);
            }
        }
        let atoms = [of_target, free].concat();
        let mut solver = Solver::new(&atoms);

        let mut targets = Vec::new();
        for row in &rows {
            let target = solver.another();
            for (at, is) in row.iter().enumerate() {
                solver.one_of(&[target.not(), Lit::new(at, *is)]);
            }
            targets.push(target);
        }
        solver.one_of(&targets);
        for (pred, ..) in &said.never {
            let never = solver.of(pred).not();
            solver.one_of(&[never]);
        }
        let asked = |key: &str, value: &str| {
            let atom = Atom::new(key, Some(value));
            let at = atoms.iter().position(|one| *one == atom);
            at.map(|at| Lit::new(at, true))
        };
        // A feature is there with those it switches on.
        for (one, others) in &package.implies {
            for other in others {
                if let (Some(one), Some(other)) = (asked("feature", one), asked("feature", other)) {
                    solver.one_of(&[one.not(), other]);
                }
            }
        }
        // One of the two holds.
        let panics = ["unwind", "abort"].map(|value| asked("panic", value));
        if let [Some(unwind), Some(abort)] = panics {
            solver.one_of(&[unwind, abort]);
            solver.one_of(&[unwind.not(), abort.not()]);
        }

        let preds = said.preds.iter().map(|pred| solver.of(pred)).collect();
        let meets: Vec<(Pred, Pred)> = said.pairs.iter().map(|pair| names.meet(pair)).collect();
        let pairs: Vec<(Lit, Lit)> = meets
            .iter()
            .map(|(surely, likely)| (solver.of(surely), solver.of(likely)))
            .collect();
        let [fine, sure] = [|two: &(Lit, Lit)| two.0, |two: &(Lit, Lit)| two.1].map(|of| {
            let all: Vec<Lit> = pairs.iter().map(of).collect();
            solver.any(&all).not()
        });
        Self {
            said,
            atoms,
            rows,
            solver,
            preds,
            pairs,
            likely: meets.into_iter().map(|(_, likely)| likely).collect(),
            fine,
            sure,
        }
    }

    /// How many values the predicates can have together, if nothing is ruled out.
    fn count(&self) -> Option<u64> {
        let free = self.atoms.len() - self.rows.first().map_or(0, Vec::len);
        let free = 2u64.checked_pow(u32::try_from(free).ok()?)?;
        free.checked_mul(self.rows.len() as u64)
    }

    fn on(&self, values: &[bool]) -> On {
        let there = self.atoms.iter().zip(values).filter(|(_, is)| **is);
        there.map(|(atom, _)| atom.clone()).collect()
    }

    fn doubt(&self, on: &On) -> Option<Doubt> {
        let at = self.likely.iter().position(|likely| likely.holds(on))?;
        let pair = &self.said.pairs[at];
        Some(Doubt {
            name: pair.name.clone(),
            why: Why::Twice,
            file: pair.file.clone(),
            line: pair.line,
        })
    }

    /// The names that some ways have twice, which rustc refuses for nothing else. Each is said once.
    fn twice(&self, all: &[OneWay]) -> Vec<Twice> {
        let those: Vec<&On> = all.iter().flat_map(|way| &way.on).collect();
        let mut seen = BTreeSet::new();
        let mut twice = Vec::new();
        for (pair, (surely, _)) in self.said.pairs.iter().zip(&self.pairs) {
            let named = (&pair.module, &pair.file, &pair.name);
            if seen.contains(&named) {
                continue;
            }
            // With as little as can be beside the two.
            let Found::Way(values) = self.solver.find(&[*surely], &|_, _| false) else {
                continue;
            };
            seen.insert(named);
            twice.push(Twice {
                name: pair.name.clone(),
                file: pair.file.clone(),
                line: pair.line,
                place: apart(&[&self.on(&values)], &those),
            });
        }
        twice
    }

    fn ways(&self, most: usize) -> (Vec<Vec<On>>, Option<Part>) {
        if let Some(count) = self.count()
            && count <= most as u64
        {
            return (self.every(), None);
        }
        if let Some(all) = self.every_program(most) {
            return (all, None);
        }
        let (all, every_three) = match self.solver.find(&[self.fine], &|_, _| false) {
            // Nor is one found that has more to it.
            Found::GivenUp => (Vec::new(), false),
            _ => self.cover(),
        };
        let part = Part {
            of_at_most: self.count(),
            every_three,
        };
        (all, Some(part))
    }

    /// Every way, with all the values that make it.
    fn every(&self) -> Vec<Vec<On>> {
        let of_target = self.rows.first().map_or(0, Vec::len);
        let free = self.atoms.len() - of_target;
        let mut all: BTreeMap<Vec<bool>, Vec<On>> = BTreeMap::new();
        let mut order = Vec::new();
        for bits in 0..1usize << free {
            for row in &self.rows {
                // The first has all of them.
                let values = row.iter().copied();
                let values = values.chain((0..free).map(|at| bits >> at & 1 == 0));
                let held = values.enumerate().map(|(at, is)| Lit::new(at, is));
                let held: Vec<Lit> = held.chain([self.fine]).collect();
                let Found::Way(values) = self.solver.find(&held, &|_, _| false) else {
                    continue;
                };
                let says: Vec<bool> = self.preds.iter().map(|lit| lit.holds(&values)).collect();
                let same = all.entry(says.clone()).or_default();
                if same.is_empty() {
                    order.push(says);
                }
                same.push(self.on(&values));
            }
        }
        order.iter().filter_map(|says| all.remove(says)).collect()
    }

    /// Every way, with some values that make it, where there are no more than `most`: what a
    /// `#[cfg(..)]` can say after what those before it say.
    fn every_program(&self, most: usize) -> Option<Vec<Vec<On>>> {
        let first = |held: &[Lit]| self.solver.find(held, &|_, _| false);
        let start = vec![self.fine];
        let mut left = match first(&start) {
            Found::Way(values) => vec![(0, start, values)],
            Found::None => return Some(Vec::new()),
            Found::GivenUp => return None,
        };
        let mut all = Vec::new();
        while let Some((from, mut held, values)) = left.pop() {
            for at in from..self.preds.len() {
                let says = match self.preds[at] {
                    lit if lit.holds(&values) => lit,
                    lit => lit.not(),
                };
                let other = [held.as_slice(), &[says.not()]].concat();
                match first(&other) {
                    Found::Way(values) => left.push((at + 1, other, values)),
                    Found::None => {}
                    Found::GivenUp => return None,
                }
                held.push(says);
                if all.len() + left.len() >= most {
                    return None;
                }
            }
            all.push(vec![self.on(&values)]);
        }
        Some(all)
    }

    /// Ways that have the values of every three predicates together, wherever a way has them, and
    /// every piece of code, and whether that is so of all of them.
    ///
    /// What is wrong in a way that is likely to be no program is only a warning. So each is looked
    /// for among the others first, and what is seen in such a way does not count there.
    fn cover(&self) -> (Vec<Vec<On>>, bool) {
        let size = self.atoms.len();
        let mut left = Left::new(size, true);
        let mut picked: Vec<Vec<bool>> = Vec::new();
        let mut is_all = true;
        for asked in [vec![self.fine, self.sure], vec![self.fine]] {
            let mut later = Left::new(size, false);
            while let Some(want) = left.first() {
                if self.solver.is_spent() {
                    is_all = false;
                    break;
                }
                let held = want.map(|(at, is)| Lit::new(at, is));
                match self.fill(&held, &asked, &left) {
                    Found::Way(values) => {
                        left.take(&values[..size]);
                        picked.push(values);
                    }
                    Found::GivenUp => {
                        is_all = false;
                        left.put(want, false);
                    }
                    Found::None => {
                        left.put(want, false);
                        later.put(want, true);
                        // Most often two of them do not go together, whatever the third is.
                        for (at, other) in [(0, 1), (0, 2), (1, 2)] {
                            let two = [&[held[at], held[other]], asked.as_slice()].concat();
                            if self.solver.find(&two, &|_, _| false) == Found::None {
                                left.move_two(want[at], want[other], &mut later);
                            }
                        }
                    }
                }
            }
            for lit in &self.preds {
                if !picked.iter().any(|values| lit.holds(values)) {
                    match self.fill(&[*lit], &asked, &left) {
                        Found::Way(values) => picked.push(values),
                        Found::None => {}
                        Found::GivenUp => is_all = false,
                    }
                }
            }
            left = later;
        }
        let mut seen = BTreeSet::new();
        picked.retain(|values| {
            let says: Vec<bool> = self.preds.iter().map(|lit| lit.holds(values)).collect();
            seen.insert(says)
        });
        let picked = picked.iter().map(|values| vec![self.on(values)]);
        (picked.collect(), is_all)
    }

    /// A way in which these are so, with many of the threes that are left.
    fn fill(&self, held: &[Lit], asked: &[Lit], left: &Left) -> Found {
        let size = self.atoms.len();
        let prefer = |settled: &[Option<bool>], at: usize| {
            at < size && {
                let [yes, no] = [true, false].map(|is| left.gain(&settled[..size], at, is));
                yes >= no
            }
        };
        self.solver.find(&[held, asked].concat(), &prefer)
    }
}

/// The values of three predicates each, that are still to be looked at together.
struct Left {
    size: usize,
    all: Vec<bool>,
    /// None of those before it is left.
    next: usize,
}

type Three = [(usize, bool); 3];

impl Left {
    /// Of so many predicates: all threes, or none.
    fn new(size: usize, is_all: bool) -> Self {
        let mut left = Self {
            size,
            all: vec![false; size * size * size * 8],
            next: 0,
        };
        if !is_all {
            return left;
        }
        for a in 0..size {
            for b in a + 1..size {
                for c in b + 1..size {
                    for bits in 0..8 {
                        let is = |nth: usize| bits >> nth & 1 == 0;
                        let at = left.at([(a, is(0)), (b, is(1)), (c, is(2))]);
                        left.all[at] = true;
                    }
                }
            }
        }
        left
    }

    fn at(&self, [a, b, c]: Three) -> usize {
        let bits = usize::from(a.1) | usize::from(b.1) << 1 | usize::from(c.1) << 2;
        ((a.0 * self.size + b.0) * self.size + c.0) * 8 + bits
    }

    fn first(&mut self) -> Option<Three> {
        self.next += self.all[self.next..].iter().position(|is| *is)?;
        let (three, bits) = (self.next / 8, self.next % 8);
        let is = |nth: usize| bits >> nth & 1 == 1;
        let (a, b, c) = (
            three / self.size / self.size,
            three / self.size % self.size,
            three % self.size,
        );
        Some([(a, is(0)), (b, is(1)), (c, is(2))])
    }

    fn put(&mut self, three: Three, is: bool) {
        let at = self.at(three);
        self.all[at] = is;
    }

    /// How many are left of `at` with two others, if it is so: with the values that these have,
    /// or with any where that is not settled.
    fn gain(&self, settled: &[Option<bool>], at: usize, is: bool) -> usize {
        let others = |from: usize| (from..self.size).filter(move |other| *other != at);
        let values = |other: usize| match settled[other] {
            Some(is) => [Some(is), None],
            None => [Some(true), Some(false)],
        };
        let mut count = 0;
        for a in others(0) {
            for b in others(a + 1) {
                for one in values(a).into_iter().flatten() {
                    for other in values(b).into_iter().flatten() {
                        let mut three = [(a, one), (b, other), (at, is)];
                        three.sort_unstable();
                        count += usize::from(self.all[self.at(three)]);
                    }
                }
            }
        }
        count
    }

    /// Leave two values, with any third, to another.
    fn move_two(&mut self, one: (usize, bool), other: (usize, bool), to: &mut Self) {
        for third in (0..self.size).filter(|at| ![one.0, other.0].contains(at)) {
            for is in [true, false] {
                let mut three = [one, other, (third, is)];
                three.sort_unstable();
                if self.all[self.at(three)] {
                    self.put(three, false);
                    to.put(three, true);
                }
            }
        }
    }

    fn take(&mut self, values: &[bool]) {
        for c in 0..values.len() {
            for b in 0..c {
                for a in 0..b {
                    self.put([(a, values[a]), (b, values[b]), (c, values[c])], false);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::parser::parse_program;

    const MOST: usize = 64;

    fn of(text: &str, package: &Package, most: usize) -> Ways {
        ways(&parse_program(text).unwrap(), package, most).unwrap_or_default()
    }

    /// What holds in each way.
    fn first(ways: &Ways) -> Vec<&On> {
        ways.all.iter().map(|way| &way.on[0]).collect()
    }

    /// The ways of a program, each as what holds there.
    fn all(text: &str) -> Vec<String> {
        written(&of(text, &Package::default(), MOST))
    }

    fn written(ways: &Ways) -> Vec<String> {
        let all = first(ways).into_iter().map(|on| {
            let atoms: Vec<String> = on.iter().map(ToString::to_string).collect();
            atoms.join(" ")
        });
        let mut all: Vec<String> = all.collect();
        all.sort();
        all
    }

    fn preds(all: &[&str]) -> String {
        let items = all.iter().enumerate();
        items
            .map(|(nth, pred)| format!("#[cfg({pred})]\nfn f{nth}() {{}}\n"))
            .collect()
    }

    #[test]
    fn a_visibility_says_which_module_sees_what_has_it() {
        let limited = |limit: &str| Visibility::Limited(limit.to_string());
        for (visibility, seen_in) in [
            (Visibility::Private, "m::n"),
            (Visibility::Public, ""),
            (limited("(crate)"), ""),
            (limited("(super)"), "m"),
            (limited("(self)"), "m::n"),
            (limited("(in crate::m)"), "m"),
            // Refused by rustc, and no path to syn.
            (limited("(a::b)"), ""),
        ] {
            assert_eq!(seen_of(&visibility, "m::n"), seen_in, "{visibility}");
        }
    }

    #[test]
    fn a_platform_is_one_that_rustc_knows() {
        assert!(all("fn f() {}").is_empty());
        assert_eq!(all(&preds(&["unix", "windows"])), ["", "unix", "windows"]);
        assert_eq!(
            all(&preds(&["target_os = \"linux\"", "unix"])),
            ["", "target_os = \"linux\" unix", "unix"]
        );
        // What stands for the same on every target is one.
        assert_eq!(
            all(&preds(&["unix", "target_family = \"unix\""])),
            ["", "target_family = \"unix\" unix"]
        );
        // One that no target has hangs on nothing that is known.
        assert_eq!(
            all(&preds(&["target_os = \"mine\""])),
            ["", "target_os = \"mine\""]
        );
    }

    #[test]
    fn what_no_target_settles_goes_both_ways() {
        assert_eq!(
            all(&preds(&["unix", "feature = \"a\""])),
            ["", "feature = \"a\"", "feature = \"a\" unix", "unix"]
        );
        // Two ways are one where every `#[cfg(..)]` says the same.
        assert_eq!(
            all(&preds(&["any(test, feature = \"a\")"])).len(),
            2,
            "there or not"
        );
        assert_eq!(
            all(&preds(&["panic = \"abort\"", "panic = \"unwind\""])),
            ["panic = \"abort\"", "panic = \"unwind\""]
        );
        assert_eq!(all(&preds(&["panic = \"abort\""])).len(), 2);
    }

    #[test]
    fn a_way_the_author_rules_out_is_none() {
        let cfgs = preds(&["unix", "windows"]);
        let only = "#[cfg(not(any(unix, windows)))]\ncompile_error!(\"unix or windows\");\n";
        assert_eq!(all(&format!("{cfgs}{only}")), ["unix", "windows"]);
        let inside = "fn g() {\n#[cfg(windows)]\ncompile_error!(\"no\");\n}\n";
        assert_eq!(all(&format!("{cfgs}{inside}")), ["", "unix"]);
        // Of every way, it is no reason to look at none.
        assert!(all(&format!("{cfgs}compile_error!(\"no\");\n")).is_empty());
    }

    #[test]
    fn a_feature_comes_with_those_it_switches_on() {
        let set = |all: &[&str]| all.iter().map(ToString::to_string).collect();
        let package = Package {
            implies: [("a".to_string(), set(&["b", "unasked"]))].into(),
            crates: None,
        };
        let text = preds(&["feature = \"a\"", "feature = \"b\""]);
        assert_eq!(
            written(&of(&text, &package, MOST)),
            ["", "feature = \"a\" feature = \"b\"", "feature = \"b\""]
        );
    }

    #[derive(Debug, PartialEq)]
    enum Meet {
        Never,
        Likely,
        Surely,
    }

    /// Two things of one name where `a` and `b` hold: whether that is known to be no program, may
    /// be none, or is one.
    #[track_caller]
    fn assert_two(one: &str, other: &str, rest: &str, meet: Meet) {
        for (one, other) in [(one, other), (other, one)] {
            let text = format!("#[cfg(a)]\n{one}\n#[cfg(b)]\n{other}\n{rest}\n");
            let ways = of(&text, &Package::default(), MOST);
            let both = ways.all.iter().find(|way| way.on[0].iter().count() == 2);
            let found = match both.map(|way| &way.doubt) {
                None => Meet::Surely,
                Some(Some(doubt)) => {
                    assert_eq!(doubt.why, Why::Twice);
                    Meet::Likely
                }
                Some(None) => Meet::Never,
            };
            assert_eq!(found, meet, "{text}");
            assert_eq!(ways.all.len(), if both.is_some() { 4 } else { 3 }, "{text}");
            let said = ways.twice.iter().map(|one| one.place.as_deref().unwrap());
            let said: Vec<&str> = said.collect();
            match meet {
                Meet::Surely => assert_eq!(said, ["where `a` and `b`"], "{text}"),
                _ => assert!(said.is_empty(), "{text}: {said:?}"),
            }
        }
    }

    #[test]
    fn two_of_a_name_are_no_program_where_both_are_there() {
        use Meet::{Likely, Never, Surely};
        assert_two("fn f() {}", "fn f() {}", "", Surely);
        assert_two("struct T;", "enum T {}", "", Surely);
        assert_two("mod m {}", "struct m { n: u64 }", "", Surely);
        assert_two("fn f() {}", "use m::f;", "mod m { pub fn f() {} }", Surely);
        assert_two(
            "impl Clone for T {}",
            "impl Clone for T {}",
            "struct T;",
            Surely,
        );
        assert_two(
            "impl T { fn f() {} }",
            "impl T { fn f() {} }",
            "struct T;",
            Surely,
        );
        assert_two("use std::time::Instant;", "struct Instant;", "", Surely);
        // Each in a namespace of its own.
        assert_two("fn f() {}", "mod f {}", "", Never);
        assert_two("fn T() {}", "struct T { n: u64 }", "", Never);
        assert_two("mod f {}", "use m::f;", "mod m { pub fn f() {} }", Never);
        assert_two("use m::T;", "fn T() {}", "mod m { pub enum T {} }", Never);
        // No name at all.
        assert_two("const _: u64 = 1;", "const _: u64 = 1;", "", Never);
        assert_two("use m::A as _;", "use m::B as _;", "", Never);
        assert_two("use m::*;", "use n::*;", "", Never);
        // Blocks for two instances of one type.
        assert_two(
            "impl T<u8> { fn f() {} }",
            "impl T<u16> { fn f() {} }",
            "struct T<X>(X);",
            Never,
        );
        // A `use` brings what can be seen from where it stands.
        let hidden = "mod m { pub mod run {} fn run() {} }";
        assert_two("use m::run;", "fn run() {}", hidden, Never);
        assert_two("use m::run;", "mod run {}", hidden, Surely);
        let shown = "mod m { pub mod run {} pub(crate) fn run() {} }";
        assert_two("use m::run;", "fn run() {}", shown, Surely);
        assert_two("use std::f64::consts::E;", "enum E {}", "", Never);
        // Of another crate, what it is can only be told by how it is written.
        assert_two("use log::Entry;", "struct Entry { n: u64 }", "", Likely);
        assert_two("use log::entry;", "fn entry() {}", "", Likely);
        assert_two("use log::entry;", "struct entry { n: u64 }", "", Never);
    }

    #[test]
    fn what_tells_some_ways_from_others_is_short() {
        let on = |all: &[&str]| -> On { all.iter().map(|one| Atom::new(one, None)).collect() };
        let place = |these: &[&[&str]], those: &[&[&str]]| {
            let [these, those] = [these, those].map(|all| {
                let all = all.iter().map(|one| on(one));
                all.collect::<Vec<On>>()
            });
            apart(
                &these.iter().collect::<Vec<_>>(),
                &those.iter().collect::<Vec<_>>(),
            )
        };
        assert_eq!(place(&[&["a"], &[]], &[]), None);
        assert_eq!(place(&[&["a"]], &[&[]]).unwrap(), "where `a`");
        assert_eq!(place(&[&[]], &[&["a"]]).unwrap(), "where `not(a)`");
        assert_eq!(
            place(&[&["a"], &["a", "b"]], &[&["b"], &[]]).unwrap(),
            "where `a`"
        );
        assert_eq!(
            place(&[&["a"]], &[&["b"], &["a", "b"], &[]]).unwrap(),
            "where `a` and `not(b)`"
        );
        // Neither one nor two tell them.
        assert_eq!(
            place(&[&["a"], &["b"]], &[&["a", "b"], &[]]).unwrap(),
            "for one, where `a` and `not(b)`"
        );
    }

    /// The values of every three of these features that are there together in some of the ways.
    fn threes(ways: &[&On], names: &[String]) -> BTreeSet<Vec<(usize, bool)>> {
        let mut out = BTreeSet::new();
        for on in ways {
            let has = |at: usize| (at, on.has(&Atom::new("feature", Some(&names[at]))));
            for a in 0..names.len() {
                for b in 0..a {
                    out.extend((0..b).map(|c| vec![has(c), has(b), has(a)]));
                }
            }
        }
        out
    }

    #[test]
    fn of_too_many_ways_every_three_predicates_are_seen_together() {
        const COUNT: usize = 12;
        let names: Vec<String> = (0..COUNT).map(|nth| format!("f{nth}")).collect();
        let each: Vec<String> = names
            .iter()
            .map(|name| format!("feature = \"{name}\""))
            .collect();
        let mut text = preds(&each.iter().map(String::as_str).collect::<Vec<_>>());
        let ways = of(&text, &Package::default(), MOST);
        let part = Part {
            of_at_most: Some(4096),
            every_three: true,
        };
        assert_eq!(ways.part, Some(part));
        assert!(ways.all.len() < 40, "{}", ways.all.len());
        let every = COUNT * (COUNT - 1) * (COUNT - 2) / 6 * 8;
        assert_eq!(threes(&first(&ways), &names).len(), every);

        // Code that needs more than three of them is seen, too.
        let asked: Vec<String> = each
            .iter()
            .enumerate()
            .map(|(nth, one)| match nth % 3 {
                0 => one.clone(),
                _ => format!("not({one})"),
            })
            .collect();
        text.push_str(&format!(
            "#[cfg(all({}))]\nfn all() {{}}\n",
            asked.join(", ")
        ));
        let ways = of(&text, &Package::default(), MOST);
        let has = |on: &On, at: usize| on.has(&Atom::new("feature", Some(&names[at])));
        let is_asked = |on: &On| (0..COUNT).all(|at| has(on, at) == (at % 3 == 0));
        assert!(first(&ways).into_iter().any(is_asked));
        // With as many as there are, none is left out.
        let ways = of(&text, &Package::default(), 4096);
        assert_eq!((ways.part, ways.all.len()), (None, 4096));
    }

    #[test]
    fn the_ways_that_are_no_program_are_not_among_the_chosen() {
        // Twelve features, of which `f0` and `f1` do not go together.
        let names: Vec<String> = (0..12).map(|nth| format!("feature = \"f{nth}\"")).collect();
        let mut text = preds(&names.iter().map(String::as_str).collect::<Vec<_>>());
        text.push_str("#[cfg(feature = \"f0\")]\nstruct T;\n#[cfg(feature = \"f1\")]\nstruct T;\n");
        let ways = of(&text, &Package::default(), MOST);
        let both = |on: &On| ["f0", "f1"].map(|one| on.has(&Atom::new("feature", Some(one))));
        assert!(first(&ways).into_iter().all(|on| both(on) != [true, true]));
        assert_eq!(ways.twice.len(), 1, "{:?}", ways.twice);
        assert_eq!(ways.twice[0].name, "T");
    }

    /// What a `#[cfg(..)]` asks for that none of these features has, or two of them have.
    fn features(name: &str, count: usize) -> Vec<String> {
        let all = 0..count;
        all.map(|nth| format!("feature = \"{name}{nth}\""))
            .collect()
    }

    /// Exactly one of these, as a `compile_error!` says.
    fn exactly_one(all: &[String]) -> String {
        let mut text = format!(
            "#[cfg(not(any({})))]\ncompile_error!(\"one\");\n",
            all.join(", ")
        );
        for (nth, one) in all.iter().enumerate() {
            for other in &all[nth + 1..] {
                text.push_str(&format!(
                    "#[cfg(all({one}, {other}))]\ncompile_error!(\"one\");\n"
                ));
            }
        }
        text
    }

    #[test]
    fn code_for_when_none_of_many_features_is_there_is_seen() {
        for count in [11, 12, 13, 16, 30] {
            let all = features("f", count);
            for (asked, is_there) in [
                (format!("not(any({}))", all.join(", ")), false),
                (format!("all({})", all.join(", ")), true),
            ] {
                let each: Vec<&str> = all.iter().map(String::as_str).collect();
                let text = format!("{}#[cfg({asked})]\nfn last() {{}}\n", preds(&each));
                let ways = of(&text, &Package::default(), MOST);
                let has_all = |on: &On| on.iter().count() == if is_there { count } else { 0 };
                assert!(first(&ways).into_iter().any(has_all), "{asked}");
                assert!(ways.part.is_some_and(|part| part.every_three));
            }
        }
    }

    #[test]
    fn one_of_each_group_is_found_however_many_groups_there_are() {
        for (groups, size) in [(4, 3), (6, 2), (6, 3), (8, 2)] {
            let all = (0..groups).map(|group| features(&format!("g{group}x"), size));
            let all: Vec<Vec<String>> = all.collect();
            let mut text: String = all.iter().map(|group| exactly_one(group)).collect();
            let each: Vec<&str> = all.iter().flatten().map(String::as_str).collect();
            text.push_str(&preds(&each));
            let ways = of(&text, &Package::default(), MOST);
            let count = size.pow(groups);
            match count <= MOST {
                true => assert_eq!((ways.all.len(), &ways.part), (count, &None)),
                false => assert!(ways.part.as_ref().is_some_and(|part| part.every_three)),
            }
            // Every three that go together: no two of one group, and not none of all of it.
            let names =
                (0..groups).flat_map(|group| (0..size).map(move |nth| format!("g{group}x{nth}")));
            let names: Vec<String> = names.collect();
            let may_be = |three: &[(usize, bool)]| {
                (0..groups as usize).all(|group| {
                    let of_group = three.iter().copied().filter(|(at, _)| at / size == group);
                    let (yes, no): (Vec<_>, Vec<_>) = of_group.partition(|(_, is)| *is);
                    yes.len() < 2 && no.len() < size
                })
            };
            let mut every = BTreeSet::new();
            for c in 0..names.len() {
                for (b, a) in (0..c).flat_map(|b| (0..b).map(move |a| (b, a))) {
                    for bits in 0..8 {
                        let is = |nth: usize| bits >> nth & 1 == 1;
                        every.insert(vec![(a, is(0)), (b, is(1)), (c, is(2))]);
                    }
                }
            }
            every.retain(|three| may_be(three));
            assert_eq!(threes(&first(&ways), &names), every, "{groups} of {size}");
            // As many as there are groups, and each one at least once.
            let on = ways.all.iter().map(|way| &way.on[0]);
            assert!(on.clone().all(|on| on.iter().count() == groups as usize));
            let seen: BTreeSet<&Atom> = on.flat_map(On::iter).collect();
            assert_eq!(seen.len(), each.len());
            // The author knows of those that are left out.
            assert!(ways.twice.is_empty());
        }
    }

    #[test]
    fn one_of_many_is_a_few_ways_and_all_there_are() {
        let all = features("chip", 40);
        let sizes = all
            .iter()
            .map(|one| format!("#[cfg({one})]\nconst SIZE: u64 = 1;\n"));
        let sizes: String = sizes.collect();
        let ways = of(
            &format!("{}{sizes}", exactly_one(&all)),
            &Package::default(),
            MOST,
        );
        assert_eq!((ways.all.len(), ways.part), (40, None));
        assert!(ways.twice.is_empty());
        // As many as may be looked at, and one more.
        let few = format!("{}{}", exactly_one(&all[..10]), preds(&[&all[0]]));
        let few = format!(
            "{few}{}",
            preds(&all[..10].iter().map(String::as_str).collect::<Vec<_>>())
        );
        assert!(of(&few, &Package::default(), 10).part.is_none());
        assert!(of(&few, &Package::default(), 9).part.is_some());
        // Where nobody says so, it is said of the name, and once.
        let ways = of(&sizes, &Package::default(), MOST);
        assert_eq!((ways.all.len(), ways.part), (41, None));
        assert_eq!(ways.twice.len(), 1, "{:?}", ways.twice);
    }

    #[test]
    fn what_can_be_seen_without_a_doubt_is_seen_so() {
        // Twelve features, of which `f0` and `f1` are likely not to go together.
        const COUNT: usize = 12;
        let names: Vec<String> = (0..COUNT).map(|nth| format!("f{nth}")).collect();
        let each = features("f", COUNT);
        let mut text = preds(&each.iter().map(String::as_str).collect::<Vec<_>>());
        text.push_str("#[cfg(feature = \"f0\")]\nuse log::Entry;\n#[cfg(feature = \"f1\")]\nstruct Entry { n: u64 }\n");
        let ways = of(&text, &Package::default(), MOST);
        let sure = ways.all.iter().filter(|way| way.doubt.is_none());
        let sure: Vec<&On> = sure.map(|way| &way.on[0]).collect();
        // All but those with both of them, and any third.
        let every = COUNT * (COUNT - 1) * (COUNT - 2) / 6 * 8;
        assert_eq!(threes(&sure, &names).len(), every - (COUNT - 2) * 2);
        assert_eq!(threes(&first(&ways), &names).len(), every);
    }

    #[test]
    fn what_can_be_there_is_seen_and_without_a_doubt_if_it_can_be() {
        const COUNT: usize = 8;
        let names: Vec<String> = (0..COUNT).map(|nth| format!("f{nth}")).collect();
        let mut seed = 11u64;
        let mut next = |sides: usize| {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            (seed >> 33) as usize % sides
        };
        let (mut hidden, mut doubted) = (0, 0);
        for _ in 0..60 {
            // Some features, each with what it is: `f0`, and `not(f1)`.
            let mut some = |count: usize| -> BTreeMap<usize, bool> {
                (0..count).map(|_| (next(COUNT), next(2) == 0)).collect()
            };
            let ruled_out: Vec<_> = (0..12).map(|nth| some(2 + nth % 2)).collect();
            let code: Vec<_> = (0..6).map(|_| some(6)).collect();
            let written = |all: &BTreeMap<usize, bool>| {
                let each = all.iter().map(|(at, is)| match is {
                    true => format!("feature = \"f{at}\""),
                    false => format!("not(feature = \"f{at}\")"),
                });
                each.collect::<Vec<_>>().join(", ")
            };
            // Each by itself, so that no two ways are one program.
            let each = features("f", COUNT);
            let mut text = preds(&each.iter().map(String::as_str).collect::<Vec<_>>());
            for all in &ruled_out {
                text.push_str(&format!(
                    "#[cfg(all({}))]\ncompile_error!(\"\");\n",
                    written(all)
                ));
            }
            for (nth, all) in code.iter().enumerate() {
                text.push_str(&format!(
                    "#[cfg(all({}))]\nfn c{nth}() {{}}\n",
                    written(all)
                ));
            }
            text.push_str("#[cfg(feature = \"f0\")]\nuse log::Entry;\n#[cfg(feature = \"f1\")]\nstruct Entry { n: u64 }\n");

            let ways = of(&text, &Package::default(), 1);
            let on = |bits: usize| -> On {
                let there = (0..COUNT).filter(|at| bits >> at & 1 == 1);
                there
                    .map(|at| Atom::new("feature", Some(&names[at])))
                    .collect()
            };
            let has = |on: &On, at: usize| on.has(&Atom::new("feature", Some(&names[at])));
            let holds = |on: &On, all: &BTreeMap<usize, bool>| {
                all.iter().all(|(at, is)| has(on, *at) == *is)
            };
            let every = (0..1 << COUNT).map(on);
            let every: Vec<On> = every
                .filter(|on| !ruled_out.iter().any(|all| holds(on, all)))
                .collect();
            let seen: Vec<&On> = first(&ways);
            let sure = |on: &&On| !(has(on, 0) && has(on, 1));
            for (every, seen) in [
                (every.iter().collect::<Vec<_>>(), seen.clone()),
                (
                    every.iter().filter(sure).collect(),
                    seen.into_iter().filter(sure).collect(),
                ),
            ] {
                assert_eq!(threes(&seen, &names), threes(&every, &names), "{text}");
                for all in &code {
                    let is_in = |ways: &[&On]| ways.iter().any(|on| holds(on, all));
                    assert_eq!(is_in(&seen), is_in(&every), "{all:?} of\n{text}");
                    hidden += usize::from(!is_in(&every));
                }
            }
            doubted += ways.all.iter().filter(|way| way.doubt.is_some()).count();
        }
        assert!(hidden > 50 && doubted > 50, "{hidden} {doubted}");
    }

    #[test]
    fn what_takes_too_long_to_find_is_not_said_to_be_nowhere() {
        // So many things, each in one of so many places, no two in one.
        let text = |things: usize, places: usize| {
            let at = |thing: usize, place: usize| format!("feature = \"t{thing}p{place}\"");
            let mut text = String::new();
            for thing in 0..things {
                let all: Vec<String> = (0..places).map(|place| at(thing, place)).collect();
                text.push_str(&format!(
                    "#[cfg(not(any({})))]\ncompile_error!(\"\");\n",
                    all.join(", ")
                ));
                for (other, place) in
                    (0..thing).flat_map(|other| (0..places).map(move |place| (other, place)))
                {
                    let two = format!("{}, {}", at(thing, place), at(other, place));
                    text.push_str(&format!("#[cfg(all({two}))]\ncompile_error!(\"\");\n"));
                }
            }
            text
        };
        // Few enough to know that there is none.
        let few = of(&text(5, 4), &Package::default(), MOST);
        assert!(few.all.is_empty() && few.part.is_none());
        let many = of(&text(11, 10), &Package::default(), MOST);
        assert!(many.all.is_empty() && many.part.is_some_and(|part| !part.every_three));
    }

    #[test]
    fn what_rustc_takes_nowhere_has_no_way() {
        for text in [
            "#[cfg(unix)]\nfn f() {}\ncompile_error!(\"no\");\n",
            "#[cfg(unix)]\nfn f() {}\n#[cfg(not(unix))]\nfn f() {}\n#[cfg(any(unix, not(unix)))]\nfn f() {}\n",
        ] {
            let ways = ways(&parse_program(text).unwrap(), &Package::default(), MOST);
            let ways = ways.expect("it has a `#[cfg(..)]`");
            assert!(ways.all.is_empty() && ways.part.is_none(), "{text}");
        }
        let plain = parse_program("fn f() {}\n").unwrap();
        assert!(ways(&plain, &Package::default(), MOST).is_none());
    }
}
