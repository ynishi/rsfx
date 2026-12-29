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
//! three predicates together, wherever a way has them, and every piece of code at least once.

use std::collections::{BTreeMap, BTreeSet};

use quote::{ToTokens, quote};
use serde::Serialize;
use syn::spanned::Spanned;
use syn::visit::{self, Visit};

use crate::domain::ast::{FnDecl, Item, Program};
use crate::domain::body::parse_body;
use crate::domain::cfg::{Atom, On, Pred};
use crate::domain::cfg_strip::{self, Marked};
use crate::domain::std_effects::std_effect;
use crate::domain::symbols::{Imports, is_std, parent, submodule};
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
    /// None where the program has no `#[cfg(..)]`, or none that rustc takes.
    pub all: Vec<(On, Option<Doubt>)>,
    /// How many there are, where `all` has not every one.
    pub of: Option<u64>,
    /// Why others were left out.
    pub twice: Vec<Twice>,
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
    /// Where it is there twice.
    pub place: String,
}

/// The ways of a program: all of them, or a choice where there are more than `most`. In a package,
/// no feature is there without those it switches on.
pub fn ways(program: &Program, package: &Package, most: u64) -> Ways {
    let mut names = Names::default();
    names.read(program, "", None, &Pred::All(Vec::new()));
    let mut said = Said::default();
    read(program, "", None, &Pred::All(Vec::new()), &mut said);
    for (module, (file, all)) in &names.0 {
        said.note_among(all, module, file.as_deref());
    }
    if said.preds.iter().all(Pred::is_none) {
        return Ways::default();
    }
    let choice = Choice::new(&said, &names, package);
    let count = choice.count();
    let (picked, of) = match count <= most {
        true => (choice.every(), None),
        false => (choice.cover(), Some(count)),
    };
    let mut twice = Vec::new();
    for pair in &said.pairs {
        let is_twice = |on: &&On| names.meet(pair, on) == Meet::Surely;
        let (these, those): (Vec<&On>, Vec<&On>) = picked.iter().partition(is_twice);
        if let Some(place) = apart(&these, &those) {
            let one = Twice {
                name: pair.name.clone(),
                file: pair.file.clone(),
                line: pair.line,
                place,
            };
            if !twice.contains(&one) {
                twice.push(one);
            }
        }
    }
    // Two are one where every `#[cfg(..)]` says the same in both.
    let mut seen = BTreeSet::new();
    let mut all = Vec::new();
    for on in picked.into_iter().filter(|on| choice.is_program(on)) {
        let says: Vec<bool> = said.preds.iter().map(|pred| pred.holds(&on)).collect();
        if seen.insert(says) {
            let doubt = choice.doubt(&on);
            all.push((on, doubt));
        }
    }
    Ways { all, of, twice }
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
    /// Where a `compile_error!` stands.
    never: Vec<Pred>,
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
            self.said.never.push(self.text.pred(mac));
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
                    cfg: own.clone(),
                    line: func.span.line,
                }),
                Item::ModInline {
                    name,
                    span,
                    program,
                    ..
                } => {
                    all.push(Def {
                        name: name.clone(),
                        stands: Stands::For(TYPE),
                        cfg: own.clone(),
                        line: span.line,
                    });
                    self.read(program, &submodule(module, name), file, own);
                }
                Item::ModDecl { name, span, .. } => all.push(Def {
                    name: name.clone(),
                    stands: Stands::For(TYPE),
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

    /// Whether the two are there together, in one namespace.
    fn meet(&self, pair: &Pair, on: &On) -> Meet {
        const STEPS: usize = 8;
        let [one, other] = &pair.both;
        if !one.0.holds(on) || !other.0.holds(on) {
            return Meet::Never;
        }
        let [one, other] =
            [one, other].map(|(_, stands)| self.space(stands, &pair.module, on, STEPS));
        if one.known & other.known != 0 {
            Meet::Surely
        } else if (one.known | one.likely) & (other.known | other.likely) != 0 {
            Meet::Likely
        } else {
            Meet::Never
        }
    }

    /// The namespaces of what a name stands for.
    fn space(&self, stands: &Stands, module: &str, on: &On, steps: usize) -> Space {
        let path = match stands {
            Stands::For(kinds) => return Space::known(*kinds),
            Stands::Use(path) => path,
        };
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
            return Space::of_outside(path);
        };
        let mut all = all.iter().filter(|def| def.name == *name).peekable();
        // A `use ..::*` or a macro brings it.
        if all.peek().is_none() || steps == 0 {
            return Space::of_outside(path);
        }
        let there = all.filter(|def| def.cfg.holds(on));
        there.fold(Space::default(), |all, def| {
            let one = self.space(&def.stands, &module, on, steps - 1);
            Space {
                known: all.known | one.known,
                likely: all.likely | one.likely,
            }
        })
    }
}

/// Whether two things of one name are there together.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Meet {
    Never,
    Likely,
    Surely,
}

/// The namespaces something is in.
#[derive(Default, Clone, Copy)]
struct Space {
    known: u8,
    /// By the way names are written.
    likely: u8,
}

impl Space {
    fn known(known: u8) -> Self {
        Self { known, likely: 0 }
    }

    /// Of what is not of the program.
    fn of_outside(path: &[String]) -> Self {
        let starts_large = |name: &String| name.starts_with(char::is_uppercase);
        let Some((name, before)) = path.split_last() else {
            return Self::default();
        };
        let likely = |likely| Self { known: 0, likely };
        let is_of_std = path.first().is_some_and(|first| is_std(first));
        let is_shouted = name.len() > 1 && !name.contains(char::is_lowercase);
        match (starts_large(name), before.last().is_some_and(starts_large)) {
            // A variant.
            (true, true) => likely(TYPE | VALUE),
            (true, false) if is_shouted => likely(VALUE),
            (true, false) if is_of_std => Self::known(TYPE),
            (true, false) => likely(TYPE),
            // A function that rsfx knows an effect of. `std::os::unix` is a module.
            (false, _) if before.len() > 1 && before[1] != "os" && std_effect(path).is_some() => {
                Self::known(VALUE)
            }
            // `std::fs`.
            (false, _) if is_of_std && before.len() == 1 => likely(TYPE),
            (false, _) => likely(VALUE),
        }
    }
}

/// What an item declares in the place it stands in. `_` is no name, and one `macro_rules!` may
/// stand behind another.
fn defs(item: &syn::Item, text: &Text<'_>) -> Vec<Def> {
    let cfg = text.pred(item);
    let line = text.line(item);
    let one = |name: &syn::Ident, stands: Stands| {
        vec![Def {
            name: name.to_string(),
            stands,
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
            cfg: cfg.clone(),
            line,
        }];
    }
    let head = quote!(#generics #ty #behind).to_token_stream().to_string();
    let methods = methods.map(|(name, cfg, line)| Def {
        name: format!("{head}::{name}"),
        stands: Stands::For(VALUE),
        cfg,
        line,
    });
    methods.collect()
}

// ---- which to look at ----

/// What there is to choose from.
struct Choice<'a> {
    said: &'a Said,
    names: &'a Names,
    package: &'a Package,
    /// The predicates that a target settles, then those that are free.
    atoms: Vec<Atom>,
    free: usize,
    /// The targets that differ in the first of these, by their values.
    rows: Vec<Vec<bool>>,
}

impl<'a> Choice<'a> {
    fn new(said: &'a Said, names: &'a Names, package: &'a Package) -> Self {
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
        Self {
            said,
            names,
            package,
            free: of_target.len(),
            atoms: [of_target, free].concat(),
            rows,
        }
    }

    fn count(&self) -> u64 {
        let free = u32::try_from(self.atoms.len() - self.free).unwrap_or(u32::MAX);
        let free = 2u64.checked_pow(free).unwrap_or(u64::MAX);
        free.saturating_mul(self.rows.len() as u64)
    }

    fn on(&self, values: &[bool]) -> On {
        let there = self.atoms.iter().zip(values).filter(|(_, is)| **is);
        there.map(|(atom, _)| atom.clone()).collect()
    }

    /// Whether rustc may take it.
    fn is_program(&self, on: &On) -> bool {
        let is_twice = |pair: &Pair| self.names.meet(pair, on) == Meet::Surely;
        self.may_be(on)
            && !self.said.never.iter().any(|pred| pred.holds(on))
            && !self.said.pairs.iter().any(is_twice)
    }

    fn doubt(&self, on: &On) -> Option<Doubt> {
        let mut pairs = self.said.pairs.iter();
        let pair = pairs.find(|pair| self.names.meet(pair, on) == Meet::Likely)?;
        Some(Doubt {
            name: pair.name.clone(),
            why: Why::Twice,
            file: pair.file.clone(),
            line: pair.line,
        })
    }

    /// Whether a compiler can be called so: a feature is there with those it switches on, and of
    /// `panic = ".."` one value holds.
    fn may_be(&self, on: &On) -> bool {
        let feature = |name: &str| Atom::new("feature", Some(name));
        let is_asked = |atom: &Atom| self.atoms.contains(atom);
        let implied = self.package.implies.iter().all(|(one, others)| {
            !on.has(&feature(one))
                || others
                    .iter()
                    .map(|other| feature(other))
                    .all(|other| on.has(&other) || !is_asked(&other))
        });
        let panics = ["unwind", "abort"].map(|value| Atom::new("panic", Some(value)));
        let count = panics.iter().filter(|atom| on.has(atom)).count();
        implied && (count == 1 || count == 0 && !panics.iter().all(is_asked))
    }

    /// Every way.
    fn every(&self) -> Vec<On> {
        let free = self.atoms.len() - self.free;
        let all = (0..1usize << free).flat_map(|bits| {
            // The first has all of them.
            let is = move |at: usize| bits >> at & 1 == 0;
            let rows = self.rows.iter();
            rows.map(move |row| {
                let values: Vec<bool> = row.iter().copied().chain((0..free).map(is)).collect();
                self.on(&values)
            })
        });
        all.filter(|on| self.may_be(on)).collect()
    }

    /// Ways that have the values of every three predicates together, wherever a way has them, and
    /// every piece of code.
    fn cover(&self) -> Vec<On> {
        let size = self.atoms.len();
        let mut left = Left::new(size);
        let mut picked: Vec<On> = Vec::new();
        while let Some(want) = left.first() {
            let made = self.rows.iter().filter_map(|row| {
                let mut values: Vec<Option<bool>> = row.iter().copied().map(Some).collect();
                values.resize(size, None);
                for (at, is) in want {
                    if values[at].is_some_and(|other| other != is) {
                        return None;
                    }
                    values[at] = Some(is);
                }
                let values = self.fill(&values, &left)?;
                Some((left.won(&values), values))
            });
            let best = made.reduce(|best, one| if one.0 > best.0 { one } else { best });
            match best {
                Some((_, values)) => {
                    left.take(&values);
                    picked.push(self.on(&values));
                }
                // No way has the three.
                None => left.drop(want),
            }
        }
        for pred in &self.said.preds {
            if !picked.iter().any(|on| pred.holds(on)) {
                picked.extend(self.search(pred, &|on| self.is_program(on)));
            }
        }
        // What cannot be there together is looked for, to be said.
        for pair in &self.said.pairs {
            let both = pair.both[0].0.and(&pair.both[1].0);
            if !picked.iter().any(|on| both.holds(on)) {
                picked.extend(self.search(&both, &|on| self.may_be(on)));
            }
        }
        picked
    }

    /// A way that has these values, and the others so that many threes that are left are in it.
    fn fill(&self, fixed: &[Option<bool>], left: &Left) -> Option<Vec<bool>> {
        let mut settled = fixed.to_vec();
        for at in 0..settled.len() {
            if settled[at].is_none() {
                let [yes, no] = [true, false].map(|is| left.gain(&settled, at, is));
                settled[at] = Some(yes >= no);
            }
        }
        let values: Vec<bool> = settled.into_iter().flatten().collect();
        let is_sure = |on: &On| self.is_program(on) && self.doubt(on).is_none();
        self.mended(values.clone(), fixed, &is_sure)
            .or_else(|| self.mended(values, fixed, &|on| self.is_program(on)))
    }

    /// The nearest way that is fine: with one or two of the values that are not fixed the other way
    /// round, or with all of them on or off.
    fn mended(
        &self,
        values: Vec<bool>,
        fixed: &[Option<bool>],
        is_fine: &dyn Fn(&On) -> bool,
    ) -> Option<Vec<bool>> {
        let is_fine = |values: &[bool]| is_fine(&self.on(values));
        let open: Vec<usize> = (0..values.len())
            .filter(|at| fixed[*at].is_none())
            .collect();
        let all = |is: bool| {
            let values = fixed.iter().map(|value| value.unwrap_or(is));
            values.collect::<Vec<bool>>()
        };
        for mut values in [values, all(true), all(false)] {
            if is_fine(&values) {
                return Some(values);
            }
            for (nth, one) in open.iter().enumerate() {
                values[*one] ^= true;
                if is_fine(&values) {
                    return Some(values);
                }
                for other in &open[nth + 1..] {
                    values[*other] ^= true;
                    if is_fine(&values) {
                        return Some(values);
                    }
                    values[*other] ^= true;
                }
                values[*one] ^= true;
            }
        }
        None
    }

    /// A way in which this holds, and that is fine.
    fn search(&self, pred: &Pred, is_fine: &dyn Fn(&On) -> bool) -> Option<On> {
        /// So many predicates in one `#[cfg(..)]` are tried in every way.
        const TRIED: usize = 12;
        let mut own = BTreeSet::new();
        pred.atoms(&mut own);
        let of_pred = |at: &usize| own.contains(&self.atoms[*at]);
        let own: Vec<usize> = (self.free..self.atoms.len()).filter(of_pred).collect();
        for others in [false, true] {
            for bits in 0..1usize << own.len().min(TRIED) {
                for row in &self.rows {
                    let mut values = row.clone();
                    values.resize(self.atoms.len(), others);
                    for (nth, at) in own.iter().enumerate() {
                        values[*at] = bits >> nth.min(TRIED) & 1 == 0;
                    }
                    let on = self.on(&values);
                    if pred.holds(&on) && is_fine(&on) {
                        return Some(on);
                    }
                }
            }
        }
        None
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
    fn new(size: usize) -> Self {
        let mut left = Self {
            size,
            all: vec![false; size * size * size * 8],
            next: 0,
        };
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

    fn drop(&mut self, three: Three) {
        let at = self.at(three);
        self.all[at] = false;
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

    fn won(&self, values: &[bool]) -> usize {
        let mut count = 0;
        for c in 0..values.len() {
            for b in 0..c {
                for a in 0..b {
                    let three = [(a, values[a]), (b, values[b]), (c, values[c])];
                    count += usize::from(self.all[self.at(three)]);
                }
            }
        }
        count
    }

    fn take(&mut self, values: &[bool]) {
        for c in 0..values.len() {
            for b in 0..c {
                for a in 0..b {
                    self.drop([(a, values[a]), (b, values[b]), (c, values[c])]);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::parser::parse_program;

    const MOST: u64 = 64;

    fn of(text: &str, package: &Package, most: u64) -> Ways {
        ways(&parse_program(text).unwrap(), package, most)
    }

    /// The ways of a program, each as what holds there.
    fn all(text: &str) -> Vec<String> {
        written(&of(text, &Package::default(), MOST))
    }

    fn written(ways: &Ways) -> Vec<String> {
        let all = ways.all.iter().map(|(on, _)| {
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

    /// Two things of one name where `a` and `b` hold: whether that is known to be no program, may
    /// be none, or is one.
    #[track_caller]
    fn assert_two(one: &str, other: &str, rest: &str, meet: Meet) {
        for (one, other) in [(one, other), (other, one)] {
            let text = format!("#[cfg(a)]\n{one}\n#[cfg(b)]\n{other}\n{rest}\n");
            let ways = of(&text, &Package::default(), MOST);
            let both = ways.all.iter().find(|(on, _)| on.iter().count() == 2);
            let found = match both {
                None => Meet::Surely,
                Some((_, Some(doubt))) => {
                    assert_eq!(doubt.why, Why::Twice);
                    Meet::Likely
                }
                Some((_, None)) => Meet::Never,
            };
            assert_eq!(found, meet, "{text}");
            assert_eq!(ways.all.len(), if both.is_some() { 4 } else { 3 }, "{text}");
            let said: Vec<&str> = ways.twice.iter().map(|one| one.place.as_str()).collect();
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

    /// The values of every three of these features that are there together in some way.
    fn threes(ways: &Ways, names: &[String]) -> BTreeSet<Vec<(usize, bool)>> {
        let mut out = BTreeSet::new();
        for (on, _) in &ways.all {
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
        assert_eq!(ways.of, Some(4096));
        assert!(ways.all.len() < 40, "{}", ways.all.len());
        let every = COUNT * (COUNT - 1) * (COUNT - 2) / 6 * 8;
        assert_eq!(threes(&ways, &names).len(), every);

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
        assert!(ways.all.iter().any(|(on, _)| is_asked(on)));
        // With as many as there are, none is left out.
        let ways = of(&text, &Package::default(), 4096);
        assert_eq!((ways.of, ways.all.len()), (None, 4096));
    }

    #[test]
    fn the_ways_that_are_no_program_are_not_among_the_chosen() {
        // Twelve features, of which `f0` and `f1` do not go together.
        let names: Vec<String> = (0..12).map(|nth| format!("feature = \"f{nth}\"")).collect();
        let mut text = preds(&names.iter().map(String::as_str).collect::<Vec<_>>());
        text.push_str("#[cfg(feature = \"f0\")]\nstruct T;\n#[cfg(feature = \"f1\")]\nstruct T;\n");
        let ways = of(&text, &Package::default(), MOST);
        let both = |on: &On| ["f0", "f1"].map(|one| on.has(&Atom::new("feature", Some(one))));
        assert!(ways.all.iter().all(|(on, _)| both(on) != [true, true]));
        assert_eq!(ways.twice.len(), 1, "{:?}", ways.twice);
        assert_eq!(ways.twice[0].name, "T");
    }
}
