//! What the `impl`s of a program add: associated types, `Drop`, `Clone`, renamed names.

use std::collections::HashMap;

use syn::visit::Visit;

use crate::domain::ast::{Item, Program};
use crate::domain::body::parse_body;
use crate::domain::trait_impls::StdTrait;
use crate::domain::word::{Word, path_key};

use super::code::idents_of;
use super::collect::{marked, type_params};
use super::paths::submodule;
use super::ty::{names_of, type_args};
use super::{AssocImpl, Home, Meant, Symbols, TraitRef, Ty, TypeKey};

impl AssocImpl {
    /// Whether `pattern`, as the `impl` writes it, covers `ty`; `bound` gets what each parameter
    /// stands for.
    fn covers(&self, pattern: &Ty, ty: &Ty, bound: &mut HashMap<Word, Ty>) -> bool {
        if pattern.param_name().is_some() && self.params.contains(&pattern.name) {
            let held = bound
                .entry(pattern.name.clone())
                .or_insert_with(|| ty.clone());
            return held == ty;
        }
        ty.is_known()
            && pattern.name == ty.name
            && pattern.by_ref == ty.by_ref
            && ty.type_ref().may_be(&pattern.name, &pattern.home)
            && self.covers_all(&pattern.args, &ty.args, bound)
    }

    fn covers_all(&self, patterns: &[Ty], types: &[Ty], bound: &mut HashMap<Word, Ty>) -> bool {
        patterns.len() == types.len()
            && patterns
                .iter()
                .zip(types)
                .all(|(pattern, ty)| self.covers(pattern, ty, bound))
    }

    /// The type, where this is the `impl` for `of` and the trait `named`.
    fn given_to(&self, of: &Ty, named: &Ty) -> Option<Ty> {
        let mut bound = HashMap::new();
        let applies = named
            .type_ref()
            .may_be(&self.of_trait.name, &self.of_trait.home)
            && self.by_ref == of.by_ref
            && self.covers_all(&self.trait_args, &named.args, &mut bound)
            && self.covers_all(&self.self_args, &of.args, &mut bound);
        applies.then(|| {
            let (params, args): (Vec<Word>, Vec<Ty>) = bound.into_iter().unzip();
            self.ty.clone().with_args(&params, &args, false)
        })
    }
}

impl Symbols {
    /// Where the trait of an `impl` in this module is declared.
    pub(super) fn trait_home(&self, path: &syn::Path, module: &str) -> Home {
        let names = names_of(path);
        let name = names.last().map_or("", Word::written);
        let home = self.home_among(self.expand(&names, module));
        let of_trait = Ty::placed(name, Vec::new(), home);
        of_trait.or_of_prelude().home
    }

    /// Records the types that have an `impl Drop` or an `impl Clone`, including an `impl` inside a
    /// function or a constant.
    pub(super) fn collect_impls(&mut self, program: &Program, module: &str) {
        for item in &program.items {
            let mut all = Implemented::default();
            match item {
                Item::RawRust { text, .. } => all.in_text(text),
                Item::Function(func) => all.in_body(&func.body),
                Item::EffectTrait(decl) => all.in_text(&decl.raw_trait),
                Item::ImplBlock(block) => {
                    all.in_text(&format!("{} {{}}", block.header));
                    for method in &block.methods {
                        all.in_body(&method.body);
                    }
                    for member in &block.raw_items {
                        all.in_text(&format!("impl T {{ {} }}", member.text));
                        all.in_text(&format!("{} {{ {} }}", block.header, member.text));
                    }
                }
                Item::ModInline { name, program, .. } => {
                    self.collect_impls(program, &submodule(module, name.key()));
                }
                _ => {}
            }
            self.has_clone_in_macro |= all.has_clone_in_macro;
            for block in &all.associated {
                self.collect_associated(block, module);
            }
            for (of, path, is_nested) in &all.impls {
                let Some(name) = path.last() else {
                    continue;
                };
                let found = self.expand(of, module);
                let is_of = |of: StdTrait| {
                    let mut last = found.iter().filter_map(|found| found.path.last());
                    last.any(|last| last == of.name())
                };
                let is_renamed_clone = || {
                    let behind = of.last().map(|last| all.names_behind(last));
                    behind
                        .is_some_and(|names| names.iter().any(|one| one == StdTrait::Clone.name()))
                };
                let is_clone = is_of(StdTrait::Clone) || is_renamed_clone();
                let is_drop = is_of(StdTrait::Drop);
                if !is_clone && !is_drop {
                    continue;
                }
                // In a nested module or a body, the path is not that of this module.
                let home =
                    (!is_nested).then(|| self.resolve_type(Ty::written(path.clone()), module).home);
                if let Some(Home::Own { module, name }) = home
                    && let Some(info) = self.infos.get_mut(&TypeKey { module, name })
                {
                    info.may_be_clone |= is_clone;
                    info.has_drop |= is_drop;
                    continue;
                }
                if is_clone {
                    for name in all.names_behind(name) {
                        // The name may be that of a `type Name = ..;` of the module.
                        let resolved = self
                            .resolve_type(Ty::unplaced(name.written(), Vec::new()), module)
                            .name;
                        self.clones.extend([name, resolved]);
                    }
                }
                if is_drop {
                    self.drops.insert(name.clone());
                }
            }
        }
    }

    /// Records the associated types that an `impl` of a trait in this module declares.
    fn collect_associated(&mut self, block: &syn::ItemImpl, module: &str) {
        let Some((_, of_trait, _)) = &block.trait_ else {
            return;
        };
        let generics = type_params(&block.generics);
        let read = |ty: &syn::Type| self.resolve_type(Ty::of(ty).mark_params(&generics), module);
        let of = read(&block.self_ty);
        let types = block.items.iter().filter_map(|item| match item {
            syn::ImplItem::Type(item) => Some((Word::of(&item.ident), read(&item.ty))),
            _ => None,
        });
        let types: Vec<(Word, Ty)> = types.collect();
        if of.param_name().is_some() {
            let names = types.into_iter().map(|(name, _)| name);
            self.associated_of_any.extend(names);
            return;
        }
        let Meant::One(key) = self.declarations(&of) else {
            return;
        };
        let key = key.clone();
        let trait_args: Vec<Ty> = trait_args(of_trait).into_iter().map(read).collect();
        let names = names_of(of_trait);
        let Some(name) = names.last() else {
            return;
        };
        let of_trait = TraitRef {
            name: name.clone(),
            home: self.trait_home(of_trait, module),
        };
        for (name, ty) in types {
            let one = AssocImpl {
                of_trait: of_trait.clone(),
                trait_args: trait_args.clone(),
                self_args: of.args.clone(),
                by_ref: of.by_ref,
                params: marked(&generics),
                ty,
            };
            let all = self.associated.entry((key.clone(), name)).or_default();
            all.push(one);
        }
    }

    /// What the associated type `name` of the type `of` is, as the trait `named` declares it
    /// (`None` for `Self::Name`: the trait is not named, and every `impl` for the type must agree).
    /// `None`: it is not decided, as where an `impl` for any type declares one of the name.
    pub fn associated(&self, of: &Ty, named: Option<&Ty>, name: &Word) -> Option<Ty> {
        if self.associated_of_any.contains(name) {
            return None;
        }
        let Meant::One(key) = self.declarations(of) else {
            return None;
        };
        let all = self.associated.get(&(key.clone(), name.clone()))?;
        let mut given = all.iter().filter_map(|one| match named {
            Some(named) => one.given_to(of, named),
            None => Some(one.ty.clone()),
        });
        let first = given.next()?;
        given.all(|other| other == first).then_some(first)
    }

    /// `ty` with each `Self::Name` and `<H as Trait>::Name` in it, written in `module`, replaced
    /// by what the associated type is. One of `Self` that is not known is no type of the name
    /// `Name`, as an associated type of a type parameter.
    pub fn place_associated(&self, mut ty: Ty, owner: Option<&Ty>, module: &str) -> Ty {
        if ty.param_name().is_some() && matches!(ty.home, Home::Written(_)) {
            if let Some(owner) = owner {
                let args = ty.args.into_iter();
                ty.args = args.map(|arg| arg.replace_self(owner)).collect();
            }
            return self.resolve_type(ty, module);
        }
        if let Home::Written(path) = &ty.home
            && let [first, name] = path.as_slice()
            && first == "Self"
        {
            let known = owner.and_then(|owner| self.associated(owner, None, name));
            let mut placed = known.unwrap_or_else(|| Ty::param(&path_key(path)));
            placed.by_ref |= ty.by_ref;
            return placed;
        }
        let args = ty.args.into_iter();
        ty.args = args
            .map(|arg| self.place_associated(arg, owner, module))
            .collect();
        ty
    }
}

/// What some code implements.
#[derive(Default)]
struct Implemented {
    /// The traits, each with the path of the type it is implemented for, and whether the `impl` is
    /// in a nested module or a body.
    impls: Vec<(Vec<Word>, Vec<Word>, bool)>,
    /// The `impl`s of traits outside nested modules and bodies that declare associated types.
    associated: Vec<syn::ItemImpl>,
    nesting: usize,
    /// The other names that a `use .. as` or a `type` gives to a trait or a type, each with the name
    /// it stands for.
    renamed: Vec<(Word, Word)>,
    /// Whether a macro definition or the arguments of a macro call name `Clone`: it is not known
    /// for which type they may implement it.
    has_clone_in_macro: bool,
}

impl Implemented {
    // The check of the code reports what cannot be parsed.
    fn in_text(&mut self, text: &str) {
        if let Ok(file) = syn::parse_str::<syn::File>(text) {
            self.visit_file(&file);
        }
    }

    fn in_body(&mut self, body: &str) {
        if let Ok(body) = parse_body(body, 1) {
            self.nesting += 1;
            self.visit_block(&body.block);
            self.nesting -= 1;
        }
    }

    /// The name, and all those that it stands for. A name may be renamed in several blocks.
    fn names_behind(&self, name: &Word) -> Vec<Word> {
        let mut all = vec![name.clone()];
        let mut at = 0;
        while at < all.len() {
            for (name, of) in &self.renamed {
                if *name == all[at] && !all.contains(of) {
                    all.push(of.clone());
                }
            }
            at += 1;
        }
        all
    }
}

impl<'ast> Visit<'ast> for Implemented {
    fn visit_item_mod(&mut self, item: &'ast syn::ItemMod) {
        self.nesting += 1;
        syn::visit::visit_item_mod(self, item);
        self.nesting -= 1;
    }

    fn visit_block(&mut self, block: &'ast syn::Block) {
        self.nesting += 1;
        syn::visit::visit_block(self, block);
        self.nesting -= 1;
    }

    fn visit_use_rename(&mut self, item: &'ast syn::UseRename) {
        let names = (Word::of(&item.rename), Word::of(&item.ident));
        self.renamed.push(names);
    }

    fn visit_item_type(&mut self, item: &'ast syn::ItemType) {
        if let syn::Type::Path(of) = &*item.ty
            && let Some(of) = of.path.segments.last()
        {
            let names = (Word::of(&item.ident), Word::of(&of.ident));
            self.renamed.push(names);
        }
        syn::visit::visit_item_type(self, item);
    }

    fn visit_macro(&mut self, one: &'ast syn::Macro) {
        let mut names = Vec::new();
        idents_of(one.tokens.clone(), &mut names);
        let is_clone = |name: &Word| name == StdTrait::Clone.name();
        self.has_clone_in_macro |= names.iter().any(is_clone);
    }

    fn visit_item_impl(&mut self, block: &'ast syn::ItemImpl) {
        if let Some((_, of, _)) = &block.trait_
            && let syn::Type::Path(ty) = &*block.self_ty
        {
            let path = names_of(&ty.path);
            self.impls.push((names_of(of), path, self.nesting > 0));
        }
        let is_type = |item: &syn::ImplItem| matches!(item, syn::ImplItem::Type(_));
        if block.trait_.is_some() && self.nesting == 0 && block.items.iter().any(is_type) {
            self.associated.push(block.clone());
        }
        syn::visit::visit_item_impl(self, block);
    }
}

/// The types among the arguments of the last segment of a path.
fn trait_args(path: &syn::Path) -> Vec<&syn::Type> {
    let last = path.segments.last();
    let args = last.map(|last| type_args(&last.arguments).collect());
    args.unwrap_or_default()
}

/// Whether it is an `impl<T> Trait for T`, or for a reference to `T`.
pub fn is_for_any_type(block: &syn::ItemImpl) -> bool {
    let owner = Ty::of(&block.self_ty).name;
    let mut params = block.generics.type_params();
    block.trait_.is_some() && params.any(|param| Word::of(&param.ident) == owner)
}
