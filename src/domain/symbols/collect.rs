//! The first pass over a program: the names and declarations that fill the tables.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

use proc_macro2::TokenTree;
use syn::parse::{ParseStream, Parser};

use crate::domain::ast::{Effect, EffectSet, ImplicitEffect, Item, Program, Visibility};
use crate::domain::macros::Configured;
use crate::domain::scopes::Namespace;
use crate::domain::trait_impls::may_derive_clone;
use crate::domain::word::Word;

use super::code::params_of;
use super::paths::{parent, seen_in, submodule};
use super::{
    Declaration, Fields, FieldsKey, FnId, FnSig, Home, Imports, OpSig, Open, Placed, PortStruct,
    ProgramNames, Receiver, Source, Symbols, Ty, TypeAlias, TypeKey, TypeRef, Use, Written,
};

impl Symbols {
    /// Collects the names of the program, including those in macro expansions.
    pub fn of(configured: &Configured<'_>) -> Self {
        let program = &*configured.expanded;
        let mut symbols = Self {
            shadowed_effects: program.shadowed_effects.clone(),
            macros: configured.macros.clone(),
            ..Self::default()
        };
        symbols.collect_names(program, "", None);
        symbols.collect_impls(program, "");
        symbols.resolve_derives();
        symbols.resolve_member_types();
        symbols.propagate_linear();
        symbols.collect_supers(program, "");
        symbols.close_supers();
        symbols.collect_port_fields(program, "");
        let (all_code, _) = symbols.code_of(program);
        let mut fns = Vec::new();
        let (mut takes_mut_self, mut built_in_owners) = (BTreeSet::new(), BTreeMap::new());
        let mut provided_returns = BTreeMap::new();
        let mut from_macros = BTreeSet::new();
        for placed in all_code.into_iter().filter(|placed| !placed.nameless) {
            let id = FnId(fns.len());
            if placed.expanded_from.is_some() {
                from_macros.insert(id);
            }
            if let Some(of) = &placed.built_in_owner {
                built_in_owners.insert(id, of.clone());
            }
            let func = &*placed.func;
            let owner_type = placed.owner_type();
            let mut params = placed.type_params.clone();
            params.extend(func.type_params());
            let resolved = |ty: Ty| {
                let ty = symbols.place_associated(ty, owner_type.as_ref(), &placed.module);
                let ty = ty.mark_params(&params);
                let ty = match &owner_type {
                    Some(owner) => ty.replace_self(owner),
                    None => ty,
                };
                symbols.resolve_type(ty, &placed.module)
            };
            let returns = func.return_type.as_deref();
            let ret = returns.and_then(Ty::parse).map(resolved);
            let full_ret = returns.and_then(Ty::parse_full).map(resolved);
            if placed.is_provided
                && let Some(ty) = returns.and_then(Ty::parse_full)
            {
                provided_returns.insert(id, symbols.for_any_self(ty, &placed, &params));
            }
            let params = params_of(func);
            if params.changes_self {
                takes_mut_self.insert(id);
            }
            // A method of an `#[effect] struct` may use its ports.
            let on_ports = match params.receiver {
                Receiver::None => None,
                _ if placed.handles.is_some() => None,
                _ => placed
                    .owner
                    .as_ref()
                    .and_then(|_| symbols.port_struct(&placed.owner_type()?.type_ref())),
            };
            let mut effects = match &placed.handles {
                Some(effect) => symbols.handler_effects(effect, &func.name),
                None => func.effects.clone(),
            };
            if let Some(effect) = on_ports {
                effects.insert_mut(effect.clone(), params.changes_self);
            }
            fns.push(FnSig {
                source: Source::Code,
                handles: placed.handles.is_some(),
                receiver: params.receiver,
                effects,
                name: func.name.clone(),
                ret,
                full_ret,
                given: match &placed.handles {
                    Some(effect) => symbols.op(effect, &func.name).map(|op| op.given.clone()),
                    None => placed.lowered.then(|| func.effects.clone()),
                }
                .unwrap_or_default(),
                open: symbols.open_effects(func, &placed.module),
                handler: placed.handles.is_some() || on_ports.is_some(),
                module: placed.module,
                // Under the name that declares it, where the `impl` has another one for it.
                owner: owner_type.as_ref().map(|owner| owner.name.clone()),
                owner_ty: owner_type.map(|mut owner| {
                    owner.args = placed.owner_args;
                    owner.by_ref = placed.owner_by_ref;
                    owner
                }),
                trait_ref: placed.trait_name.map(|name| TypeRef {
                    name,
                    home: placed.trait_home,
                }),
                is_provided: placed.is_provided,
            });
        }
        for (name, effect) in &symbols.effects {
            let owner_home = symbols.effect_homes.get(effect);
            let owner_home = owner_home.map_or(Home::Unknown, TypeKey::home);
            for ((_, op), sig) in symbols.ops.iter().filter(|((of, _), _)| of == effect) {
                let mut effects = EffectSet::empty();
                effects.insert_mut(effect.clone(), sig.takes_mut);
                effects.extend_from(&sig.given);
                if sig.takes_mut {
                    takes_mut_self.insert(FnId(fns.len()));
                }
                fns.push(FnSig {
                    source: Source::Operation,
                    handles: false,
                    module: String::new(),
                    owner: Some(name.clone()),
                    owner_ty: Some(Ty::placed(name.written(), Vec::new(), owner_home.clone())),
                    name: op.clone(),
                    receiver: Receiver::Ref,
                    effects,
                    ret: sig.ret.clone(),
                    full_ret: sig.ret.clone(),
                    given: sig.given.clone(),
                    open: Open::new(),
                    handler: true,
                    trait_ref: None,
                    is_provided: false,
                });
            }
        }
        for (module, name) in &symbols.foreign {
            fns.push(Self::foreign_sig(module, name));
        }
        symbols.fns = fns;
        symbols.takes_mut_self = takes_mut_self;
        symbols.from_macros = from_macros;
        symbols.built_in_owners = built_in_owners;
        symbols.provided_returns = provided_returns;
        symbols
    }

    /// [`Self::provided_return`] of `placed`, which a trait provides, from its return type as it is
    /// written. `params` are the type parameters in scope.
    fn for_any_self(&self, written: Ty, placed: &Placed<'_>, params: &[Word]) -> Ty {
        let this = Word::from_source("Self");
        let params: Vec<Word> = params.iter().chain([&this]).cloned().collect();
        // The `T` of an `impl<T> Trait for T`, or for `&T`, of which `Self` is the reference.
        let of_impl = placed.owner.as_ref().filter(|_| placed.of_trait);
        let names = [Some(&this), of_impl].into_iter().flatten().cloned();
        let names = marked(&names.collect::<Vec<Word>>());
        let this = Ty::param(this.key());
        let whole = match placed.owner_by_ref {
            true => this.clone().referenced(),
            false => this.clone(),
        };
        let ty = written.mark_params(&params);
        let ty = ty.with_args(&names, &[whole, this.clone()], false);
        // An associated type that a path names in full (`<X as Trait>::Name`) is a parameter until
        // it is resolved.
        self.resolve_type(ty, &placed.module).keep_param(&this)
    }

    /// The signature of a function of an `extern` block: its body is unknown, so a call of it has
    /// the `Ffi` effect.
    pub fn foreign_sig(module: &str, name: &Word) -> FnSig {
        let mut effects = EffectSet::empty();
        effects.insert_mut(ImplicitEffect::Ffi.into(), false);
        FnSig {
            source: Source::Foreign,
            handles: false,
            module: module.to_string(),
            owner: None,
            owner_ty: None,
            name: name.clone(),
            receiver: Receiver::None,
            effects,
            ret: None,
            full_ret: None,
            given: EffectSet::empty(),
            open: Open::new(),
            handler: false,
            trait_ref: None,
            is_provided: false,
        }
    }

    fn collect_names(&mut self, program: &Program, module: &str, within: Option<&str>) {
        let file = program.file.as_deref().or(within);
        self.modules
            .insert(module.to_string(), file.map(str::to_string));
        for item in &program.items {
            match item {
                Item::EffectTrait(decl) => {
                    self.effects.insert(decl.name.clone(), decl.effect.clone());
                    let key = TypeKey {
                        module: module.to_string(),
                        name: decl.name.clone(),
                    };
                    self.effect_homes.insert(decl.effect.clone(), key);
                    // rustc reports a trait that does not parse.
                    let read = syn::parse_str::<syn::ItemTrait>(&decl.raw_trait);
                    let params_of_op = |op: &Word| {
                        let Ok(read) = &read else {
                            return Vec::new();
                        };
                        let mut params = type_params(&read.generics);
                        for item in &read.items {
                            if let syn::TraitItem::Fn(item) = item
                                && Word::of(&item.sig.ident) == *op
                            {
                                params.extend(type_params(&item.sig.generics));
                            }
                        }
                        // An associated type of the trait is none of the program.
                        params.push(Word::from_source("Self"));
                        params
                    };
                    let returns: Vec<Option<Ty>> = decl
                        .methods
                        .iter()
                        .map(|method| {
                            let ty = method.return_type.as_deref().and_then(Ty::parse);
                            ty.map(|ty| {
                                let params = params_of_op(&method.name);
                                // `Self` alone stays: it is the type that is called on.
                                match ty.name == "Self" {
                                    true => ty,
                                    false => ty.mark_params(&params),
                                }
                            })
                        })
                        .collect();
                    let vis = read.map_or(syn::Visibility::Inherited, |read| read.vis);
                    self.declare(decl.name.clone(), module, &vis, Declaration::Other);
                    let seen_in = seen_in(&vis, module);
                    self.record_item(module, &decl.name, &[Namespace::Type], &seen_in);
                    for (method, ret) in decl.methods.iter().zip(returns) {
                        self.ops.insert(
                            (decl.effect.clone(), method.name.clone()),
                            OpSig {
                                takes_mut: method.takes_mut,
                                ret,
                                module: module.to_string(),
                                transition: method.transition.clone(),
                                given: method.effects.clone(),
                                given_is_whole: method.unresolved.is_empty(),
                            },
                        );
                    }
                }
                Item::LinearStruct(decl, mark) => {
                    // Two structs of one name under `#[cfg(..)]` are one.
                    let key = (module.to_string(), decl.name.clone());
                    let held = self.marked.entry(key).or_default();
                    held.ghost |= mark.ghost;
                    held.or_error = mark.or_error;
                    self.collect_raw_names(&decl.raw_struct, module);
                    let key = TypeKey {
                        module: module.to_string(),
                        name: decl.name.clone(),
                    };
                    if let Some(info) = self.infos.get_mut(&key) {
                        info.linear = Some(mark.or_error);
                    }
                }
                Item::EffectStruct(decl) => {
                    let effect = Effect::Custom(decl.name.clone());
                    self.effects.insert(decl.name.clone(), effect.clone());
                    let key = TypeKey {
                        module: module.to_string(),
                        name: decl.name.clone(),
                    };
                    self.effect_homes.insert(effect.clone(), key);
                    self.port_structs.insert(effect, PortStruct::default());
                    self.collect_raw_names(&decl.raw_struct, module);
                }
                Item::RawRust { text, .. } => self.collect_raw_names(text, module),
                Item::Function(func) => {
                    let seen_in = match &func.visibility {
                        Visibility::Private => module.to_string(),
                        Visibility::Public => String::new(),
                        Visibility::Restricted(limit) => {
                            syn::parse_str::<syn::Visibility>(&format!("pub{limit}"))
                                .ok()
                                .map_or_else(|| module.to_string(), |vis| seen_in(&vis, module))
                        }
                    };
                    self.record_item(module, &func.name, &[Namespace::Value], &seen_in);
                }
                Item::ModInline { name, program, .. } => {
                    self.collect_names(program, &submodule(module, name.key()), file);
                }
                _ => {}
            }
        }
    }

    /// Records an item that a module declares and a path can name.
    fn record_item(&mut self, module: &str, name: &Word, namespaces: &[Namespace], seen_in: &str) {
        let key = (module.to_string(), name.clone());
        let known = self.items.entry(key).or_default();
        for namespace in namespaces {
            known.add(*namespace, seen_in);
        }
    }

    /// Records the types whose attributes may give them an `impl Clone`, once all imports are
    /// known.
    fn resolve_derives(&mut self) {
        for (name, module, attrs) in std::mem::take(&mut self.written_attrs) {
            if may_derive_clone(&attrs, &|names| self.expand(names, &module))
                && let Some(info) = self.infos.get_mut(&TypeKey { module, name })
            {
                info.may_be_clone = true;
            }
        }
    }

    fn collect_raw_names(&mut self, raw: &str, module: &str) {
        for item in read_items(raw).unwrap_or_default() {
            if let Some((name, vis, namespaces)) = declared_by(&item) {
                let seen_in = seen_in(vis, module);
                self.record_item(module, &Word::of(name), namespaces, &seen_in);
            }
            match item {
                syn::Item::Struct(decl) => {
                    let name = Word::of(&decl.ident);
                    if matches!(decl.fields, syn::Fields::Unit) {
                        self.units.insert((module.to_string(), name.clone()));
                    }
                    let key = self.collect_type(&name, module, &decl.generics);
                    let params = type_params(&decl.generics);
                    self.collect_fields((key, None), &decl.fields, module, &params);
                    let declaration = Declaration::Struct(Fields::of(&decl.fields));
                    self.declare(name.clone(), module, &decl.vis, declaration);
                    let attrs = (name.clone(), module.to_string(), decl.attrs);
                    self.written_attrs.push(attrs);
                }
                syn::Item::Enum(decl) => {
                    let name = Word::of(&decl.ident);
                    let key = self.collect_type(&name, module, &decl.generics);
                    let mut variants = Vec::new();
                    for variant in &decl.variants {
                        let of = Word::of(&variant.ident);
                        let owner = (key.clone(), Some(of.clone()));
                        let params = type_params(&decl.generics);
                        self.collect_fields(owner, &variant.fields, module, &params);
                        variants.push(of);
                    }
                    if let Some(info) = self.infos.get_mut(&key) {
                        info.variants = Some(variants);
                    }
                    let declaration = Declaration::of_enum(&decl);
                    self.declare(name.clone(), module, &decl.vis, declaration);
                    let attrs = (name.clone(), module.to_string(), decl.attrs);
                    self.written_attrs.push(attrs);
                }
                syn::Item::Union(decl) => {
                    let name = Word::of(&decl.ident);
                    self.declare(name, module, &decl.vis, Declaration::Other);
                }
                syn::Item::Trait(decl) => {
                    let name = Word::of(&decl.ident);
                    self.declare(name, module, &decl.vis, Declaration::Other);
                }
                syn::Item::Use(item) => self.import_all(module, &item.tree, &item.vis),
                syn::Item::ForeignMod(item) => {
                    for item in &item.items {
                        match &*foreign_item(item) {
                            syn::ForeignItem::Fn(item) => {
                                let name = Word::of(&item.sig.ident);
                                let seen_in = seen_in(&item.vis, module);
                                self.record_item(module, &name, &[Namespace::Value], &seen_in);
                                self.foreign.push((module.to_string(), name));
                            }
                            syn::ForeignItem::Static(item) => {
                                let name = Word::of(&item.ident);
                                let seen_in = seen_in(&item.vis, module);
                                self.record_item(module, &name, &[Namespace::Value], &seen_in);
                                let key = (module.to_string(), name);
                                self.written_statics.push((key, None));
                            }
                            _ => {}
                        }
                    }
                }
                syn::Item::ExternCrate(item) => {
                    if let Some((_, name)) = &item.rename {
                        self.import(module, name, vec![Word::of(&item.ident)], &item.vis);
                    }
                }
                syn::Item::Type(item) => {
                    if let syn::Type::Path(target) = &*item.ty {
                        let path = target.path.segments.iter();
                        self.import(
                            module,
                            &item.ident,
                            path.map(|s| Word::of(&s.ident)).collect(),
                            &item.vis,
                        );
                    }
                    let key = (module.to_string(), Word::of(&item.ident));
                    if is_param_alias(&item) {
                        self.param_aliases.insert(key.clone());
                    }
                    self.seen_in.insert(key.clone(), seen_in(&item.vis, module));
                    let params = type_params(&item.generics);
                    let alias = TypeAlias {
                        target: Ty::of(&item.ty).mark_params(&params),
                        params: marked(&params),
                        has_const_params: item.generics.const_params().next().is_some(),
                    };
                    self.aliases.insert(key, alias);
                }
                syn::Item::Const(item) => {
                    let key = (module.to_string(), Word::of(&item.ident));
                    // A mutable `static` of the same name stays mutable state.
                    self.statics.entry(key).or_insert(false);
                }
                syn::Item::Static(item) => {
                    let key = (module.to_string(), Word::of(&item.ident));
                    self.written_statics.push((key, static_type(&item)));
                }
                syn::Item::Macro(item) => {
                    for item in thread_locals(&item.mac) {
                        let name = Word::of(&item.ident);
                        let seen_in = seen_in(&item.vis, module);
                        self.record_item(module, &name, &[Namespace::Value], &seen_in);
                        let key = (module.to_string(), name);
                        self.written_statics.push((key, static_type(&item)));
                    }
                }
                _ => {}
            }
        }
    }

    /// Records a type or a trait of a module.
    fn declare(
        &mut self,
        name: Word,
        module: &str,
        vis: &syn::Visibility,
        declaration: Declaration,
    ) {
        let key = (module.to_string(), name);
        self.seen_in.insert(key.clone(), seen_in(vis, module));
        let name = key.1.clone();
        if self.declared.insert(key, declaration).is_none() {
            *self.declarations_of_name.entry(name).or_default() += 1;
        }
    }

    /// Records a struct or an `enum`, and returns what the tables know it by.
    fn collect_type(&mut self, name: &Word, module: &str, generics: &syn::Generics) -> TypeKey {
        let key = TypeKey {
            module: module.to_string(),
            name: name.clone(),
        };
        let all = self.by_name.entry(name.clone()).or_default();
        // Sorted: what is found among them does not depend on the order of the declarations.
        if let Err(at) = all.binary_search(&key) {
            all.insert(at, key.clone());
        }
        let info = self.infos.entry(key.clone()).or_default();
        // Marked, so that a type of the program with the name of one is not taken for it.
        info.params = marked(&type_params(generics));
        info.has_const_params |= generics.const_params().next().is_some();
        key
    }

    fn collect_fields(
        &mut self,
        owner: FieldsKey,
        fields: &syn::Fields,
        module: &str,
        params: &[Word],
    ) {
        let mut names = Vec::new();
        for (idx, field) in fields.iter().enumerate() {
            let name = match &field.ident {
                Some(ident) => Word::of(ident),
                None => Word::from_source(&idx.to_string()),
            };
            let written = Written {
                ty: Ty::of(&field.ty).mark_params(params),
                full: Ty::full(&field.ty).mark_params(params),
                module: module.to_string(),
            };
            self.written_fields
                .insert((owner.clone(), name.clone()), written);
            self.field_decls
                .insert((owner.clone(), name.clone()), field.ty.clone());
            names.push(name);
        }
        self.shapes.insert(owner, names);
    }

    /// A type that contains a linear value is linear too. It may be dropped on an error exit
    /// only if all the linear values in it may.
    fn propagate_linear(&mut self) {
        loop {
            let mut changes = Vec::new();
            for (owner, fields) in &self.shapes {
                let Some(info) = self.infos.get(&owner.0) else {
                    continue;
                };
                for field in fields {
                    let Some(ty) = self.full_fields.get(&(owner.clone(), field.clone())) else {
                        continue;
                    };
                    let linear = self.linear_kind(ty);
                    let holds = info.params.iter().enumerate();
                    let holds = holds.filter(|(idx, param)| {
                        !info.holds_params.contains(idx) && self.holds_by_value(ty, param)
                    });
                    let holds: Vec<usize> = holds.map(|(idx, _)| idx).collect();
                    changes.push((owner.0.clone(), linear, holds));
                }
            }
            let mut has_changed = false;
            for (key, linear, holds) in changes {
                let Some(info) = self.infos.get_mut(&key) else {
                    continue;
                };
                if let Some(or_error) = linear {
                    let known = info.linear.map_or(or_error, |known| known && or_error);
                    has_changed |= info.linear != Some(known);
                    info.linear = Some(known);
                }
                for idx in holds {
                    has_changed |= info.holds_params.insert(idx);
                }
            }
            if !has_changed {
                return;
            }
        }
    }

    fn holds_by_value(&self, ty: &Ty, param: &Word) -> bool {
        !ty.by_ref
            && (ty.name == *param
                || self
                    .parts(ty)
                    .into_iter()
                    .any(|part| self.holds_by_value(part, param)))
    }

    /// Records the names that a `use` of a module imports.
    fn import_all(&mut self, module: &str, tree: &syn::UseTree, vis: &syn::Visibility) {
        let mut written = Imports::default();
        written.add(tree, &mut Vec::new());
        let seen_in = seen_in(vis, module);
        let of = |path| Use {
            path,
            seen_in: seen_in.clone(),
        };
        let imports = self.imports.entry(module.to_string()).or_default();
        let names = written.names.into_iter();
        imports
            .names
            .extend(names.map(|(here, path)| (here, of(path))));
        imports.unnamed.extend(written.unnamed.into_iter().map(of));
        imports.globs.extend(written.globs.into_iter().map(of));
    }

    /// Records one name by which an item of a module refers to another (`type`, `extern crate`).
    fn import(&mut self, module: &str, here: &syn::Ident, path: Vec<Word>, vis: &syn::Visibility) {
        let seen_in = seen_in(vis, module);
        let imports = self.imports.entry(module.to_string()).or_default();
        imports.names.insert(Word::of(here), Use { path, seen_in });
    }

    /// Resolves the aliases in the types of fields and operations, once all aliases are known.
    fn resolve_member_types(&mut self) {
        let written = std::mem::take(&mut self.written_fields);
        self.full_fields = written
            .iter()
            .map(|(field, written)| {
                (
                    field.clone(),
                    self.resolve_type(written.full.clone(), &written.module),
                )
            })
            .collect();
        self.fields = written
            .into_iter()
            .map(|(field, written)| (field, self.resolve_type(written.ty, &written.module)))
            .collect();
        let mut ops = std::mem::take(&mut self.ops);
        for op in ops.values_mut() {
            op.ret = op.ret.take().map(|ty| self.resolve_type(ty, &op.module));
        }
        self.ops = ops;
        for ((module, name), ty) in std::mem::take(&mut self.written_statics) {
            let changes = self.is_state(ty, &module);
            // With two statics of one name, either one being mutable state makes the name so.
            *self.statics.entry((module, name)).or_default() |= changes;
        }
    }

    pub fn program_names(&self) -> ProgramNames {
        let mut of_modules: BTreeSet<(String, Word)> = self.declared.keys().cloned().collect();
        of_modules.extend(self.aliases.keys().cloned());
        of_modules.extend(self.statics.keys().cloned());
        of_modules.extend(self.foreign.iter().cloned());
        let imported = self.imports.iter().flat_map(|(module, all)| {
            let names = all.names.keys();
            names.map(move |name| (module.clone(), name.clone()))
        });
        of_modules.extend(imported);
        let modules = self.modules.keys().filter(|module| !module.is_empty());
        of_modules.extend(modules.map(|module| {
            let name = module.rsplit("::").next().unwrap_or_default();
            (parent(module).to_string(), Word::from_source(name))
        }));
        let mut of_types = BTreeSet::new();
        for sig in &self.fns {
            match &sig.owner {
                Some(owner) => of_types.insert((owner.clone(), sig.name.clone())),
                None => of_modules.insert((sig.module.clone(), sig.name.clone())),
            };
        }
        for (of, info) in &self.infos {
            let variants = info.variants.iter().flatten();
            of_types.extend(variants.map(|one| (of.name.clone(), one.clone())));
        }
        ProgramNames {
            of_modules,
            of_types,
            effects: self.effects.keys().cloned().collect(),
        }
    }
}

/// The type of a `static` (`None`: it is `static mut`).
pub fn static_type(item: &syn::ItemStatic) -> Option<Ty> {
    let is_mut = matches!(item.mutability, syn::StaticMutability::Mut(_));
    (!is_mut).then(|| Ty::full(&item.ty))
}

/// The `static`s of `thread_local! { .. }`.
pub fn thread_locals(mac: &syn::Macro) -> Vec<syn::ItemStatic> {
    if mac
        .path
        .segments
        .last()
        .is_none_or(|last| Word::of(&last.ident) != "thread_local")
    {
        return Vec::new();
    }
    // The `;` after the last one may be omitted.
    let mut tokens = mac.tokens.clone();
    tokens.extend([TokenTree::Punct(proc_macro2::Punct::new(
        ';',
        proc_macro2::Spacing::Alone,
    ))]);
    let parser = |input: ParseStream<'_>| {
        let mut items = Vec::new();
        while !input.is_empty() {
            if input.parse::<Option<syn::Token![;]>>()?.is_none() {
                items.push(input.parse()?);
            }
        }
        Ok(items)
    };
    parser.parse2(tokens).unwrap_or_default()
}

/// The names of these type parameters as a type has them where it is one ([`Ty::param`]).
pub(super) fn marked(params: &[Word]) -> Vec<Word> {
    let marked = params.iter().map(|param| Ty::param(param.key()).name);
    marked.collect()
}

pub fn type_params(generics: &syn::Generics) -> Vec<Word> {
    generics
        .type_params()
        .map(|param| Word::of(&param.ident))
        .collect()
}

/// The name and the visibility of an item that a path can name, and the namespaces it is in.
fn declared_by(item: &syn::Item) -> Option<(&syn::Ident, &syn::Visibility, &'static [Namespace])> {
    use Namespace::{Type, Value};
    let declared: (&syn::Ident, &syn::Visibility, &'static [Namespace]) = match item {
        syn::Item::Const(item) => (&item.ident, &item.vis, &[Value]),
        syn::Item::Enum(item) => (&item.ident, &item.vis, &[Type]),
        syn::Item::Fn(item) => (&item.sig.ident, &item.vis, &[Value]),
        syn::Item::Static(item) => (&item.ident, &item.vis, &[Value]),
        // `struct Name;` and `struct Name(..);` are values as well.
        syn::Item::Struct(item) if !matches!(item.fields, syn::Fields::Named(_)) => {
            (&item.ident, &item.vis, &[Value, Type])
        }
        syn::Item::Struct(item) => (&item.ident, &item.vis, &[Type]),
        syn::Item::Trait(item) => (&item.ident, &item.vis, &[Type]),
        syn::Item::TraitAlias(item) => (&item.ident, &item.vis, &[Type]),
        syn::Item::Type(item) => (&item.ident, &item.vis, &[Type]),
        syn::Item::Union(item) => (&item.ident, &item.vis, &[Type]),
        _ => return None,
    };
    Some(declared)
}

/// The items of a piece of Rust.
pub(super) fn read_items(text: &str) -> syn::Result<Vec<syn::Item>> {
    if text.trim() == ";" {
        return Ok(Vec::new());
    }
    syn::parse_str::<syn::File>(text).map(|file| file.items)
}

/// Whether the target of a `type` is one of its own type parameters: `type Same<T> = T;`.
pub fn is_param_alias(item: &syn::ItemType) -> bool {
    let mut target = &*item.ty;
    while let syn::Type::Paren(syn::TypeParen { elem, .. })
    | syn::Type::Group(syn::TypeGroup { elem, .. }) = target
    {
        target = elem;
    }
    let syn::Type::Path(target) = target else {
        return false;
    };
    let mut params = item.generics.type_params();
    let name = target.path.get_ident().map(Word::of);
    target.qself.is_none() && params.any(|param| name == Some(Word::of(&param.ident)))
}

/// An item of an `extern "C" { .. }` as if it had no `safe` or `unsafe`: `syn` does not parse an
/// item with `safe`, nor a `static` with `unsafe`.
pub fn foreign_item(item: &syn::ForeignItem) -> Cow<'_, syn::ForeignItem> {
    let syn::ForeignItem::Verbatim(tokens) = item else {
        return Cow::Borrowed(item);
    };
    let mut tokens: Vec<TokenTree> = tokens.clone().into_iter().collect();
    // The first of these words: it precedes any name, and the ones in an attribute or in a
    // `pub(in ..)` are inside a group.
    let qualifier = |token: &TokenTree| matches!(token, TokenTree::Ident(word) if word == "safe" || word == "unsafe");
    let Some(at) = tokens.iter().position(qualifier) else {
        return Cow::Borrowed(item);
    };
    tokens.remove(at);
    // What still does not parse is rejected by `rustc`, such as a function with a body.
    match syn::parse2::<syn::ForeignItem>(tokens.into_iter().collect()) {
        Ok(syn::ForeignItem::Verbatim(_)) | Err(_) => Cow::Borrowed(item),
        Ok(read) => Cow::Owned(read),
    }
}
