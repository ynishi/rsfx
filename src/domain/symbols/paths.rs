//! Where a path leads through `use`, and the visibility of an item.

use std::collections::BTreeSet;

use crate::domain::scopes::{Namespace, Presence};
use crate::domain::std_effects::std_namespace;
use crate::domain::word::Word;

use super::ty::names_of;
use super::{
    Found, GlobsOnPath, Home, Imported, Imports, Last, MAX_STEPS, Reach, Resolution, SeenIn,
    Symbols, Ty, TypeRef, Use,
};

/// What a `use .. as _;` has in the place of a name.
const UNNAMED: &str = "_";

impl SeenIn {
    pub(super) fn add(&mut self, namespace: Namespace, seen_in: &str) {
        let known = match namespace {
            Namespace::Value => &mut self.value,
            Namespace::Type => &mut self.ty,
        };
        // Two items of one name, under `#[cfg(..)]`: keep the widest visibility.
        if known.as_ref().is_none_or(|known| is_within(known, seen_in)) {
            *known = Some(seen_in.to_string());
        }
    }

    fn of(&self, namespace: Namespace) -> Option<&String> {
        match namespace {
            Namespace::Value => self.value.as_ref(),
            Namespace::Type => self.ty.as_ref(),
        }
    }

    /// The widest visibility, of an item in either namespace.
    pub(super) fn widest(&self) -> Option<&String> {
        match (&self.value, &self.ty) {
            (Some(value), Some(ty)) if is_within(value, ty) => Some(ty),
            (value, ty) => value.as_ref().or(ty.as_ref()),
        }
    }
}

impl Imports {
    pub fn add(&mut self, tree: &syn::UseTree, prefix: &mut Vec<Word>) {
        let depth = prefix.len();
        match tree {
            syn::UseTree::Path(path) => {
                prefix.push(Word::of(&path.ident));
                self.add(&path.tree, prefix);
            }
            syn::UseTree::Name(name) => self.name(prefix, &name.ident, &name.ident),
            syn::UseTree::Rename(name) => self.name(prefix, &name.ident, &name.rename),
            syn::UseTree::Glob(_) => self.globs.push(prefix.clone()),
            syn::UseTree::Group(group) => {
                for tree in &group.items {
                    self.add(tree, prefix);
                }
            }
        }
        prefix.truncate(depth);
    }

    fn name(&mut self, prefix: &[Word], name: &syn::Ident, here: &syn::Ident) {
        let mut path = prefix.to_vec();
        if name != "self" {
            path.push(Word::of(name));
        }
        // `use a::b::{self}` imports the name `b`.
        let last = (here == "self").then(|| path.last().cloned()).flatten();
        let here = last.unwrap_or_else(|| Word::of(here));
        if here.key() == UNNAMED {
            self.unnamed.push(path.clone());
        }
        self.names.insert(here, path);
    }

    /// The path of each `use` of a name, also of those without one.
    pub fn targets(&self) -> impl Iterator<Item = &Vec<Word>> {
        let named = self.names.iter();
        let named = named.filter(|(name, _)| name.key() != UNNAMED);
        named.map(|(_, path)| path).chain(&self.unnamed)
    }

    /// Looks up an imported name, and returns it as its `use` has it.
    pub fn named(&self, name: &Word) -> Option<(&Word, &Vec<Word>)> {
        self.names.get_key_value(name)
    }
}

impl Found {
    /// Whether an explicit `use` names it on the way, and not only a glob that may import it.
    pub fn by_use(&self) -> bool {
        !self.named_by.is_empty()
    }
}

impl Symbols {
    /// The candidates a path may resolve to, the likeliest first (the others come through
    /// `use ..::*`).
    pub fn expand(&self, path: &[Word], module: &str) -> Vec<Found> {
        self.resolve_cached(None, path, module)
    }

    /// The candidates for `path` when `use glob::*;`, written in `module`, imports its first name.
    /// A `use` along the path, of a name or of a glob, is resolved only if it is visible to all the
    /// globs that import the name. A `use` of a name that is not visible to them still shadows
    /// what the globs of its module import by that name.
    ///
    /// Namespaces are not distinguished here: when an invisible `use` has the name of an item in
    /// another namespace that a `pub use ..::*` of the same module imports, rustc takes the
    /// latter, and it is not resolved here.
    pub fn expand_glob(&self, glob: &[Word], path: &[Word], module: &str) -> Vec<Found> {
        self.resolve_cached(Some(glob), path, module)
    }

    /// Whether the name with these candidates ([`Self::expand`], [`Self::expand_glob`]) exists in
    /// `namespace`, visibly from `module`: the most certain of the candidates counts.
    pub fn presence(&self, found: &[Found], namespace: Namespace, module: &str) -> Presence {
        let all = found
            .iter()
            .map(|one| self.presence_of(one, namespace, module));
        all.max().unwrap_or(Presence::Absent)
    }

    pub(super) fn presence_of(&self, one: &Found, namespace: Namespace, module: &str) -> Presence {
        match one.path.as_slice() {
            [name] => {
                let item = self.items.get(&(one.module.clone(), name.clone()));
                let is_module = self
                    .modules
                    .contains_key(&submodule(&one.module, name.key()));
                let is_in = |namespace: Namespace| {
                    let seen_in = item.and_then(|item| item.of(namespace));
                    seen_in.is_some_and(|seen_in| is_within(module, seen_in))
                        || (is_module && namespace == Namespace::Type)
                };
                if is_in(namespace) {
                    Presence::Declared
                } else if one.by_use() && !is_in(namespace.other()) {
                    Presence::Named
                } else {
                    Presence::Absent
                }
            }
            [of, variant] if self.items.contains_key(&(one.module.clone(), of.clone())) => {
                let of = TypeRef {
                    name: of.clone(),
                    home: Home::Own {
                        module: one.module.clone(),
                        name: of.clone(),
                    },
                };
                if self.has_variant(&of, variant) {
                    Presence::Declared
                } else {
                    Presence::Absent
                }
            }
            path => match std_namespace(path) {
                Some(known) if known == namespace => Presence::Declared,
                Some(_) => Presence::Absent,
                // `std` itself declares only modules and macros.
                None if namespace == Namespace::Value
                    && matches!(path, [root, _] if is_std(root.key())) =>
                {
                    Presence::Absent
                }
                None if one.by_use() => Presence::Named,
                None => Presence::Possible,
            },
        }
    }

    /// The same as [`Self::expand`], but stops at the first `type Name = ..;` along the path.
    pub fn expand_to_alias(&self, path: &[Word], module: &str) -> Vec<Found> {
        self.resolve(None, path, module, true)
    }

    /// Whether a path from `module`, or with `glob` one that `use glob::*;` there imports, leads to
    /// its item through a `type Name = ..;` of a module.
    pub fn leads_through_alias(&self, glob: Option<&[Word]>, path: &[Word], module: &str) -> bool {
        let found = self.resolve(glob, path, module, true);
        let mut names = found.into_iter().map(|one| (one.module, one.path));
        names.any(|(module, path)| match path.as_slice() {
            [name] => self.is_alias(&(module, name.clone())),
            _ => false,
        })
    }

    /// Resolves a path and caches the result.
    fn resolve_cached(&self, glob: Option<&[Word]>, path: &[Word], module: &str) -> Vec<Found> {
        let whole = [glob.unwrap_or_default(), path].concat();
        let from_glob = glob.map_or(0, |_| path.len());
        let key = (module.to_string(), whole, from_glob);
        if let Some(found) = self.resolve_cache.borrow().get(&key) {
            return found.clone();
        }
        let found = self.resolve(glob, path, module, false);
        self.resolve_cache.borrow_mut().insert(key, found.clone());
        found
    }

    /// Resolves a path from `module`; with `glob`, a path that `use glob::*;` there imports.
    pub(super) fn resolve(
        &self,
        glob: Option<&[Word]>,
        path: &[Word],
        module: &str,
        to_alias: bool,
    ) -> Vec<Found> {
        let globs = glob.map(|_| (path.len(), module.to_string()));
        let path = [glob.unwrap_or_default(), path].concat();
        let state = Resolution {
            len: path.len(),
            to_alias,
            globs: globs.into_iter().collect(),
            ..Resolution::default()
        };
        let mut found = Vec::new();
        // It stays `Unknown`: no `home` is given.
        let mut reach = Reach::Unknown;
        self.resolve_step(
            path,
            module,
            state,
            &mut BTreeSet::new(),
            &mut found,
            &mut reach,
        );
        found
    }

    /// What is in scope in a module as a type or a trait through its `use`s, or is declared there. A
    /// trait is in scope under any name, so a path does not tell it.
    pub fn imported(&self, module: &str) -> Imported {
        let mut all = Imported::default();
        self.add_imported(module, module, &mut BTreeSet::new(), &mut all);
        all
    }

    /// The same for what `use glob::*;`, written in `module`, brings.
    pub fn imported_by_glob(&self, glob: &[Word], module: &str) -> Imported {
        let mut all = Imported::default();
        self.add_from_glob(glob, module, module, &mut BTreeSet::new(), &mut all);
        all
    }

    /// Adds what the module `of` has and `module` can see. `read` are the modules that were read.
    fn add_imported(
        &self,
        of: &str,
        module: &str,
        read: &mut BTreeSet<String>,
        all: &mut Imported,
    ) {
        if !read.insert(of.to_string()) {
            return;
        }
        // These names shadow what a `use ..::*` brings, also where `module` does not see them.
        let mut own: BTreeSet<&Word> = BTreeSet::new();
        for key in self.declared.keys().filter(|(at, _)| at == of) {
            let (at, name) = key;
            own.insert(name);
            let seen_in = self.seen_in.get(key);
            if seen_in.is_some_and(|seen_in| is_within(module, seen_in)) {
                let home = Home::Own {
                    module: at.clone(),
                    name: name.clone(),
                };
                let ty = Ty::placed(name.written(), Vec::new(), home);
                all.types.push((name.clone(), ty));
            }
        }
        let Some(imports) = self.imports.get(of) else {
            return;
        };
        let mut add = |name: &Word, one: &Use| {
            if is_within(module, &one.seen_in) {
                let ty = self.resolve_type(Ty::written(one.path.clone()), of);
                all.types.push((name.clone(), ty));
            }
        };
        for (name, one) in &imports.names {
            // The one that is here under `_` is among those without a name.
            if name.key() != UNNAMED {
                own.insert(name);
                add(name, one);
            }
        }
        let unnamed = Word::from_source(UNNAMED);
        imports.unnamed.iter().for_each(|one| add(&unnamed, one));
        for glob in &imports.globs {
            if !is_within(module, &glob.seen_in) {
                continue;
            }
            let mut through = Imported::default();
            self.add_from_glob(&glob.path, of, module, read, &mut through);
            through
                .types
                .retain(|(name, _)| name.key() == UNNAMED || !own.contains(name));
            all.types.append(&mut through.types);
            all.from_std |= through.from_std;
            all.from_unknown |= through.from_unknown;
        }
    }

    /// Adds what `use glob::*;`, written in the module `at`, brings that `module` can see.
    fn add_from_glob(
        &self,
        glob: &[Word],
        at: &str,
        module: &str,
        read: &mut BTreeSet<String>,
        all: &mut Imported,
    ) {
        match self.module_of(glob, at) {
            Ok(of) => self.add_imported(&of, module, read, all),
            Err(path) if path.first().is_some_and(|first| is_std(first.key())) => {
                all.from_std = true;
            }
            // The variants of an `enum` are no traits.
            Err(_) => {
                let of = self.resolve_type(Ty::written(glob.to_vec()), at);
                all.from_unknown |= !matches!(of.home, Home::Own { .. });
            }
        }
    }

    /// The module of the program that a path written in `module` names, or what is left of the path
    /// where it leads to none that is known. A name that comes through a `use ..::*` is not followed.
    fn module_of(&self, path: &[Word], module: &str) -> Result<String, Vec<Word>> {
        let (mut path, mut at) = (path.to_vec(), module.to_string());
        let mut steps = 0;
        while let Some((first, rest)) = path.split_first() {
            let next = match first.key() {
                "crate" => Some(String::new()),
                "self" => Some(at.clone()),
                "super" => Some(parent(&at).to_string()),
                name => {
                    Some(submodule(&at, name)).filter(|inside| self.modules.contains_key(inside))
                }
            };
            if let Some(next) = next {
                at = next;
                path = rest.to_vec();
                continue;
            }
            let imports = self.imports.get(&at);
            let used = imports.and_then(|imports| imports.names.get(first));
            let Some(used) = used.filter(|_| steps < MAX_STEPS) else {
                return Err(path);
            };
            steps += 1;
            path = used.path.iter().chain(rest).cloned().collect();
        }
        Ok(at)
    }

    /// The same as [`Self::expand`], in a body that has its own `use`s.
    pub fn expand_with(&self, path: &[Word], module: &str, uses: &Imports) -> Vec<Found> {
        let mut path = path.to_vec();
        if let Some(target) = path.first().and_then(|first| uses.names.get(first)) {
            path.splice(..1, target.iter().cloned());
        }
        let mut found = self.expand(&path, module);
        for glob in &uses.globs {
            found.extend(self.expand_glob(glob, &path, module));
        }
        found
    }

    pub(super) fn resolve_step(
        &self,
        path: Vec<Word>,
        module: &str,
        state: Resolution<'_>,
        visited: &mut BTreeSet<Visited>,
        found: &mut Vec<Found>,
        reached: &mut Reach,
    ) {
        // `reach` already has its result.
        if *reached != Reach::Unknown {
            return;
        }
        // The lookup of a type or a trait. `reach` also stops at a `type`, but for any name.
        let is_type = state.to_alias && state.query.is_none();
        // For a type, each `use` that names it needs all of its candidates.
        let named_by = if is_type {
            state.named_by.clone()
        } else {
            Vec::new()
        };
        // A visit through other globs may see more here.
        let key = (
            module.to_string(),
            path.clone(),
            state.globs.clone(),
            state.query.as_ref().and_then(|query| query.outside.clone()),
            named_by,
        );
        if !visited.insert(key) {
            return;
        }
        let mut next = Resolution {
            steps: state.steps + 1,
            ..state
        };
        // `next` changes below, and `here` describes the path as it arrived.
        let globs = next.globs.clone();
        let named_by = next.named_by.clone();
        let here = |path: Vec<Word>| Found {
            module: module.to_string(),
            imported_in: globs.get(&path.len()).cloned(),
            path,
            named_by: named_by.clone(),
        };
        let Some((first, rest)) = path.split_first() else {
            return;
        };
        if state.steps > MAX_STEPS {
            *reached = self.reach_at(module, &path, &next);
            found.push(here(path));
            return;
        }
        let last = next.query.as_ref().map(|query| query.last);
        if !rest.is_empty() || last == Some(Last::Module) {
            let from = match first.key() {
                "crate" => Some(String::new()),
                "self" => Some(module.to_string()),
                "super" => Some(parent(module).to_string()),
                _ => Some(submodule(module, first.key()))
                    .filter(|sub| self.modules.contains_key(sub)),
            };
            if let Some(from) = from {
                // The path gets shorter here, so this recursion terminates by itself.
                next.steps = state.steps;
                // Globs recorded for removed names do not apply to the names that take their place.
                next.globs.retain(|behind, _| *behind <= rest.len());
                if !matches!(first.key(), "crate" | "self" | "super") {
                    next = Resolution {
                        len: rest.len(),
                        glob_guesses: 0,
                        ..next
                    };
                }
                next.enter(&from);
                if let Some(certain) = next.certain_reach() {
                    *reached = certain;
                    return;
                }
                // The path names a module, and a free one.
                if rest.is_empty() {
                    *reached = Reach::Free;
                    return;
                }
                self.resolve_step(rest.to_vec(), &from, next, visited, found, reached);
                return;
            }
        }
        if state.to_alias
            && self
                .aliases
                .contains_key(&(module.to_string(), first.clone()))
        {
            *reached = self.reach_at(module, &path, &next);
            found.push(here(path));
            return;
        }
        let imports = self.imports.get(module);
        // `use anyhow::anyhow;`: `anyhow::Result` still refers to the crate. With `mod f;` and
        // `use f::f;`, `reach` checks the module.
        let starts_with_itself = |one: &&Use| {
            let of_own_module =
                next.query.is_some() && self.modules.contains_key(&submodule(module, first.key()));
            one.path.first() == Some(first) && !of_own_module
        };
        // The `low` of `use low::low;` may be a module that a glob imports: `reach` checks that.
        let is_longer = !rest.is_empty() || last == Some(Last::Module);
        let named = imports
            .and_then(|imports| imports.names.get(first))
            .filter(|one| next.query.is_none() || !is_longer || !starts_with_itself(one));
        // A local declaration of this name may still be meant: it may be in another namespace.
        let is_hidden = named.is_some_and(|one| !next.can_see(&one.seen_in, path.len()));
        if let Some(one) = named
            && !is_hidden
            && one.path.as_slice() != std::slice::from_ref(first)
        {
            if let Some(query) = &mut next.query {
                if !is_within(module, query.home) {
                    query.used = true;
                } else if matches!(
                    self.reach_cached(None, &one.path, module, query.home, Last::Module),
                    Reach::Outside { .. }
                ) {
                    // It is reported at the `use`, and not again for what it imports.
                    *reached = Reach::Free;
                    return;
                }
            }
            let whole: Vec<Word> = one.path.iter().chain(rest).cloned().collect();
            // For a longer path, the `use` names the scope in which the last name is looked up.
            if rest.is_empty() {
                next.named_by.push((module.to_string(), first.clone()));
            }
            if next.query.is_none() && one.path.first() == Some(first) {
                found.push(match rest {
                    [] => Found {
                        named_by: next.named_by,
                        ..here(whole)
                    },
                    _ => here(path),
                });
                return;
            }
            // The `use` states where the name is, and rustc checks its visibility.
            let length = path.len();
            next.globs.retain(|behind, _| *behind < length);
            next = Resolution {
                len: whole.len(),
                glob_guesses: 0,
                ..next
            };
            // Beyond an outside module, a `use` that names what a glob imported proves that it is
            // there.
            if let Some(certain) = next.certain_reach() {
                *reached = certain;
                return;
            }
            self.resolve_step(whole, module, next, visited, found, reached);
            return;
        }
        // The name that a glob imports may itself come through a glob, but only one level: nesting
        // every glob inside every other would not terminate.
        if path.len() > state.len {
            next = Resolution {
                len: path.len(),
                glob_guesses: state.glob_guesses + 1,
                ..next
            };
        }
        let is_std = is_std(first.key());
        if next.glob_guesses > 1 && !is_std {
            return;
        }
        // A type or a trait of the module shadows what its globs import by that name, also where it
        // is not visible itself. An item in the value namespace does not.
        let own = (module.to_string(), first.clone());
        let is_own_hidden = is_type
            && self
                .seen_in
                .get(&own)
                .is_some_and(|seen_in| !next.can_see(seen_in, path.len()));
        let whole = path.clone();
        *reached = self.reach_at(module, &path, &next);
        found.push(here(path));
        if is_std || is_hidden || is_own_hidden || *reached != Reach::Unknown {
            return;
        }
        for glob in imports.into_iter().flat_map(|imports| &imports.globs) {
            if !next.can_see(&glob.seen_in, whole.len()) {
                continue;
            }
            let mut next = next.clone();
            if let Some(query) = &mut next.query {
                if !is_within(module, query.home) {
                    query.used = true;
                } else if matches!(
                    self.reach_cached(None, &glob.path, module, query.home, Last::Module),
                    Reach::Outside { .. }
                ) {
                    // It is reported at the `use`, and not again for what it imports.
                    continue;
                }
            }
            next.add_glob(module, whole.len());
            let through = glob.path.iter().chain(&whole).cloned().collect();
            self.resolve_step(through, module, next, visited, found, reached);
        }
    }
}

impl Resolution<'_> {
    /// Records a glob, written in `module`, that imports the first name of a path of this length.
    fn add_glob(&mut self, module: &str, length: usize) {
        let common = self.globs.entry(length);
        let common = common.or_insert_with(|| module.to_string());
        while !is_within(module, common) {
            *common = parent(common).to_string();
        }
    }

    /// Whether a `use` visible in `seen_in` may be resolved for the first name of a path of this
    /// length: all the globs that import the name must be able to see it.
    pub(super) fn can_see(&self, seen_in: &str, length: usize) -> bool {
        let common = self.globs.get(&length);
        common.is_none_or(|common| is_within(common, seen_in))
    }
}

/// A state that [`Symbols::resolve_step`] has visited: module, path, the globs along the path, the
/// value of [`ReachQuery::outside`], and for a type [`Found::named_by`].
///
/// [`ReachQuery::outside`]: super::ReachQuery::outside
type Visited = (
    String,
    Vec<Word>,
    GlobsOnPath,
    Option<(String, bool)>,
    Vec<(String, Word)>,
);

pub fn submodule(module: &str, name: &str) -> String {
    if module.is_empty() {
        name.to_string()
    } else {
        format!("{module}::{name}")
    }
}

/// The name of a function with its module and its type, as used in output: `page::Page::half`.
pub fn function_name(module: &str, owner: Option<&Word>, name: &Word) -> String {
    let within = owner.map_or_else(
        || module.to_string(),
        |owner| submodule(module, owner.written()),
    );
    submodule(&within, name.written())
}

/// Whether a module is `outer`, or is nested in it.
pub fn is_within(module: &str, outer: &str) -> bool {
    outer.is_empty()
        || module
            .strip_prefix(outer)
            .is_some_and(|rest| rest.is_empty() || rest.starts_with("::"))
}

/// The module in which an item declared in `module` is visible, submodules included.
pub fn seen_in(vis: &syn::Visibility, module: &str) -> String {
    match vis {
        syn::Visibility::Public(_) => String::new(),
        syn::Visibility::Inherited => module.to_string(),
        syn::Visibility::Restricted(within) => module_at(&names_of(&within.path), module),
    }
}

/// The module that a path of module names refers to from `module`, without resolving any `use`.
pub fn module_at(names: &[Word], module: &str) -> String {
    names
        .iter()
        .fold(module.to_string(), |at, name| match name.key() {
            "crate" => String::new(),
            "self" => at,
            "super" => parent(&at).to_string(),
            name => submodule(&at, name),
        })
}

pub fn parent(module: &str) -> &str {
    module.rsplit_once("::").map_or("", |(parent, _)| parent)
}

pub fn is_std(name: &str) -> bool {
    matches!(name, "std" | "core" | "alloc")
}
