//! Which module a path reaches, for `#[deps(..)]`.

use std::collections::BTreeSet;

use crate::domain::word::Word;

use super::paths::is_within;
use super::{Home, Imports, Last, Reach, ReachQuery, Resolution, SeenIn, Symbols, TypeRef};

impl Symbols {
    /// Where a path written in `module` leads, for the `#[deps(..)]` of `home`: the first module
    /// it enters that is not free. The free modules are the submodules and the enclosing
    /// modules of `home`.
    ///
    /// The `use`s along the path are resolved, except a `use` that is inside `home` and imports
    /// from outside it: that is reported at the `use`, and what it imports is `Free`. `uses`: the
    /// `use`s of the body that contains the path.
    pub fn reach(
        &self,
        path: &[Word],
        module: &str,
        uses: &Imports,
        home: &str,
        last: Last,
    ) -> Reach {
        match self.expand_first_use(path, module, uses, home, last) {
            Some(path) => self.reach_with_globs(&path, module, uses, home, last),
            None => Reach::Free,
        }
    }

    /// Replaces the first name of the path with its full path, where a `use` of the body imports it
    /// by name; `None` where that `use` imports from outside.
    fn expand_first_use(
        &self,
        path: &[Word],
        module: &str,
        uses: &Imports,
        home: &str,
        last: Last,
    ) -> Option<Vec<Word>> {
        let Some((first, rest)) = path.split_first() else {
            return Some(Vec::new());
        };
        // `use low;` adds nothing to the path. The `low` of `use low::low;` is the module, and so
        // is the `low` in `low::f` after it.
        let is_longer = !rest.is_empty() || last == Last::Module;
        let named = uses.named(first).filter(|(_, target)| {
            let is_itself = target.as_slice() == std::slice::from_ref(first);
            !(is_itself || is_longer && target.first() == Some(first))
        });
        let Some((name, target)) = named else {
            return Some(path.to_vec());
        };
        // The target may start with a name of another `use`, but not with the name it imports.
        let mut others = uses.clone();
        others.names.remove(name);
        let target = self.expand_first_use(target, module, &others, home, Last::Module)?;
        let own = self.reach_with_globs(&target, module, &others, home, Last::Module);
        let is_reported = matches!(own, Reach::Outside { .. });
        (!is_reported).then(|| [target.as_slice(), rest].concat())
    }

    /// [`Self::reach`] of a path whose first name no `use` of the body imports by name; its globs
    /// may import it.
    fn reach_with_globs(
        &self,
        path: &[Word],
        module: &str,
        uses: &Imports,
        home: &str,
        last: Last,
    ) -> Reach {
        let mut reach = self.reach_cached(None, path, module, home, last);
        for glob in &uses.globs {
            if reach != Reach::Unknown {
                break;
            }
            // A glob that imports from outside is reported at the `use`, and not at each use of
            // its names.
            let Some(glob) = self.expand_first_use(glob, module, uses, home, Last::Module) else {
                continue;
            };
            let own = self.reach_cached(None, &glob, module, home, Last::Module);
            if !matches!(own, Reach::Outside { .. }) {
                reach = self.reach_cached(Some(&glob), path, module, home, last);
            }
        }
        reach
    }

    /// Resolves a path for [`Self::reach`] and caches the result.
    pub(super) fn reach_cached(
        &self,
        glob: Option<&[Word]>,
        path: &[Word],
        module: &str,
        home: &str,
        last: Last,
    ) -> Reach {
        let whole = [glob.unwrap_or_default(), path].concat();
        let from_glob = glob.map_or(0, |_| path.len());
        let key = (
            module.to_string(),
            whole.clone(),
            from_glob,
            home.to_string(),
            last,
        );
        if let Some(known) = self.reach_cache.borrow().get(&key) {
            return known.clone();
        }
        // A glob may lead back to itself: a recursive query for the same key gets `Unknown`.
        self.reach_cache
            .borrow_mut()
            .insert(key.clone(), Reach::Unknown);
        let state = Resolution {
            len: whole.len(),
            to_alias: true,
            globs: glob
                .map(|_| (path.len(), module.to_string()))
                .into_iter()
                .collect(),
            query: Some(ReachQuery {
                home,
                last,
                outside: None,
                used: false,
            }),
            ..Resolution::default()
        };
        let mut reach = Reach::Unknown;
        self.resolve_step(
            whole,
            module,
            state,
            &mut BTreeSet::new(),
            &mut Vec::new(),
            &mut reach,
        );
        self.reach_cache.borrow_mut().insert(key, reach.clone());
        reach
    }

    /// The result of [`Self::reach`] for a candidate that a path resolved to (`Unknown`: not
    /// declared there, or not a `reach` query).
    pub(super) fn reach_at(&self, module: &str, path: &[Word], state: &Resolution<'_>) -> Reach {
        match &state.query {
            Some(query) if self.is_declared(module, path, state) => query.reach(),
            _ => Reach::Unknown,
        }
    }

    /// Whether `module` declares, visibly to the globs, the first name of `path` that a
    /// `use ..::*` along the path imports (the first name of the path, if there is no glob). The
    /// segments after that name are not checked.
    fn is_declared(&self, module: &str, path: &[Word], state: &Resolution<'_>) -> bool {
        let longest = state.globs.keys().next_back();
        let at = longest.map_or(0, |length| path.len().saturating_sub(*length));
        let declared = |name: &Word| {
            let item = self.items.get(&(module.to_string(), name.clone()));
            item.and_then(SeenIn::widest)
        };
        let seen_in = match (path.get(..at), path.get(at)) {
            (Some([]), Some(name)) => declared(name),
            // `use low::Kind::*;` imports the variants of `Kind`.
            (Some([of]), Some(name)) => {
                let held = TypeRef {
                    name: of.clone(),
                    home: Home::Own {
                        module: module.to_string(),
                        name: of.clone(),
                    },
                };
                self.has_variant(&held, name)
                    .then(|| declared(of))
                    .flatten()
            }
            _ => None,
        };
        seen_in.is_some_and(|seen_in| state.can_see(seen_in, path.len() - at))
    }
}

impl ReachQuery<'_> {
    /// The result, if resolution ends here.
    fn reach(&self) -> Reach {
        match &self.outside {
            Some((module, by_use)) => Reach::Outside {
                module: module.clone(),
                by_use: *by_use,
            },
            None => Reach::Free,
        }
    }
}

impl Resolution<'_> {
    /// Records that the path has entered `module`.
    pub(super) fn enter(&mut self, module: &str) {
        let Some(query) = &mut self.query else {
            return;
        };
        let is_free = is_within(module, query.home) || is_within(query.home, module);
        if !is_free && query.outside.is_none() {
            query.outside = Some((module.to_string(), query.used));
        }
    }

    /// The result, once an outside module was entered and no name remains that a glob imported:
    /// the path itself leads there. With such a name, it is not certain that the glob imports it
    /// from there.
    pub(super) fn certain_reach(&self) -> Option<Reach> {
        let query = self.query.as_ref()?;
        let is_certain = query.outside.is_some() && self.globs.is_empty();
        is_certain.then(|| query.reach())
    }
}
