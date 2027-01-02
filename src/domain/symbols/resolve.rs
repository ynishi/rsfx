//! A type or a shape resolved to the declaration that it names.

use crate::domain::scopes::{Namespace, Presence};
use crate::domain::std_effects::{is_prelude, is_std_type, is_unimported_type};
use crate::domain::word::Word;

use super::paths::{is_std, is_within};
use super::{
    Declaration, Found, Home, Imports, MAX_STEPS, Placed, Shape, Symbols, Ty, TypeAlias, TypeAt,
};

impl Found {
    /// Whether the path starts with the name of a crate. By convention, one starts in lower case
    /// and a type parameter in upper case.
    pub fn is_in_crate(&self) -> bool {
        let first = self.path.first();
        let first = first.and_then(|first| first.key().chars().next());
        self.path.len() > 1 && first.is_some_and(|ch| ch.is_lowercase() || ch == '_')
    }
}

impl TypeAlias {
    /// `ty`, a part of the target, with each parameter replaced by the argument that stands for it,
    /// and by the unknown type where that is not decided.
    fn applied(&self, mut ty: Ty, args: &[Ty]) -> Ty {
        if ty.param_name().is_some()
            && let Some(at) = self.params.iter().position(|param| *param == ty.name)
        {
            let is_decided = !self.has_const_params && args.len() <= self.params.len();
            let arg = args.get(at).filter(|_| is_decided);
            let mut arg = arg.cloned().unwrap_or_else(Ty::unknown);
            arg.by_ref_of(&ty);
            return arg;
        }
        let inner = ty.args.into_iter();
        ty.args = inner.map(|one| self.applied(one, args)).collect();
        ty
    }
}

impl Symbols {
    /// What the path of a type resolves to, through `use` and `type`: of the candidates, the first
    /// that the program declares, and if there is none, `PhantomData` of the standard library if
    /// one of them is its path and no `use` gives the name to something else. The name alone does
    /// not make a type `PhantomData`. An alias for one of its own type parameters
    /// (`type Same<T> = T;`) is [`TypeAt::Other`]: the argument is not put in. `glob`: the path of
    /// the `use ..::*`, written in `module`, that imports the path.
    pub fn type_at(&self, path: &[Word], module: &str, mut glob: Option<&[Word]>) -> TypeAt {
        let mut path = path.to_vec();
        let mut module = module.to_string();
        for _ in 0..MAX_STEPS {
            // The target of a `type` is written at the `type`, so our glob does not import it.
            let glob = glob.take();
            // Stop at a `type`: its target may be private where the `type` is not.
            let found = self.resolve(glob, &path, &module, true);
            let Some(own) = self.own_among(&found) else {
                if is_phantom_data_among(&found) {
                    return TypeAt::PhantomData;
                }
                break;
            };
            if self.param_aliases.contains(&own) {
                break;
            }
            let Some(TypeAlias { target, .. }) = self.aliases.get(&own) else {
                return match self.marked.get(&own) {
                    Some(mark) => TypeAt::Linear(own.1, *mark),
                    None => TypeAt::Other,
                };
            };
            if target.by_ref {
                break;
            }
            if target.is_tuple() && target.args.is_empty() {
                return TypeAt::Unit;
            }
            path = match &target.home {
                Home::Written(path) => path.clone(),
                _ => vec![target.name.clone()],
            };
            module = own.0;
        }
        TypeAt::Other
    }

    /// Whether a path resolves to a type or a trait that the program declares, as seen from
    /// `module`. `glob`: the path of the `use ..::*`, written in `module`, that imports the path.
    pub fn is_own(&self, path: &[Word], module: &str, glob: Option<&[Word]>) -> bool {
        let found = self.resolve(glob, path, module, true);
        self.own_among(&found).is_some()
    }

    /// The first of these candidates where the program declares a type or a trait, by module and
    /// name. A `use ..::*` imports only what is visible where it is written
    /// ([`Found::imported_in`]). Without one, the path or a `use` names the declaration: if it is
    /// not visible, rustc reports it.
    fn own_among(&self, found: &[Found]) -> Option<(String, Word)> {
        found.iter().find_map(|found| {
            let [name] = found.path.as_slice() else {
                return None;
            };
            let key = (found.module.clone(), name.clone());
            let outer = self.seen_in.get(&key)?;
            let imported_in = found.imported_in.as_deref();
            imported_in
                .is_none_or(|module| is_within(module, outer))
                .then_some(key)
        })
    }

    /// The module of the type a path resolves to, through `use` and `type`. A path that rsfx
    /// cannot resolve (a type parameter, `T::Item`, a name of no `use`) is not reported as of
    /// another crate.
    pub fn home_of(&self, path: &[Word], module: &str, uses: &Imports) -> Home {
        self.home_among(self.expand_with(path, module, uses))
    }

    /// The same, for the candidates that the path resolves to.
    pub fn home_among(&self, mut found: Vec<Found>) -> Home {
        for _ in 0..MAX_STEPS {
            let own = found.iter().find_map(|found| match found.path.as_slice() {
                [name] => Some((found.module.clone(), name.clone())),
                _ => None,
            });
            let of_program = found.iter().find_map(|found| match found.path.as_slice() {
                [name] => {
                    let key = (found.module.clone(), name.clone());
                    self.declared.contains_key(&key).then_some(key)
                }
                _ => None,
            });
            if let Some((module, name)) = of_program {
                return Home::Own { module, name };
            }
            let alias = own.as_ref().and_then(|own| self.aliases.get(own));
            if let Some(TypeAlias { target, .. }) = alias {
                let (Home::Written(path), Some((module, _))) = (&target.home, own) else {
                    return Home::Unknown;
                };
                found = self.expand(path, &module);
                continue;
            }
            return match found.first() {
                Some(first) if first.is_in_crate() => Home::Outside,
                _ => Home::Unknown,
            };
        }
        Home::Unknown
    }

    /// Resolves the path of `home`, if it still holds one.
    pub fn resolve_home(&self, home: Home, module: &str, uses: &Imports) -> Home {
        match home {
            Home::Written(path) => self.home_of(&path, module, uses),
            Home::Bound(path) => match self.home_of(&path, module, uses) {
                Home::Outside => Home::Unknown,
                own => own,
            },
            known => known,
        }
    }

    /// What a module declares by the name of a type.
    pub fn declaration_at(&self, module: &str, name: &Word) -> Option<&Declaration> {
        let key = (module.to_string(), name.clone());
        self.declared.get(&key)
    }

    /// What a path written in `module`, with these candidates outside a body, names in `namespace`.
    /// A variant is recognized by the module that declares its enum, not by the names alone.
    pub fn shape_among(&self, mut found: Vec<Found>, namespace: Namespace, module: &str) -> Shape {
        // What the module declares shadows what a `use ..::*` in it may import by the same name.
        let is_declared =
            |one: &Found| self.presence_of(one, namespace, module) == Presence::Declared;
        if let Some(at) = found.iter().position(is_declared) {
            found = vec![found.swap_remove(at)];
        }
        let variant = found.iter().find_map(|found| {
            let [of, name] = found.path.as_slice() else {
                return None;
            };
            let (name, _) = self.declaration_at(&found.module, of)?.variant(name)?;
            let of = Home::Own {
                module: found.module.clone(),
                name: of.clone(),
            };
            Some(Shape::Variant {
                of,
                name: name.clone(),
            })
        });
        if let Some(variant) = variant {
            return variant;
        }
        // Functions, constants and `static`s: no type of that name is in the module.
        let is_value = found.iter().any(|found| match found.path.as_slice() {
            [name] => {
                let item = self.items.get(&(found.module.clone(), name.clone()));
                item.is_some_and(|item| item.value.is_some() && item.ty.is_none())
            }
            _ => false,
        });
        match self.home_among(found) {
            Home::Own { module, name } => match self.declaration_at(&module, &name) {
                Some(Declaration::Struct(_)) => Shape::Struct(Home::Own { module, name }),
                _ => Shape::Other,
            },
            Home::Outside => Shape::Other,
            _ if is_value => Shape::Other,
            _ => Shape::Unknown,
        }
    }

    /// Whether a path resolves to a `static` that is mutable state.
    pub fn names_state(&self, found: &[Found]) -> bool {
        let known = |found: &Found| match found.path.as_slice() {
            [name] => self
                .statics
                .get(&(found.module.clone(), name.clone()))
                .copied(),
            _ => None,
        };
        found.iter().find_map(known).unwrap_or(false)
    }

    /// Whether a path resolves to a `const` or a `static` of a module: in a pattern, its name
    /// binds nothing.
    pub fn is_constant(&self, found: &[Found]) -> bool {
        found.iter().any(|found| match found.path.as_slice() {
            [name] => self
                .statics
                .contains_key(&(found.module.clone(), name.clone())),
            _ => false,
        })
    }

    /// The type with every name resolved through `use` and `type` to its declaration.
    pub fn resolve_type(&self, ty: Ty, module: &str) -> Ty {
        self.resolve_type_within(ty, module, 0)
    }

    fn resolve_type_within(&self, mut ty: Ty, module: &str, depth: usize) -> Ty {
        // The arguments are resolved where they are written, before an alias moves to its module.
        ty.args = ty
            .args
            .into_iter()
            .map(|arg| self.resolve_type_within(arg, module, depth))
            .collect();
        self.resolve_applied_within(ty, module, depth)
    }

    /// [`Self::resolve_type`] for a type whose arguments are resolved already.
    pub fn resolve_applied(&self, ty: Ty, module: &str) -> Ty {
        self.resolve_applied_within(ty, module, 0)
    }

    fn resolve_applied_within(&self, mut ty: Ty, module: &str, depth: usize) -> Ty {
        // `<H as Trait>::Name` ([`Ty::read`]).
        if ty.param_name().is_some()
            && let Home::Written(path) = &ty.home
        {
            let known = path.last().zip(ty.args.first()).and_then(|(name, of)| {
                let named = ty.args.get(1);
                self.associated(of, named, name)
            });
            let (by_ref, hides_reference) = (ty.by_ref, ty.hides_reference);
            let known = known.map(|mut known| {
                known.hides_reference |= hides_reference || (by_ref && known.by_ref);
                known
            });
            let mut known = known.unwrap_or_else(|| {
                ty.args.clear();
                ty.home = Home::Unknown;
                ty
            });
            known.by_ref |= by_ref;
            return known;
        }
        // A `type`: its target, with the arguments in the place of its parameters.
        let named = match &ty.home {
            Home::Written(path) => self.alias_at(path, module),
            Home::Unknown => self.alias_at(std::slice::from_ref(&ty.name), module),
            _ => None,
        };
        if let Some((of, name)) = named
            && depth <= MAX_STEPS
            && ty.is_known()
            && !ty.is_tuple()
            && let Some(alias) = self.aliases.get(&(of.clone(), name))
        {
            let target = self.resolve_type_within(alias.target.clone(), &of, depth + 1);
            let mut target = alias.applied(target, &ty.args);
            target.by_ref_of(&ty);
            return target;
        }
        if let Home::Written(path) | Home::Bound(path) = &ty.home {
            ty.of_std = is_from_std(&self.expand(path, module)).or(ty.of_std);
        }
        ty.home = self.resolve_home(ty.home, module, &Imports::default());
        for one in &mut ty.also {
            let home = std::mem::take(&mut one.home);
            one.home = self.resolve_home(home, module, &Imports::default());
            let found = self.expand(std::slice::from_ref(&one.name), module);
            if let Home::Own { name, .. } = &one.home {
                one.name = name.clone();
            } else if let Some(last) = found
                .into_iter()
                .next()
                .and_then(|found| found.path.last().cloned())
            {
                one.name = last;
            }
        }
        if let Home::Own { module: of, name } = &ty.home
            && self.declaration_at(of, name).is_some()
        {
            ty.name = name.clone();
            return ty;
        }
        if !ty.is_known() || ty.is_tuple() {
            return ty;
        }
        let found = self.expand(&[ty.name.clone()], module).into_iter().next();
        // A name of the prelude that nothing here declares or imports.
        let is_unimported = ty.home == Home::Unknown
            && is_unimported_type(ty.name.key())
            && found.as_ref().is_none_or(|found| {
                found.path.len() == 1
                    && !self
                        .aliases
                        .contains_key(&(found.module.clone(), found.path[0].clone()))
                    && self.declaration_at(&found.module, &found.path[0]).is_none()
                    && !found.by_use()
            });
        if is_unimported {
            ty.home = Home::Outside;
        }
        let Some(found) = found else {
            return ty;
        };
        let name = found
            .path
            .last()
            .cloned()
            .unwrap_or_else(|| ty.name.clone());
        ty.name = name;
        ty
    }

    /// The `type Name = ..;` that a path names, by module and name.
    pub(super) fn alias_at(&self, path: &[Word], module: &str) -> Option<(String, Word)> {
        if self.aliases.is_empty() {
            return None;
        }
        let asked = (module.to_string(), path.to_vec());
        if let Some(known) = self.alias_cache.borrow().get(&asked) {
            return known.clone();
        }
        // Not followed to its target, which has no arguments there.
        let found = self.resolve(None, path, module, true);
        let alias = found.into_iter().find_map(|found| {
            let [name] = found.path.as_slice() else {
                return None;
            };
            let key = (found.module.clone(), name.clone());
            self.aliases.contains_key(&key).then_some(key)
        });
        self.alias_cache.borrow_mut().insert(asked, alias.clone());
        alias
    }

    /// Whether a name of a module is a `type Name = ..;`.
    pub fn is_alias(&self, name: &(String, Word)) -> bool {
        self.aliases.contains_key(name)
    }

    /// The return type of a function; for a method, on a value of type `whole`.
    pub fn full_return(&self, placed: &Placed<'_>, whole: Option<&Ty>) -> Option<Ty> {
        let ty = Ty::parse_full(placed.func.return_type.as_deref()?)?;
        let mut params = placed.type_params.clone();
        params.extend(placed.func.type_params());
        let ty = self.place_associated(ty, placed.owner_type().as_ref(), &placed.module);
        let ty = match &placed.owner_type() {
            Some(owner) => ty.replace_self(owner),
            None => ty,
        };
        let ty = self.resolve_type(ty.mark_params(&params), &placed.module);
        let owner = placed.owner_type();
        let params = owner.map(|of| self.params_of_type(&of.type_ref()).to_vec());
        let args = whole.map_or(&[][..], |whole| &whole.args);
        Some(ty.with_args(&params.unwrap_or_default(), args, true))
    }
}

/// Whether the type or the trait that a path with these candidates names is of the standard library,
/// if it is none of the program (`None`: it is not known which crate it is of). One that only a
/// `use ..::*` may import is known by its name.
pub fn is_from_std(found: &[Found]) -> Option<bool> {
    let is_in_std = |one: &Found| {
        let root = one.path.first().filter(|_| one.is_in_crate());
        root.is_some_and(|root| is_std(root.key()))
    };
    let first = found.first()?;
    if first.is_in_crate() {
        return Some(is_in_std(first));
    }
    let is_of_prelude = matches!(first.path.as_slice(), [name] if is_prelude(name.key()));
    let is_imported = found.iter().any(|one| {
        let name = one.path.last().filter(|_| is_in_std(one));
        name.is_some_and(|name| is_std_type(name.key()))
    });
    (is_of_prelude || is_imported).then_some(true)
}

/// Whether one of these candidates is `PhantomData` of the standard library, and every `use` that
/// names one of them may name it. If a `use` names something else, such as
/// `use std::vec::Vec as PhantomData;`, two globs import the name, and some versions of rustc accept
/// that and take the other type.
fn is_phantom_data_among(found: &[Found]) -> bool {
    let is_std = |one: &Found| is_phantom_data(&one.path);
    let may_name_it = |by: &(String, Word)| {
        found
            .iter()
            .any(|one| is_std(one) && one.named_by.contains(by))
    };
    found.iter().any(is_std) && found.iter().flat_map(|one| &one.named_by).all(may_name_it)
}

/// Whether a path is that of `PhantomData` in the standard library.
fn is_phantom_data(path: &[Word]) -> bool {
    matches!(
        path,
        [root, module, name]
            if matches!(root.key(), "std" | "core")
                && module == "marker"
                && name == "PhantomData"
    )
}
