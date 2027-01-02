//! In [`types`](super): what a path or a type that is written in a body refers to.

use crate::domain::scopes::{Construction, Namespace};
use crate::domain::symbols::{FieldsOf, Found, Home, Shape, Ty, TypeRef};
use crate::domain::word::Word;

use super::Inferrer;

impl Inferrer<'_> {
    /// The items of the modules, or of another crate, that a path may resolve to: none if it
    /// resolves to an item declared in the body.
    pub(super) fn expand(&self, names: &[Word], namespace: Namespace) -> Vec<Found> {
        self.scopes.resolve(names, namespace).parts().0
    }

    /// Resolves a type annotation written in this body.
    pub(super) fn annotated(&self, ty: &syn::Type) -> Option<Ty> {
        let params = self.params.iter();
        let params = params.filter(|(name, depth)| !self.scopes.hides_param(name, *depth));
        let params: Vec<Word> = params.map(|(name, _)| name.clone()).collect();
        let ty = Ty::full(ty);
        let ty = self
            .symbols
            .place_associated(ty, self.owner.as_ref(), self.module);
        let ty = ty.mark_params(&params);
        let ty = self.scopes.resolve_type(ty, self.owner.as_ref());
        Some(self.bounded(ty))
    }

    /// Replaces a type parameter with its bound, which is all that is known of it. Nothing is known
    /// of one without a bound.
    pub(super) fn bounded(&self, mut ty: Ty) -> Ty {
        let name = ty.param_name().map(Word::from_source);
        if let Some(bound) = self.bounds.get(name.as_ref().unwrap_or(&ty.name)) {
            let bound = self.symbols.resolve_type(bound.clone(), self.module);
            (ty.name, ty.also, ty.home) = (bound.name, bound.also, bound.home);
        }
        ty.args = ty.args.into_iter().map(|arg| self.bounded(arg)).collect();
        ty
    }

    /// The type of the value that an expression makes with this path.
    pub(super) fn constructed(&self, names: &[Word], by: Construction) -> Option<Ty> {
        let known = self.scopes.constructed(names, by, self.owner.as_ref());
        known.or_else(|| {
            let (shape, home) = self.named_alike(names, Namespace::Type)?;
            Some(Ty::placed(shape.of.name.written(), Vec::new(), home))
        })
    }

    /// The struct, or the variant (`Enum::Variant`), of a module that a pattern of this path
    /// destructures, and the home of its type (`None` also for one of the body: the types of its
    /// fields are not known). `whole` is the type of the value.
    pub(super) fn destructured(
        &self,
        names: &[Word],
        namespace: Namespace,
        whole: Option<&Ty>,
    ) -> Option<(FieldsOf, Home)> {
        let last = names.last()?;
        let of_whole = whole.map(Ty::type_ref);
        if let Some(of) = of_whole.filter(|of| self.symbols.has_variant(of, last)) {
            return Some((FieldsOf::of_variant(&of, last), of.home));
        }
        match self.scopes.shape(names, namespace, self.owner.as_ref()) {
            Shape::Struct(home) => match &home {
                Home::Own { name, .. } => {
                    let of = TypeRef {
                        name: name.clone(),
                        home: home.clone(),
                    };
                    Some((FieldsOf::of_struct(&of), home))
                }
                _ => None,
            },
            Shape::Variant { of, name } => match &of {
                Home::Own { name: of_name, .. } => {
                    let held = TypeRef {
                        name: of_name.clone(),
                        home: of.clone(),
                    };
                    Some((FieldsOf::of_variant(&held, &name), of))
                }
                _ => None,
            },
            Shape::Other | Shape::Unknown => self.named_alike(names, namespace),
        }
    }

    /// The struct, or the variant (`Enum::Variant`), of the program with the name of one that no
    /// module is known to declare, and the home of that one: in another crate, or unknown.
    fn named_alike(&self, names: &[Word], namespace: Namespace) -> Option<(FieldsOf, Home)> {
        let found = self.expand(names, namespace);
        let is_declared = |found: &Found, name: &Word| {
            let there = self.symbols.declaration_at(&found.module, name);
            there.is_some()
        };
        let unplaced = |name: &Word| TypeRef {
            name: name.clone(),
            home: Home::Unknown,
        };
        let shape = found.iter().find_map(|found| match found.path.as_slice() {
            [of] | [of, _] if is_declared(found, of) => None,
            [.., of, variant] if self.symbols.has_variant(&unplaced(of), variant) => {
                Some(FieldsOf::of_variant(&unplaced(of), variant))
            }
            // It is an item of that type.
            [.., of, _] if self.symbols.declares_type(of) => None,
            [.., name] => self
                .symbols
                .declares_type(name)
                .then(|| FieldsOf::of_struct(&unplaced(name))),
            [] => None,
        })?;
        Some((shape, self.symbols.home_among(found)))
    }
}
