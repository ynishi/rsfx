//! In [`types`](super): one type made of two: an annotated and an inferred one, or those of the
//! values of several places.

use crate::domain::symbols::{Home, Ty};

use super::{COLLECTED, arg, is_map, is_sequence, is_set};

/// The type that the values of several places have in common.
pub(super) enum Joined {
    /// There is no value yet.
    Nothing,
    Of(Ty),
    /// One of the values has no known type, or two differ.
    Lost,
}

impl Joined {
    pub(super) fn add(&mut self, ty: Option<Ty>) {
        let joined = match (std::mem::replace(self, Self::Lost), ty) {
            (Self::Nothing, Some(ty)) => Some(ty),
            (Self::Of(one), Some(other)) => agreed(one, other),
            _ => None,
        };
        if let Some(ty) = joined {
            *self = Self::Of(ty);
        }
    }

    pub(super) fn ty(self) -> Option<Ty> {
        match self {
            Self::Of(ty) => Some(ty),
            Self::Nothing | Self::Lost => None,
        }
    }
}

/// One type that both describe: each fills in what the other does not know (`Option<_>` and
/// `Option<u8>`). `None`: they differ.
pub(super) fn agreed(one: Ty, other: Ty) -> Option<Ty> {
    if !one.is_known() {
        return Some(other);
    }
    if !other.is_known() {
        return Some(one);
    }
    let homes_differ =
        one.home != Home::Unknown && other.home != Home::Unknown && one.home != other.home;
    if one.name != other.name || one.by_ref != other.by_ref || homes_differ {
        return None;
    }
    let args = match (one.args.is_empty(), other.args.is_empty()) {
        (true, _) => other.args,
        (_, true) => one.args,
        _ if one.args.len() == other.args.len() => {
            let both = one.args.into_iter().zip(other.args);
            both.map(|(one, other)| agreed(one, other))
                .collect::<Option<Vec<_>>>()?
        }
        _ => return None,
    };
    let home = match one.home {
        Home::Unknown => other.home,
        home => home,
    };
    Some(Ty { args, home, ..one })
}

/// Whether any part of the type is unknown.
pub(super) fn is_partial(ty: &Ty) -> bool {
    !ty.is_known() || ty.args.iter().any(is_partial)
}

pub(super) fn known(ty: Option<Ty>) -> Option<Ty> {
    ty.filter(|ty| ty.is_known() && ty.name != COLLECTED)
}

/// The annotated type, with its unknown parts (`Vec<_>`) filled in from the inferred type.
pub(super) fn fill_unknown(annotated: Ty, inferred: Option<Ty>) -> Ty {
    let Some(inferred) = inferred else {
        return annotated;
    };
    if inferred.name == COLLECTED {
        let Some(item) = arg(&inferred, 0) else {
            return annotated;
        };
        // `collect::<Result<Vec<_>, _>>()`
        if annotated.is_wrapper() && item.name == annotated.name {
            let mut parts = item.args.into_iter();
            let all = Ty::built_in(COLLECTED, vec![parts.next().unwrap_or_else(Ty::unknown)]);
            let inferred = Ty::unplaced(
                annotated.name.written(),
                std::iter::once(all).chain(parts).collect(),
            );
            return fill_unknown(annotated, Some(inferred));
        }
        let parts = if is_map(annotated.std_key()) && item.is_tuple() {
            item.args
        } else if is_sequence(annotated.std_key()) || is_set(annotated.std_key()) {
            vec![item]
        } else {
            return annotated;
        };
        let args = annotated.args.iter().enumerate();
        let args = args.map(|(at, arg)| match parts.get(at) {
            Some(part) if !arg.is_known() => part.clone(),
            _ => arg.clone(),
        });
        return Ty {
            args: args.collect(),
            ..annotated
        };
    }
    if !annotated.is_known() {
        return inferred;
    }
    // Every type of a body has the same name.
    if let (Home::Body { .. }, Home::Body { .. }) = (&annotated.home, &inferred.home)
        && annotated.home != inferred.home
    {
        return annotated;
    }
    if annotated.name == inferred.name && annotated.args.is_empty() {
        return Ty {
            by_ref: annotated.by_ref,
            // With the reference, which the annotation writes.
            hides_reference: annotated.hides_reference,
            home: match annotated.home {
                Home::Unknown => inferred.home,
                home => home,
            },
            ..inferred
        };
    }
    if annotated.name != inferred.name || annotated.args.len() != inferred.args.len() {
        return annotated;
    }
    let args = annotated.args.iter().cloned().zip(inferred.args);
    Ty {
        args: args
            .map(|(annotated, inferred)| fill_unknown(annotated, Some(inferred)))
            .collect(),
        ..annotated
    }
}

/// Joins the types of two control-flow paths.
pub(super) fn join(one: Option<Ty>, other: Option<Ty>) -> Option<Ty> {
    match known(one) {
        Some(one) => Some(fill_unknown(one, other)),
        None => other,
    }
}
