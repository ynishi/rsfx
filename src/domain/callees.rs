//! Which function a call leads to: the one place that decides it, for a path ([`of_path`]) and for
//! a method of a receiver ([`of_method`]). The one who asks gives the types: none is inferred
//! here.
//!
//! ```text
//! a path ------> in the body? --> what the body declares
//!           \--> `Effect::op` --> the operation
//!            \-> free: the functions of the module
//!             \-> through a type: its own, otherwise what a trait provides for it
//!              \-> through a trait: what `Self` is, then its `impl` or the default
//!
//! a receiver --> the methods that its declarations have       (first)
//!           \--> what a trait provides for it                 (if it has none)
//!            \-> its `Deref` target                           (if it certainly has none of these)
//! ```
//!
//! A function that is found only by the later lookups is one that `rustc` certainly calls; where
//! that cannot be told, the answer is what the declarations of the receiver have, and if they have
//! nothing, [`Target::Unknown`] or [`Target::MayHave`]. [`traits`] decides what a trait provides.
//! [`Target::is_certain`] tells an answer that is certain from one that is not, and with
//! [`Site::only_certain`] an answer that is only likely is told as one that is not certain.
//!
//! A type of the standard library has methods of its own, and a trait of the program may give it one
//! of the same name. `rustc` looks for the two at each [`step`] of the receiver, and takes the first
//! that it finds: one of the type's own, if a step has both. What a type of another crate has of its
//! own is not known. It may be an alias for the type of the standard library with its name, as
//! `anyhow::Result` is, and the answer says where that would be another one ([`Why::OrAlias`]).
//!
//! [`Callees`] is what is known of the program, and a [`Site`] where the call is written. The
//! inference of types asks for each call, and keeps the answers ([`Targets`]).
#![allow(dead_code)]

mod traits;

use std::cell::{OnceCell, RefCell};
use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

use crate::domain::ast::{Effect, Program};
use crate::domain::generated_items::unexpanded_in;
use crate::domain::members::{MAX_DEREFS, Member, Members, Method};
use crate::domain::scopes::{Construction, LocalItem, Namespace, Resolved, Scopes};
use crate::domain::std_effects::{
    OwnMethod, Takes, is_always_of_pointer, is_for_some_args, is_method_of_pointer, is_of_pointers,
    is_own_function, is_passed_on, is_std_type, known_std_trait_methods, own_method, std_effect,
    std_namespace, std_trait_methods, std_trait_self,
};
use crate::domain::symbols::{
    ARRAY, FnId, FnSig, Found, Home, Imported, Meant, Open, Receiver, Reference, SLICE, Source,
    Symbols, Ty, TypeRef, is_std, same_shape,
};
use crate::domain::trait_impls::derived_methods;
use crate::domain::type_facts::{Declared, SelfIn, TypeFacts, written};
use crate::domain::types::is_primitive;
use crate::domain::word::{Word, joined};

use traits::{Holds, Provided};

/// What a call leads to, or a path that is used as a value.
#[derive(Debug)]
pub(crate) enum Target {
    /// Functions and methods of the program.
    Functions {
        all: Vec<FnId>,
        why: Why,
        /// What `Self` is for this call (`None`: not known).
        on: Option<Box<Ty>>,
        /// Those of them, or beside them, that a return type is taken from with
        /// [`Known::AsBefore`].
        before: Vec<FnId>,
        /// Whether what the receiver dereferences to has them, and not the receiver itself.
        is_behind: bool,
    },
    /// An operation of an effect, which may be a type parameter of the function.
    Operation {
        effect: Effect,
        op: FnId,
        /// The body that the effect itself gives the operation, or an `#[effect] struct` its
        /// method: none for an operation of a supertrait.
        default: Option<FnId>,
    },
    /// A function that the body declares: its code is checked where it is written. One of an
    /// `extern` block has none.
    OfBody {
        ret: Option<Box<Ty>>,
        foreign: Option<Box<FnSig>>,
    },
    /// A function of the standard library or of another crate, by its path, with the type whose
    /// method it is. The path of one of a type of the standard library is the name of the type and
    /// that of the function, however the call is written; of a type of another crate, it is the one
    /// that the written path leads to. A `clone` or a `to_owned` that copies a reference is that of
    /// the trait, on the type of the reference.
    Outside {
        path: Vec<Word>,
        on: Option<Box<Ty>>,
    },
    /// The derived `clone` of this type.
    DerivedClone(Box<Ty>),
    /// A struct or a variant.
    Makes(Box<Ty>, Construction),
    Static {
        is_state: bool,
    },
    /// It is not certain whether the type has the method.
    MayHave {
        /// The type, which may be what the receiver dereferences to.
        on: Box<Ty>,
        /// The functions of the modules that the type may have by the name (empty: none is known).
        has: Vec<FnId>,
        /// What the call leads to if the type has not. It is given only as far as the declarations
        /// of a body tell what the type dereferences to: a type of a module is not looked behind,
        /// and the answer is then [`Unsure::HasMethod`].
        otherwise: Box<Target>,
    },
    Unknown(Unsure),
}

/// Why it is not known what a call leads to, or why only the name of a method tells it
/// ([`Why::ByName`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Unsure {
    /// The type of the receiver is not known, also where it is what a type of the body dereferences
    /// to.
    Receiver,
    /// The type of the receiver is known, at least its outer part, and no method of the name is
    /// found for it.
    NotFound,
    /// It is not certain whether the type has the method, and [`Target::MayHave`] does not tell more.
    HasMethod,
    /// It is not known what the path refers to.
    Path,
    /// The receiver has a type by a `type` of the body, and an `impl` of the body has the name.
    InBody,
}

impl Target {
    /// Whether the call certainly leads there, or to each of these for some values of a bound.
    pub(crate) fn is_certain(&self) -> bool {
        match self {
            Self::Functions { why, is_behind, .. } => {
                *why == Why::One || (*why == Why::AnyOf && !is_behind)
            }
            Self::Operation { .. }
            | Self::OfBody { .. }
            | Self::Makes(..)
            | Self::Static { .. }
            | Self::DerivedClone(_) => true,
            // A name of another function of a type that has no such function tells nothing.
            Self::Outside { path, on } => {
                let [.., of, name] = path.as_slice() else {
                    return false;
                };
                let on = on.as_deref();
                // What a type or a trait of another crate has is not known, whatever its name.
                if on.is_some_and(|on| on.of_std == Some(false) && !is_of_program(on)) {
                    return false;
                }
                if *name == "clone" {
                    let is_own = |on: &Ty| on.name == *of && is_of_std(on);
                    return *of == "Clone" || on.is_none_or(is_own);
                }
                is_of_std_trait(of, name)
                    || on.is_some_and(|on| {
                        is_of_program(on)
                            || own_method(on, name.key()).is_some()
                            || is_own_function(on, name.key())
                    })
            }
            Self::MayHave { .. } | Self::Unknown(_) => false,
        }
    }

    /// The same, found by what the receiver dereferences to.
    fn behind_deref(self) -> Self {
        match self {
            Self::Functions {
                all,
                why,
                on,
                before,
                ..
            } => Self::Functions {
                all,
                why,
                on,
                before,
                is_behind: true,
            },
            other => other,
        }
    }

    /// Whether it is the method `name` of the type `of` of the standard library, however the call
    /// is written. A type of another crate with this name is another one.
    pub(crate) fn is_std(&self, of: &str, name: &str) -> bool {
        let Target::Outside { path, on: Some(on) } = self else {
            return false;
        };
        on.is_of_std() && on.std_name() == Some(of) && path.last().is_some_and(|last| *last == name)
    }

    /// The same functions of the program for a type of another crate that may have the method of its
    /// own ([`Why::OrAlias`]).
    fn or_of_alias(self) -> Self {
        match self {
            Self::Functions {
                all,
                on,
                before,
                is_behind,
                ..
            } => Self::Functions {
                all,
                why: Why::OrAlias,
                on,
                before,
                is_behind,
            },
            other => other,
        }
    }
}

/// Whether `of::name` is a method of a trait of the standard library.
fn is_of_std_trait(of: &Word, name: &Word) -> bool {
    let methods = std_trait_methods(of.key()).or_else(|| known_std_trait_methods(of.key()));
    methods.is_some_and(|all| all.contains(&name.key()))
}

/// Whether it is a type that a module or a body of the program declares.
fn is_of_program(ty: &Ty) -> bool {
    ty.is_local() || matches!(ty.home, Home::Own { .. } | Home::Body { .. })
}

/// Whether it is known to be a type of the standard library or of the language.
pub(crate) fn is_of_std(ty: &Ty) -> bool {
    ty.is_of_std() || ty.is_tuple() || is_primitive(ty.std_key())
}

/// What is known of the type that a call returns ([`return_type`]).
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Returned {
    Type(Ty),
    /// It is a call of something whose return type is not told. Not with [`Known::AsBefore`].
    NotKnown,
    /// It is to be looked up among those of the standard library, by the path or the name.
    Standard,
}

/// What each call of a text leads to, and each path that is passed on as a value, by the position of
/// the last name: that of the method, or that of the last segment of the path.
#[derive(Debug, Default)]
pub(crate) struct Targets(BTreeMap<usize, Rc<Target>>);

impl Targets {
    /// `None`: nothing at this position was read. [`Target::Unknown`]: it was read, and what it
    /// leads to is not known.
    pub(crate) fn at(&self, position: usize) -> Option<&Target> {
        self.0.get(&position).map(Rc::as_ref)
    }

    /// [`Self::at`], to keep.
    pub(crate) fn shared_at(&self, position: usize) -> Option<Rc<Target>> {
        self.0.get(&position).cloned()
    }

    /// Keeps the answer of the last time that the position was read.
    pub(crate) fn insert(&mut self, position: usize, target: Rc<Target>) {
        self.0.insert(position, target);
    }
}

/// What is known of the program to find what its calls lead to: one for all of its bodies.
pub(crate) struct Callees<'p> {
    /// The expanded program.
    program: &'p Program,
    symbols: &'p Symbols,
    /// Read when it is first asked for.
    facts: OnceCell<TypeFacts>,
    /// [`Self::in_bodies`]
    in_bodies: OnceCell<TypeFacts>,
    /// [`Self::imported`], by the module.
    imported: RefCell<HashMap<String, Rc<Imported>>>,
}

impl<'p> Callees<'p> {
    pub(crate) fn new(program: &'p Program, symbols: &'p Symbols) -> Self {
        Self {
            program,
            symbols,
            facts: OnceCell::new(),
            in_bodies: OnceCell::new(),
            imported: RefCell::default(),
        }
    }

    /// The expanded program that `self` is about.
    pub(crate) fn program(&self) -> &'p Program {
        self.program
    }

    pub(crate) fn symbols(&self) -> &'p Symbols {
        self.symbols
    }

    /// Reads what the modules declare, unless it was read. Who asks from within a recursion calls
    /// this before it.
    pub(crate) fn read_modules(&self) {
        self.facts();
    }

    fn facts(&self) -> &TypeFacts {
        self.facts
            .get_or_init(|| TypeFacts::of_program(self.program, self.symbols))
    }

    /// What the functions, the constants and the contracts of the program declare for the types of
    /// its modules: an `impl` there holds in the whole program.
    fn in_bodies(&self) -> &TypeFacts {
        self.in_bodies.get_or_init(|| {
            let mut all = TypeFacts::default();
            for placed in self.symbols.code_of(self.program).0 {
                // An `impl` is written there, or a macro call generates it.
                let text = &placed.func.body;
                if !text.contains("impl") && !text.contains('!') {
                    continue;
                }
                // A body that cannot be parsed is reported elsewhere.
                let Some(code) = self.symbols.expanded_body(&placed) else {
                    continue;
                };
                let (block, text) = (&code.body.block, code.text());
                all.has_unexpanded |= !unexpanded_in(block, &text).is_empty();
                let scopes = Scopes::new(self.symbols, &placed.module, text);
                all.add_from_body(&Members::of_body(block, scopes).facts);
            }
            all
        })
    }

    /// What is in scope in a module as a type or a trait.
    fn imported(&self, module: &str) -> Rc<Imported> {
        if let Some(known) = self.imported.borrow().get(module) {
            return Rc::clone(known);
        }
        let all = Rc::new(self.symbols.imported(module));
        let mut held = self.imported.borrow_mut();
        held.insert(module.to_string(), Rc::clone(&all));
        all
    }
}

/// Why there are the functions that there are.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Why {
    /// There is only one.
    One,
    /// A trait bound or a `#[cfg(..)]`: each of them may be called.
    AnyOf,
    /// Traits, or the `impl`s of a slice, give several, and it is not certain which one is called.
    NotSure,
    /// The type of the receiver is not known, or only its outer part, and only the name fits.
    ByName(Unsure),
    /// It is not known what `Self` of this path through a trait is.
    SelfUnknown,
    /// It is not known which of the types with this name it is.
    SameName { or_outside: bool },
    /// Or the method of this name that the type of the standard library has of its own: that depends
    /// on whether the receiver is a `&mut`, which is not known.
    OrOwn,
    /// Or the function of this name that the type of another crate has of its own: it has it if it is
    /// an alias for the type of the standard library with its name, which is not known. There may be
    /// several of the program, as with [`Self::AnyOf`].
    OrAlias,
}

/// A path that names what is called, or that is passed on as a value.
pub(crate) struct PathUse<'a> {
    pub(crate) names: &'a [Word],
    /// The `X` of `<X as Trait>::name`.
    pub(crate) qualified: Option<&'a Ty>,
    /// The types of the arguments of the call, the receiver first.
    pub(crate) args: &'a [Option<&'a Ty>],
    /// The annotation that the value of the call is bound under.
    pub(crate) expected: Option<&'a Ty>,
    /// Whether the path is called. What a call is to give may tell its `Self`.
    pub(crate) is_called: bool,
    /// Whether it is `<&X>::name`.
    pub(crate) is_of_reference: bool,
}

/// Where a call is written. A caller without scopes gives `None`, and no function is then found
/// for which it would have to be known what is in scope.
pub(crate) struct Site<'a, 's> {
    pub(crate) module: &'a str,
    pub(crate) scopes: Option<&'a Scopes<'s>>,
    pub(crate) members: Option<&'a Members>,
    pub(crate) owner: Option<&'a Ty>,
    pub(crate) bounds: &'a HashMap<Word, Ty>,
    /// The effect type parameters of the function.
    pub(crate) open: &'a Open,
    /// Whether a trait that a type implements counts as the one of the standard library with its
    /// name only if its path tells that it is. Otherwise the name is enough, so what a trait of
    /// another crate with that name gives the type is missed.
    pub(crate) std_traits_by_path: bool,
    /// Whether an answer that is only likely is told as one that is not certain.
    pub(crate) only_certain: bool,
}

/// Which calls give a return type.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Known {
    /// Those that the walk over linear values takes one for: a free function, a method or path of
    /// the type's own, a default method named through its trait, what the modules provide for a
    /// type of the body, an operation, a function of the body, a lookup by name. Where these tell
    /// none, it takes one that the standard library has for the path or the name.
    AsBefore,
    All,
    /// [`Self::All`], for a check of the code as it is written, where a macro call among the items
    /// has not generated its functions yet. One of them tells the type if it is certain that the call
    /// leads to it ([`Why::One`]). Where the call may lead to others as well, only the written ones
    /// tell it: a generated one takes away no type that they share, and one that is generated for
    /// some type does not make that type the likely one.
    Written,
}

/// A [`Site`] with what is known of the program.
struct Lookup<'a, 's> {
    callees: &'a Callees<'a>,
    symbols: &'a Symbols,
    facts: &'a TypeFacts,
    module: &'a str,
    scopes: Option<&'a Scopes<'s>>,
    members: Option<&'a Members>,
    owner: Option<&'a Ty>,
    bounds: &'a HashMap<Word, Ty>,
    open: &'a Open,
    std_traits_by_path: bool,
    only_certain: bool,
}

impl<'a, 's> Lookup<'a, 's> {
    fn new(callees: &'a Callees<'_>, site: &Site<'a, 's>) -> Self {
        Self {
            callees,
            symbols: callees.symbols,
            facts: callees.facts(),
            module: site.module,
            scopes: site.scopes,
            members: site.members,
            owner: site.owner,
            bounds: site.bounds,
            open: site.open,
            std_traits_by_path: site.std_traits_by_path,
            only_certain: site.only_certain,
        }
    }
}

/// What the path of `path` leads to.
pub(crate) fn of_path(
    callees: &Callees<'_>,
    site: &Site<'_, '_>,
    path: &PathUse<'_>,
) -> Rc<Target> {
    Rc::new(Lookup::new(callees, site).path(path))
}

/// What a method call of `name` on a value of type `on` leads to (`None`: the type is not known).
pub(crate) fn of_method(
    callees: &Callees<'_>,
    site: &Site<'_, '_>,
    on: Option<&Ty>,
    name: &Word,
) -> Rc<Target> {
    Rc::new(Lookup::new(callees, site).method(on, name, 0))
}

/// What `<ty as Clone>::clone` leads to: [`Target::Unknown`] where that is not certain.
pub(crate) fn of_clone(callees: &Callees<'_>, site: &Site<'_, '_>, ty: &Ty) -> Rc<Target> {
    Rc::new(Lookup::new(callees, site).clone_of(ty))
}

/// The answer that it is not certain whether the type `on` has the method. `otherwise`: what the
/// call leads to if it has not (`None`: it is not known).
fn may_have(on: &Ty, has: Vec<FnId>, otherwise: Option<Target>) -> Target {
    Target::MayHave {
        on: Box::new(on.clone()),
        has,
        otherwise: Box::new(otherwise.unwrap_or(Target::Unknown(Unsure::HasMethod))),
    }
}

/// The methods of this name, for a receiver of which no type is known.
pub(crate) fn by_name(symbols: &Symbols, name: &Word) -> Rc<Target> {
    Rc::new(named(symbols, name, Unsure::Receiver))
}

/// The methods of this name, where `why` tells how much is known of the type of the receiver.
fn named(symbols: &Symbols, name: &Word, why: Unsure) -> Target {
    let all = symbols
        .sigs()
        .filter(|(_, sig)| sig.receiver != Receiver::None && sig.name == *name);
    let all: Vec<FnId> = all.map(|(id, _)| id).collect();
    if all.is_empty() {
        return Target::Unknown(why);
    }
    Target::Functions {
        // Without the operations of the effects, which have common names.
        before: symbols.method_candidates(None, name),
        all,
        why: Why::ByName(why),
        on: None,
        is_behind: false,
    }
}

/// What is known of the return type of a call that leads to `target`: the one place that decides it,
/// and whether the standard library is asked. A type is known if all that the call may lead to give
/// the same one. `args` are the types of the arguments, for a function with type parameters.
pub(crate) fn return_type(
    symbols: &Symbols,
    target: &Target,
    known: Known,
    _args: &[Option<&Ty>],
) -> Returned {
    let ty = match target {
        Target::Functions {
            all,
            why,
            on,
            before,
            ..
        } => match known {
            Known::AsBefore => common_return(symbols, before, on.as_deref(), known),
            Known::All | Known::Written => match why {
                // The `Item` of the bound tells what an iterator of any type gives. What the
                // program returns from its own iterators does not.
                _ if is_of_any_iterator(symbols, all, on.as_deref()) => return Returned::Standard,
                // Functions that only the name fits are not what the call is known to lead to.
                Why::ByName(_) => None,
                // The method of the standard library is the likelier one.
                Why::OrOwn => return Returned::Standard,
                // The type of the value that is cloned tells more than what one type writes.
                Why::SelfUnknown if is_clone_of_std(symbols, all) => return Returned::Standard,
                // The type that is meant may be one of another crate, for a trait that is not of
                // the program. What the program has is taken for it if all of that agrees.
                Why::SelfUnknown
                | Why::One
                | Why::AnyOf
                | Why::NotSure
                | Why::SameName { .. }
                | Why::OrAlias => match known {
                    Known::Written => written_first(symbols, all, *why, on.as_deref()),
                    Known::All | Known::AsBefore => {
                        common_return(symbols, all, on.as_deref(), known)
                    }
                },
            },
        },
        Target::Operation { op, .. } => symbols.sig(*op).full_ret.clone(),
        // Such as the `to_string` of a type of the body, whose name tells the type.
        Target::OfBody { ret: None, .. } => return Returned::Standard,
        Target::OfBody { ret: Some(ret), .. } => Some((**ret).clone()),
        Target::Makes(ty, _) => Some((**ty).clone()),
        Target::DerivedClone(ty) => Some((**ty).clone().owned()),
        Target::Outside { path, on: Some(on) } if copies_reference(path, on) => {
            Some((**on).clone())
        }
        Target::Outside { .. }
        | Target::Static { .. }
        | Target::MayHave { .. }
        | Target::Unknown(_) => {
            return Returned::Standard;
        }
    };
    match ty.filter(Ty::is_known) {
        Some(ty) => Returned::Type(ty),
        None if known == Known::AsBefore => Returned::Standard,
        None => Returned::NotKnown,
    }
}

/// The return type of the functions that a call may lead to, as [`Known::Written`] takes it.
fn written_first(symbols: &Symbols, all: &[FnId], why: Why, on: Option<&Ty>) -> Option<Ty> {
    let written = all.iter().copied();
    let written: Vec<FnId> = written.filter(|id| !symbols.is_from_macro(*id)).collect();
    let of_written = common_return(symbols, &written, on, Known::Written).filter(Ty::is_known);
    let is_one = why == Why::One || (why == Why::OrAlias && all.len() == 1);
    match is_one {
        true => of_written.or_else(|| common_return(symbols, all, on, Known::Written)),
        false => of_written,
    }
}

/// Whether these functions of one trait are the `clone`s that the program writes for the `Clone` of
/// the standard library.
fn is_clone_of_std(symbols: &Symbols, all: &[FnId]) -> bool {
    all.first().is_some_and(|id| {
        let sig = symbols.sig(*id);
        let of = sig.trait_ref.as_ref();
        sig.name == "clone" && of.is_some_and(|of| !matches!(of.home, Home::Own { .. }))
    })
}

/// Whether the value that these methods are called on is known by its bound alone, that of an
/// iterator (`impl Iterator<Item = u8>`), and they are of this trait, or of another one that is not
/// of the program. The other bounds of the value may be traits of the program.
fn is_of_any_iterator(symbols: &Symbols, all: &[FnId], on: Option<&Ty>) -> bool {
    let Some(on) = on.filter(|on| on.std_key() == "Iterator") else {
        return false;
    };
    !symbols.is_program_type(on)
        && all.iter().all(|id| {
            let sig = symbols.sig(*id);
            let declared = || sig.owner_ty.as_ref().map(Ty::type_ref);
            let of = sig.trait_ref.clone().or_else(declared);
            of.is_some_and(|of| of.name == on.name || !matches!(of.home, Home::Own { .. }))
        })
}

/// Whether the function of the standard library at this path, on this type, returns a copy of the
/// reference that it is called on.
pub(crate) fn copies_reference(path: &[Word], on: &Ty) -> bool {
    let [.., of, name] = path else {
        return false;
    };
    let names = (of.key(), name.key());
    on.by_ref && matches!(names, ("Clone", "clone") | ("ToOwned", "to_owned"))
}

/// The place of a method among those that `rustc` looks through for a receiver: for each type that
/// the receiver dereferences to, the type as it is, `&` of it and `&mut` of it. `derefs`: how many
/// times the type behind the reference, or the value, is dereferenced for the method. `reference`:
/// whether the receiver is a `&mut` (`None`: it is no reference).
///
/// ```text
/// x: Option<T>     Option<T>, &Option<T>, &mut Option<T>
/// x: &Option<T>    &Option<T>, &&Option<T>, &mut &Option<T>, then as above
/// x: Vec<T>        as an Option<T>, then [T], &[T], &mut [T]
/// ```
fn step(reference: Option<bool>, takes: Takes, derefs: usize) -> usize {
    let own = match takes {
        Takes::Value | Takes::Boxed => 0,
        Takes::Ref => 1,
        Takes::Mut | Takes::MutOfRef => 2,
    };
    let Some(is_mut) = reference else {
        return 3 * derefs + own;
    };
    match (takes, is_mut) {
        (Takes::Ref, false) | (Takes::Mut, true) if derefs == 0 => 0,
        (Takes::MutOfRef, _) => own,
        // What is behind the reference comes after the reference.
        _ => 3 * (derefs + 1) + own,
    }
}

/// The return type that these functions share, with the type arguments of `on` in the place of the
/// type parameters of the type, and `on` in the place of the `Self` of a trait.
fn common_return(symbols: &Symbols, all: &[FnId], on: Option<&Ty>, known: Known) -> Option<Ty> {
    let returned = |id: FnId| match known {
        Known::AsBefore => symbols.sig(id).full_ret.clone(),
        Known::All | Known::Written => return_on(symbols, id, on),
    };
    let (id, rest) = all.split_first()?;
    let first = symbols.sig(*id);
    let mut ret = returned(*id)?;
    for other in rest {
        let ty = returned(*other)?;
        let other = symbols.sig(*other);
        // Functions that are not called alike give no type to the walk over linear values.
        let is_alike = other.effects == first.effects
            && same_shape(&other.ret, &first.ret)
            && other.receiver == first.receiver;
        if known == Known::AsBefore && !is_alike {
            return None;
        }
        if !ret.same_shape(&ty) {
            return None;
        }
        ret = ret.common(&ty);
    }
    // The arguments of `on` are those of a type, not of the trait that provides a function.
    let is_provided = known != Known::AsBefore && symbols.provided_return(*id).is_some();
    let Some(on) = on.filter(|_| !is_provided) else {
        return Some(ret);
    };
    let params = first.owner_ty.as_ref();
    let params = params.map(|of| symbols.params_of_type(&of.type_ref()));
    let forget = known != Known::AsBefore;
    Some(ret.with_args(params.unwrap_or_default(), &on.args, forget))
}

/// The return type of a function in a call where `Self` is `on`. If that is not known, the `Self`
/// of a default method is the trait, whose other methods the value has as well.
fn return_on(symbols: &Symbols, id: FnId, on: Option<&Ty>) -> Option<Ty> {
    let sig = symbols.sig(id);
    let of_trait = sig.owner_ty.as_ref().filter(|_| sig.trait_ref.is_none());
    let this = on.map(|on| self_in(sig, on)).or_else(|| of_trait.cloned());
    let (Some(written), Some(this)) = (symbols.provided_return(id), this) else {
        return sig.full_ret.clone();
    };
    let name = Ty::param("Self").name;
    Some(written.clone().with_args(&[name], &[this], true))
}

/// What the type parameter of [`Symbols::provided_return`] is where the function is called on `on`.
fn self_in(sig: &FnSig, on: &Ty) -> Ty {
    // `(&x).method()` of an `impl<T> Trait for T` that takes `self`: `T` is the reference.
    let is_of_any = sig.trait_ref.is_some() && sig.owner_ty.as_ref().is_some_and(|of| !of.by_ref);
    let is_whole = is_of_any && sig.receiver == Receiver::Value && on.reference != Reference::Field;
    let this = on.clone().any();
    match is_whole {
        true => this,
        false => this.owned(),
    }
}

/// Whether the type arguments that an `impl` is written for can be those of the type: not if both
/// are known and differ.
fn fits_args(sig: &FnSig, on: &Ty) -> bool {
    sig.owner_ty.as_ref().is_none_or(|of| fits(of, on))
}

/// [`fits_args`] of an `impl` that is for `of`.
fn fits(of: &Ty, on: &Ty) -> bool {
    fn differ(one: &Ty, other: &Ty) -> bool {
        if !one.is_known() || !other.is_known() {
            return false;
        }
        if one.param_name().is_some() || other.param_name().is_some() {
            return false;
        }
        // A name of one of the two may stand for the other (`type`, an associated type).
        if one.home == Home::Unknown || other.home == Home::Unknown {
            return false;
        }
        one.name != other.name
            || one.by_ref != other.by_ref
            || (one.args.len() == other.args.len()
                && one.args.iter().zip(&other.args).any(|(a, b)| differ(a, b)))
    }
    of.args.len() != on.args.len() || !of.args.iter().zip(&on.args).any(|(a, b)| differ(a, b))
}

fn why_of(meant: Meant<'_>, count: usize) -> Why {
    match meant {
        Meant::Any { or_outside, .. } => Why::SameName { or_outside },
        _ if count > 1 => Why::AnyOf,
        _ => Why::One,
    }
}

impl Lookup<'_, '_> {
    fn path(&self, path: &PathUse<'_>) -> Target {
        let names = path.names;
        if path.is_of_reference
            && let [of @ .., name] = names
            && *name == "clone"
            && !of.is_empty()
        {
            return self.clone_of_reference(of, name);
        }
        // `<X as Trait>::name` of a type of the body is as `X::name`.
        if self.only_certain
            && let Some(on) = path.qualified.map(|on| self.qualified(on))
            && on.is_local()
            && let Some(name) = names.last()
        {
            return self.through_type_of_body(&on, name);
        }
        let resolved = match self.scopes {
            Some(scopes) => scopes.resolve(names, Namespace::Value),
            None => Resolved::Outside(self.symbols.expand(names, self.module)),
        };
        let found = match resolved {
            Resolved::Local(item) => return self.local_item(names, item),
            Resolved::Outside(found) => found,
        };
        let is_of_self = matches!(names, [first, _, ..] if first == "Self");
        if is_of_self && self.owner.is_some_and(Ty::is_local) {
            return self.through_body_type(names);
        }
        if let Some(operation) = self.operation(names, &found) {
            return operation;
        }
        // `_` is a type without a name, as in `<[u8]>::to_vec`, and no `use .. as _` names it. Where
        // the `use` is of a trait of the program, its functions are still taken, as before.
        let is_nameless = matches!(names, [first, _, ..] if first == "_");
        // A `use ..::*` may give several resolutions, of which a later one names the function.
        let mut outside = None;
        let mut is_guessed = false;
        for place in &found {
            if self.is_guess(names, &found, place) {
                is_guessed = true;
                continue;
            }
            if std_effect(&place.path).is_some() {
                return self.with_effect(place);
            }
            match self.at(path, place) {
                // A later resolution of the path may tell what it names.
                Target::Unknown(_) | Target::MayHave { .. } => {}
                Target::Outside { .. } if is_nameless => {}
                target @ Target::Outside { .. } => {
                    let is_sure = self.is_sure(names, place);
                    let held = outside.as_ref();
                    if held.is_none_or(|(_, was_sure)| is_sure && !was_sure) {
                        outside = Some((target, is_sure));
                    }
                }
                target => return target,
            }
        }
        // An item of the program comes before what a `use ..::*` may import.
        if let Some(scopes) = self.scopes
            && let Some(made) = scopes.constructed(names, Construction::Call, self.owner)
        {
            return Target::Makes(Box::new(made), Construction::Call);
        }
        if let Some((target, is_sure)) = outside
            && (is_sure || !is_guessed)
        {
            return target;
        }
        if self.is_variant_of_prelude(names, &found) {
            return Target::Outside {
                path: names.to_vec(),
                on: None,
            };
        }
        if is_guessed {
            return Target::Unknown(Unsure::Path);
        }
        if is_nameless {
            return Target::Outside {
                path: names.to_vec(),
                on: None,
            };
        }
        match found.first() {
            Some(place) if place.path.len() > 1 => Target::Outside {
                path: place.path.clone(),
                on: None,
            },
            _ => Target::Unknown(Unsure::Path),
        }
    }

    /// `<&X>::clone`, which copies the reference.
    fn clone_of_reference(&self, of: &[Word], name: &Word) -> Target {
        let of = match self.scopes {
            Some(scopes) => scopes.resolve_type(written(of.to_vec()), self.owner),
            None => self
                .symbols
                .resolve_type(Ty::written(of.to_vec()), self.module),
        };
        Target::Outside {
            path: vec![Word::from_source("Clone"), name.clone()],
            on: Some(Box::new(of.referenced())),
        }
    }

    /// The `X` of `<X as Trait>::name`. It is resolved as of the module, or with
    /// [`Site::only_certain`] where it is written: `Self` is the type of the `impl` there, a type
    /// parameter what its bound is, and it may be a type of the body.
    fn qualified(&self, written: &Ty) -> Ty {
        let of_module = || self.symbols.resolve_type(written.clone(), self.module);
        let Some(scopes) = self.scopes.filter(|_| self.only_certain) else {
            return of_module();
        };
        let is_one_name = match &written.home {
            Home::Written(names) => names.len() == 1,
            _ => true,
        };
        let bound = self.bounds.get(&written.name).filter(|_| is_one_name);
        let on = match (self.owner, bound) {
            (Some(owner), _) if is_one_name && written.name == "Self" => owner.clone(),
            (_, Some(bound)) => self.symbols.resolve_type(bound.clone(), self.module),
            _ => return scopes.resolve_type(written.clone(), self.owner),
        };
        match written.by_ref {
            true => on.referenced(),
            false => on,
        }
    }

    /// A path into a part of the standard library that has an effect. What it names may be a function
    /// of a type without one: `std::thread::Result::ok`.
    fn with_effect(&self, place: &Found) -> Target {
        let outside = || Target::Outside {
            path: place.path.clone(),
            on: None,
        };
        let Some((name, of)) = place.path.split_last() else {
            return outside();
        };
        let of = Ty::written(of.to_vec());
        let of = self.symbols.resolve_type(of, &place.module);
        match of.std_key().starts_with(char::is_uppercase) {
            true => Self::outside_of(place, &of, name),
            // A module.
            false => outside(),
        }
    }

    /// Whether only a `use ..::*` of another crate gives this resolution to the path, one of
    /// `found`, and it is not known whether that crate has the name.
    fn is_guess(&self, names: &[Word], found: &[Found], place: &Found) -> bool {
        // Where no `use` names it, the path stays as it is written in one of the modules.
        let is_written = |one: &Found| names.ends_with(&one.path);
        if is_written(place) || place.by_use() || !place.is_in_crate() {
            return false;
        }
        if !found.iter().any(is_written) {
            return false;
        }
        // What the `use` is to import, without what follows that name in the path.
        let behind = names.len().saturating_sub(1);
        let imported = &place.path[..place.path.len().saturating_sub(behind)];
        let namespace = match behind {
            0 => Namespace::Value,
            _ => Namespace::Type,
        };
        let is_of_std = imported.first().is_some_and(|root| is_std(root.key()));
        let is_type_of_std =
            is_of_std && behind > 0 && imported.last().is_some_and(|of| is_std_type(of.key()));
        if is_type_of_std || std_namespace(imported) == Some(namespace) {
            return false;
        }
        // A module that the `use ..::*` is of may have a `use` of the type by its name.
        let Some(scopes) = self.scopes.filter(|_| behind > 0) else {
            return true;
        };
        let (of, _) = scopes.resolve(&names[..behind], Namespace::Type).parts();
        let mut of = of.iter().filter(|one| one.by_use());
        !of.any(|one| place.path.starts_with(&one.path))
    }

    /// Whether the path, which resolves to something outside of the program at `place`, is known
    /// not to start with a name that a `use ..::*` of another crate may import.
    fn is_sure(&self, names: &[Word], place: &Found) -> bool {
        let is_known = names.first().is_some_and(|name| {
            let here = (place.module.clone(), name.clone());
            name == "Self" || self.bounds.contains_key(name) || self.symbols.is_alias(&here)
        });
        let of = place.path.split_last().map_or(&[][..], |(_, of)| of);
        let is_of_std = || {
            let of = Ty::written(of.to_vec());
            self.symbols.resolve_type(of, &place.module).is_of_std()
        };
        is_known || place.is_in_crate() || (!of.is_empty() && is_of_std())
    }

    /// Whether the path is a variant that the prelude of the standard library has in scope, and no
    /// item or `use` of the program has the name.
    fn is_variant_of_prelude(&self, names: &[Word], found: &[Found]) -> bool {
        let [name] = names else {
            return false;
        };
        // No resolution at all: an item that a macro generates may have the name.
        let is_free = found.iter().any(|one| one.path == names && !one.by_use())
            && !self.symbols.is_constant(found)
            && self.symbols.variant_among(found, None).is_none();
        matches!(name.key(), "Some" | "None" | "Ok" | "Err") && is_free
    }

    fn local_item(&self, names: &[Word], item: LocalItem) -> Target {
        match item {
            LocalItem::Function(ret) => Target::OfBody {
                ret: ret.map(Box::new),
                foreign: None,
            },
            LocalItem::Foreign => {
                let name = Word::from_source(&joined(names));
                let sig = Symbols::foreign_sig(self.module, &name);
                Target::OfBody {
                    ret: None,
                    foreign: Some(Box::new(sig)),
                }
            }
            LocalItem::Static { is_state } => Target::Static { is_state },
            LocalItem::Type => self.through_body_type(names),
            LocalItem::Const | LocalItem::Module => Target::Unknown(Unsure::Path),
        }
    }

    /// `Type::name` where the type is one of the body.
    fn through_body_type(&self, names: &[Word]) -> Target {
        let [of @ .., name] = names else {
            return Target::Unknown(Unsure::Path);
        };
        let Some(scopes) = self.scopes else {
            return Target::Unknown(Unsure::Path);
        };
        if of.is_empty() {
            let made = scopes.constructed(names, Construction::Call, self.owner);
            return made.map_or(Target::Unknown(Unsure::Path), |made| {
                Target::Makes(Box::new(made), Construction::Call)
            });
        }
        let ty = match self.owner {
            Some(owner) if owner.is_local() && of.len() == 1 && of[0] == "Self" => owner.clone(),
            _ => scopes.resolve_type(written(of.to_vec()), None),
        };
        self.through_type_of_body(&ty, name)
    }

    /// The function `name` of this type of the body, in a path.
    fn through_type_of_body(&self, ty: &Ty, name: &Word) -> Target {
        let Some(members) = self.members else {
            return Target::Unknown(Unsure::Path);
        };
        let clone = || match name == "clone" && members.derives_clone(ty) {
            true => Target::DerivedClone(Box::new(ty.clone())),
            false => Target::Unknown(Unsure::NotFound),
        };
        let provided =
            |traits: &[Ty], is_trait| self.provided_to_body(ty, traits, is_trait, name, false);
        let found = if matches!(ty.home, Home::Body { .. }) {
            members.find(&ty.home, name, false, provided)
        } else if members.facts.names.contains(name) {
            Member::InBody
        } else {
            provided(&[], false).map_or(Member::Unknown, Member::Provided)
        };
        match found {
            Member::InBody => Target::OfBody {
                ret: None,
                foreign: None,
            },
            Member::Provided(all) => Self::given_to_body(all, ty),
            Member::Unknown => clone(),
        }
    }

    /// What a call on a type of the body leads to that the modules provide the functions for.
    fn given_to_body(all: Provided, on: &Ty) -> Target {
        let why = |count| why_of(Meant::Outside, count);
        all.target(on, why, true)
            .unwrap_or_else(|| may_have(on, Vec::new(), None))
    }

    /// `Effect::op`, if the path is one.
    fn operation(&self, names: &[Word], found: &[Found]) -> Option<Target> {
        if names.len() < 2 {
            return None;
        }
        let name = names.last()?;
        let effect = found.iter().find_map(|found| {
            let qualifier = found.path.iter().rev().nth(1)?;
            let mut open = self.open.keys();
            let param = open.find(|effect| Word::from_source(&effect.to_string()) == *qualifier);
            param.or_else(|| self.symbols.effect_at(&found.module, qualifier))
        })?;
        // Whether the function is of the type or the trait of this effect.
        let is_of = |sig: &FnSig, effect: &Effect| {
            let of = sig.owner_ty.as_ref().map(Ty::type_ref);
            of.and_then(|of| self.symbols.effect_of(&of)) == Some(effect)
        };
        let (op, default) = if self.symbols.is_port_struct(effect) {
            let of_struct = self.symbols.sigs().find(|(_, sig)| {
                sig.name == *name && sig.receiver != Receiver::None && is_of(sig, effect)
            });
            of_struct.map(|(id, _)| (id, Some(id)))
        } else {
            let bounds = self.open.get(effect).into_iter().flatten();
            let mut all = std::iter::once(effect).chain(bounds);
            all.find_map(|effect| {
                let op = self.symbols.op_id(effect, name)?;
                // The body that the declaration of this effect gives it: one of an `impl` is that
                // of a handler.
                let default = self.symbols.sigs().find(|(_, sig)| {
                    sig.source == Source::Code
                        && sig.trait_ref.is_none()
                        && sig.name == *name
                        && is_of(sig, effect)
                });
                Some((op, default.map(|(id, _)| id)))
            })
        }?;
        Some(Target::Operation {
            effect: effect.clone(),
            op,
            default,
        })
    }

    /// One resolution of a path.
    fn at(&self, path: &PathUse<'_>, place: &Found) -> Target {
        let Some((name, qualifiers)) = place.path.split_last() else {
            return Target::Unknown(Unsure::Path);
        };
        let Some(last) = qualifiers.last() else {
            let all = self.symbols.path_candidates(place, self.owner);
            if all.is_empty() {
                return Target::Unknown(Unsure::Path);
            }
            return Target::Functions {
                why: why_of(Meant::Outside, all.len()),
                before: all.clone(),
                all,
                on: None,
                is_behind: false,
            };
        };
        let bound = self.bounds.get(last).filter(|_| qualifiers.len() == 1);
        let of = match (self.owner, bound) {
            (Some(owner), _) if last == "Self" => owner.clone(),
            (_, Some(bound)) => self.symbols.resolve_type(bound.clone(), &place.module),
            _ => {
                let of = Ty::written(qualifiers.to_vec());
                self.symbols.resolve_type(of, &place.module)
            }
        };
        // A trait of the standard library that the program has no `impl` of is no item here.
        let of_std = !self.symbols.is_program_type(&of)
            && of
                .std_name()
                .and_then(|of| std_trait_self(of, name.key()))
                .is_some();
        if of_std || self.is_trait(&of) {
            match self.through_trait(path, place, &of, name) {
                // `Self` is the type parameter: each of them may be called.
                Target::Functions {
                    all,
                    why: Why::SelfUnknown,
                    on,
                    before,
                    is_behind,
                } if bound.is_some() => Target::Functions {
                    all,
                    why: Why::AnyOf,
                    on,
                    before,
                    is_behind,
                },
                other => other,
            }
        } else {
            self.through_type(path, place, &of, name)
        }
    }

    /// Whether the type of the standard library `of`, as a path names it, has the function `name` of
    /// its own (`None`: it has one for some type arguments only, and these are not known). A path
    /// does not show its type arguments, and the receiver among the arguments of the call may.
    fn has_own_function(path: &PathUse<'_>, of: &Ty, name: &Word) -> Option<bool> {
        if !is_own_function(of, name.key()) {
            return Some(false);
        }
        if !of.args.is_empty() || !is_for_some_args(of, name.key()) {
            return Some(true);
        }
        let receiver = path.args.first().copied().flatten();
        let receiver = receiver.filter(|on| on.std_key() == of.std_key());
        let arg = receiver.and_then(|on| on.args.first());
        arg.filter(|arg| arg.is_known())?;
        receiver.map(|on| is_own_function(on, name.key()))
    }

    /// `Type::name`.
    fn through_type(&self, path: &PathUse<'_>, place: &Found, of: &Ty, name: &Word) -> Target {
        if of.is_local() {
            return Target::Unknown(Unsure::Path);
        }
        let meant = self.symbols.declarations(of);
        // Through a type, an inherent function comes before one of a trait, whatever it takes.
        let has_own = match meant == Meant::Outside && of.of_std != Some(false) {
            true => Self::has_own_function(path, of, name),
            false => Some(false),
        };
        if has_own == Some(true) {
            return Self::outside_of(place, of, name);
        }
        let own = self.symbols.sigs().filter(|(_, sig)| {
            sig.name == *name && of.refs().any(|of| sig.may_be_of(&of)) && fits_args(sig, of)
        });
        let own: Vec<(FnId, &FnSig)> = own.collect();
        let has_inherent = own.iter().any(|(_, sig)| sig.trait_ref.is_none());
        let own = own.iter();
        let own = own.filter(|(_, sig)| !has_inherent || sig.trait_ref.is_none());
        let own: Vec<FnId> = own.map(|(id, _)| *id).collect();
        if !own.is_empty() {
            let is_alias = || {
                let is_foreign = meant == Meant::Outside && of.of_std == Some(false);
                is_foreign && is_own_function(of, name.key())
            };
            return Target::Functions {
                why: match has_own {
                    Some(_) if is_alias() => Why::OrAlias,
                    Some(_) => why_of(meant, own.len()),
                    None => Why::SameName { or_outside: true },
                },
                before: own.clone(),
                all: own,
                on: Some(Box::new(of.clone())),
                is_behind: false,
            };
        }
        if has_own.is_none() {
            return Self::outside_of(place, of, name);
        }
        if self.may_have_unseen(of, name) {
            return may_have(of, Vec::new(), None);
        }
        let provided = self.provided(of, name, false, None);
        if let Some(target) = provided.target(of, |count| why_of(meant, count), false) {
            return target;
        }
        if name == "clone" && self.derives_clone(of) {
            return Target::DerivedClone(Box::new(of.clone()));
        }
        if meant == Meant::Outside && !self.symbols.has_variant(&of.type_ref(), name) {
            return Self::outside_of(place, of, name);
        }
        if Self::is_only_of_std(meant, of, name) {
            return Self::outside_of(place, of, name);
        }
        Target::Unknown(Unsure::Path)
    }

    /// Whether the type may be one of the program or that of the standard library with its name, and
    /// only the latter can have the method `name`: none of the program was found.
    fn is_only_of_std(meant: Meant<'_>, of: &Ty, name: &Word) -> bool {
        meant.or_outside() && own_method(of, name.key()).is_some()
    }

    /// The function `name` of this type, or of this module, of another crate.
    fn outside_of(place: &Found, of: &Ty, name: &Word) -> Target {
        // The type may be written by an alias. A qualifier that names a module stays as it is, and
        // so does the path to a type that is not known to be of the standard library.
        let key = of.std_key();
        let is_type = key.starts_with(char::is_uppercase) || is_primitive(key) || key == "str";
        let path = match is_type && of.is_of_std() {
            true => vec![of.name.clone(), name.clone()],
            false => place.path.clone(),
        };
        Target::Outside {
            path,
            on: Some(Box::new(of.clone())),
        }
    }

    /// `Trait::name`, `<X as Trait>::name` and `T::name` of a bound.
    fn through_trait(&self, path: &PathUse<'_>, place: &Found, of: &Ty, name: &Word) -> Target {
        let mut on = self.self_of(path, of, name);
        let sigs = || self.symbols.sigs().filter(|(_, sig)| sig.name == *name);
        // A bound may have several traits (`T: A + B`).
        let is_of = |one: &TypeRef| of.refs().any(|of| of.may_be(&one.name, &one.home));
        let impls =
            sigs().filter(|(_, sig)| !sig.handles && sig.trait_ref.as_ref().is_some_and(is_of));
        let impls: Vec<(FnId, &FnSig)> = impls.collect();
        // The default methods and, for an effect, the operations, with those of its other bounds.
        let defaults = sigs()
            .filter(|(_, sig)| sig.trait_ref.is_none() && of.refs().any(|of| sig.may_be_of(&of)));
        let defaults: Vec<FnId> = defaults.map(|(id, _)| id).collect();
        let find = |on: &Ty| -> Option<Vec<FnId>> {
            if self.is_trait(on) || on.param_name().is_some() || on.is_local() || !on.is_known() {
                return None;
            }
            let own = impls
                .iter()
                .filter(|(id, sig)| !sig.is_provided && self.is_in_impl_for(*id, sig, on));
            let own: Vec<FnId> = own.map(|(id, _)| *id).collect();
            if !own.is_empty() {
                return Some(own);
            }
            if self.has_impl(on, of) && !defaults.is_empty() {
                return Some(defaults.clone());
            }
            // Of an `impl<T> Trait for T`, or by an `impl` in a body.
            let provided = self.provided(on, name, false, Some(of)).sure;
            (!provided.is_empty()).then_some(provided)
        };
        // It may have another function for this call than those that are found.
        let is_doubted = self.only_certain
            && on.as_ref().is_some_and(|on| {
                self.has_impls_by_args(on, of) || self.has_unexpanded_members(on)
            });
        let mut found = on.as_ref().filter(|_| !is_doubted).and_then(&find);
        // The standard library has an `impl` for the pointer that calls that of what it points to.
        let pointer = on.as_ref().filter(|on| {
            found.is_none()
                && !is_doubted
                && is_passed_on(on.std_key(), of.std_key(), name.key())
                && !self.symbols.is_program_type(on)
        });
        let inner = pointer.map(|on| on.pointee().clone());
        let is_through_pointer = inner.is_some();
        if let Some(inner) = inner {
            found = find(&inner);
            on = Some(inner);
        }
        // A trait of another crate may have the name of one of the standard library, or a `clone`.
        let may_be_std = !self.only_certain || of.of_std != Some(false);
        // The derived `clone` is the one of its type, whatever other types write.
        if name == "clone"
            && found.is_none()
            && may_be_std
            && let Some(on) = on.as_ref().filter(|on| self.derives_clone(on))
        {
            return Target::DerivedClone(Box::new(on.clone()));
        }
        // A trait of the standard library, and no `impl` of the program of it fits `Self`.
        if found.is_none()
            && !is_through_pointer
            && !is_doubted
            && may_be_std
            && of.std_name().is_some()
            && !self.symbols.is_program_type(of)
            && let Some(on) = on.as_ref()
            && !(self.only_certain && self.may_call_that_of_a_part(of, on, name))
            && let Some(target) = self.without_impl(place, on, name)
        {
            return target;
        }
        let (all, why, on) = match (found, on) {
            (Some(found), on) => {
                let meant = on.as_ref().map(|on| self.symbols.declarations(on));
                let why = match why_of(meant.unwrap_or(Meant::Outside), found.len()) {
                    // Whatever `Self` is, the function is the one of the trait.
                    Why::SameName { .. } => Why::SameName { or_outside: false },
                    why => why,
                };
                (found, why, on)
            }
            (None, on) => {
                let all = impls.iter().map(|(id, _)| *id);
                let all: Vec<FnId> = all.chain(defaults.iter().copied()).collect();
                let why = match &on {
                    // The `impl` of a type of the body is not in the list, and its return type is
                    // that of the trait.
                    Some(on) if self.is_trait(on) || on.param_name().is_some() || on.is_local() => {
                        Why::AnyOf
                    }
                    _ => Why::SelfUnknown,
                };
                (all, why, None)
            }
        };
        if all.is_empty() {
            return match on {
                on if !self.symbols.is_program_type(of) => Target::Outside {
                    path: place.path.clone(),
                    on: on.map(Box::new),
                },
                _ => Target::Unknown(Unsure::Path),
            };
        }
        Target::Functions {
            all,
            why,
            on: on.map(Box::new),
            before: self.symbols.path_candidates(place, self.owner),
            is_behind: false,
        }
    }

    /// What the path `Trait::name` of a trait of the standard library leads to where `Self` is `on`,
    /// for which no `impl` of the modules and no derived `clone` was found: not to what another type
    /// writes (`None`: it is not certain that there is none).
    fn without_impl(&self, place: &Found, on: &Ty, name: &Word) -> Option<Target> {
        if !on.is_known() || on.param_name().is_some() || self.is_trait(on) {
            return None;
        }
        // An `impl` in the body, also for a type of a module.
        let declared = self.members;
        let declared = declared.and_then(|members| members.facts.of.get(&on.home));
        if declared.is_some_and(|declared| declared.functions.contains_key(name)) {
            return Some(Target::OfBody {
                ret: None,
                foreign: None,
            });
        }
        let (is_certain, is_of_program) = match (&on.home, self.symbols.declarations(on)) {
            (Home::Body { .. }, _) => (true, true),
            // Whether a type of another crate has the trait, and what it does, is not known.
            (_, Meant::Outside) if self.only_certain && on.of_std == Some(false) => (false, false),
            (_, Meant::Outside) => (!on.is_local() && on.std_name().is_some(), false),
            (_, Meant::One(_)) => (!self.facts.has_unexpanded, true),
            (_, Meant::Any { .. }) => (false, true),
        };
        if !is_certain || self.is_written_in_a_body(on, name) {
            return None;
        }
        // `T` is not `Clone`, and `&T` is: `Self` is the reference, which is copied.
        let is_clone = match is_of_program && matches!(name.key(), "clone" | "to_owned") {
            true => self.is_clone(on),
            false => Holds::Yes,
        };
        let is_copy = match is_clone {
            Holds::Yes => false,
            Holds::No => true,
            Holds::Unknown => return None,
        };
        let on = match is_copy {
            true => on.clone().referenced(),
            false => on.clone(),
        };
        Some(Target::Outside {
            path: place.path.clone(),
            on: Some(Box::new(on)),
        })
    }

    /// Whether the function `name` of this trait of the standard library, which the program does not
    /// write for `on`, may call one that the program writes for a part of it: a derived one calls
    /// that of each field, and that of an `Option` calls that of its payload. What a `clone` calls is
    /// found by the type.
    fn may_call_that_of_a_part(&self, of: &Ty, on: &Ty, name: &Word) -> bool {
        if name == "clone" {
            return false;
        }
        if is_of_program(on) || self.symbols.is_program_type(on) {
            return derived_methods(of.std_key()).is_some();
        }
        on.args.iter().any(|arg| self.may_hold_own(arg))
    }

    /// Whether the type may be one of the program, or have one in its arguments.
    fn may_hold_own(&self, ty: &Ty) -> bool {
        let is_own = is_of_program(ty) || self.symbols.is_program_type(ty);
        is_own
            || !ty.is_known()
            || ty.param_name().is_some()
            || ty.args.iter().any(|arg| self.may_hold_own(arg))
    }

    /// What `Self` is in a call of `of::name` (`None`: not known).
    fn self_of(&self, path: &PathUse<'_>, of: &Ty, name: &Word) -> Option<Ty> {
        if let Some(qualified) = path.qualified {
            return Some(self.qualified(qualified)).filter(Ty::is_known);
        }
        let declared = of.refs().find_map(|of| {
            let signature = self.facts.of.get(&of.home)?.signatures.get(name)?;
            let SelfIn {
                params,
                returns,
                is_in_return,
            } = signature;
            Some((params.clone(), *returns, *is_in_return))
        });
        let of_std = || {
            of.refs().find_map(|of| {
                let signature = std_trait_self(Ty::from_ref(&of).std_name()?, name.key())?;
                let params: Vec<(usize, usize)> = signature.param.into_iter().collect();
                Some((params, signature.returns, signature.returns))
            })
        };
        let (params, returns, is_in_return) = declared.or_else(of_std)?;
        // A trait that a reference has as well: which of the two `Self` is, is not known where a
        // reference may be left out of the type of the argument. An `impl` of the program for a
        // reference is not told from one for the type, also where the argument is the reference.
        let may_be_reference = self.only_certain && {
            let by_program = self.is_implemented_for_reference(of);
            let is_of_reference = by_program || of.refs().any(|of| is_of_pointers(of.name.key()));
            params.iter().any(|(at, references)| {
                let arg = path.args.get(*at).copied().flatten();
                arg.is_some_and(|arg| {
                    (is_of_reference && arg.hides_reference)
                        || (by_program && *references == 0 && arg.by_ref)
                })
            })
        };
        if may_be_reference {
            return None;
        }
        let from_args = params.iter().find_map(|(at, references)| {
            let arg = path.args.get(*at).copied().flatten()?;
            match references {
                0 => Some(arg.clone()),
                _ => arg.by_ref.then(|| arg.clone().owned()),
            }
        });
        let expected = || {
            let expected = path.expected.filter(|_| returns)?;
            let is_named = expected.is_known() && !expected.by_ref && !self.is_trait(expected);
            is_named.then(|| expected.clone())
        };
        // `rustc` may dereference the argument of a call for what the call is to give.
        if self.only_certain
            && path.is_called
            && is_in_return
            && from_args
                .as_ref()
                .is_some_and(|ty| self.may_be_dereferenced(ty))
        {
            return expected();
        }
        from_args.or_else(expected).filter(Ty::is_known)
    }

    /// Whether the type dereferences to another one: a pointer of the standard library, or a type
    /// of the program with a `Deref`.
    fn may_be_dereferenced(&self, ty: &Ty) -> bool {
        is_method_of_pointer(ty.std_key(), "deref").is_some()
            || self.declared(ty).is_some_and(|of| !of.targets.is_empty())
    }

    /// Whether the type is a trait: that of a bound, of a `dyn` or an `impl`, or of a qualifier.
    fn is_trait(&self, ty: &Ty) -> bool {
        if ty.is_local() || ty.is_tuple() || self.symbols.is_program_type(ty) {
            return false;
        }
        let declared = self.facts.of.get(&ty.home);
        if declared.is_some_and(|declared| declared.is_trait) || !ty.also.is_empty() {
            return true;
        }
        let effect = self.symbols.effect_of(&ty.type_ref());
        if effect.is_some_and(|effect| !self.symbols.is_port_struct(effect)) {
            return true;
        }
        let of = ty.type_ref();
        let mut implemented = self
            .symbols
            .sigs()
            .filter_map(|(_, sig)| sig.trait_ref.as_ref());
        implemented.any(|one| of.may_be(&one.name, &one.home))
    }

    /// What the modules declare for a type of a module, or the body for one of its own.
    fn declared(&self, ty: &Ty) -> Option<&Declared> {
        match &ty.home {
            Home::Own { .. } => self.facts.of.get(&ty.home),
            Home::Body { .. } => self.members?.facts.of.get(&ty.home),
            _ => None,
        }
    }

    /// Whether the function is in an `impl` that may be for this type.
    fn is_in_impl_for(&self, id: FnId, sig: &FnSig, on: &Ty) -> bool {
        match self.symbols.built_in_owner(id) {
            Some(of) => of.name == on.name && fits(of, on),
            None => on.refs().any(|on| sig.may_be_of(&on)) && fits_args(sig, on),
        }
    }

    fn derives_clone(&self, ty: &Ty) -> bool {
        if ty.is_local() {
            return self
                .members
                .is_some_and(|members| members.derives_clone(ty));
        }
        self.declared(ty)
            .is_some_and(|declared| declared.derives_clone)
    }

    fn is_clone(&self, ty: &Ty) -> Holds {
        match self.derives_clone(ty) {
            true => Holds::Yes,
            false => self.implements(ty, &Ty::std("Clone", Vec::new())),
        }
    }

    /// What a method call leads to on a type of the program that does not declare the method, where
    /// a trait of the standard library gives it to the type, or to a reference to it: that comes
    /// before what the type dereferences to. The derived `clone` of the type is no such one.
    fn of_std_trait(&self, on: &Ty, name: &Word) -> Option<Target> {
        self.declared(on).filter(|declared| !declared.is_trait)?;
        let outside = |of_trait: &str, on: Ty| Target::Outside {
            path: vec![Word::from_source(of_trait), name.clone()],
            on: Some(Box::new(on)),
        };
        let owned = || on.clone().owned();
        // A field that is read through a reference is a value.
        let is_reference = on.by_ref && on.reference != Reference::Field;
        Some(match name.key() {
            "to_string" => match self.implements(on, &Ty::std("Display", Vec::new())) {
                Holds::Yes => outside("ToString", owned()),
                Holds::No => return None,
                Holds::Unknown => may_have(on, Vec::new(), None),
            },
            "to_owned" => match self.is_clone(on) {
                Holds::Yes => outside("ToOwned", owned()),
                // `T` is not `Clone`, and `&T` is: the reference is copied.
                Holds::No if is_reference => outside("ToOwned", on.clone()),
                Holds::No => return None,
                Holds::Unknown => may_have(on, Vec::new(), None),
            },
            "clone" if is_reference => match self.is_clone(on) {
                Holds::Yes => return None,
                Holds::No => outside("Clone", on.clone()),
                Holds::Unknown => may_have(on, Vec::new(), None),
            },
            _ => return None,
        })
    }

    /// [`of_clone`]: what the derived clone of a type that has a field of this type calls.
    fn clone_of(&self, ty: &Ty) -> Target {
        let name = Word::from_source("clone");
        let of_body = || Target::OfBody {
            ret: None,
            foreign: None,
        };
        let derived = || Target::DerivedClone(Box::new(ty.clone()));
        if ty.is_local() {
            // It is not known which type of the body it is.
            let members = self.members;
            let Some(members) = members.filter(|_| matches!(ty.home, Home::Body { .. })) else {
                return Target::Unknown(Unsure::InBody);
            };
            return match members.declares_method(&ty.home, &name) {
                true => of_body(),
                false if members.derives_clone(ty) => derived(),
                false => Target::Unknown(Unsure::NotFound),
            };
        }
        // A bound does not tell which type it stands for.
        if ty.param_name().is_some() || self.is_trait(ty) {
            return Target::Unknown(Unsure::NotFound);
        }
        if self.has_in_body(ty, &name) {
            return of_body();
        }
        // Those of an `impl` of the `Clone` of the standard library: a derived clone calls no
        // other function of the name. A `use` may give the trait another name, and under one it may
        // also be a trait of another crate: this counts only if there is no `impl Clone`.
        let all = self.symbols.sigs().filter(|(id, sig)| {
            let of = sig.trait_ref.as_ref();
            sig.name == name
                && !sig.handles
                && sig.receiver != Receiver::None
                && of.is_some_and(|of| !matches!(of.home, Home::Own { .. }))
                && self.is_in_impl_for(*id, sig, ty)
        });
        let (named, others): (Vec<_>, Vec<_>) =
            all.partition(|(_, sig)| sig.trait_ref.as_ref().is_some_and(|of| of.name == "Clone"));
        let all = match named.is_empty() {
            true => others,
            false => named,
        };
        let all: Vec<FnId> = all.into_iter().map(|(id, _)| id).collect();
        if all.is_empty() {
            return match self.derives_clone(ty) {
                true => derived(),
                false => Target::Unknown(Unsure::NotFound),
            };
        }
        Target::Functions {
            why: why_of(self.symbols.declarations(ty), all.len()),
            all,
            on: Some(Box::new(ty.clone())),
            before: Vec::new(),
            is_behind: false,
        }
    }

    /// The methods of this name that the `impl`s for a type of the standard library have.
    fn of_impls(&self, on: &Ty, name: &Word) -> Vec<FnId> {
        let all = self.symbols.sigs().filter(|(id, sig)| {
            sig.name == *name && sig.receiver != Receiver::None && self.is_in_impl_for(*id, sig, on)
        });
        all.map(|(id, _)| id).collect()
    }

    /// Whether the method that the type of the standard library has of its own comes before those
    /// that the `impl`s of the program give it (`None`: that depends on whether the receiver is a
    /// `&mut`, which is not known).
    fn is_own_first(&self, on: &Ty, name: &Word, own: OwnMethod) -> Option<bool> {
        let of_impls = self.of_impls(on, name);
        let is_first = |reference: Option<bool>| {
            let own = step(reference, own.takes, own.derefs);
            let others = of_impls.iter();
            let mut others = others.filter_map(|id| self.step_of(*id, reference));
            others.all(|other| own <= other)
        };
        match on.reference {
            _ if !on.by_ref => Some(is_first(None)),
            Reference::Shared => Some(is_first(Some(false))),
            Reference::Mut => Some(is_first(Some(true))),
            // Where the two agree, so does the value that a field may be.
            Reference::Unknown | Reference::Field => {
                let shared = is_first(Some(false));
                (shared == is_first(Some(true))).then_some(shared)
            }
        }
    }

    /// [`step`] of a method of an `impl` (`None`: the receiver does not get there).
    fn step_of(&self, id: FnId, reference: Option<bool>) -> Option<usize> {
        let sig = self.symbols.sig(id);
        let takes = match sig.receiver {
            Receiver::None => return None,
            Receiver::Value => Takes::Value,
            Receiver::Ref if self.symbols.takes_mut_self(id) => Takes::Mut,
            Receiver::Ref => Takes::Ref,
        };
        let of = self.symbols.built_in_owner(id).or(sig.owner_ty.as_ref());
        if !of.is_some_and(|of| of.by_ref) {
            return Some(step(reference, takes, 0));
        }
        // `Self` is the reference, which is the first type, or `&` of the value.
        match reference {
            Some(_) => Some(step(None, takes, 0)),
            None => (takes == Takes::Value).then(|| step(None, Takes::Ref, 0)),
        }
    }

    fn method(&self, on: Option<&Ty>, name: &Word, depth: usize) -> Target {
        let Some(on) = on.filter(|ty| ty.is_known()) else {
            return named(self.symbols, name, Unsure::Receiver);
        };
        let bound = on.param_name().and_then(|param| {
            let bound = self.bounds.get(&Word::from_source(param))?;
            Some(self.symbols.resolve_type(bound.clone(), self.module))
        });
        let on = bound.as_ref().unwrap_or(on);
        // An `impl` of the program for a pointer comes before the methods of the pointer, and
        // those before what it points to.
        let is_std =
            !self.symbols.is_implemented_for_pointer(on, name) && !self.symbols.is_program_type(on);
        if is_std && is_method_of_pointer(on.std_key(), name.key()) == Some(true) {
            return self
                .of_pointee(on, name, depth)
                .unwrap_or_else(|| Target::Outside {
                    path: vec![on.name.clone(), name.clone()],
                    on: Some(Box::new(on.clone())),
                });
        }
        let on = self.symbols.method_receiver(on, name);
        if !on.is_known() {
            // The pointer around it is known.
            return named(self.symbols, name, Unsure::NotFound);
        }
        if on.is_local() {
            return self.of_body_type(on, name, depth);
        }
        let own = match self.symbols.is_program_type(on) {
            true => None,
            false => own_method(on, name.key()),
        };
        let is_own_first = own.map(|own| self.is_own_first(on, name, own));
        if on.of_std == Some(false) {
            let target = self.of_module_type(on, name, depth);
            return match is_own_first {
                // An `impl` of the program comes first, whatever the type has.
                None | Some(Some(false)) => target,
                Some(_) => target.or_of_alias(),
            };
        }
        let of_own = || Target::Outside {
            path: vec![on.name.clone(), name.clone()],
            on: Some(Box::new(on.clone())),
        };
        match is_own_first {
            Some(Some(true)) => of_own(),
            None | Some(Some(false)) => self.of_module_type(on, name, depth),
            Some(None) => match self.of_module_type(on, name, depth) {
                Target::Functions {
                    all, on, is_behind, ..
                } => Target::Functions {
                    all,
                    why: Why::OrOwn,
                    on,
                    before: Vec::new(),
                    is_behind,
                },
                _ => of_own(),
            },
        }
    }

    /// What a method of a name that a `Box`, an `Rc` or an `Arc` may have of its own leads to on
    /// this one, if what it points to has a method of the name (`None`: it has none that is known).
    /// The pointer has the trait of the method only if what it points to has it, and its method
    /// then calls that one. Otherwise the method of what it points to is called.
    fn of_pointee(&self, pointer: &Ty, name: &Word, depth: usize) -> Option<Target> {
        let key = pointer.std_key();
        if !matches!(key, "Box" | "Rc" | "Arc") || is_always_of_pointer(key, name.key()) {
            return None;
        }
        let target = self.method(Some(pointer.args.first()?), name, depth);
        let is_known = match &target {
            Target::Functions { why, .. } => {
                matches!(
                    why,
                    Why::One | Why::AnyOf | Why::NotSure | Why::SameName { .. } | Why::OrAlias
                )
            }
            Target::OfBody { .. } => true,
            _ => false,
        };
        is_known.then_some(target)
    }

    fn of_body_type(&self, on: &Ty, name: &Word, depth: usize) -> Target {
        let Some(members) = self.members else {
            return may_have(on, Vec::new(), None);
        };
        let provided =
            |traits: &[Ty], is_trait| self.provided_to_body(on, traits, is_trait, name, true);
        let is_undeclared = matches!(on.home, Home::Body { .. })
            && matches!(
                members.find(&on.home, name, true, provided),
                Member::Unknown
            );
        // Each type that it dereferences to is looked at in turn.
        if is_undeclared {
            if name == "clone" && members.derives_clone(on) {
                return Target::DerivedClone(Box::new(on.clone()));
            }
            if self.may_have_unseen(on, name) {
                return may_have(on, Vec::new(), None);
            }
            if let Some(target) = self.of_std_trait(on, name) {
                return target;
            }
            let declared = self.declared(on);
            let is_derived = declared.is_some_and(|of| of.derived.contains(name.key()));
            if !is_derived && let Some(target) = self.before_deref(on, name) {
                return match target {
                    Target::Unknown(_) | Target::MayHave { .. } => {
                        self.unless_it_has(on, name, depth, Vec::new())
                    }
                    other => other,
                };
            }
            if !is_derived
                && depth < MAX_DEREFS
                && let Some(target) = members.target_of(on)
            {
                return self.method(Some(&target), name, depth + 1).behind_deref();
            }
        }
        match members.method(on, name, provided) {
            Method::OfBody => Target::OfBody {
                ret: None,
                foreign: None,
            },
            Method::NotFound => Target::Unknown(Unsure::NotFound),
            Method::Provided(all) => match Self::given_to_body(all, on) {
                Target::MayHave { has, .. } => self.unless_it_has(on, name, depth, has),
                given => given,
            },
            Method::Of(target) if depth < MAX_DEREFS && target.is_known() => {
                self.method(Some(&target), name, depth + 1).behind_deref()
            }
            Method::Of(target) => {
                // The receiver itself may have a type by a `type` of the body, which is known to be
                // no other one, and not what it stands for.
                let is_by_alias = depth == 0 && !matches!(on.home, Home::Body { .. });
                if is_by_alias {
                    return self.by_alias_of_body(name);
                }
                let why = match target.is_known() {
                    true => Unsure::NotFound,
                    false => Unsure::Receiver,
                };
                named(self.symbols, name, why)
            }
        }
    }

    /// What a method call leads to on a receiver that has a type by a `type` of the body: an
    /// `impl` of the body may have the method, or else one that the modules provide, which is not
    /// certain. Otherwise only the name tells it.
    fn by_alias_of_body(&self, name: &Word) -> Target {
        let declared = self.members.map(|members| &members.facts.names);
        if declared.is_some_and(|names| names.contains(name)) {
            return named(self.symbols, name, Unsure::InBody);
        }
        let provided = self.symbols.sigs().filter(|(_, sig)| {
            sig.name == *name && sig.is_provided && !sig.handles && sig.receiver != Receiver::None
        });
        let all: Vec<FnId> = provided.map(|(id, _)| id).collect();
        if all.is_empty() {
            return named(self.symbols, name, Unsure::NotFound);
        }
        Target::Functions {
            // As for [`named`].
            before: self.symbols.method_candidates(None, name),
            all,
            why: Why::ByName(Unsure::HasMethod),
            on: None,
            is_behind: false,
        }
    }

    /// What a method call leads to on a type of the body of which it is not certain that it has the
    /// method: [`Target::MayHave`], with what it leads to if it has not, where the declarations of
    /// the body tell what it dereferences to. `has`: the functions that it may have.
    fn unless_it_has(&self, on: &Ty, name: &Word, depth: usize, has: Vec<FnId>) -> Target {
        let members = self.members.filter(|_| depth < MAX_DEREFS);
        let behind = match members.map(|members| members.callee(self.symbols, on, name)) {
            Some(Method::Of(to)) if !matches!(to.home, Home::Own { .. }) => {
                Some(self.method(Some(&to), name, depth + 1))
            }
            _ => None,
        };
        may_have(on, has, behind)
    }

    /// A receiver of a type of a module, of another crate, or a trait.
    fn of_module_type(&self, on: &Ty, name: &Word, depth: usize) -> Target {
        let meant = self.symbols.declarations(on);
        let is_trait = self.is_trait(on);
        let today = self.symbols.method_candidates(Some(on), name);
        let mut all = today.clone();
        if is_trait {
            // Each `impl` of the traits may be the one that is called.
            let impls = self.symbols.sigs().filter(|(_, sig)| {
                let of = sig.trait_ref.as_ref();
                sig.name == *name
                    && sig.receiver != Receiver::None
                    && !sig.handles
                    && of.is_some_and(|of| on.refs().any(|on| on.may_be(&of.name, &of.home)))
            });
            let impls: Vec<FnId> = impls.map(|(id, _)| id).collect();
            all.extend(impls.into_iter().filter(|id| !today.contains(id)));
        }
        // The name of a slice or an array is not that of its `impl`.
        if matches!(on.name.key(), SLICE | ARRAY) {
            all.extend(self.of_impls(on, name));
        }
        let fitting: Vec<FnId> = all
            .iter()
            .copied()
            .filter(|id| fits_args(self.symbols.sig(*id), on))
            .collect();
        let found = |all: Vec<FnId>, before: Vec<FnId>| {
            // The `impl`s of a slice or an array are for the elements, which may not be known.
            let is_of_elements = matches!(on.name.key(), SLICE | ARRAY) && all.len() > 1;
            let why = match why_of(meant, all.len()) {
                _ if is_of_elements => Why::NotSure,
                Why::One if is_trait => Why::AnyOf,
                why => why,
            };
            Target::Functions {
                all,
                why,
                on: Some(Box::new(on.clone())),
                before,
                is_behind: false,
            }
        };
        if !fitting.is_empty() {
            let before = today.into_iter().filter(|id| fitting.contains(id));
            let before = before.collect();
            return found(fitting, before);
        }
        // Nothing of the type's own fits: its `Deref` target comes before an `impl` for other
        // type arguments.
        match self.behind(on, name, is_trait, depth) {
            Target::Unknown(_) | Target::MayHave { .. } | Target::Outside { .. }
                if !all.is_empty() =>
            {
                found(all, today)
            }
            behind => behind,
        }
    }

    /// What a method call leads to if the declarations of the type have no method of the name.
    fn behind(&self, on: &Ty, name: &Word, is_trait: bool, depth: usize) -> Target {
        if self.has_in_body(on, name) {
            return Target::OfBody {
                ret: None,
                foreign: None,
            };
        }
        if self.may_have_unseen(on, name) {
            return may_have(on, Vec::new(), None);
        }
        let why = |count| why_of(self.symbols.declarations(on), count);
        let provided = self.provided(on, name, true, None);
        if let Some(target) = provided.target(on, why, false) {
            return target;
        }
        if name == "clone" && self.derives_clone(on) {
            return Target::DerivedClone(Box::new(on.clone()));
        }
        if let Some(target) = self.of_std_trait(on, name) {
            return target;
        }
        let derived = self.declared(on);
        let is_derived = derived.is_some_and(|declared| declared.derived.contains(name.key()));
        let outside = || Target::Outside {
            path: vec![on.name.clone(), name.clone()],
            on: Some(Box::new(on.clone())),
        };
        if is_derived {
            return outside();
        }
        // Only where it is certain that the type has no method of the name is that of its target
        // called.
        if let Some(target) = self.before_deref(on, name) {
            return target;
        }
        let target = if self.symbols.is_program_type(on) {
            self.declared(on).and_then(|_| self.facts.target_of(on))
        } else if is_method_of_pointer(on.std_key(), name.key()) == Some(false) {
            on.args.last().cloned()
        } else {
            None
        };
        if let Some(target) = target.filter(Ty::is_known)
            && depth < MAX_DEREFS
        {
            // Which traits of the program a type outside of it has is not decided here.
            if self.only_certain
                && !self.symbols.is_program_type(on)
                && self.may_be_provided_to_outside(on, name)
            {
                return may_have(on, Vec::new(), None);
            }
            return match self.method(Some(&target), name, depth + 1) {
                // A way that is new gives no type to the walk over linear values.
                Target::Functions { all, why, on, .. } => Target::Functions {
                    all,
                    why,
                    on,
                    before: Vec::new(),
                    is_behind: true,
                },
                other => other,
            };
        }
        if Self::is_only_of_std(self.symbols.declarations(on), on, name) {
            return outside();
        }
        if self.symbols.is_program_type(on) || is_trait {
            return Target::Unknown(Unsure::NotFound);
        }
        outside()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::generated_items::CodeText;
    use crate::domain::macros::Configured;
    use crate::domain::parser::parse_program;
    use crate::domain::symbols::{Source, bounds_of};

    fn program(source: &str) -> (Symbols, Program) {
        let parsed = parse_program(source).expect("it parses");
        let configured = Configured::of(&parsed, None);
        let symbols = Symbols::of(&configured);
        (symbols, (*configured.expanded).clone())
    }

    /// What `of_method` and `of_path` find in a function of the root module.
    fn ask<T>(source: &str, ask: impl FnOnce(&Callees<'_>, &Site<'_, '_>) -> T) -> T {
        let (symbols, expanded) = program(source);
        let callees = Callees::new(&expanded, &symbols);
        let scopes = Scopes::new(&symbols, "", CodeText::Body(Default::default()));
        let (bounds, open) = (HashMap::new(), Open::new());
        let site = Site {
            module: "",
            scopes: Some(&scopes),
            members: None,
            owner: None,
            bounds: &bounds,
            open: &open,
            std_traits_by_path: false,
            only_certain: false,
        };
        ask(&callees, &site)
    }

    fn of_type(callees: &Callees<'_>, name: &str) -> Ty {
        let written = Ty::written(vec![Word::from_source(name)]);
        callees.symbols().resolve_type(written, "")
    }

    fn returns(callees: &Callees<'_>, target: &Target, known: Known) -> Option<String> {
        match return_type(callees.symbols(), target, known, &[]) {
            Returned::Type(ty) => Some(ty.name.written().to_string()),
            Returned::NotKnown | Returned::Standard => None,
        }
    }

    /// A type as it is written in the root module.
    fn typed(callees: &Callees<'_>, text: &str) -> Ty {
        let written: syn::Type = syn::parse_str(text).expect("a type");
        callees.symbols().resolve_type(Ty::full(&written), "")
    }

    /// What a call of this path with arguments of these types leads to.
    fn path_to(
        callees: &Callees<'_>,
        site: &Site<'_, '_>,
        path: &str,
        args: &[Option<&Ty>],
    ) -> Rc<Target> {
        let names: Vec<Word> = path.split("::").map(Word::from_source).collect();
        let used = PathUse {
            names: &names,
            qualified: None,
            args,
            expected: None,
            is_called: true,
            is_of_reference: false,
        };
        of_path(callees, site, &used)
    }

    /// The path of a function outside of the program.
    fn outside_path(target: &Target) -> String {
        match target {
            Target::Outside { path, .. } => joined(path),
            other => panic!("{other:?}"),
        }
    }

    const PROGRAM: &str = "
        #[effect]
        trait Store {
            fn get(&self) -> u32;
        }
        unsafe extern \"C\" {
            fn abs(x: i32) -> i32;
        }
        struct W;
        struct Own;
        impl Own {
            fn make(&self) -> u32 { 1 }
        }
        trait Tr {
            fn make(&self) -> u32 { 1 }
        }
        impl Tr for W {}
        fn main() {}
    ";

    #[test]
    fn the_list_has_the_code_then_the_operations_then_the_foreign_functions() {
        let (symbols, _) = program(PROGRAM);
        let sources: Vec<Source> = symbols.sigs().map(|(_, sig)| sig.source).collect();
        let rank = |source: &Source| match source {
            Source::Code => 0,
            Source::Operation => 1,
            Source::Foreign => 2,
        };
        assert!(sources.windows(2).all(|two| rank(&two[0]) <= rank(&two[1])));
        let count = |of| sources.iter().filter(|source| **source == of).count();
        assert_eq!((count(Source::Operation), count(Source::Foreign)), (1, 1));
    }

    #[test]
    fn an_answer_is_certain_only_where_the_call_leads_there() {
        ask(PROGRAM, |callees, _| {
            let own = of_type(callees, "Own");
            let vec = Ty::std("Vec", Vec::new());
            let of_other = typed(callees, "foreign::Vec<u8>");
            let trait_of_other = typed(callees, "foreign::Dup");
            let functions = |why, is_behind| Target::Functions {
                all: Vec::new(),
                why,
                on: None,
                before: Vec::new(),
                is_behind,
            };
            let outside = |path: &str, on: Option<&Ty>| Target::Outside {
                path: path.split("::").map(Word::from_source).collect(),
                on: on.cloned().map(Box::new),
            };
            let (op, _) = callees.symbols().sigs().next().expect("a function");
            let effect = callees.symbols().effects.values().next();
            let effect = effect.expect("an effect").clone();
            let ret = Box::new(own.clone());
            for (target, expected) in [
                (functions(Why::One, false), true),
                // The one function that a type has, also by what it dereferences to.
                (functions(Why::One, true), true),
                (functions(Why::AnyOf, false), true),
                // Behind a `Deref`, it may be a `dyn Trait`, of which any is called.
                (functions(Why::AnyOf, true), false),
                (functions(Why::NotSure, false), false),
                (functions(Why::ByName(Unsure::HasMethod), false), false),
                (functions(Why::SelfUnknown, false), false),
                (functions(Why::SameName { or_outside: false }, false), false),
                (functions(Why::OrOwn, false), false),
                (functions(Why::OrAlias, false), false),
                (
                    Target::Operation {
                        effect,
                        op,
                        default: None,
                    },
                    true,
                ),
                (
                    Target::OfBody {
                        ret: None,
                        foreign: None,
                    },
                    true,
                ),
                (Target::Makes(ret.clone(), Construction::Call), true),
                (Target::Static { is_state: false }, true),
                (Target::DerivedClone(ret), true),
                (outside("Box::clone", None), true),
                (outside("ToString::to_string", None), true),
                // A method of a derive macro of a type of the program.
                (outside("Own::cmp", Some(&own)), true),
                (outside("Vec::push", Some(&vec)), true),
                (outside("Vec::new", Some(&vec)), true),
                (outside("Vec::twin", Some(&vec)), false),
                (outside("Vec::clone", Some(&vec)), true),
                // A type of another crate is not the one of the standard library with its name, and
                // a trait of another crate may have a `clone` as well.
                (outside("Vec::push", Some(&of_other)), false),
                (outside("Clone::clone", Some(&of_other)), false),
                (outside("foreign::Dup::clone", Some(&trait_of_other)), false),
                (outside("dep::read", None), false),
                (may_have(&own, Vec::new(), None), false),
                (Target::Unknown(Unsure::NotFound), false),
            ] {
                assert_eq!(target.is_certain(), expected, "{target:?}");
            }
        });
    }

    #[test]
    fn a_default_method_of_a_type_gives_no_type_as_before() {
        ask(PROGRAM, |callees, site| {
            let name = Word::from_source("make");
            let own = of_method(callees, site, Some(&of_type(callees, "Own")), &name);
            let ty = returns(callees, &own, Known::AsBefore);
            assert_eq!(ty.as_deref(), Some("u32"));
            let default = of_method(callees, site, Some(&of_type(callees, "W")), &name);
            assert_eq!(returns(callees, &default, Known::AsBefore), None);
            let ty = returns(callees, &default, Known::All);
            assert_eq!(ty.as_deref(), Some("u32"));
        });
    }

    #[test]
    fn a_path_through_a_trait_with_an_unknown_self_gives_the_type_that_all_of_it_share() {
        let returned = |source: &str, path: &str| {
            ask(source, |callees, site| {
                let target = path_to(callees, site, path, &[]);
                assert!(
                    matches!(
                        &*target,
                        Target::Functions {
                            why: Why::SelfUnknown,
                            ..
                        }
                    ),
                    "{target:?}"
                );
                returns(callees, &target, Known::All)
            })
        };
        assert_eq!(returned(PROGRAM, "Tr::make").as_deref(), Some("u32"));
        let split = "
            struct A;
            struct B;
            trait Tr { fn make() -> Self; }
            impl Tr for A { fn make() -> Self { A } }
            impl Tr for B { fn make() -> Self { B } }
            fn main() {}
        ";
        assert_eq!(returned(split, "Tr::make"), None);
        let standard = "
            struct A;
            impl Default for A { fn default() -> Self { A } }
            impl Clone for A { fn clone(&self) -> Self { A } }
            fn main() {}
        ";
        assert_eq!(returned(standard, "Default::default").as_deref(), Some("A"));
        // That follows from the value.
        assert_eq!(returned(standard, "Clone::clone"), None);
    }

    #[test]
    fn an_impl_for_other_type_arguments_is_not_called() {
        let source = "
            struct Wide<T>(T);
            impl Wide<u8> {
                fn width(&self) -> u8 { 1 }
            }
            impl Wide<u16> {
                fn width(&self) -> u16 { 2 }
            }
            fn main() {}
        ";
        ask(source, |callees, site| {
            let mut wide = of_type(callees, "Wide");
            wide.args = vec![Ty::std("u16", Vec::new())];
            let target = of_method(callees, site, Some(&wide), &Word::from_source("width"));
            let ty = returns(callees, &target, Known::All);
            assert_eq!(ty.as_deref(), Some("u16"));
        });
    }

    #[test]
    fn an_impl_for_a_pointer_comes_before_what_it_points_to() {
        let source = "
            struct W;
            impl W {
                fn tick(&self) -> u8 { 1 }
            }
            trait Tick {
                fn tick(&self) -> u16;
            }
            impl Tick for Box<W> {
                fn tick(&self) -> u16 { 2 }
            }
            fn main() {}
        ";
        ask(source, |callees, site| {
            let name = Word::from_source("tick");
            let boxed = Ty::std("Box", vec![of_type(callees, "W")]);
            let target = of_method(callees, site, Some(&boxed), &name);
            let ty = returns(callees, &target, Known::All);
            assert_eq!(ty.as_deref(), Some("u16"));
            let counted = Ty::std("Rc", vec![of_type(callees, "W")]);
            let target = of_method(callees, site, Some(&counted), &name);
            let ty = returns(callees, &target, Known::All);
            assert_eq!(ty.as_deref(), Some("u8"));
        });
    }

    #[test]
    fn a_method_of_the_standard_library_on_a_pointer_is_not_that_of_the_program() {
        let source = "
            struct W;
            impl W {
                fn clone(&self) -> u32 { 1 }
                fn tick(&self) -> u32 { 1 }
            }
            fn main() {}
        ";
        ask(source, |callees, site| {
            let rc = Ty::std("Rc", vec![of_type(callees, "W")]);
            let clone = of_method(callees, site, Some(&rc), &Word::from_source("clone"));
            assert!(matches!(&*clone, Target::Outside { .. }));
            let tick = of_method(callees, site, Some(&rc), &Word::from_source("tick"));
            assert!(matches!(&*tick, Target::Functions { .. }));
        });
    }

    #[test]
    fn a_reference_of_an_unknown_kind_leads_to_the_trait_or_to_the_type() {
        let source = "
            struct Token;
            trait Shared {
                fn insert(&self) -> u32;
            }
            impl Shared for Option<Token> {
                fn insert(&self) -> u32 { 1 }
            }
            fn main() {}
        ";
        ask(source, |callees, site| {
            let insert = |on: &Ty| {
                let target = of_method(callees, site, Some(on), &Word::from_source("insert"));
                match &*target {
                    Target::Functions { why, .. } => Some(*why),
                    target => {
                        assert!(target.is_std("Option", "insert"), "{target:?}");
                        None
                    }
                }
            };
            let value = typed(callees, "Option<Token>");
            assert_eq!(insert(&value), Some(Why::One));
            assert_eq!(insert(&typed(callees, "&Option<Token>")), Some(Why::One));
            assert_eq!(insert(&typed(callees, "&mut Option<Token>")), None);
            let reference = value.referenced();
            assert_eq!(insert(&reference), Some(Why::OrOwn));
            let name = Word::from_source("insert");
            let target = of_method(callees, site, Some(&reference), &name);
            assert_eq!(returns(callees, &target, Known::All), None);
        });
    }

    #[test]
    fn a_type_of_another_crate_is_not_that_of_the_standard_library() {
        let source = "use other::Result; fn main() {}";
        ask(source, |callees, site| {
            for (path, of, name, expected) in [
                ("Result::ok", "Result", "ok", "other::Result::ok"),
                ("foreign::Result::ok", "Result", "ok", "foreign::Result::ok"),
                ("foreign::Mutex::new", "Mutex", "new", "foreign::Mutex::new"),
            ] {
                let target = path_to(callees, site, path, &[]);
                assert_eq!(outside_path(&target), expected);
                assert!(!target.is_std(of, name), "{path}");
            }
            for (path, of, name) in [
                ("std::result::Result::ok", "Result", "ok"),
                ("core::option::Option::take", "Option", "take"),
                ("std::sync::Mutex::new", "Mutex", "new"),
                ("Vec::new", "Vec", "new"),
            ] {
                let target = path_to(callees, site, path, &[]);
                assert_eq!(outside_path(&target), format!("{of}::{name}"));
                assert!(target.is_std(of, name), "{path}");
            }
            let on = typed(callees, "foreign::Result<u8, u8>");
            let ok = of_method(callees, site, Some(&on), &Word::from_source("ok"));
            assert!(!ok.is_std("Result", "ok"));
        });
    }

    #[test]
    fn a_type_of_another_crate_may_have_the_method_of_its_namesake() {
        let source = "
            use other::Result;
            trait Ext {
                fn ok(&self) -> u32;
                fn note(&self) -> u32;
            }
            impl<T> Ext for Result<T> {
                fn ok(&self) -> u32 { 1 }
                fn note(&self) -> u32 { 1 }
            }
            fn main() {}
        ";
        ask(source, |callees, site| {
            let why = |target: &Target| match target {
                Target::Functions { why, .. } => *why,
                other => panic!("{other:?}"),
            };
            for (on, name, expected) in [
                ("Result<u8>", "ok", Why::OrAlias),
                ("&mut Result<u8>", "ok", Why::OrAlias),
                ("&Result<u8>", "ok", Why::One),
                // The one of the standard library has no such method.
                ("Result<u8>", "note", Why::One),
            ] {
                let on = typed(callees, on);
                let target = of_method(callees, site, Some(&on), &Word::from_source(name));
                assert_eq!(why(&target), expected, "{on} {name}");
                let ty = returns(callees, &target, Known::All);
                assert_eq!(ty.as_deref(), Some("u32"));
            }
            assert_eq!(
                why(&path_to(callees, site, "Result::ok", &[])),
                Why::OrAlias
            );
            assert_eq!(why(&path_to(callees, site, "Result::note", &[])), Why::One);
        });
    }

    #[test]
    fn a_function_of_a_type_is_told_also_in_a_module_that_has_an_effect() {
        ask("fn main() {}", |callees, site| {
            let ok = path_to(callees, site, "std::thread::Result::ok", &[]);
            assert!(ok.is_std("Result", "ok"), "{ok:?}");
            let spawn = path_to(callees, site, "std::thread::spawn", &[]);
            assert!(
                matches!(&*spawn, Target::Outside { on: None, .. }),
                "{spawn:?}"
            );
            assert_eq!(outside_path(&spawn), "std::thread::spawn");
        });
    }

    #[test]
    fn a_name_that_a_glob_of_another_crate_may_import_is_not_known() {
        let source = "use dep::*; struct Id(u32); type Saved = Result<u8, u8>; fn main() {}";
        ask(source, |callees, site| {
            let to = |path: &str| path_to(callees, site, path, &[]);
            assert!(matches!(&*to("Id"), Target::Makes(..)));
            assert!(matches!(&*to("helper"), Target::Unknown(_)));
            assert!(matches!(&*to("HashMap::new"), Target::Unknown(_)));
            for name in ["Some", "Ok", "Err", "None"] {
                assert_eq!(outside_path(&to(name)), name);
            }
            // What names a crate, the prelude or an alias of the program is no such name.
            assert_eq!(outside_path(&to("json::to_string")), "json::to_string");
            assert!(to("Vec::new").is_std("Vec", "new"));
            assert!(to("Saved::ok").is_std("Result", "ok"));
        });
        let source = "use std::collections::*; fn main() {}";
        ask(source, |callees, site| {
            let to = |path: &str| path_to(callees, site, path, &[]);
            assert!(to("HashMap::new").is_std("HashMap", "new"));
            assert_eq!(outside_path(&to("Some")), "Some");
            assert!(matches!(&*to("helper"), Target::Unknown(_)));
        });
        let source = "enum Kind { Some(u8) } use Kind::*; fn main() {}";
        ask(source, |callees, site| {
            let some = path_to(callees, site, "Some", &[]);
            assert!(matches!(&*some, Target::Makes(..)));
        });
    }

    #[test]
    fn a_trait_of_the_standard_library_leads_to_no_impl_for_another_type() {
        let source = "
            struct Token;
            struct W;
            impl Clone for W {
                fn clone(&self) -> W { W }
            }
            fn main() {}
        ";
        ask(source, |callees, site| {
            let clone_of = |on: &str| {
                let on = typed(callees, on);
                let target = path_to(callees, site, "Clone::clone", &[Some(&on)]);
                let returned = return_type(callees.symbols(), &target, Known::All, &[]);
                (target, returned)
            };
            let (target, returned) = clone_of("&W");
            assert!(matches!(&*target, Target::Functions { why: Why::One, .. }));
            let Returned::Type(ty) = returned else {
                panic!("{returned:?}");
            };
            assert_eq!((ty.name.key(), ty.by_ref), ("W", false));
            // `T` is not `Clone`: the reference is copied.
            let (target, returned) = clone_of("&Token");
            assert_eq!(outside_path(&target), "Clone::clone");
            let Returned::Type(ty) = returned else {
                panic!("{returned:?}");
            };
            assert_eq!((ty.name.key(), ty.by_ref), ("Token", true));
        });
    }

    #[test]
    fn a_text_of_a_type_that_is_not_shown_is_that_of_what_it_dereferences_to() {
        let items = "
            use std::ops::Deref;
            struct Inner;
            impl Inner {
                fn to_string(&self) -> u8 { 1 }
            }
            struct Outer(Inner);
            impl Deref for Outer {
                type Target = Inner;
                fn deref(&self) -> &Inner { &self.0 }
            }
            fn main() {}
        ";
        let shown = "
            impl std::fmt::Display for Outer {
                fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { Ok(()) }
            }
        ";
        let to_string = |callees: &Callees<'_>, site: &Site<'_, '_>| {
            let on = typed(callees, "&Outer");
            of_method(callees, site, Some(&on), &Word::from_source("to_string"))
        };
        ask(items, |callees, site| {
            let target = to_string(callees, site);
            assert!(matches!(&*target, Target::Functions { .. }));
        });
        ask(&format!("{items}{shown}"), |callees, site| {
            let target = to_string(callees, site);
            assert_eq!(outside_path(&target), "ToString::to_string");
        });
    }

    #[test]
    fn a_bound_with_several_traits_has_the_functions_of_each() {
        let source = "
            struct X;
            trait A { fn a() -> u8; }
            trait B { fn b() -> u16; }
            impl A for X { fn a() -> u8 { 1 } }
            impl B for X { fn b() -> u16 { 2 } }
            fn main() {}
        ";
        ask(source, |callees, site| {
            let func: syn::ItemFn = syn::parse_str("fn f<T: A + B>() {}").expect("a function");
            let bounds = bounds_of(&func.sig.generics);
            let site = Site {
                bounds: &bounds,
                module: site.module,
                scopes: site.scopes,
                members: site.members,
                owner: site.owner,
                open: site.open,
                std_traits_by_path: site.std_traits_by_path,
                only_certain: site.only_certain,
            };
            for (path, expected) in [("T::a", "u8"), ("T::b", "u16")] {
                let target = path_to(callees, &site, path, &[]);
                let ty = returns(callees, &target, Known::All);
                assert_eq!(ty.as_deref(), Some(expected), "{path}");
            }
        });
    }
}
