//! `#[no_alloc]`: a function that allocates nothing on the heap, itself or through the functions
//! that it calls ([`E0404`](crate::domain::code::RsfxCode::E0404)). An allocating function need
//! not declare it: the bodies of the program are analyzed.
//!
//! All the code of a body is analyzed, with the arguments of its macro calls. Not followed: the
//! handler of an effect, a closure that is passed in, an operator, and code outside the program other
//! than the names in `allocates` and `method_allocates`.
//!
//! The code of the macro calls in a body, and in a `requires`, is read in the place of the call
//! ([`ExpandedBody`](crate::domain::expanded_body::ExpandedBody)), or as a text of its own
//! ([`call_code`](crate::domain::call_code)). In both, `Self` is the type of the `impl` with the
//! call. The message names the macro for code in its rules. If a call cannot be expanded, all the
//! rules of its macro are read, and all of its arguments.
//!
//! [`names`] finds the names in the code and what each refers to. Here, each one is classified:
//!
//! ```text
//! body --> names::read --> Allocations
//!   a path: Resolved      Local     --> nothing: the code of an item in the body is analyzed where
//!                                       it is written
//!                         Outside   --> a function of the program, or one of the standard library
//!                                       that allocates
//!   a method, or a path through a type, of a type of the body
//!           Members::find InBody    --> nothing, as for Local
//!                         Provided  --> a default method of a trait of a module, or a member of an
//!                                       `impl<T> Trait for T`
//!                         Unknown   --> as if the type were not known
//!   a clone, of a type of the body or of a module
//!           `clone` is written      --> that function, as above
//!                   is derived      --> the clone of each field
//!                   is neither      --> nothing: it copies a reference
//!   a macro that the program does not define
//!                                   --> `vec!` and `format!` allocate
//! ```

use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::rc::Rc;

use proc_macro2::{TokenStream, TokenTree};

use crate::domain::ast::{Attr, ContractKind, Diagnostic, Effect, Program};
use crate::domain::code::RsfxCode;
use crate::domain::expanded_body::{CodeOfFn, Location, SourcePlace, TextKind};
use crate::domain::members::{
    Environment, MAX_DEREFS, Member, Members, is_punct, is_same_type, written,
};
use crate::domain::names::{self, Context, Name};
use crate::domain::rule_scope::RuleScope;
use crate::domain::scopes::{LocalItem, Resolved};
use crate::domain::symbols::{
    ARRAY, FieldsOf, Found, Home, Imports, Placed, Receiver, SLICE, Symbols, Ty, TypeRef,
    contracts_with_args, params_of,
};
use crate::domain::types::{Around, ReturnTypes, infer_expanded};
use crate::domain::word::{Word, joined};

/// Checks an expanded program.
pub fn check_no_alloc(program: &Program, symbols: &Symbols, diagnostics: &mut Vec<Diagnostic>) {
    // A `mod` expanded from a macro inherits the `#[no_alloc]` of the enclosing module.
    let scope = RuleScope::of(program, |module| module.no_alloc, Attr::is_no_alloc);
    if scope.is_empty() {
        return;
    }
    let (code, _) = symbols.code_of(program);
    let returns = ProgramReturns::new(code, symbols);
    let marked: Vec<bool> = returns
        .iter_placed()
        .map(|placed| scope.covers(placed))
        .collect();
    let facts = (0..returns.len()).map(|_| OnceCell::new()).collect();
    let program = Bodies {
        returns,
        marked,
        facts,
        symbols,
    };
    for (at, is_marked) in program.marked.iter().enumerate() {
        if *is_marked {
            program.check(at, diagnostics);
        }
    }
}

/// Shared [`ReturnTypes`] implementation resolving function and method return types across a
/// program's collected [`Placed`] items.
pub struct ProgramReturns<'a> {
    entries: Vec<ReturnEntry<'a>>,
    symbols: &'a Symbols,
}

struct ReturnEntry<'a> {
    placed: Placed<'a>,
    is_method: bool,
}

impl<'a> ProgramReturns<'a> {
    pub fn new(code: Vec<Placed<'a>>, symbols: &'a Symbols) -> Self {
        let entries = code
            .into_iter()
            .filter(|placed| !placed.nameless)
            .map(|placed| ReturnEntry {
                is_method: params_of(&placed.func).receiver != Receiver::None,
                placed,
            })
            .collect();
        Self { entries, symbols }
    }

    pub(crate) fn placed(&self, index: usize) -> &Placed<'a> {
        &self.entries[index].placed
    }

    pub(crate) fn len(&self) -> usize {
        self.entries.len()
    }

    pub(crate) fn iter_placed(&self) -> impl Iterator<Item = &Placed<'a>> {
        self.entries.iter().map(|entry| &entry.placed)
    }

    /// The functions a path may name: those of the first resolution of the path that has any.
    pub(crate) fn functions(
        &self,
        found: &[Found],
        owner: Option<&Ty>,
        bounds: &HashMap<Word, Ty>,
    ) -> Vec<usize> {
        for place in found {
            let Some((name, qualifiers)) = place.path.split_last() else {
                continue;
            };
            let owners: Option<Vec<TypeRef>> = qualifiers.last().map(|qualifier| {
                let ty = match (qualifier.key(), owner) {
                    ("Self", Some(owner)) => owner.clone(),
                    _ => bounds
                        .get(qualifier)
                        .cloned()
                        .unwrap_or_else(|| Ty::written(qualifiers.to_vec())),
                };
                let ty = self.symbols.resolve_type(ty, &place.module);
                ty.refs().collect()
            });
            let all = self.named(name.key(), |entry| match &owners {
                None => entry.placed.owner.is_none() && entry.placed.module == place.module,
                Some(owners) => owners.iter().any(|owner| of_placed(&entry.placed, owner)),
            });
            if !all.is_empty() {
                return all;
            }
        }
        Vec::new()
    }

    /// The methods that a method call on a value may refer to.
    pub(crate) fn methods(&self, ty: Option<&Ty>, name: &str) -> Vec<usize> {
        self.named(name, |entry| {
            entry.is_method
                && match ty {
                    Some(ty) => ty.refs().any(|owner| of_placed(&entry.placed, &owner)),
                    None => entry.placed.handles.is_none(),
                }
        })
    }

    pub(crate) fn own_methods(&self, name: &str, owner: &TypeRef) -> Vec<usize> {
        self.named(name, |entry| {
            entry.is_method && is_of_type(&entry.placed, owner)
        })
    }

    /// The functions of this name that a type declared in a body may have from the modules
    /// ([`Placed::is_provided`]).
    fn provided(&self, name: &str) -> Vec<usize> {
        self.named(name, |entry| {
            entry.placed.is_provided && entry.placed.handles.is_none()
        })
    }

    /// Those of [`Self::provided`] that a type has which implements these traits of the modules: a
    /// default method of one of them, or a member of an `impl<T> Trait for T`.
    fn provided_by(&self, traits: &[Ty], name: &str) -> Vec<usize> {
        self.named(name, |entry| {
            let placed = &entry.placed;
            placed.is_provided
                && placed.handles.is_none()
                && (placed.of_trait || traits.iter().any(|of| is_in_trait(placed, of)))
        })
    }

    /// The functions of this name of these traits of the modules, in every `impl` of them.
    fn of_traits(&self, traits: &[Ty], name: &str) -> Vec<usize> {
        self.named(name, |entry| {
            let placed = &entry.placed;
            let implemented = placed.trait_name.as_ref();
            let implemented = implemented.filter(|_| placed.handles.is_none());
            traits.iter().any(|of| {
                is_in_trait(placed, of)
                    || implemented.is_some_and(|name| of.is_trait(name, &placed.trait_home))
            })
        })
    }

    fn named(&self, name: &str, fits: impl Fn(&ReturnEntry<'_>) -> bool) -> Vec<usize> {
        self.entries
            .iter()
            .enumerate()
            .filter(|(_, entry)| entry.placed.func.name == name && fits(entry))
            .map(|(at, _)| at)
            .collect()
    }

    /// The return type of these functions, if they all have the same one.
    fn common_return_type(&self, all: &[usize], on: Option<&Ty>) -> Option<Ty> {
        let mut each = all
            .iter()
            .map(|at| self.symbols.full_return(&self.entries[*at].placed, on));
        let first = each.next()??;
        each.try_fold(first, |all, other| {
            let other = other.filter(|other| all.same_shape(other))?;
            Some(all.common(&other))
        })
    }
}

impl ReturnTypes for ProgramReturns<'_> {
    fn of_path(
        &self,
        found: &[Found],
        owner: Option<&Ty>,
        bounds: &HashMap<Word, Ty>,
    ) -> Option<Ty> {
        self.common_return_type(&self.functions(found, owner, bounds), None)
    }

    fn of_method(&self, on: &Ty, name: &Word) -> Option<Ty> {
        self.common_return_type(&self.methods(Some(on), name.key()), Some(on))
    }
}

struct Bodies<'a> {
    returns: ProgramReturns<'a>,
    /// The functions marked `#[no_alloc]`: each is checked itself, so a caller need not analyze it.
    marked: Vec<bool>,
    facts: Vec<OnceCell<Facts>>,
    symbols: &'a Symbols,
}

/// The allocations and the calls in a body.
#[derive(Default)]
struct Facts {
    allocates: Vec<(String, Location)>,
    calls: Vec<Call>,
}

struct Call {
    shown: String,
    site: Location,
    /// The functions that may be called, by their index in [`ProgramReturns`].
    candidates: Vec<usize>,
    /// Whether the type of the receiver is known: if not, the call may refer to any method of that
    /// name.
    is_receiver_known: bool,
}

impl Bodies<'_> {
    fn name(&self, at: usize) -> String {
        let placed = self.returns.placed(at);
        match &placed.owner {
            Some(owner) => format!("{}::{}", owner.written(), placed.func.name.written()),
            None => placed.func.name.written().to_string(),
        }
    }

    fn check(&self, at: usize, diagnostics: &mut Vec<Diagnostic>) {
        let placed = self.returns.placed(at);
        let func = &*placed.func;
        let file = self.symbols.file_of(&placed.module);
        let mut report = |problem: String, line: usize, macro_name: Option<&str>| {
            let message = format!(
                "function `{}` is marked `#[no_alloc]` {problem}",
                func.name.written()
            );
            let mut diagnostic = Diagnostic::new(RsfxCode::E0404, message, line).in_file(file);
            diagnostic.name_macro(macro_name);
            diagnostics.push(diagnostic);
        };
        if let Some(alloc) = self.declared_alloc(placed) {
            let expanded_from = placed.expanded_from.as_ref().map(Word::written);
            let problem = format!("but declares `{alloc}` effect");
            report(problem, func.span.line, expanded_from);
        }
        let facts = self.facts(at);
        for (alloc, site) in &facts.allocates {
            let problem = format!("and cannot perform heap allocation `{alloc}`");
            report(problem, site.line, site.macro_name.as_deref());
        }
        for call in &facts.calls {
            if let Some(chain) = self.allocation_path(&call.candidates) {
                let note = if call.is_receiver_known {
                    ""
                } else {
                    " (the type of the receiver is unknown here, and one of the methods of that name allocates)"
                };
                let problem = format!(
                    "and cannot call `{}`, which allocates: {chain}{note}",
                    call.shown
                );
                report(problem, call.site.line, call.site.macro_name.as_deref());
            }
        }
    }

    /// The `Alloc` in the `with` of a function, the built-in one or one of the program, as written
    /// there.
    fn declared_alloc(&self, placed: &Placed<'_>) -> Option<String> {
        let func = &*placed.func;
        let mut effects = func.effects.iter();
        let alloc = effects.find(|effect| effect.has_name_of(&Effect::Alloc))?;
        let open = self.symbols.open_effects(func, &placed.module);
        Some(self.symbols.shown(alloc, &open))
    }

    /// The shortest call chain from one of these functions to an allocation, as text.
    fn allocation_path(&self, from: &[usize]) -> Option<String> {
        let mut before: BTreeMap<usize, Option<usize>> =
            from.iter().map(|at| (*at, None)).collect();
        let mut next: VecDeque<usize> = from.iter().copied().collect();
        while let Some(at) = next.pop_front() {
            if self.marked[at] {
                continue;
            }
            let placed = self.returns.placed(at);
            let file = self.symbols.file_of(&placed.module);
            let place = |line: usize| match file {
                Some(file) => format!("{file}:{line}"),
                None => format!("line {line}"),
            };
            let facts = self.facts(at);
            let end = if let Some(alloc) = self.declared_alloc(placed) {
                Some(format!(
                    "declares `{alloc}` ({})",
                    place(placed.func.span.line)
                ))
            } else {
                facts
                    .allocates
                    .first()
                    .map(|(alloc, site)| format!("`{alloc}` ({})", place(site.line)))
            };
            if let Some(end) = end {
                let mut chain = vec![end];
                let mut step = Some(at);
                while let Some(at) = step {
                    chain.push(format!("`{}`", self.name(at)));
                    step = before[&at];
                }
                chain.reverse();
                return Some(chain.join(" -> "));
            }
            for to in facts.calls.iter().flat_map(|call| &call.candidates) {
                before.entry(*to).or_insert_with(|| {
                    next.push_back(*to);
                    Some(at)
                });
            }
        }
        None
    }

    fn facts(&self, at: usize) -> &Facts {
        self.facts[at].get_or_init(|| self.read(at))
    }

    fn read(&self, at: usize) -> Facts {
        let placed = self.returns.placed(at);
        let func = &*placed.func;
        let mut bounds = placed.bounds.clone();
        bounds.extend(params_of(func).bounds);
        let mut allocations = Allocations {
            bodies: self,
            recorded: BTreeSet::new(),
            facts: Facts::default(),
        };
        // A body and a contract are each read as a whole.
        let around = Around {
            owner: placed.owner_type(),
            bounds,
            ..Around::default()
        };
        let none = Members::default();
        let open = self.symbols.open_effects(func, &placed.module);
        let environment = Environment {
            symbols: self.symbols,
            module: &placed.module,
            returns: (&self.returns).into(),
            members: &none,
            open: &open,
        };
        let mut read = |placed: &Placed<'_>, kind: TextKind| {
            // A text that cannot be parsed is reported elsewhere.
            if let Some(code) = self.symbols.expanded_body(placed) {
                let types = infer_expanded(&code, placed, self.symbols, &self.returns);
                let code = Rc::new(CodeOfFn::new(placed, code, kind));
                names::read(
                    &code,
                    Rc::new(types),
                    &around,
                    environment,
                    &mut |name, context, location| allocations.add(name, context, location),
                );
            }
        };
        read(placed, TextKind::Body);
        // The `requires` are checked on each call, so they count too.
        let contracts = func.contracts.iter().zip(contracts_with_args(placed));
        for (number, (contract, code)) in contracts.enumerate() {
            if contract.kind == ContractKind::Requires {
                read(&code, TextKind::Contract(number));
            }
        }
        allocations.facts
    }

    /// Calls [`ProgramReturns::functions`].
    fn functions(
        &self,
        found: &[Found],
        owner: Option<&Ty>,
        bounds: &HashMap<Word, Ty>,
    ) -> Vec<usize> {
        self.returns.functions(found, owner, bounds)
    }

    /// Calls [`ProgramReturns::methods`].
    fn methods(&self, ty: Option<&Ty>, name: &str) -> Vec<usize> {
        self.returns.methods(ty, name)
    }

    /// Returns the allocation that a clone of a value of this type performs: the type itself, or a
    /// field that contains an allocating type. The `clone` methods of the modules that the clone
    /// calls are added to `calls`. `seen` has the types of the program whose fields were read.
    fn clone_allocation(
        &self,
        ty: &Ty,
        members: &Members,
        seen: &mut Vec<Ty>,
        calls: &mut Vec<usize>,
    ) -> Option<String> {
        // Cloning a reference copies the reference only.
        if ty.by_ref {
            return None;
        }
        let name = ty.std_key();
        if !ty.is_local() && !self.symbols.is_program_type(ty) {
            return if ty.is_wrapper() || ty.is_tuple() || name == ARRAY {
                ty.args
                    .iter()
                    .find_map(|ty| self.clone_allocation(ty, members, seen, calls))
            } else {
                owns_heap(name).then(|| ty.to_string())
            };
        }
        match self.written_clone(ty, members) {
            Member::InBody => return None,
            Member::Provided(clones) => {
                calls.extend(clones);
                return None;
            }
            Member::Unknown => {}
        }
        if !is_to_read(seen, ty) {
            return None;
        }
        seen.push(ty.clone());
        let fields = match ty.is_local() {
            true => members.cloned_fields(ty),
            false => self.fields_of_module_type(ty),
        };
        fields.into_iter().find_map(|(shown, ty)| {
            let found = self.clone_allocation(&ty, members, seen, calls)?;
            Some(format!("{shown}: {found}"))
        })
    }

    /// The `clone` that the program writes for this type of it (`Unknown`: none, so the type
    /// derives it, or has none).
    fn written_clone(&self, ty: &Ty, members: &Members) -> Member<Vec<usize>> {
        // Its code is analyzed where it is written.
        if members.declares_method(&ty.home, &Word::from_source("clone")) {
            return Member::InBody;
        }
        if !ty.is_local() {
            let own = self.returns.own_methods("clone", &ty.type_ref());
            return match own.is_empty() {
                true => Member::Unknown,
                false => Member::Provided(own),
            };
        }
        match ty.home {
            Home::Body { .. } => {
                let clone = Word::from_source("clone");
                self.returns.member(members, ty, &clone, true)
            }
            // It is not known which type of the body it is.
            _ => Member::Unknown,
        }
    }

    /// The fields of a type of a module, of all variants for an `enum`: each as shown in a message,
    /// with its type in a value of the type `ty`.
    fn fields_of_module_type(&self, ty: &Ty) -> Vec<(String, Ty)> {
        let name = &ty.type_ref();
        let variants = self.symbols.variants_with_linearity(ty);
        let variants = variants.into_iter().flatten();
        let variants = variants.map(|(variant, _)| FieldsOf::of_variant(name, &variant));
        let mut all = Vec::new();
        for owner in std::iter::once(FieldsOf::of_struct(name)).chain(variants) {
            for field in self.symbols.fields_of(&owner) {
                let ty = self.symbols.full_field(&owner, field, Some(ty));
                let shown = || {
                    let variant = owner
                        .variant
                        .iter()
                        .map(|one| format!("::{}", one.written()));
                    let variant: String = variant.collect();
                    format!("{}{variant}.{}", owner.of.name.written(), field.written())
                };
                all.extend(ty.map(|ty| (shown(), ty)));
            }
        }
        all
    }

    /// The type whose `clone` `.clone()` calls on a value of this type: that of the `Deref` target
    /// for an owned value of a type of the body that has none.
    fn cloned_by_method(&self, ty: &Ty, members: &Members) -> Ty {
        let mut ty = ty.clone();
        for _ in 0..MAX_DEREFS {
            let has_clone = || {
                members.derives_clone(&ty)
                    || !matches!(self.written_clone(&ty, members), Member::Unknown)
            };
            if ty.by_ref || !matches!(ty.home, Home::Body { .. }) || has_clone() {
                break;
            }
            let Some(target) = members.target_of(&ty) else {
                break;
            };
            ty = target;
        }
        ty
    }

    /// Whether `.clone()` on a value of this type copies a reference, because it is one to a type
    /// of a module that has no `clone`. On an owned value of such a type, the method is that of its
    /// `Deref` target.
    fn copies_reference(&self, ty: &Ty) -> bool {
        ty.by_ref
            && self.symbols.is_program_type(ty)
            && !self.symbols.may_be_clone(ty)
            && self.returns.own_methods("clone", &ty.type_ref()).is_empty()
            && self.returns.provided("clone").is_empty()
    }
}

/// The maximum number of parts, of all types together, for which one declaration is read with
/// further type arguments: in a type such as `struct W<T>(Option<W<(T, T)>>)`, which rustc rejects,
/// they grow without an end.
const MAX_PARTS: usize = 256;

/// Whether the fields of a type are still to be read: once for each list of type arguments, since
/// these decide what the fields are.
fn is_to_read(seen: &[Ty], ty: &Ty) -> bool {
    let of_declaration = seen
        .iter()
        .filter(|one| one.name == ty.name && one.home == ty.home);
    let held: Vec<&Ty> = of_declaration.collect();
    let parts = held.iter().map(|one| one.parts()).sum::<usize>() + ty.parts();
    held.is_empty() || (parts <= MAX_PARTS && !held.iter().any(|one| is_same_type(one, ty)))
}

/// Whether it is a function of this type, or of an `impl` of this trait. The handlers of an effect
/// are not included: which handler an effect uses is determined elsewhere.
fn of_placed(placed: &Placed<'_>, of: &TypeRef) -> bool {
    is_of_type(placed, of)
        || (placed.handles.is_none()
            && placed
                .trait_name
                .as_ref()
                .is_some_and(|name| of.may_be(name, &placed.trait_home)))
}

/// Whether it is in an `impl` or a trait of this name.
fn is_of_type(placed: &Placed<'_>, of: &TypeRef) -> bool {
    let owner = placed.owner_type();
    owner.is_some_and(|owner| of.may_be(&owner.name, &owner.home))
}

/// Whether it is in the declaration of this trait, which a body names.
fn is_in_trait(placed: &Placed<'_>, of: &Ty) -> bool {
    let owner = placed.owner.as_ref().filter(|_| !placed.of_trait);
    owner.is_some_and(|owner| of.is_trait(owner, &placed.owner_home))
}

impl ProgramReturns<'_> {
    /// What a type or a trait of the body has by a name: the functions that the modules provide are
    /// those of `self`. If `takes_self`, only methods count.
    fn member(
        &self,
        members: &Members,
        ty: &Ty,
        name: &Word,
        takes_self: bool,
    ) -> Member<Vec<usize>> {
        let any = |all: Vec<usize>| (!all.is_empty()).then_some(all);
        if !matches!(ty.home, Home::Body { .. }) {
            if members.facts.names.contains(name) {
                return Member::InBody;
            }
            return any(self.provided(name.key())).map_or(Member::Unknown, Member::Provided);
        }
        members.find(&ty.home, name, takes_self, |traits, is_trait| {
            // `Self` in a trait is any type that implements it, and so its supertraits.
            let of_supertraits = is_trait.then(|| self.of_traits(traits, name.key()));
            let of_supertraits = of_supertraits.and_then(any);
            of_supertraits.or_else(|| any(self.provided_by(traits, name.key())))
        })
    }
}

/// Gathers the allocations and the calls of a body from the names in it.
struct Allocations<'a> {
    bodies: &'a Bodies<'a>,
    /// The facts so far, each by its place and the functions that it calls: the code of a macro may
    /// be read more than once.
    recorded: BTreeSet<(Place, Vec<usize>)>,
    facts: Facts,
}

/// [`Location::place`]
type Place = (TextKind, SourcePlace);

impl Allocations<'_> {
    fn add(&mut self, name: Name<'_>, context: &Context<'_, '_>, site: Location) {
        match name {
            Name::Path {
                may_call: false, ..
            } => {}
            Name::Path { path, resolved, .. } => self.path(path, resolved, context, site),
            Name::Method { name, ty } => self.method(name, ty, context.members, site),
            Name::Macro { path } => self.unknown_macro(path, site),
        }
    }

    /// Adds a path that may be called.
    fn path(
        &mut self,
        path: &[Word],
        resolved: Resolved,
        context: &Context<'_, '_>,
        site: Location,
    ) {
        let Some(last) = path.last() else {
            return;
        };
        let shown = joined(path);
        let (found, local) = resolved.parts();
        let owner = context.owner;
        let is_of_self = matches!(path, [first, _, ..] if first == "Self");
        let is_local_self = is_of_self && context.owner.is_some_and(Ty::is_local);
        if local.is_some() || is_local_self {
            // The code of a function in the body is analyzed where it is written.
            let [of @ .., _] = path else { return };
            let is_of_type = is_local_self || matches!(local, Some(LocalItem::Type));
            if of.is_empty() || !is_of_type {
                return;
            }
            let ty = match context.owner {
                Some(owner) if is_local_self && of.len() == 1 => owner.clone(),
                _ => context.scopes.resolve_type(written(of.to_vec()), None),
            };
            let returns = &self.bodies.returns;
            match returns.member(context.members, &ty, last, false) {
                Member::InBody => {}
                Member::Provided(candidates) => self.record_call(Call {
                    shown,
                    site,
                    candidates,
                    is_receiver_known: true,
                }),
                Member::Unknown if last == "clone" => {
                    self.clone_of(&ty, context.members, shown, site);
                }
                Member::Unknown if method_allocates(last.key()) => {
                    self.record_allocation(shown, site);
                }
                Member::Unknown => {}
            }
            return;
        }
        let candidates = self.bodies.functions(&found, owner, context.bounds);
        let of_type = match path {
            [of @ .., name] if name == "clone" => of.last().map(|ty| (ty, of)),
            _ => None,
        };
        if !candidates.is_empty() {
            self.record_call(Call {
                shown,
                site,
                candidates,
                is_receiver_known: true,
            });
        } else if let Some((ty, of)) = of_type {
            let ty = Ty::placed(ty.written(), Vec::new(), Home::Written(of.to_vec()));
            let ty = context.scopes.resolve_type(ty, context.owner);
            self.clone_of(&ty, context.members, shown, site);
        } else if found.iter().any(|found| self.allocates(found)) {
            self.record_allocation(shown, site);
        }
    }

    fn method(&mut self, name: &Word, ty: Option<Ty>, members: &Members, site: Location) {
        let mut ty = ty.filter(Ty::is_known);
        let shown = format!(".{}()", name.written());
        if let Some(known) = &ty {
            // `Option::cloned` clones the referent of its payload.
            let inside = known.payload().filter(|_| name == "cloned");
            if name == "clone" {
                let cloned = self.bodies.cloned_by_method(known, members);
                if !self.bodies.copies_reference(&cloned) {
                    self.clone_of(&cloned, members, shown, site);
                }
                return;
            }
            if let Some(inside) = inside {
                self.clone_of(&inside, members, shown, site);
                return;
            }
        }
        let mut provided = Vec::new();
        if let Some(local) = ty.as_ref().map(Ty::pointee).filter(|ty| ty.is_local()) {
            match self.bodies.returns.member(members, local, name, true) {
                Member::InBody => return,
                Member::Provided(candidates) => provided = candidates,
                Member::Unknown => ty = None,
            }
        }
        let ty = ty.as_ref();
        let ty = ty.map(|ty| self.bodies.symbols.method_receiver(ty, name));
        let candidates = if provided.is_empty() {
            self.bodies.methods(ty, name.key())
        } else {
            provided
        };
        let is_receiver_known = ty.is_some();
        let call = Call {
            shown,
            site,
            candidates,
            is_receiver_known,
        };
        if is_receiver_known && !call.candidates.is_empty() {
            self.record_call(call);
        } else if method_allocates(name.key())
            || ty.is_some_and(|ty| method_of_std_allocates(ty.std_key(), name.key()))
        {
            self.record_allocation(call.shown, call.site);
        } else if !call.candidates.is_empty() && !is_std_method_name(name.key()) {
            self.record_call(call);
        }
    }

    fn unknown_macro(&mut self, path: &[Word], site: Location) {
        if let Some(name @ ("vec" | "format")) = path.last().map(Word::key) {
            self.record_allocation(format!("{name}!"), site);
        }
    }

    /// Whether a fact at this place is new, and records that it is there.
    fn is_new(&mut self, place: Place, candidates: &[usize]) -> bool {
        self.recorded.insert((place, candidates.to_vec()))
    }

    fn record_allocation(&mut self, shown: String, site: Location) {
        if self.is_new(site.place, &[]) {
            self.facts.allocates.push((shown, site));
        }
    }

    fn record_call(&mut self, call: Call) {
        if self.is_new(call.site.place, &call.candidates) {
            self.facts.calls.push(call);
        }
    }

    /// Records the allocation or the calls of a clone, which depend only on the type.
    fn clone_of(&mut self, ty: &Ty, members: &Members, shown: String, site: Location) {
        let mut clones = Vec::new();
        let ty = ty.clone().owned();
        let allocation = self
            .bodies
            .clone_allocation(&ty, members, &mut Vec::new(), &mut clones);
        if let Some(allocation) = allocation {
            self.record_allocation(format!("{shown}` of `{allocation}"), site);
        } else if !clones.is_empty() {
            self.record_call(Call {
                shown,
                site,
                candidates: clones,
                is_receiver_known: true,
            });
        }
    }

    fn allocates(&self, found: &Found) -> bool {
        let [.., ty, name] = found.path.as_slice() else {
            return false;
        };
        // `type Buffer = Vec<u8>;`
        let ty = self
            .bodies
            .symbols
            .resolve_type(Ty::unplaced(ty.written(), Vec::new()), &found.module)
            .name;
        matches!(
            (ty.key(), name.key()),
            ("Box", "new" | "pin")
                | ("Vec" | "String", "new" | "with_capacity" | "from")
                | (
                    "HashMap" | "BTreeMap" | "HashSet" | "BTreeSet",
                    "new" | "with_capacity"
                )
                | ("Rc" | "Arc", "new")
        ) || method_allocates(name.key())
            || method_of_std_allocates(ty.key(), name.key())
    }
}

/// The types of the standard library whose clone allocates (`Rc` and `Arc` only increment a
/// reference count).
fn owns_heap(ty: &str) -> bool {
    ty == "Box" || is_text(ty) || is_collection(ty)
}

fn is_text(ty: &str) -> bool {
    matches!(ty, "String" | "PathBuf" | "OsString" | "CString")
}

fn is_collection(ty: &str) -> bool {
    matches!(
        ty,
        "Vec"
            | "VecDeque"
            | "HashMap"
            | "BTreeMap"
            | "HashSet"
            | "BTreeSet"
            | "BinaryHeap"
            | "LinkedList"
    )
}

/// Methods whose names are too common to tell: they count as allocating on these types only.
fn method_of_std_allocates(ty: &str, name: &str) -> bool {
    let grows = matches!(
        name,
        "insert"
            | "append"
            | "entry"
            | "reserve"
            | "reserve_exact"
            | "resize"
            | "resize_with"
            | "extend_from_slice"
            | "extend_from_within"
            | "push_back"
            | "push_front"
            | "split_off"
            | "insert_str"
            | "repeat"
            | "concat"
            | "join"
    );
    let makes_text = matches!(
        name,
        "repeat"
            | "replace"
            | "replacen"
            | "to_uppercase"
            | "to_lowercase"
            | "to_ascii_uppercase"
            | "to_ascii_lowercase"
    );
    let joins = matches!(name, "repeat" | "concat" | "join") && (ty == SLICE || ty == ARRAY);
    (grows && (is_collection(ty) || is_text(ty)))
        || joins
        || (makes_text && matches!(ty, "str" | "String"))
}

fn method_allocates(name: &str) -> bool {
    matches!(
        name,
        "to_string" | "to_owned" | "to_vec" | "into_boxed_slice" | "push" | "push_str" | "extend" | "collect"
            // The stable sorts allocate: `sort_unstable` does not.
            | "sort" | "sort_by" | "sort_by_key" | "sort_by_cached_key"
    )
}

/// Methods of slices, strings, numbers, options and iterators. On a receiver of unknown type, a
/// call to one of them is assumed to be the standard library's: any program has a `get` of its own
/// somewhere.
fn is_std_method_name(name: &str) -> bool {
    matches!(
        name,
        "abs"
            | "all"
            | "and_then"
            | "any"
            | "as_bytes"
            | "as_mut"
            | "as_ref"
            | "as_str"
            | "bytes"
            | "chars"
            | "chunks"
            | "clamp"
            | "contains"
            | "copied"
            | "count"
            | "enumerate"
            | "ends_with"
            | "filter"
            | "filter_map"
            | "find"
            | "first"
            | "flat_map"
            | "fold"
            | "get"
            | "get_mut"
            | "is_empty"
            | "iter"
            | "iter_mut"
            | "last"
            | "len"
            | "lines"
            | "map"
            | "max"
            | "min"
            | "next"
            | "ok"
            | "parse"
            | "position"
            | "rev"
            | "skip"
            | "split"
            | "starts_with"
            | "sum"
            | "swap"
            | "take"
            | "then"
            | "trim"
            | "unwrap_or"
            | "windows"
            | "zip"
    )
}

/// Collects the `use`s of a body, and the names that its `let`s, loops and closures bind.
pub fn uses_and_names(tokens: TokenStream, uses: &mut Imports, names: &mut BTreeSet<Word>) {
    let tokens: Vec<TokenTree> = tokens.into_iter().collect();
    let mut at = 0;
    while at < tokens.len() {
        let until = |end: &dyn Fn(&TokenTree) -> bool| {
            let rest = tokens[at + 1..].iter();
            rest.take_while(|token| !end(token))
                .cloned()
                .collect::<TokenStream>()
        };
        match &tokens[at] {
            TokenTree::Group(group) => uses_and_names(group.stream(), uses, names),
            TokenTree::Ident(ident) if ident == "use" => {
                let tree = until(&|token| is_punct(Some(token), ';'));
                if let Ok(tree) = syn::parse2::<syn::UseTree>(tree) {
                    uses.add(&tree, &mut Vec::new());
                }
            }
            TokenTree::Ident(ident) if ident == "let" => {
                pattern_names(
                    until(&|token| is_punct(Some(token), '=') || is_punct(Some(token), ';')),
                    names,
                );
            }
            TokenTree::Ident(ident) if ident == "for" => {
                pattern_names(
                    until(&|token| matches!(token, TokenTree::Ident(word) if word == "in")),
                    names,
                );
            }
            TokenTree::Punct(p) if p.as_char() == '|' => {
                pattern_names(until(&|token| is_punct(Some(token), '|')), names);
            }
            _ => {}
        }
        at += 1;
    }
}

/// Collects every identifier in the tokens of a pattern, including those of types and constants.
fn pattern_names(tokens: TokenStream, names: &mut BTreeSet<Word>) {
    for token in tokens {
        match token {
            TokenTree::Group(group) => pattern_names(group.stream(), names),
            TokenTree::Ident(ident) => {
                names.insert(Word::of(&ident));
            }
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::domain::code::RsfxCode;
    use crate::domain::effect_check::check_effects;
    use crate::domain::parser::parse_program;

    #[test]
    fn enforces_no_alloc_on_hot_path_module_and_function() {
        let src = r#"
fn make_buf() -> Vec<u64> with { Alloc } {
    Vec::new()
}

#[no_alloc]
mod hot_path {
    pub fn ok_step(xs: &[f64]) -> f64 with {} {
        let mut sum = 0.0;
        let mut i = 0;
        while i < xs.len() {
            sum += xs[i];
            i += 1;
        }
        sum
    }

    pub fn bad_vec() -> Vec<u64> with {} {
        vec![1, 2, 3]
    }
}

#[no_alloc]
fn bad_calls_alloc() -> Vec<u64> with { Alloc } {
    make_buf()
}
"#;
        let program = parse_program(src).unwrap();
        let diags = check_effects(&program);
        assert!(
            diags.iter().all(|d| d.code == RsfxCode::E0404),
            "unexpected diagnostics: {diags:?}"
        );
        assert!(
            diags.len() >= 2,
            "expected E0404 for vec! and Alloc effect/call, got {diags:?}"
        );
    }

    /// The diagnostics about `hot`, which is `#[no_alloc]` and has this body.
    fn diagnostics_of_hot(body: &str) -> Vec<String> {
        let src = format!(
            r#"
use std::collections::BTreeMap;
use std::fmt::Debug as Shown; use std::sync::Arc;
type Buffer = Vec<u64>;
static NAME: &str = "";
mod far {{
    pub fn made(n: u64) -> Vec<u64> {{ vec![n] }}
    pub fn plain(n: u64) -> u64 {{ n }}
}}
use far::made as brought;
macro_rules! row {{ ($n:expr) => {{ far::made($n) }}; }}
macro_rules! twice {{ ($n:expr) => {{ $n * 2 }}; }}
fn deep(n: u64) -> usize {{ deeper(n) }}
fn deeper(n: u64) -> usize {{ if n > 9 {{ deep(n - 1) }} else {{ n.to_string().len() }} }}
fn round(n: u64) -> u64 {{ if n == 0 {{ 0 }} else {{ round(n - 1) }} }}
fn needs(n: u64) -> u64 requires n.to_string().len() > 0 {{ n }}
#[no_alloc]
fn checked(n: u64) -> usize {{ vec![n].len() }}
struct Ring {{ at: usize, all: [u64; 4] }}
impl Ring {{
    fn push(&mut self, n: u64) {{ self.all[self.at] = n; }}
    fn read(&self) -> u64 {{ self.all[self.at] }}
    fn copy(&self) -> Vec<u64> {{ self.all.to_vec() }}
    fn own() -> Self {{ Ring {{ at: 0, all: [0; 4] }} }}
}}
struct Log {{ lines: Vec<u64> }}
impl Log {{
    fn read(&self) -> u64 {{ self.lines.to_vec()[0] }}
    fn get(&self) -> u64 {{ self.read() }}
}}
trait Shape {{ fn area(&self) -> u64; fn twice(&self) -> u64 {{ 2 }} }}
impl Shape for Ring {{ fn area(&self) -> u64 {{ 1 }} }}
impl Shape for Log {{ fn area(&self) -> u64 {{ self.lines.to_vec()[0] }} }}
#[effect]
trait Store {{ fn put(&mut self, n: u64); }}
struct Kept(Vec<u64>);
impl Store for Kept {{ fn put(&mut self, n: u64) {{ self.0.push(n); }} }}
#[derive(Clone)]
struct Point {{ x: u64, name: &'static str, last: Option<u64> }}
#[derive(Clone)]
struct Trail {{ at: Point, all: Vec<Point> }}
impl Trail {{
    fn points(&self) -> impl Iterator<Item = (u64, &Vec<Point>)> {{ std::iter::once((1, &self.all)) }}
    fn made(_: u64) -> Option<Self> {{ None }}
}}
#[derive(Clone)]
enum Step {{ Stay, Go(Trail), Back {{ to: Point }} }}
#[derive(Clone)]
struct Of<A> {{ it: A }}
struct Hand(u64);
impl Clone for Hand {{ fn clone(&self) -> Self {{ let _ = vec![1]; Hand(self.0) }} }}
struct Cheap(u64);
impl Clone for Cheap {{ fn clone(&self) -> Self {{ Cheap(self.0) }} }}
#[derive(Clone)]
struct Holds {{ hand: Hand }}
#[derive(Clone)]
struct Seen<'a> {{ all: &'a Vec<u64>, shared: Arc<Vec<u64>> }}
#[no_alloc]
fn hot<T: Shape + Clone>(n: u64, ring: &mut Ring, log: &Log, shape: &dyn Shape, any: T, f: fn(u64) -> u64,
    v: &mut Vec<u64>, text: &str, map: &mut BTreeMap<u64, u64>, maybe: Option<&String>, name: &Option<String>,
    point: &Point, trail: &Trail, step: Step, hand: &Hand, holds: &Holds, cheap: &Cheap, seen: Seen,
    shared: Arc<Vec<u64>>, boxed: Box<u64>, of: Of<String>, of_n: Of<u64>,
    names: &[String], pairs: &[(u64, String)], all: &[Trail])
    with {{ mut Store }}
{{ {body} }}
"#
        );
        let diags = check_effects(&parse_program(&src).unwrap());
        let of_hot = diags
            .into_iter()
            .filter(|diag| !diag.message.contains("`checked`"));
        of_hot
            .map(|diag| format!("{} {}", diag.code, diag.message))
            .collect()
    }

    #[test]
    fn an_allocation_is_found_in_every_form() {
        for (body, expected) in [
            ("if let Some(v) = Some(vec![n]) { }", "`vec!`"),
            ("for _ in 0..vec![n].len() { }", "`vec!`"),
            ("assert!(vec![n].len() == 1);", "`vec!`"),
            (
                "debug_assert!(n > 0, \"{}\", n.to_string());",
                "`.to_string()`",
            ),
            ("let _ = loop { break Box::new(n) };", "`Box::new`"),
            ("let _ = unsafe { String::from(NAME) };", "`String::from`"),
            (
                "let _ = Vec::<u64>::with_capacity(9);",
                "`Vec::with_capacity`",
            ),
            ("let _ = <Vec<u64>>::new();", "`Vec::new`"),
            ("let _ = <[u64]>::to_vec(&[n]);", "`_::to_vec`"),
            ("let _ = Buffer::new();", "`Buffer::new`"),
            ("let _ = (0..n).collect::<Vec<_>>();", "`.collect()`"),
            ("let _ = Some(NAME).map(String::from);", "`String::from`"),
            (
                "use std::vec::Vec as V; let _: V<u64> = V::new();",
                "`V::new`",
            ),
            ("let _ = BTreeMap::<u64, u64>::new();", "`BTreeMap::new`"),
            // Through the functions that it calls.
            (
                "deep(n);",
                "`deep`, which allocates: `deep` -> `deeper` -> `.to_string()` (line 14)",
            ),
            (
                "needs(n);",
                "`needs`, which allocates: `needs` -> `.to_string()`",
            ),
            (
                "far::made(n);",
                "`far::made`, which allocates: `made` -> `vec!`",
            ),
            ("brought(n);", "`brought`, which allocates"),
            ("use crate::far::made; made(n);", "`made`, which allocates"),
            ("use crate::far::*; made(n);", "`made`, which allocates"),
            ("let _ = Some(n).map(deep);", "`deep`, which allocates"),
            ("let go = deep; go(n);", "`deep`, which allocates"),
            ("row!(n);", "`far::made`, which allocates"),
            (
                "ring.copy();",
                "`.copy()`, which allocates: `Ring::copy` -> `.to_vec()`",
            ),
            ("Ring::copy(ring);", "`Ring::copy`, which allocates"),
            ("log.read();", "`.read()`, which allocates: `Log::read`"),
            (
                "log.get();",
                "`.get()`, which allocates: `Log::get` -> `Log::read` -> `.to_vec()`",
            ),
            ("shape.area();", "`.area()`, which allocates: `Log::area`"),
            ("any.area();", "`.area()`, which allocates: `Log::area`"),
            (
                "Shape::area(shape);",
                "`Shape::area`, which allocates: `Log::area`",
            ),
            // By the type of the value.
            ("v.clone();", "`.clone()` of `Vec<u64>`"),
            (
                "let w: String = text.into(); w.clone();",
                "`.clone()` of `String`",
            ),
            ("name.clone();", "`.clone()` of `String`"),
            ("maybe.cloned();", "`.cloned()` of `String`"),
            ("boxed.clone();", "`.clone()` of `Box<u64>`"),
            ("trail.clone();", "`.clone()` of `Trail.all: Vec<Point>`"),
            ("trail.all.clone();", "`.clone()` of `Vec<Point>`"),
            (
                "step.clone();",
                "`.clone()` of `Step::Go.0: Trail.all: Vec<Point>`",
            ),
            ("of.clone();", "`.clone()` of `Of.it: String`"),
            (
                "hand.clone();",
                "`.clone()`, which allocates: `Hand::clone` -> `vec!`",
            ),
            (
                "holds.clone();",
                "`.clone()`, which allocates: `Hand::clone` -> `vec!`",
            ),
            (
                "Trail::clone(trail);",
                "`Trail::clone` of `Trail.all: Vec<Point>`",
            ),
            ("Vec::clone(v);", "`Vec::clone` of `Vec`"),
            // Through closures, patterns and elements of a container.
            (
                "trail.all.iter().map(|p| p.name).for_each(drop); all.iter().for_each(|t| drop(t.clone()));",
                "of `Trail.all",
            ),
            (
                "let _ = all.iter().filter(|t| t.all.len() > 1).map(|t| t.clone()).count();",
                "of `Trail.all",
            ),
            (
                "let _ = names.iter().enumerate().any(|(_, name)| name.clone() == text);",
                "of `String`",
            ),
            ("let _ = maybe.map(|name| name.clone());", "of `String`"),
            (
                "let _ = maybe.is_some_and(|name| name.clone() == text);",
                "of `String`",
            ),
            (
                "if let Some((_, name)) = pairs.first() { name.clone(); }",
                "of `String`",
            ),
            (
                "let Some((_, name)) = pairs.last() else { return; }; name.clone();",
                "of `String`",
            ),
            (
                "match &step { Step::Go(to) => { to.clone(); } _ => {} }",
                "of `Trail.all",
            ),
            (
                "match all { [first, ..] => { first.clone(); } [] => {} }",
                "of `Trail.all",
            ),
            (
                "let Trail { all, .. } = trail; all.clone();",
                "of `Vec<Point>`",
            ),
            ("names[0].clone();", "of `String`"),
            (
                "let _ = &all[1..]; all[1..][0].all.clone();",
                "of `Vec<Point>`",
            ),
            ("for name in names { name.clone(); }", "of `String`"),
            (
                "for (_, name) in pairs.iter() { name.clone(); }",
                "of `String`",
            ),
            (
                "let row = [[n; 2]; 2]; let w = [trail]; w[0].all.clone(); row.clone();",
                "of `Vec<Point>`",
            ),
            (
                "trail.points().next().map(|(_, all)| all.clone());",
                "of `Vec<Point>`",
            ),
            (
                "Trail::made(n).map(|made| made.all.clone());",
                "of `Vec<Point>`",
            ),
            (
                "map.get(&n).map(|n| n.clone()); names.first().cloned();",
                "`.cloned()` of `String`",
            ),
            (
                "let f = |name: &String| name.clone(); let _ = f;",
                "of `String`",
            ),
            ("names.join(text);", "`.join()`"),
            ("v.insert(0, n);", "`.insert()`"),
            ("map.entry(n);", "`.entry()`"),
            ("v.sort();", "`.sort()`"),
            ("text.to_uppercase();", "`.to_uppercase()`"),
            (
                "n.elsewhere().copy();",
                "the type of the receiver is unknown here",
            ),
        ] {
            let found = diagnostics_of_hot(body);
            assert!(
                found.len() == 1 && found[0].starts_with("E0404") && found[0].contains(expected),
                "{body}: {found:?}"
            );
        }
    }

    #[test]
    fn code_that_allocates_nothing_is_accepted() {
        for body in [
            "far::plain(n); round(n);",
            // Its own `push`, on its own type.
            "ring.push(n); ring.read(); Ring::own();",
            "let _ = NAME.as_bytes().get(1);",
            "ring.area(); shape.twice(); any.twice();",
            "twice!(n);",
            "n.clone(); text.clone(); point.clone(); cheap.clone(); of_n.clone(); any.clone();",
            // Only a reference count, or only the reference.
            "shared.clone(); Arc::clone(&shared); seen.clone(); maybe.clone();",
            "v.iter().map(|n| n.clone()).max(); for n in v.iter() { n.clone(); } v[0].clone();",
            "if let Some((n, _)) = pairs.first() { n.clone(); } map.iter().for_each(|(k, _)| drop(k.clone()));",
            "names.iter().map(|name| name.as_str()).map(|name| name.clone()).max();",
            // The outer name is shadowed by another binding inside.
            "let name = n; names.iter().for_each(|_| drop(name.clone()));",
            "v.sort_unstable(); v.len(); map.get(&n); v.swap(0, 1); v.pop();",
            // It is reported at that function.
            "checked(n);",
            // A name is not a call.
            "let deep = n; f(deep); let _ = deep < n && n > 1;",
            "let push = n; let _ = push + 1;",
            // What a handler or a passed-in closure does is charged to the caller that provides it.
            "Store::put(n); f(n);",
            "assert!(n != 1, \"vec![1]\"); let _ = |vec: u64| vec != 1;",
        ] {
            assert_eq!(diagnostics_of_hot(body), Vec::<String>::new(), "{body}");
        }
    }

    #[test]
    fn a_type_expanded_from_a_macro_is_known() {
        let src = r#"
macro_rules! id {
    ($(#[$doc:meta])* $n:ident) => {
        $(#[$doc])*
        #[derive(Clone)]
        pub struct $n(String);
        impl $n {
            pub fn text(&self) -> &str { &self.0 }
            pub fn long(&self) -> String { format!("<{}>", self.0) }
        }
    };
}
macro_rules! both { ($a:ident $b:ident) => { id!($a); count!($b); }; }
macro_rules! count { ($n:ident) => { #[derive(Clone, Copy)] pub struct $n(u64); }; }
id!(
    /// A key.
    Key
);
both!(Name At);
struct Row { key: Key, at: At }
#[no_alloc]
fn hot(key: &Key, row: &Row, names: &[Name], at: At) {
    key.clone();
    row.key.clone();
    names.iter().map(|name| name.clone()).count();
    key.long();
    key.text().clone();
    at.clone();
    row.at.clone();
}
"#;
        let diags = check_effects(&parse_program(src).unwrap());
        let found: Vec<(usize, bool)> = diags
            .iter()
            .map(|d| {
                (
                    d.line,
                    d.message.contains("String`") || d.message.contains("format!"),
                )
            })
            .collect();
        assert_eq!(
            found,
            [(23, true), (24, true), (25, true), (26, true)],
            "{diags:?}"
        );
        assert!(
            diags[3]
                .message
                .contains("`Key::long` -> `format!` (line 15)"),
            "{diags:?}"
        );
    }

    /// Each macro calls the next one twice, so the number of calls doubles with each of them: this
    /// test ends only if not all of them are analyzed. (rustc would expand them all.)
    #[test]
    fn the_rules_of_macros_that_call_one_another_are_analyzed_a_limited_number_of_times() {
        for scope in ["", "fn f() {} f();"] {
            let one = |at: usize| {
                let call = format!("{{ {scope} m{}!() }}", at + 1);
                format!("macro_rules! m{at} {{ () => {{ {call} + {call} }}; }}\n")
            };
            let last = "macro_rules! m40 { () => { vec![1].len() }; }\n";
            let macros: String = (0..40).map(one).chain([last.to_string()]).collect();
            for src in [
                format!("#[no_alloc]\nfn t() -> usize {{\n{macros} m0!() }}"),
                format!("{macros}\n#[no_alloc]\nfn t() -> usize {{ m0!() }}"),
            ] {
                let diags = check_effects(&parse_program(&src).unwrap());
                let codes: Vec<String> = diags.iter().map(|d| d.code.to_string()).collect();
                assert_eq!(codes, ["E0404"], "{diags:?}");
            }
        }
    }

    /// The code of a macro that does not fit in the body is a chain of texts, each as deep as a text
    /// may be. They are not read inside one another.
    #[test]
    fn a_chain_of_macros_does_not_overflow_the_stack() {
        let chain = format!("deep!($($t)*){}", ".max(1)".repeat(10));
        for (step, levels) in [("Some(deep!($($t)*)).unwrap_or(0)", 60), (&chain, 35)] {
            let src = format!(
                "macro_rules! deep {{\n\
                     () => {{ vec![1].len() }};\n\
                     (a $($t:tt)*) => {{ {step} }};\n\
                 }}\n\
                 #[no_alloc]\n\
                 fn f() -> usize {{ deep!({}) }}\n",
                "a ".repeat(levels)
            );
            let check = move || {
                let diags = check_effects(&parse_program(&src).unwrap());
                diags.iter().map(|d| d.code.clone()).collect::<Vec<_>>()
            };
            let thread = std::thread::Builder::new().stack_size(2 << 20);
            let codes = thread.spawn(check).unwrap().join().unwrap();
            assert_eq!(codes, [RsfxCode::E0404], "{levels} levels of {step}");
        }
    }

    /// Checked without rustc, which rejects each of these programs: the types never end, or the
    /// crate of the attribute is missing.
    #[test]
    fn the_clone_of_a_type_that_rustc_rejects_here_is_analyzed_too() {
        let grows = "#[derive(Clone)] struct W<T> { v: T, next: Option<W<(T, T)>> }";
        let in_turn = "#[derive(Clone)] struct W<T>(T, Option<B<(T, u8)>>, Option<B<(u8, T)>>); #[derive(Clone)] struct B<T>(Option<W<(T, T, T)>>);";
        let by_another = "#[derive(Derivative)] #[derivative(Clone)] struct W<T> { v: T }";
        for (items, arg, expected) in [
            (grows, "u8", &[][..]),
            (grows, "String", &["E0404"]),
            (in_turn, "u8", &[]),
            (in_turn, "String", &["E0404"]),
            (by_another, "u8", &[]),
            (by_another, "String", &["E0404"]),
        ] {
            let code = format!("fn f(w: &W<{arg}>) {{ let _o = w.clone(); }}");
            for src in [
                format!("{items}\n#[no_alloc]\nfn t() {{ {code} }}"),
                format!("#[no_alloc]\nfn t() {{ {items} {code} }}"),
            ] {
                let diags = check_effects(&parse_program(&src).unwrap());
                let codes: Vec<String> = diags.iter().map(|d| d.code.to_string()).collect();
                assert_eq!(codes, expected, "{src}\n{diags:?}");
            }
        }
    }

    #[test]
    fn a_marked_module_is_checked_in_the_impls_of_traits_too() {
        let src = "#[no_alloc]\nmod hot {\n    pub struct A;\n    impl Drop for A {\n        fn drop(&mut self) { let _ = vec![1]; }\n    }\n    pub mod low {\n        fn f() -> String { String::new() }\n    }\n}\n";
        let diags = check_effects(&parse_program(src).unwrap());
        let found: Vec<(String, usize)> =
            diags.iter().map(|d| (d.code.to_string(), d.line)).collect();
        let expected = [("E0404".to_string(), 5), ("E0404".to_string(), 8)];
        assert_eq!(found, expected, "{diags:?}");
    }
}
