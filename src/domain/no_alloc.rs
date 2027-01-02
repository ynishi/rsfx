//! `#[no_alloc]`: a function that allocates nothing on the heap, itself or through the functions
//! that it calls ([`E0404`](crate::domain::code::RsfxCode::E0404)). An allocating function need
//! not declare it: the bodies of the program are analyzed.
//!
//! All the code of a body is analyzed, with the arguments of its macro calls. Not followed: the
//! handler of an effect, a closure that is passed in, an operator, and code outside the program other
//! than the names in `allocates_outside`.
//!
//! The code of the macro calls in a body, and in a `requires`, is read in the place of the call
//! ([`ExpandedBody`](crate::domain::expanded_body::ExpandedBody)), or as a text of its own
//! ([`call_code`](crate::domain::call_code)). In both, `Self` is the type of the `impl` with the
//! call. The message names the macro for code in its rules. If a call cannot be expanded, all the
//! rules of its macro are read, and all of its arguments.
//!
//! Which function a call leads to is not decided here. [`names`] finds the names in the code, and
//! [`callees`](crate::domain::callees) tells where each leads, by what the inference of types kept
//! for it, or, where the inference does not read, by what is around the name. Here,
//! `Allocations::meaning` decides what that means for the rule:
//!
//! ```text
//! inference --> callees --> what each call, and each path that is passed on, leads to
//!                              |
//!   rules, arguments that are no expression: `names` asks `callees` there
//!                              |
//!                              v
//!   only what it means
//!     is the answer certain?
//!       yes --> a function of the program --> its code --> the calls in it --> ..
//!           --> a clone                   --> what the type holds: the clone of a field is also
//!                                             what `callees` tells
//!           --> a function outside        --> the names that usually allocate
//!       no  --> what the functions that are known, the type and the name tell
//!   a macro that the program does not define
//!                                         --> `vec!` and `format!` allocate
//! ```
//!
//! A call may lead to a function that the type does not declare: a trait provides it, or the type
//! has it through `Deref` (`Call::is_given`). Such a function is written for other types as well,
//! and what it calls on `Self` or on a type parameter is not known there. So from there on, only what
//! is certain counts (`Call::is_sure`): not each function that `self.area()` in a default method
//! may lead to. From a function that the type declares, or that a path names, all of them count.
//!
//! `x.clone()` and `Clone::clone(&x)` are the same for a value of a known type, but in three places.
//! `.clone()` on a `&&T` counts as a clone of the `T`, although it copies a `&T`.
//! `Clone::clone(&boxed)` of a `Box`, where nothing tells whether it is to give the `Box` or what
//! the `Box` holds, is not counted, although it may clone the `Box`. And a type of another crate
//! with the name of one of the standard library is taken for that one by `.clone()` only.

use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::rc::Rc;

use proc_macro2::{TokenStream, TokenTree};

use crate::domain::ast::{Attr, ContractKind, Diagnostic, Effect};
use crate::domain::callees::{Callees, Target, Unsure, Why, copies_reference, is_of_std};
use crate::domain::code::RsfxCode;
use crate::domain::expanded_body::{CodeOfFn, Location, SourcePlace, TextKind};
use crate::domain::members::{Environment, Member, Members, is_punct, is_same_type, written};
use crate::domain::names::{self, Context, Name};
use crate::domain::rule_scope::RuleScope;
use crate::domain::scopes::Resolved;
use crate::domain::std_effects::is_std_type;
use crate::domain::symbols::{
    ARRAY, CodeOfFns, FieldsOf, FnId, Found, Home, Imports, Placed, SLICE, Symbols, Ty,
    contracts_with_args, params_of,
};
use crate::domain::types::{Around, Asking, Returns, infer_expanded};
use crate::domain::word::{Word, joined};

/// Checks the expanded program that `callees` is about.
pub(crate) fn check_no_alloc(callees: &Callees<'_>, diagnostics: &mut Vec<Diagnostic>) {
    let (program, symbols) = (callees.program(), callees.symbols());
    // A `mod` expanded from a macro inherits the `#[no_alloc]` of the enclosing module.
    let scope = RuleScope::of(program, |module| module.no_alloc, Attr::is_no_alloc);
    if scope.is_empty() {
        return;
    }
    let code = symbols.code_of_fns(program);
    let functions = code.iter().map(|(id, placed)| {
        let function = Function {
            placed,
            is_marked: scope.covers(placed),
            facts: OnceCell::new(),
        };
        (id, function)
    });
    let bodies = Bodies {
        code: &code,
        functions: functions.collect(),
        callees,
        symbols,
    };
    for function in bodies.functions.values() {
        if function.is_marked {
            bodies.check(function, diagnostics);
        }
    }
}

/// A function of the list that has code.
struct Function<'a> {
    placed: &'a Placed<'a>,
    /// Whether it is marked `#[no_alloc]`: it is checked itself, so a caller need not analyze it.
    is_marked: bool,
    facts: OnceCell<Facts>,
}

struct Bodies<'a> {
    /// Which functions of the list have code.
    code: &'a CodeOfFns<'a>,
    functions: BTreeMap<FnId, Function<'a>>,
    callees: &'a Callees<'a>,
    symbols: &'a Symbols,
}

/// The allocations and the calls in a body.
#[derive(Default)]
struct Facts {
    allocates: Vec<Allocation>,
    calls: Vec<Call>,
}

struct Allocation {
    shown: String,
    site: Location,
    /// As [`Call::is_sure`].
    is_sure: bool,
}

struct Call {
    shown: String,
    site: Location,
    /// The functions that may be called.
    candidates: Vec<FnId>,
    /// Whether the type of the receiver is known: if not, the call may refer to any method of that
    /// name.
    is_receiver_known: bool,
    /// Whether neither the type of the receiver nor what the path names declares the functions: a
    /// trait provides them, or a `Deref` leads to them.
    is_given: bool,
    /// Whether it is certain that the call leads there, and not only to one of several for some
    /// values of a bound or of `Self`.
    is_sure: bool,
}

/// A function that a search comes to, with whether only what is sure counts from there on.
type Step = (FnId, bool);

/// What the clone of a value does.
#[derive(Default)]
struct Cloned {
    /// The allocation, as shown, with whether it is sure.
    allocation: Option<(String, bool)>,
    /// The `clone` methods of the modules that are called.
    calls: Vec<FnId>,
    /// Whether something in the type is not known, which may do more.
    has_unknown: bool,
}

impl Cloned {
    /// Whether it is certain what the clone does, as far as the rule goes.
    fn is_told(&self) -> bool {
        match &self.allocation {
            Some((_, is_sure)) => *is_sure,
            None => !self.has_unknown,
        }
    }
}

/// The name of a function in a call chain.
fn shown_name(placed: &Placed<'_>) -> String {
    match &placed.owner {
        Some(owner) => format!("{}::{}", owner.written(), placed.func.name.written()),
        None => placed.func.name.written().to_string(),
    }
}

impl<'a> Bodies<'a> {
    /// What `callees` is asked with: an answer that is only likely is told as one that is not
    /// certain.
    fn asking(&self) -> Asking<'a> {
        Asking::for_no_alloc(self.callees)
    }

    fn check(&self, function: &Function<'a>, diagnostics: &mut Vec<Diagnostic>) {
        let placed = function.placed;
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
        let facts = self.facts(function);
        for Allocation {
            shown: alloc, site, ..
        } in &facts.allocates
        {
            let problem = format!("and cannot perform heap allocation `{alloc}`");
            report(problem, site.line, site.macro_name.as_deref());
        }
        for call in &facts.calls {
            if let Some(chain) = self.allocation_path(call) {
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

    /// The shortest call chain from one of the functions of a call to an allocation, as text. A
    /// function may be searched twice: for what is sure in it, and for all of it.
    fn allocation_path(&self, from: &Call) -> Option<String> {
        let first = || from.candidates.iter().map(|id| (*id, from.is_given));
        let mut before: BTreeMap<Step, Option<Step>> = first().map(|at| (at, None)).collect();
        let mut next: VecDeque<Step> = first().collect();
        while let Some(at) = next.pop_front() {
            let (id, only_sure) = at;
            let function = self.functions.get(&id);
            let Some(function) = function.filter(|function| !function.is_marked) else {
                continue;
            };
            let placed = function.placed;
            let file = self.symbols.file_of(&placed.module);
            let place = |line: usize| match file {
                Some(file) => format!("{file}:{line}"),
                None => format!("line {line}"),
            };
            let facts = self.facts(function);
            let end = if let Some(alloc) = self.declared_alloc(placed) {
                Some(format!(
                    "declares `{alloc}` ({})",
                    place(placed.func.span.line)
                ))
            } else {
                let mut all = facts.allocates.iter();
                all.find(|one| one.is_sure || !only_sure)
                    .map(|one| format!("`{}` ({})", one.shown, place(one.site.line)))
            };
            if let Some(end) = end {
                let mut chain = vec![end];
                let mut step = Some(at);
                while let Some(at) = step {
                    let named = self.functions.get(&at.0);
                    chain.extend(named.map(|one| format!("`{}`", shown_name(one.placed))));
                    step = before[&at];
                }
                chain.reverse();
                return Some(chain.join(" -> "));
            }
            let calls = facts.calls.iter();
            for call in calls.filter(|call| call.is_sure || !only_sure) {
                for id in &call.candidates {
                    let to = (*id, only_sure || call.is_given);
                    before.entry(to).or_insert_with(|| {
                        next.push_back(to);
                        Some(at)
                    });
                }
            }
        }
        None
    }

    fn facts<'f>(&'f self, function: &'f Function<'a>) -> &'f Facts {
        function.facts.get_or_init(|| self.read(function.placed))
    }

    fn read(&self, placed: &Placed<'_>) -> Facts {
        let func = &*placed.func;
        let mut bounds = placed.bounds.clone();
        bounds.extend(params_of(func).bounds);
        let mut allocations = Allocations {
            bodies: self,
            recorded: BTreeMap::new(),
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
        let returns = Returns::Callees(self.asking());
        let environment = Environment {
            symbols: self.symbols,
            module: &placed.module,
            returns,
            members: &none,
            open: &open,
        };
        let mut read = |placed: &Placed<'_>, kind: TextKind| {
            // A text that cannot be parsed is reported elsewhere.
            if let Some(code) = self.symbols.expanded_body(placed) {
                let types = infer_expanded(&code, placed, self.symbols, returns);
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

    /// What a clone of a value of this type does.
    fn cloned(&self, ty: &Ty, context: &Context<'_, '_>) -> Cloned {
        let mut cloned = Cloned::default();
        let ty = ty.clone().owned();
        cloned.allocation = self.clone_allocation(&ty, context, &mut Vec::new(), &mut cloned);
        cloned
    }

    /// Returns the allocation that a clone of a value of this type performs: the type itself, or a
    /// field that contains an allocating type. What else the clone does is added to `cloned`.
    /// `seen` has the types of the program whose fields were read.
    fn clone_allocation(
        &self,
        ty: &Ty,
        context: &Context<'_, '_>,
        seen: &mut Vec<Ty>,
        cloned: &mut Cloned,
    ) -> Option<(String, bool)> {
        // Cloning a reference copies the reference only.
        if ty.by_ref {
            return None;
        }
        let name = ty.std_key();
        if !ty.is_local() && !self.symbols.is_program_type(ty) {
            if ty.is_wrapper() || ty.is_tuple() || name == ARRAY {
                cloned.has_unknown |= !is_of_std(ty);
                let mut parts = ty.args.iter();
                return parts.find_map(|ty| self.clone_allocation(ty, context, seen, cloned));
            }
            let is_told = is_of_std(ty);
            let is_shared = matches!(name, "Rc" | "Arc");
            cloned.has_unknown |= !is_told || (!is_shared && self.holds_own(&ty.args));
            return owns_heap(name).then(|| (ty.to_string(), is_told));
        }
        let target = context.clone_of(self.asking(), ty);
        let is_sure = match &*target {
            // Its code is analyzed where it is written.
            Target::OfBody { .. } => return None,
            Target::Functions { all, why, .. } => {
                let coded = all.iter().filter(|id| self.code.get(**id).is_some());
                cloned.calls.extend(coded.copied());
                cloned.has_unknown |= *why != Why::One;
                return None;
            }
            // It is derived, or the type has none: the fields are read.
            target => target.is_certain(),
        };
        cloned.has_unknown |= !is_sure;
        if !is_to_read(seen, ty) {
            return None;
        }
        seen.push(ty.clone());
        let fields = match ty.is_local() {
            true => context.members.cloned_fields(ty),
            false => self.fields_of_module_type(ty),
        };
        fields.into_iter().find_map(|(shown, ty)| {
            let (found, is_found) = self.clone_allocation(&ty, context, seen, cloned)?;
            Some((format!("{shown}: {found}"), is_sure && is_found))
        })
    }

    /// Whether one of these types is one of the program or a type parameter, or holds one: what is
    /// cloned with a value of a type of the standard library that has it as an argument is not known.
    fn holds_own(&self, all: &[Ty]) -> bool {
        all.iter().filter(|ty| !ty.by_ref).any(|ty| {
            ty.is_local()
                || ty.param_name().is_some()
                || self.symbols.is_program_type(ty)
                || self.holds_own(&ty.args)
        })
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

/// What a call means for the rule.
enum Meaning {
    /// It calls one of these functions of the program.
    Calls {
        all: Vec<FnId>,
        is_receiver_known: bool,
        /// [`Call::is_given`]
        is_given: bool,
    },
    /// It clones a value of this type.
    Clones {
        ty: Ty,
        /// Whether neither the receiver nor the path has the type: a `Deref` leads to it, or the
        /// path names only the trait.
        is_given: bool,
    },
    /// It calls a function outside of the program that allocates.
    Allocates,
    Nothing,
}

impl Meaning {
    fn allocation(allocates: bool) -> Self {
        match allocates {
            true => Self::Allocates,
            false => Self::Nothing,
        }
    }
}

/// A call, or a path that is passed on, as the code writes it.
struct Called<'c> {
    /// The name of the method, or the last one of the path.
    name: &'c Word,
    /// The type of the receiver of a method, if it was inferred, or the one that is written before
    /// the name in a path.
    ty: Option<Ty>,
    /// What the path resolves to (`None`: it is a method).
    resolved: Option<&'c Resolved>,
    /// What is around it.
    context: &'c Context<'c, 'c>,
}

impl Called<'_> {
    fn is_method(&self) -> bool {
        self.resolved.is_none()
    }

    /// Whether it is a method of a receiver that has a type by a `type` of the body.
    fn is_of_alias(&self) -> bool {
        let on = self.ty.as_ref().map(Ty::pointee);
        self.is_method()
            && on.is_some_and(|on| on.is_local() && !matches!(on.home, Home::Body { .. }))
    }
}

/// The type that is written before the last name of a path (`None`: none is written, or none that
/// is known).
fn written_type(path: &[Word], context: &Context<'_, '_>) -> Option<Ty> {
    let [of @ .., _] = path else {
        return None;
    };
    if of.is_empty() {
        return None;
    }
    match (of, context.owner) {
        ([first], Some(owner)) if first == "Self" && owner.is_local() => Some(owner.clone()),
        _ => {
            let of = written(of.to_vec());
            let of = context.scopes.resolve_type(of, context.owner);
            Some(of).filter(Ty::is_known)
        }
    }
}

/// Gathers the allocations and the calls of a body from the names in it.
struct Allocations<'a> {
    bodies: &'a Bodies<'a>,
    /// Which of the facts so far is at a place and calls these functions (none for an allocation):
    /// the code of a macro may be read more than once.
    recorded: BTreeMap<(Place, Vec<FnId>), usize>,
    facts: Facts,
}

/// [`Location::place`]
type Place = (TextKind, SourcePlace);

impl Allocations<'_> {
    fn add(&mut self, name: Name<'_>, context: &Context<'_, '_>, site: Location) {
        let (shown, called, at) = match &name {
            Name::Path {
                may_call: false, ..
            } => return,
            Name::Path {
                path, resolved, at, ..
            } => {
                let Some(last) = path.last() else {
                    return;
                };
                let called = Called {
                    name: last,
                    ty: written_type(path, context),
                    resolved: Some(resolved),
                    context,
                };
                (joined(path), called, at)
            }
            Name::Method {
                name: method,
                ty,
                at,
            } => {
                let called = Called {
                    name: method,
                    ty: ty.clone().filter(Ty::is_known),
                    resolved: None,
                    context,
                };
                (format!(".{}()", method.written()), called, at)
            }
            Name::Macro { path, at } => return self.unknown_macro(path, at.is_some(), site),
        };
        let target = context.leads_to(self.bodies.asking(), &name);
        // Which of the rules of a macro applies is not known where they are read.
        let is_sure = at.is_some() && self.is_sure(&target);
        match self.meaning(&target, &called) {
            Meaning::Calls {
                all,
                is_receiver_known,
                is_given,
            } => self.record_call(Call {
                shown,
                site,
                candidates: all,
                is_receiver_known,
                is_given,
                is_sure,
            }),
            Meaning::Clones { ty, is_given } => {
                let (cloned, is_given) = match is_given {
                    true => self.cloned_if_given(&ty, &called),
                    false => (self.bodies.cloned(&ty, context), false),
                };
                self.record_clone(cloned, shown, site, is_given, is_sure);
            }
            Meaning::Allocates => self.record_allocation(shown, site, is_sure),
            Meaning::Nothing => {}
        }
    }

    /// [`Call::is_sure`] of a call that leads to `target`.
    fn is_sure(&self, target: &Target) -> bool {
        let code = self.bodies.code;
        match target {
            Target::Functions { all, why, .. } => {
                *why == Why::One && all.iter().all(|id| code.get(*id).is_some())
            }
            // A handler may put another body in the place of the one that the effect gives.
            Target::Operation { .. } => false,
            // No trait comes before a constructor that the type has.
            Target::Outside { path, on: Some(on) } if is_of_std(on) => {
                let name = path.last().map_or("", Word::key);
                target.is_certain() || constructor_allocates(on.std_key(), name)
            }
            _ => target.is_certain(),
        }
    }

    /// What a call that leads to `target` means: the one place that decides it.
    fn meaning(&self, target: &Target, called: &Called<'_>) -> Meaning {
        // The code of a function of the body is analyzed where it is written.
        if self.is_of_body(called) {
            return Meaning::Nothing;
        }
        if !target.is_certain() || self.is_of_unnamed_trait(target, called) {
            return self.meaning_if_uncertain(target, called);
        }
        match target {
            Target::DerivedClone(ty) => self.clones(ty, called),
            // Which `clone` a bound stands for is up to the caller.
            Target::Functions {
                why: Why::AnyOf, ..
            } if self.is_clone_of_bound(called) => Meaning::Nothing,
            Target::Functions {
                all,
                why,
                is_behind,
                ..
            } => {
                let is_given = *why == Why::One && self.is_given(all, *is_behind, called);
                let calls = self.calls(all, true, is_given);
                calls.unwrap_or_else(|| self.by_table(called))
            }
            // What a handler does is charged to the caller that provides it: the body that the
            // effect itself gives the operation is what is followed.
            Target::Operation { default, .. } => {
                let calls = self.calls(default.as_slice(), true, false);
                calls.unwrap_or_else(|| self.by_table(called))
            }
            Target::Outside { path, on } => self.outside(path, on.as_deref(), called),
            // The code of a function of the body is analyzed where it is written.
            Target::OfBody { .. }
            | Target::Makes(..)
            | Target::Static { .. }
            | Target::MayHave { .. }
            | Target::Unknown(_) => Meaning::Nothing,
        }
    }

    /// Whether the body, with the texts of its calls that were read so far, declares the function of
    /// this name for the type of the receiver, or for the one that the path names. The inference does
    /// not know what the text of a call declares.
    fn is_of_body(&self, called: &Called<'_>) -> bool {
        // `.clone()` on a pointer clones the pointer.
        let on = called.ty.as_ref().map(|ty| match called.name == "clone" {
            true => ty,
            false => ty.pointee(),
        });
        let Some(on) = on.filter(|on| matches!(on.home, Home::Body { .. })) else {
            return false;
        };
        let members = called.context.members;
        let found = members.find(&on.home, called.name, called.is_method(), |_, _| None::<()>);
        matches!(found, Member::InBody)
    }

    /// Whether any function of a trait may be called, and the path does not name the trait or a type
    /// parameter with it, as in `<dyn Trait as Trait>::name`.
    fn is_of_unnamed_trait(&self, target: &Target, called: &Called<'_>) -> bool {
        match target {
            Target::Functions {
                all,
                why: Why::AnyOf,
                ..
            } => !called.is_method() && !all.iter().any(|id| self.declares(called, *id)),
            _ => false,
        }
    }

    /// [`Call::is_given`] of a call that certainly leads to these functions.
    fn is_given(&self, all: &[FnId], is_behind: bool, called: &Called<'_>) -> bool {
        let on = called.ty.as_ref().map(Ty::pointee);
        if on.is_some_and(Ty::is_local) {
            // Where the type does not tell what has the method, its name does, unless it is a common
            // one ([`Self::by_method_name`]).
            return is_behind && is_std_method_name(called.name.key());
        }
        !all.iter().any(|id| self.declares(called, *id))
    }

    /// Whether the type of the receiver, or what the path names, declares the function: in an `impl`
    /// for the type, or for a trait in its declaration or in one of its `impl`s.
    fn declares(&self, called: &Called<'_>, id: FnId) -> bool {
        let symbols = self.bodies.symbols;
        let sig = symbols.sig(id);
        let is_of = |ty: &Ty| {
            ty.refs().any(|of| {
                let implemented = sig.trait_ref.as_ref();
                sig.may_be_of(&of) || implemented.is_some_and(|one| of.may_be(&one.name, &one.home))
            })
        };
        let found = match called.resolved {
            None => {
                let on = called.ty.as_ref();
                return on.is_some_and(|ty| is_of(symbols.method_receiver(ty, called.name)));
            }
            Some(Resolved::Local(_)) => return true,
            Some(Resolved::Outside(found)) => found,
        };
        if called.ty.as_ref().is_some_and(Ty::is_local) {
            return true;
        }
        let context = called.context;
        found.iter().any(|place| {
            let Some((_, of)) = place.path.split_last() else {
                return false;
            };
            let Some(last) = of.last() else {
                return sig.owner.is_none() && sig.trait_ref.is_none();
            };
            match context.owner.filter(|_| last == "Self") {
                Some(owner) => is_of(owner),
                None => {
                    let bound = context.bounds.get(last).cloned();
                    let ty = bound.unwrap_or_else(|| Ty::written(of.to_vec()));
                    is_of(&symbols.resolve_type(ty, &place.module))
                }
            }
        })
    }

    /// The clone of a value of the type `ty`, which the call certainly leads to.
    fn clones(&self, ty: &Ty, called: &Called<'_>) -> Meaning {
        let is_it = |of: &Ty| of.is_local() || of.type_ref().may_be(&ty.name, &ty.home);
        Meaning::Clones {
            ty: ty.clone(),
            is_given: !called.ty.as_ref().is_some_and(is_it),
        }
    }

    /// What a call of a function outside of the program means, where it is certain that it is the one
    /// that is called.
    fn outside(&self, path: &[Word], on: Option<&Ty>, called: &Called<'_>) -> Meaning {
        let Some(name) = path.last() else {
            return Meaning::Nothing;
        };
        if name == "clone" {
            return match on {
                Some(on) if !copies_reference(path, on) => self.clones(on, called),
                _ => Meaning::Nothing,
            };
        }
        // `Option::cloned` clones the referent of its payload.
        if name == "cloned"
            && let Some(ty) = on.and_then(Ty::payload)
        {
            let is_direct = called.is_method() && called.ty.as_ref().is_some_and(Ty::is_wrapper);
            return Meaning::Clones {
                ty,
                is_given: !is_direct,
            };
        }
        let of = match on {
            Some(on) => on.std_key(),
            None => path.iter().rev().nth(1).map_or("", Word::key),
        };
        Meaning::allocation(allocates_outside(of, name.key()))
    }

    /// [`Self::meaning`] where it is not certain what the call leads to: by the functions that are
    /// known, the type and the name.
    fn meaning_if_uncertain(&self, target: &Target, called: &Called<'_>) -> Meaning {
        // It is not certain which type is meant, or what `Self` is: any of them may be called.
        if let Target::Functions {
            all,
            why,
            on,
            is_behind: false,
            ..
        } = target
            && is_any_of_them(*why, on.as_deref())
        {
            // `<Type as Trait>::name` is as `Type::name`: only what the type declares counts.
            let declared = all.iter().copied();
            let declared: Vec<FnId> = declared
                .filter(|id| called.is_method() || self.declares(called, *id))
                .collect();
            if let Some(calls) = self.calls(&declared, true, false) {
                return calls;
            }
        }
        // What a type of the body may have, or has from one of several traits.
        let of_body_type = match target {
            Target::MayHave { on, has, .. } if on.is_local() => Some(has),
            Target::Functions {
                all,
                why: Why::NotSure,
                on: Some(on),
                is_behind: false,
                ..
            } if on.is_local() => Some(all),
            _ => None,
        };
        if let Some(calls) = of_body_type.and_then(|all| self.calls(all, true, false)) {
            return calls;
        }
        if called.is_of_alias() {
            match target {
                Target::Functions {
                    all,
                    why: Why::ByName(Unsure::HasMethod),
                    ..
                } => return self.calls(all, true, false).unwrap_or(Meaning::Nothing),
                // The code of the `impl` of the body is analyzed where it is written.
                Target::Functions {
                    why: Why::ByName(Unsure::InBody),
                    ..
                }
                | Target::Unknown(Unsure::InBody) => return Meaning::Nothing,
                _ => {}
            }
        }
        let name = called.name.key();
        if name == "clone" {
            if let Target::MayHave { on, has, .. } = target
                && has.is_empty()
                && self.is_copied_reference(on)
            {
                return Meaning::Nothing;
            }
            let ty = match target {
                Target::MayHave { on, .. } => Some(&**on),
                _ => called.ty.as_ref(),
            };
            if let Some(ty) = ty.filter(|ty| ty.is_known()) {
                return Meaning::Clones {
                    ty: ty.clone(),
                    is_given: false,
                };
            }
        }
        let on = called.ty.as_ref().map(Ty::pointee);
        if called.is_method() && on.is_none_or(Ty::is_local) {
            return self.by_method_name(called);
        }
        self.by_table(called)
    }

    /// A method of a receiver of which no type tells the methods: one of the common names is taken
    /// for that of the standard library, and any other for each method of the program with it.
    fn by_method_name(&self, called: &Called<'_>) -> Meaning {
        let name = called.name.key();
        if method_allocates(name) {
            return Meaning::Allocates;
        }
        if is_std_method_name(name) {
            return Meaning::Nothing;
        }
        let target = called.context.by_name(self.bodies.asking(), called.name);
        let Target::Functions { all, .. } = &*target else {
            return Meaning::Nothing;
        };
        // Which handler an effect uses is determined elsewhere.
        let all = all.iter().copied();
        let all: Vec<FnId> = all
            .filter(|id| !self.bodies.symbols.sig(*id).handles)
            .collect();
        self.calls(&all, false, false).unwrap_or(Meaning::Nothing)
    }

    /// The call of those of these functions that have code (`None`: none has).
    fn calls(&self, all: &[FnId], is_receiver_known: bool, is_given: bool) -> Option<Meaning> {
        let coded = all.iter().copied();
        let all: Vec<FnId> = coded
            .filter(|id| self.bodies.code.get(*id).is_some())
            .collect();
        (!all.is_empty()).then_some(Meaning::Calls {
            all,
            is_receiver_known,
            is_given,
        })
    }

    /// What the names of a call tell, where there is no code to follow.
    fn by_table(&self, called: &Called<'_>) -> Meaning {
        let name = called.name.key();
        let ty = called.ty.as_ref();
        let allocates = match called.resolved {
            None => {
                let of_std = |ty: &Ty| {
                    let ty = self.bodies.symbols.method_receiver(ty, called.name);
                    method_of_std_allocates(ty.std_key(), name)
                };
                method_allocates(name) || ty.is_some_and(of_std)
            }
            // Only the name tells what a type of the body has.
            Some(_) if ty.is_some_and(Ty::is_local) => method_allocates(name),
            Some(Resolved::Outside(found)) => found.iter().any(|found| self.allocates(found)),
            Some(Resolved::Local(_)) => false,
        };
        Meaning::allocation(allocates)
    }

    /// Whether it is `.clone()` on a value of which only a trait bound is known.
    fn is_clone_of_bound(&self, called: &Called<'_>) -> bool {
        let is_bound = |ty: &Ty| {
            !ty.is_local() && !self.bodies.symbols.is_program_type(ty) && !is_std_type(ty.std_key())
        };
        called.is_method() && called.name == "clone" && called.ty.as_ref().is_some_and(is_bound)
    }

    /// Whether `.clone()` on a value of this type copies a reference, because it is one to a type of
    /// a module that is not `Clone`.
    fn is_copied_reference(&self, ty: &Ty) -> bool {
        let symbols = self.bodies.symbols;
        ty.by_ref && symbols.is_program_type(ty) && !symbols.may_be_clone(ty)
    }

    fn unknown_macro(&mut self, path: &[Word], is_sure: bool, site: Location) {
        if let Some(name @ ("vec" | "format")) = path.last().map(Word::key) {
            self.record_allocation(format!("{name}!"), site, is_sure);
        }
    }

    fn record_allocation(&mut self, shown: String, site: Location, is_sure: bool) {
        let facts = &mut self.facts.allocates;
        let key = (site.place, Vec::new());
        let at = *self.recorded.entry(key).or_insert(facts.len());
        match facts.get_mut(at) {
            Some(held) => held.is_sure |= is_sure,
            None => facts.push(Allocation {
                shown,
                site,
                is_sure,
            }),
        }
    }

    fn record_call(&mut self, call: Call) {
        let facts = &mut self.facts.calls;
        let key = (call.site.place, call.candidates.clone());
        let at = *self.recorded.entry(key).or_insert(facts.len());
        match facts.get_mut(at) {
            Some(held) => {
                held.is_sure |= call.is_sure;
                held.is_given &= call.is_given;
            }
            None => facts.push(call),
        }
    }

    /// What the clone of a value of the type `ty` does, where neither the receiver nor the path has
    /// this type, with [`Call::is_given`] of its calls. If it is not told, it is taken for what is
    /// written there.
    fn cloned_if_given(&self, ty: &Ty, called: &Called<'_>) -> (Cloned, bool) {
        let cloned = self.bodies.cloned(ty, called.context);
        let written = self.cloned_as_written(called);
        if !cloned.is_told() {
            return (written, false);
        }
        let is_written = cloned.calls.iter().all(|id| written.calls.contains(id));
        (cloned, !is_written)
    }

    /// What a clone does as far as only the type of the receiver tells it, or the trait that the
    /// path names: it may be any `clone` of the trait.
    fn cloned_as_written(&self, called: &Called<'_>) -> Cloned {
        if called.name != "clone" {
            return Cloned::default();
        }
        if called.is_method() {
            let on = called
                .ty
                .as_ref()
                .filter(|on| !self.is_copied_reference(on));
            return on.map_or_else(Cloned::default, |on| self.bodies.cloned(on, called.context));
        }
        let sigs = self.bodies.symbols.sigs();
        let all = sigs.filter(|(id, sig)| {
            sig.name == *called.name
                && !sig.handles
                && self.bodies.code.get(*id).is_some()
                && self.declares(called, *id)
        });
        Cloned {
            calls: all.map(|(id, _)| id).collect(),
            ..Cloned::default()
        }
    }

    /// Records the allocation or the calls of a clone. `is_sure`: whether it is certain that the
    /// call is this clone.
    fn record_clone(
        &mut self,
        cloned: Cloned,
        shown: String,
        site: Location,
        is_given: bool,
        is_sure: bool,
    ) {
        let is_sure = is_sure && cloned.is_told();
        if let Some((allocation, _)) = cloned.allocation {
            self.record_allocation(format!("{shown}` of `{allocation}"), site, is_sure);
        } else if !cloned.calls.is_empty() {
            self.record_call(Call {
                shown,
                site,
                candidates: cloned.calls,
                is_receiver_known: true,
                is_given,
                is_sure,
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
        allocates_outside(ty.key(), name.key())
    }
}

/// Whether it is not certain only which type, or what `Self` is, and each of the functions may be
/// the one that is called. The method that a slice or an array has of its own is not doubted for
/// those of its `impl`s.
fn is_any_of_them(why: Why, on: Option<&Ty>) -> bool {
    match why {
        Why::SameName { .. } | Why::OrAlias | Why::SelfUnknown => true,
        Why::OrOwn => !on.is_some_and(|on| matches!(on.name.key(), SLICE | ARRAY)),
        Why::One | Why::AnyOf | Why::NotSure | Why::ByName(_) => false,
    }
}

/// Whether the function `name` of the type `of` outside of the program allocates: a constructor, or
/// one of the names of methods.
fn allocates_outside(of: &str, name: &str) -> bool {
    constructor_allocates(of, name) || method_allocates(name) || method_of_std_allocates(of, name)
}

fn constructor_allocates(of: &str, name: &str) -> bool {
    matches!(
        (of, name),
        ("Box", "new" | "pin")
            | ("Vec" | "String", "new" | "with_capacity" | "from")
            | (
                "HashMap" | "BTreeMap" | "HashSet" | "BTreeSet",
                "new" | "with_capacity"
            )
            | ("Rc" | "Arc", "new")
    )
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
