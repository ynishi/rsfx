//! `#[no_alloc]`: a function that allocates nothing on the heap, itself or through the functions
//! that it calls ([`E0404`](crate::domain::code::RsfxCode::E0404)). An allocating function need
//! not declare it: the bodies of the program are analyzed.
//!
//! A body is analyzed as tokens, so that no form of expression and no argument of a macro is
//! missed. Not followed: the handler of an effect, a closure that is passed in, an operator, and
//! code outside the program other than the names in `allocates` and `method_allocates`.
//!
//! What a name refers to is decided elsewhere, and looked up by the position of the token:
//!
//! ```text
//! body --parse--> syntax tree --> infer_types --> BodyTypes: which names are variables, and the
//!                      |                          types of the receivers
//!                      +--------> Braces:         which `{` starts a block, a `mod` or an `impl`
//!                                                 --> Members: the functions of each type
//! body --> tokens --> Scan: at a `{`, enters its scope; at a name
//!                       1. a variable                 --> nothing
//!                       2. Scopes::resolve: Local     --> nothing: the code of an item in the body
//!                                                         is analyzed where it is written
//!                                           Outside   --> a function of the program, or one of
//!                                                         the standard library that allocates
//!                     at a method, or a path through a type, of a type of the body
//!                       Members::find: InBody         --> nothing, as for Local
//!                                      Provided       --> a default method of a trait of a module,
//!                                                         or a member of an `impl<T> Trait for T`
//!                                      Unknown        --> as if the type were not known
//!                     at a macro call                 --> the rules of the macro, or what it
//!                                                         generates, in the scopes of the call
//! ```

use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::rc::Rc;

use proc_macro2::{Delimiter, Group, Ident, Span, TokenStream, TokenTree};
use syn::visit::{self, Visit};

use crate::domain::ast::{Attr, ContractKind, Diagnostic, Effect, Program};
use crate::domain::body::{parse_body, take_blocks};
use crate::domain::code::RsfxCode;
use crate::domain::macros::{BodyCall, DEFINITION_LEN, Generated, local_definition};
use crate::domain::rule_scope::RuleScope;
use crate::domain::scopes::{BlockItems, LocalItem, Namespace, Scopes};
use crate::domain::symbols::{
    ARRAY, Found, Home, Imports, Placed, Receiver, SLICE, Symbols, Ty, is_for_any_type, names_of,
    names_passed, params_of,
};
use crate::domain::types::{
    BodyTypes, Certainty, NameUse, ReturnTypes, Variables, infer_types, uses_in,
};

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
        owner: Option<&str>,
        bounds: &HashMap<String, Ty>,
    ) -> Vec<usize> {
        for place in found {
            let Some((name, qualifiers)) = place.path.split_last() else {
                continue;
            };
            let owners: Option<Vec<String>> = qualifiers.last().map(|qualifier| {
                let ty = match (qualifier.as_str(), owner) {
                    ("Self", Some(owner)) => Ty::named(owner),
                    _ => bounds
                        .get(qualifier)
                        .cloned()
                        .unwrap_or_else(|| Ty::named(qualifier)),
                };
                let ty = self.symbols.resolve_type(ty, &place.module);
                std::iter::once(ty.name).chain(ty.also).collect()
            });
            let all = self.named(name, |entry| match &owners {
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
                    Some(ty) => std::iter::once(&ty.name)
                        .chain(&ty.also)
                        .any(|owner| of_placed(&entry.placed, owner)),
                    None => entry.placed.handles.is_none(),
                }
        })
    }

    pub(crate) fn own_methods(&self, name: &str, owner: &str) -> Vec<usize> {
        self.named(name, |entry| {
            entry.is_method && entry.placed.owner.as_deref() == Some(owner)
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
            let is_of = |of: &Ty| {
                let is_same_module = match (&of.home, &placed.owner_home) {
                    (of @ Home::Own { .. }, owner @ Home::Own { .. }) => of == owner,
                    _ => true,
                };
                placed.owner.as_deref() == Some(of.name.as_str()) && is_same_module
            };
            placed.is_provided
                && placed.handles.is_none()
                && (placed.of_trait || traits.iter().any(is_of))
        })
    }

    /// The functions of this name of these traits of the modules, in every `impl` of them.
    fn of_traits(&self, traits: &[Ty], name: &str) -> Vec<usize> {
        self.named(name, |entry| {
            traits.iter().any(|of| of_placed(&entry.placed, &of.name))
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
        each.all(|other| other.as_ref() == Some(&first))
            .then_some(first)
    }
}

impl ReturnTypes for ProgramReturns<'_> {
    fn of_path(
        &self,
        found: &[Found],
        owner: Option<&str>,
        bounds: &HashMap<String, Ty>,
    ) -> Option<Ty> {
        self.common_return_type(&self.functions(found, owner, bounds), None)
    }

    fn of_method(&self, on: &Ty, name: &str) -> Option<Ty> {
        self.common_return_type(&self.methods(Some(on), name), Some(on))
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
    allocates: Vec<(String, usize)>,
    calls: Vec<Call>,
}

struct Call {
    shown: String,
    line: usize,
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
            Some(owner) => format!("{owner}::{}", placed.func.name),
            None => placed.func.name.clone(),
        }
    }

    fn check(&self, at: usize, diagnostics: &mut Vec<Diagnostic>) {
        let placed = self.returns.placed(at);
        let func = &*placed.func;
        let file = self.symbols.file_of(&placed.module);
        let mut report = |problem: String, line: usize| {
            let message = format!("function `{}` is marked `#[no_alloc]` {problem}", func.name);
            let mut diagnostic = Diagnostic::new(RsfxCode::E0404, message, line).in_file(file);
            diagnostic.name_macro(placed.expanded_from.as_deref());
            diagnostics.push(diagnostic);
        };
        if let Some(alloc) = self.declared_alloc(placed) {
            report(format!("but declares `{alloc}` effect"), func.span.line);
        }
        let facts = self.facts(at);
        for (alloc, line) in &facts.allocates {
            report(
                format!("and cannot perform heap allocation `{alloc}`"),
                *line,
            );
        }
        for call in &facts.calls {
            if let Some(chain) = self.allocation_path(&call.candidates) {
                let note = if call.is_receiver_known {
                    ""
                } else {
                    " (the type of the receiver is unknown here, and one of the methods of that name allocates)"
                };
                report(
                    format!(
                        "and cannot call `{}`, which allocates: {chain}{note}",
                        call.shown
                    ),
                    call.line,
                );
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
                    .map(|(alloc, line)| format!("`{alloc}` ({})", place(*line)))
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
        let Ok(tokens) = func.body.parse::<TokenStream>() else {
            return Facts::default();
        };
        let mut bounds = placed.bounds.clone();
        bounds.extend(params_of(func).bounds);
        let mut types = infer_types(placed, &uses_in(func), self.symbols, &self.returns);
        let params = std::mem::take(&mut types.params);
        let mut scan = Scan {
            bodies: self,
            module: &placed.module,
            owner: placed.owner.as_deref().map(Ty::named),
            scopes: Scopes::new(self.symbols, &placed.module),
            bounds,
            members: Members::default(),
            text: Rc::default(),
            ids: 0,
            local: Vec::new(),
            in_macro: false,
            macros: BTreeMap::new(),
            analyzed: BTreeSet::new(),
            recorded: BTreeSet::new(),
            facts: Facts::default(),
        };
        // A body that cannot be parsed is reported elsewhere.
        let braces = match parse_body(&func.body, func.body_span.line) {
            Ok(body) => scan.braces_of(&[body.block]),
            Err(_) => HashMap::new(),
        };
        scan.text = Rc::new(Text {
            id: scan.new_id(),
            origin: None,
            types,
            braces,
            variables: Variables::new(),
        });
        scan.tokens(tokens, Lines::From(func.body_span.line));
        // The `requires` are checked on each call, so they count too.
        for contract in func
            .contracts
            .iter()
            .filter(|c| c.kind == ContractKind::Requires)
        {
            if let Ok(tokens) = contract.expr.parse() {
                // A contract is a text of its own, in which only the parameters are in scope.
                scan.text = Rc::new(Text {
                    id: scan.new_id(),
                    variables: params.clone(),
                    ..Text::default()
                });
                scan.tokens(tokens, Lines::At(contract.span.line));
            }
        }
        scan.facts
    }

    /// Calls [`ProgramReturns::functions`].
    fn functions(
        &self,
        found: &[Found],
        owner: Option<&str>,
        bounds: &HashMap<String, Ty>,
    ) -> Vec<usize> {
        self.returns.functions(found, owner, bounds)
    }

    /// Calls [`ProgramReturns::methods`].
    fn methods(&self, ty: Option<&Ty>, name: &str) -> Vec<usize> {
        self.returns.methods(ty, name)
    }

    /// Returns the allocation that a clone of a value of this type performs: the type itself, or a
    /// field that contains an allocating type. The `clone` methods of the program that the clone
    /// calls are added to `calls`.
    fn clone_allocation(
        &self,
        ty: &Ty,
        seen: &mut BTreeSet<String>,
        calls: &mut Vec<usize>,
    ) -> Option<String> {
        // Cloning a reference copies the reference only.
        if ty.by_ref {
            return None;
        }
        let name = ty.name.as_str();
        if !self.symbols.types.contains(name) {
            return if ty.is_wrapper() || ty.is_tuple() || name == ARRAY {
                ty.args
                    .iter()
                    .find_map(|ty| self.clone_allocation(ty, seen, calls))
            } else {
                owns_heap(name).then(|| ty.to_string())
            };
        }
        let own = self.returns.own_methods("clone", name);
        if !own.is_empty() {
            calls.extend(own);
            return None;
        }
        // `#[derive(Clone)]`
        if !seen.insert(name.to_string()) {
            return None;
        }
        let variants = self
            .symbols
            .variants_with_linearity(ty)
            .into_iter()
            .flatten()
            .map(|(variant, _)| format!("{name}::{variant}"));
        for owner in std::iter::once(name.to_string()).chain(variants) {
            for field in self.symbols.fields_of(&owner) {
                let ty = self.symbols.full_field(&owner, field, Some(ty));
                if let Some(found) = ty.and_then(|ty| self.clone_allocation(&ty, seen, calls)) {
                    return Some(format!("{owner}.{field}: {found}"));
                }
            }
        }
        None
    }
}

/// Whether it is a function of this type, or of an `impl` of this trait. The handlers of an effect
/// are not included: which handler an effect uses is determined elsewhere.
fn of_placed(placed: &Placed<'_>, owner: &str) -> bool {
    placed.owner.as_deref() == Some(owner)
        || (placed.handles.is_none() && placed.trait_name.as_deref() == Some(owner))
}

/// The source line of the tokens.
#[derive(Clone, Copy)]
enum Lines {
    /// The text starts on this line.
    From(usize),
    /// Every token counts as this line: the expansion of a macro, at its call.
    At(usize),
}

impl Lines {
    fn of(self, token: &TokenTree) -> usize {
        match self {
            Self::From(first) => first + token.span().start().line - 1,
            Self::At(line) => line,
        }
    }
}

/// What starts at a `{` of a body.
enum Brace {
    /// A block, or a `mod` in the body, with its items.
    Scope(BlockItems),
    /// The members of an `impl` for this type, or of this trait, as written.
    Members(Ty),
}

/// A type as written, by the segments of its path.
fn written(path: Vec<String>) -> Ty {
    let name = path.last().cloned().unwrap_or_default();
    Ty::named(&name).at(Home::Written(path))
}

/// The functions that the `impl`s and the traits of a body declare. Their code is analyzed where it
/// is written.
#[derive(Default)]
struct Members {
    /// The names of the functions of every `impl`, for a type of which it is not known which one of
    /// the body it is.
    names: BTreeSet<String>,
    /// What each type and each trait of the body has, by its [`Home::Body`].
    of: HashMap<Home, Declared>,
    /// What every type has: the `impl<T> Trait for T` of the body.
    of_any: Declared,
}

#[derive(Default)]
struct Declared {
    functions: BTreeSet<String>,
    /// The traits that the type implements, or the supertraits of the trait.
    traits: Vec<Ty>,
    is_trait: bool,
}

/// Which function a type of the body has by a name.
enum Member {
    /// One that the body declares.
    InBody,
    /// One of these, which the modules provide.
    Provided(Vec<usize>),
    /// It is not known: the type may dereference to another one, for example.
    Unknown,
}

impl Members {
    /// What a type or a trait of the body has by a name. `functions` are those of `returns`.
    fn find(&self, ty: &Ty, name: &str, returns: &ProgramReturns<'_>) -> Member {
        let own = self.of.get(&ty.home);
        let is_which_known = matches!(ty.home, Home::Body { .. });
        if !is_which_known && self.names.contains(name) {
            return Member::InBody;
        }
        let provided = if is_which_known {
            let is_trait = own.is_some_and(|own| own.is_trait);
            let Some(traits) = self.traits_outside(&ty.home, name, is_trait) else {
                return Member::InBody;
            };
            // `Self` in a trait is any type that implements it, and so its supertraits.
            let of_supertraits = is_trait.then(|| returns.of_traits(&traits, name));
            let of_supertraits = of_supertraits.filter(|all| !all.is_empty());
            of_supertraits.unwrap_or_else(|| returns.provided_by(&traits, name))
        } else {
            returns.provided(name)
        };
        match provided.is_empty() {
            true => Member::Unknown,
            false => Member::Provided(provided),
        }
    }

    /// The traits of the modules that a type of the body implements, or that are supertraits of a
    /// trait of the body (`None`: the body declares a function `name` of the type or the trait).
    fn traits_outside(&self, of: &Home, name: &str, is_trait: bool) -> Option<Vec<Ty>> {
        let mut outside = Vec::new();
        let mut followed = BTreeSet::new();
        let first = self.of.get(of).into_iter().chain([&self.of_any]);
        let mut left: Vec<(&Declared, bool)> = first.map(|one| (one, true)).collect();
        while let Some((declared, is_first)) = left.pop() {
            if declared.functions.contains(name) {
                return None;
            }
            for one in &declared.traits {
                let Home::Body { at, .. } = &one.home else {
                    // A type has an `impl` of its own for each supertrait of its traits.
                    if is_first || is_trait {
                        outside.push(one.clone());
                    }
                    continue;
                };
                if followed.insert(*at) {
                    left.extend(self.of.get(&one.home).map(|declared| (declared, false)));
                }
            }
        }
        Some(outside)
    }
}

/// Reads the `{`s of a text that have a meaning for names, in its macro calls as well, and what the
/// `impl`s and the traits in it declare.
struct Braces<'s, 'a> {
    /// Keyed by the position of the `{`.
    starts: HashMap<usize, Brace>,
    /// The scopes around the current place.
    scopes: &'s mut Scopes<'a>,
    members: &'s mut Members,
}

impl Braces<'_, '_> {
    fn resolved(&self, path: &syn::Path) -> Ty {
        self.scopes.resolve_type(written(names_of(path)), None)
    }

    fn add(&mut self, at: syn::token::Brace, brace: Brace) {
        let at = at.span.open().byte_range().start;
        self.starts.insert(at, brace);
    }

    /// Adds those among the tokens of a macro.
    fn add_tokens(&mut self, tokens: TokenStream) {
        let mut blocks = Vec::new();
        take_blocks(tokens, &mut blocks);
        for block in &blocks {
            self.visit_block(block);
        }
    }
}

impl<'ast> Visit<'ast> for Braces<'_, '_> {
    fn visit_block(&mut self, block: &'ast syn::Block) {
        let items = BlockItems::of_block(block);
        self.scopes.enter(&items, 0);
        self.add(block.brace_token, Brace::Scope(items));
        visit::visit_block(self, block);
        self.scopes.leave();
    }

    fn visit_item_mod(&mut self, item: &'ast syn::ItemMod) {
        let Some((brace, items)) = &item.content else {
            return;
        };
        let items = BlockItems::of_module(items);
        self.scopes.enter(&items, 0);
        self.add(*brace, Brace::Scope(items));
        visit::visit_item_mod(self, item);
        self.scopes.leave();
    }

    fn visit_item_impl(&mut self, item: &'ast syn::ItemImpl) {
        let of = Ty::full(&item.self_ty);
        self.add(item.brace_token, Brace::Members(of.clone()));
        let of_trait = item.trait_.as_ref().map(|(_, path, _)| self.resolved(path));
        let functions = item.items.iter().filter_map(|item| match item {
            syn::ImplItem::Fn(item) => Some(item.sig.ident.to_string()),
            _ => None,
        });
        let functions: BTreeSet<String> = functions.collect();
        self.members.names.extend(functions.iter().cloned());
        let of = self.scopes.resolve_type(of, None);
        let declared = if is_for_any_type(item) {
            Some(&mut self.members.of_any)
        } else if let Home::Body { .. } = of.home {
            Some(self.members.of.entry(of.home).or_default())
        } else {
            None
        };
        if let Some(declared) = declared {
            declared.functions.extend(functions);
            declared.traits.extend(of_trait);
        }
        visit::visit_item_impl(self, item);
    }

    fn visit_item_trait(&mut self, item: &'ast syn::ItemTrait) {
        let of = written(vec![item.ident.to_string()]);
        self.add(item.brace_token, Brace::Members(of.clone()));
        let supertraits = item.supertraits.iter().filter_map(|bound| match bound {
            syn::TypeParamBound::Trait(bound) => Some(self.resolved(&bound.path)),
            _ => None,
        });
        let supertraits: Vec<Ty> = supertraits.collect();
        let functions = item.items.iter().filter_map(|item| match item {
            syn::TraitItem::Fn(item) => Some(item.sig.ident.to_string()),
            _ => None,
        });
        let of = self.scopes.resolve_type(of, None);
        let declared = self.members.of.entry(of.home).or_default();
        declared.is_trait = true;
        declared.functions.extend(functions);
        declared.traits.extend(supertraits);
        visit::visit_item_trait(self, item);
    }

    fn visit_macro(&mut self, call: &'ast syn::Macro) {
        self.add_tokens(call.tokens.clone());
    }
}

/// What is known of the text whose tokens are analyzed. The positions are those of this text.
#[derive(Default)]
struct Text {
    /// Tells it from the other texts of this [`Scan`].
    id: usize,
    /// For the code of a macro of the program, and for what a call generates: the call in a body or
    /// in a contract that leads to it.
    origin: Option<Place>,
    types: BodyTypes,
    braces: HashMap<usize, Brace>,
    /// The variables in scope in all of the text.
    variables: Variables,
}

impl Text {
    /// How certain it is that a name of one segment refers to a variable, or is no reference to an
    /// item (`None`: it refers to an item).
    fn variable(&self, name: &str, at: usize) -> Option<Certainty> {
        let known = self.types.names.get(&at).map(|name| name.certainty());
        known.or_else(|| self.variables.get(name).copied())
    }

    fn is_variable(&self, name: &str, at: usize, is_called: bool) -> bool {
        let certainty = self.variable(name, at);
        certainty.is_some_and(|certainty| certainty.is_variable(is_called))
    }
}

/// A `macro_rules!` of a body. As in rustc, the items that its rules name are resolved where it is
/// called, and the variables where it is defined.
struct LocalMacro {
    name: String,
    rules: TokenStream,
    /// `None`: another macro generates it, and its rules are analyzed where it is defined.
    source: Option<Source>,
}

/// Code of a macro, with what holds in it wherever the macro is called.
struct Source {
    /// Tells the macro from the others of this [`Scan`].
    id: usize,
    text: Rc<Text>,
    owner: Option<Ty>,
    bounds: HashMap<String, Ty>,
    lines: Lines,
}

/// The rules of a macro of the program, as a text of its own.
struct ProgramMacro {
    rules: TokenStream,
    blocks: Vec<syn::Block>,
    source: Source,
}

/// A macro call among the tokens of the current text.
struct MacroCall<'t> {
    path: &'t [String],
    args: TokenStream,
    /// The variables that the arguments may name.
    given: Variables,
    /// Of the first name of the path.
    span: Span,
    line: usize,
    /// Whether it is a call of a metavariable: `$name!(..)`.
    is_of_metavariable: bool,
}

/// The [id](Text::id) of a text, and a position in it.
type Place = (usize, usize);

/// The number of times that the rules of macros are analyzed for one call in a body. Beyond it, the
/// rules of each macro are analyzed in the scopes of only one more of its calls.
const MAX_ANALYZED: usize = 256;

struct Scan<'a> {
    bodies: &'a Bodies<'a>,
    module: &'a str,
    /// The type that `Self` refers to.
    owner: Option<Ty>,
    /// The scopes of the body around the current token.
    scopes: Scopes<'a>,
    bounds: HashMap<String, Ty>,
    members: Members,
    text: Rc<Text>,
    /// The number of ids given to a [`Text`] or a [`Source`].
    ids: usize,
    /// The macros of the body in scope. The last one of a name shadows the others.
    local: Vec<Rc<LocalMacro>>,
    /// Whether the tokens are the code of a macro: a call there is not expanded, and all the rules
    /// of its macro are analyzed.
    in_macro: bool,
    /// The macros of the program, each by the [origin](Text::origin) of its text and by its path.
    macros: BTreeMap<(Place, Vec<String>), Rc<ProgramMacro>>,
    /// The macros whose rules were analyzed for the current call outside the code of any macro,
    /// each with the [scopes](Scopes::marks) in which they were.
    analyzed: BTreeSet<(usize, Vec<usize>)>,
    /// The facts so far, each by its place and the functions that it calls: the rules of a macro may
    /// be analyzed more than once.
    recorded: BTreeSet<(Place, Vec<usize>)>,
    facts: Facts,
}

impl Scan<'_> {
    fn new_id(&mut self) -> usize {
        self.ids += 1;
        self.ids
    }

    /// The `{`s of a text with these blocks. What the blocks declare is added to the members.
    fn braces_of(&mut self, blocks: &[syn::Block]) -> HashMap<usize, Brace> {
        let mut braces = Braces {
            starts: HashMap::new(),
            scopes: &mut self.scopes,
            members: &mut self.members,
        };
        for block in blocks {
            braces.visit_block(block);
        }
        braces.starts
    }

    /// Whether a fact at this position of the current text is new, and records that it is there.
    fn is_new(&mut self, place: usize, candidates: &[usize]) -> bool {
        let fact = ((self.text.id, place), candidates.to_vec());
        self.recorded.insert(fact)
    }

    fn record_allocation(&mut self, shown: String, place: usize, line: usize) {
        if self.is_new(place, &[]) {
            self.facts.allocates.push((shown, line));
        }
    }

    fn record_call(&mut self, place: usize, call: Call) {
        if self.is_new(place, &call.candidates) {
            self.facts.calls.push(call);
        }
    }

    fn tokens(&mut self, tokens: TokenStream, lines: Lines) {
        let tokens: Vec<TokenTree> = tokens.into_iter().collect();
        let mut at = 0;
        while at < tokens.len() {
            if let Some((name, rules)) = local_definition(&tokens[at..]) {
                self.define(name, rules, lines);
                at += DEFINITION_LEN;
                continue;
            }
            let (path, end) = match &tokens[at] {
                TokenTree::Group(group) => {
                    let macros = self.local.len();
                    self.group(group, lines);
                    // A `macro_rules!` ends with the `{ .. }` around it. The braces of a macro call
                    // are none around the code that it generates.
                    let is_call = is_punct(at.checked_sub(1).map(|before| &tokens[before]), '!');
                    if group.delimiter() == Delimiter::Brace && !is_call {
                        self.local.truncate(macros);
                    }
                    at += 1;
                    continue;
                }
                TokenTree::Ident(ident) if ident == "use" => {
                    let rest = tokens[at..].iter();
                    at += rest.take_while(|token| !is_punct(Some(token), ';')).count();
                    continue;
                }
                TokenTree::Ident(_) => read_path(&tokens, at),
                // `<Vec<u64>>::new`, in a position where `<` cannot be a comparison.
                TokenTree::Punct(p) if p.as_char() == '<' && starts_value(&tokens, at) => {
                    read_path(&tokens, at)
                }
                _ => {
                    at += 1;
                    continue;
                }
            };
            self.path(&tokens, at, &path, end, lines);
            // Only types appear between `<` and `>`.
            at = end.max(at + 1);
        }
    }

    /// Analyzes the tokens of a group, in the scope that starts at its `{`.
    fn group(&mut self, group: &Group, lines: Lines) {
        let at = group.span_open().byte_range().start;
        let text = Rc::clone(&self.text);
        let brace = text.braces.get(&at);
        match brace.filter(|_| group.delimiter() == Delimiter::Brace) {
            None => self.tokens(group.stream(), lines),
            Some(Brace::Scope(items)) => {
                self.scopes.enter(items, 0);
                self.tokens(group.stream(), lines);
                self.scopes.leave();
            }
            Some(Brace::Members(of)) => {
                let of = self.scopes.resolve_type(of.clone(), self.owner_name());
                let outer = self.owner.replace(of);
                self.tokens(group.stream(), lines);
                self.owner = outer;
            }
        }
    }

    fn owner_name(&self) -> Option<&str> {
        self.owner.as_ref().map(|owner| owner.name.as_str())
    }

    fn path(&mut self, tokens: &[TokenTree], at: usize, path: &[String], end: usize, lines: Lines) {
        let Some(last) = path.last() else { return };
        let place = tokens[at].span().byte_range().start;
        let line = lines.of(&tokens[end - 1]);
        let is_called = matches!(tokens.get(end), Some(TokenTree::Group(group)) if group.delimiter() == Delimiter::Parenthesis);
        let before = at.checked_sub(1).map(|before| &tokens[before]);
        if is_punct(before, '.') && !is_punct(at.checked_sub(2).map(|before| &tokens[before]), '.')
        {
            if is_called {
                let ty = self.text.types.receivers.get(&place).cloned();
                self.method(ty, last, place, line);
            }
            return;
        }
        if let Some(bang) = tokens.get(end)
            && is_punct(Some(bang), '!')
            && !is_punct(tokens.get(end + 1), '=')
        {
            let args = match tokens.get(end + 1) {
                Some(TokenTree::Group(args)) => args.stream(),
                _ => TokenStream::new(),
            };
            let given = self.text.types.given.get(&bang.span().byte_range().start);
            let given = given.unwrap_or(&self.text.variables).clone();
            let is_crate = path.first().is_some_and(|first| first == "crate");
            self.macro_call(&MacroCall {
                path,
                args,
                given,
                span: tokens[at].span(),
                line,
                is_of_metavariable: is_punct(before, '$') && !is_crate,
            });
            return;
        }
        // `fn name(..)` in a body is not a call.
        if matches!(before, Some(TokenTree::Ident(before)) if before == "fn") {
            return;
        }
        // A function passed as a value may be called by the code that receives it.
        let is_value = |token: Option<&TokenTree>| match token {
            None => true,
            Some(TokenTree::Punct(p)) => matches!(p.as_char(), ',' | '=' | ';'),
            Some(_) => false,
        };
        let is_reference =
            path.len() > 1 || is_called || (is_value(before) && is_value(tokens.get(end)));
        if !is_reference || path.len() == 1 && self.text.is_variable(last, place, is_called) {
            return;
        }
        let shown = path.join("::");
        let (found, local) = self.scopes.resolve(path, Namespace::Value).parts();
        let is_of_self = matches!(path, [first, _, ..] if first == "Self");
        let is_local_self = is_of_self && self.owner.as_ref().is_some_and(Ty::is_local);
        if local.is_some() || is_local_self {
            // The code of a function in the body is analyzed where it is written.
            let [of @ .., _] = path else { return };
            let is_of_type = is_local_self || matches!(local, Some(LocalItem::Type));
            if of.is_empty() || !is_of_type {
                return;
            }
            let ty = match &self.owner {
                Some(owner) if is_local_self && of.len() == 1 => owner.clone(),
                _ => self.scopes.resolve_type(written(of.to_vec()), None),
            };
            match self.members.find(&ty, last, &self.bodies.returns) {
                Member::InBody => {}
                Member::Provided(candidates) => self.record_call(
                    place,
                    Call {
                        shown,
                        line,
                        candidates,
                        is_receiver_known: true,
                    },
                ),
                Member::Unknown if method_allocates(last) => {
                    self.record_allocation(shown, place, line);
                }
                Member::Unknown => {}
            }
            return;
        }
        let candidates = self
            .bodies
            .functions(&found, self.owner_name(), &self.bounds);
        let of_type = match path {
            [of @ .., name] if name == "clone" => of.last().map(|ty| (ty, of)),
            _ => None,
        };
        if !candidates.is_empty() {
            let call = Call {
                shown,
                line,
                candidates,
                is_receiver_known: true,
            };
            self.record_call(place, call);
        } else if let Some((ty, of)) = of_type {
            let ty = Ty::named(ty).at(Home::Written(of.to_vec()));
            let ty = self.scopes.resolve_type(ty, self.owner_name());
            self.clone_of(&ty, shown, place, line);
        } else if found.iter().any(|found| self.allocates(found)) {
            self.record_allocation(shown, place, line);
        }
    }

    fn method(&mut self, ty: Option<Ty>, name: &str, place: usize, line: usize) {
        let mut ty = ty.filter(Ty::is_known);
        let shown = format!(".{name}()");
        if let Some(known) = &ty {
            // `Option::cloned` clones the referent of its payload.
            let inside = known.payload().filter(|_| name == "cloned");
            if name == "clone" || inside.is_some() {
                self.clone_of(inside.as_ref().unwrap_or(known), shown, place, line);
                return;
            }
        }
        let mut provided = Vec::new();
        if let Some(local) = ty.as_ref().map(Ty::pointee).filter(|ty| ty.is_local()) {
            match self.members.find(local, name, &self.bodies.returns) {
                Member::InBody => return,
                Member::Provided(candidates) => provided = candidates,
                Member::Unknown => ty = None,
            }
        }
        let ty = ty.as_ref().map(Ty::pointee);
        let candidates = if provided.is_empty() {
            self.bodies.methods(ty, name)
        } else {
            provided
        };
        let is_receiver_known = ty.is_some();
        let call = Call {
            shown,
            line,
            candidates,
            is_receiver_known,
        };
        if is_receiver_known && !call.candidates.is_empty() {
            self.record_call(place, call);
        } else if method_allocates(name)
            || ty.is_some_and(|ty| method_of_std_allocates(&ty.name, name))
        {
            self.record_allocation(call.shown, place, line);
        } else if !call.candidates.is_empty() && !is_std_method_name(name) {
            self.record_call(place, call);
        }
    }

    /// Records the allocation or the calls of a clone, which depend only on the type.
    fn clone_of(&mut self, ty: &Ty, shown: String, place: usize, line: usize) {
        let mut clones = Vec::new();
        if let Some(allocation) =
            self.bodies
                .clone_allocation(&ty.clone().owned(), &mut BTreeSet::new(), &mut clones)
        {
            self.record_allocation(format!("{shown}` of `{allocation}"), place, line);
        } else if !clones.is_empty() {
            let call = Call {
                shown,
                line,
                candidates: clones,
                is_receiver_known: true,
            };
            self.record_call(place, call);
        }
    }

    /// Adds a macro of the body, whose rules are analyzed at each call of it. Which macro a call in
    /// the code of another macro refers to is not always known, so the rules of one that is defined
    /// there are analyzed here.
    fn define(&mut self, name: String, rules: TokenStream, lines: Lines) {
        let source = if self.in_macro {
            self.tokens(rules.clone(), lines);
            None
        } else {
            Some(Source {
                id: self.new_id(),
                text: Rc::clone(&self.text),
                owner: self.owner.clone(),
                bounds: self.bounds.clone(),
                lines,
            })
        };
        self.local.push(Rc::new(LocalMacro {
            name,
            rules,
            source,
        }));
    }

    /// Analyzes what a macro call does. Its arguments are analyzed with the rest of the tokens.
    fn macro_call(&mut self, call: &MacroCall<'_>) {
        let place = call.span.byte_range().start;
        if self.in_macro {
            self.rules_of_call(call, place);
            return;
        }
        let symbols = self.bodies.symbols;
        // What it generates, if that may depend on a `#[cfg(..)]`, or else all its rules.
        let code = symbols.code_of_call(&BodyCall {
            path: call.path,
            args: &call.args,
            module: self.module,
            local: &local_macros(&self.local),
        });
        // Kept until `analyzed` is cleared, which tells the scopes in them by their address.
        let mut sources = Vec::new();
        match code {
            Some(code) => {
                for one in code {
                    sources.extend(self.generated(call, one));
                }
            }
            None => self.rules_of_call(call, place),
        }
        self.analyzed.clear();
        drop(sources);
    }

    /// Analyzes the rules of the macro that a call names.
    fn rules_of_call(&mut self, call: &MacroCall<'_>, place: usize) {
        if call.is_of_metavariable {
            // It may be any macro of the body.
            for one in self.local.clone() {
                self.rules_of_local(&one);
            }
        }
        let mut local = self.local.iter().rev();
        let own = local.find(|one| matches!(call.path, [only] if *only == one.name));
        if let Some(own) = own.cloned() {
            self.rules_of_local(&own);
        } else if let Some(rules) = self.bodies.symbols.macro_rules(call.path, self.module) {
            let Some(one) = self.program_macro(call, rules) else {
                self.unreadable(call);
                return;
            };
            if self.is_to_analyze(one.source.id) {
                // What its `impl`s are for depends on the scopes around the call.
                self.braces_of(&one.blocks);
                self.code_of_macro(one.rules.clone(), &one.source);
            }
        } else if let Some(name @ ("vec" | "format")) = call.path.last().map(String::as_str) {
            self.record_allocation(format!("{name}!"), place, call.line);
        }
    }

    fn rules_of_local(&mut self, one: &LocalMacro) {
        if let Some(source) = &one.source
            && self.is_to_analyze(source.id)
        {
            self.code_of_macro(one.rules.clone(), source);
        }
    }

    /// Whether the rules of this macro are still to be analyzed in the current scopes: in equal
    /// ones, they mean the same. So a macro that calls itself, and one that is called many times,
    /// come to an end.
    fn is_to_analyze(&mut self, id: usize) -> bool {
        let marks = if self.analyzed.len() < MAX_ANALYZED {
            self.scopes.marks()
        } else {
            Vec::new()
        };
        self.analyzed.insert((id, marks))
    }

    /// The [origin](Text::origin) of the code that a call in the current text leads to.
    fn origin_of(&self, call: &MacroCall<'_>) -> Place {
        let own = (self.text.id, call.span.byte_range().start);
        self.text.origin.unwrap_or(own)
    }

    /// The rules of the macro of the program that a call names.
    fn program_macro(
        &mut self,
        call: &MacroCall<'_>,
        rules: &TokenStream,
    ) -> Option<Rc<ProgramMacro>> {
        let key = (self.origin_of(call), call.path.to_vec());
        if let Some(known) = self.macros.get(&key) {
            return Some(Rc::clone(known));
        }
        let rules = as_text(rules)?;
        let mut blocks = Vec::new();
        take_blocks(rules.clone(), &mut blocks);
        let source = self.source_of(call, &blocks, BTreeMap::new());
        let one = Rc::new(ProgramMacro {
            rules,
            blocks,
            source,
        });
        self.macros.insert(key, Rc::clone(&one));
        Some(one)
    }

    /// Records a call of a macro whose code cannot be read: it may allocate.
    fn unreadable(&mut self, call: &MacroCall<'_>) {
        let shown = format!("{}!", call.path.join("::"));
        self.record_allocation(shown, call.span.byte_range().start, call.line);
    }

    /// A text of its own with these blocks, to which a call leads. Only `names` are variables.
    fn source_of(
        &mut self,
        call: &MacroCall<'_>,
        blocks: &[syn::Block],
        names: BTreeMap<usize, NameUse>,
    ) -> Source {
        let id = self.new_id();
        Source {
            id,
            text: Rc::new(Text {
                id,
                origin: Some(self.origin_of(call)),
                types: BodyTypes::of_names(names),
                braces: self.braces_of(blocks),
                variables: Variables::new(),
            }),
            owner: None,
            bounds: HashMap::new(),
            lines: Lines::At(call.line),
        }
    }

    /// Analyzes a piece of the code that a call generates. A token from the current text is a
    /// variable if it is one there: an argument, or a name in the rules of a macro of the body. A
    /// name in the rules of a macro of the program is taken for a variable that is passed to it by
    /// the same name. Returns what the scopes in the piece belong to.
    fn generated(&mut self, call: &MacroCall<'_>, piece: Generated) -> Option<Source> {
        let passed = names_passed(&call.args, &piece);
        let Some(code) = as_text(&piece.code) else {
            self.unreadable(call);
            return None;
        };
        let (mut before, mut after) = (Vec::new(), Vec::new());
        ident_tokens(piece.code, &mut before);
        ident_tokens(code.clone(), &mut after);
        let names = before.into_iter().zip(after).filter_map(|(from, to)| {
            let name = from.to_string();
            // Spans of different texts cannot be joined.
            let certainty = if call.span.join(from.span()).is_some() {
                self.text.variable(&name, from.span().byte_range().start)
            } else {
                let given = call.given.get(&name).copied();
                given.filter(|_| passed.contains(&name))
            };
            let at = to.span().byte_range().start;
            Some((at, NameUse::Variable(certainty?)))
        });
        let names = names.collect();
        let mut blocks = Vec::new();
        take_blocks(code.clone(), &mut blocks);
        let source = self.source_of(call, &blocks, names);
        self.code_of_macro(code, &source);
        Some(source)
    }

    /// Analyzes the code of a macro. The items that it names are resolved in the current scopes.
    fn code_of_macro(&mut self, code: TokenStream, source: &Source) {
        let text = std::mem::replace(&mut self.text, Rc::clone(&source.text));
        let owner = std::mem::replace(&mut self.owner, source.owner.clone());
        let bounds = std::mem::replace(&mut self.bounds, source.bounds.clone());
        let in_macro = std::mem::replace(&mut self.in_macro, true);
        let macros = self.local.len();
        self.tokens(code, source.lines);
        self.local.truncate(macros);
        self.text = text;
        self.owner = owner;
        self.bounds = bounds;
        self.in_macro = in_macro;
    }

    fn allocates(&self, found: &Found) -> bool {
        let [.., ty, name] = found.path.as_slice() else {
            return false;
        };
        // `type Buffer = Vec<u8>;`
        let ty = self
            .bodies
            .symbols
            .resolve_type(Ty::named(ty), &found.module)
            .name;
        matches!(
            (ty.as_str(), name.as_str()),
            ("Box", "new" | "pin")
                | ("Vec" | "String", "new" | "with_capacity" | "from")
                | (
                    "HashMap" | "BTreeMap" | "HashSet" | "BTreeSet",
                    "new" | "with_capacity"
                )
                | ("Rc" | "Arc", "new")
        ) || method_allocates(name)
            || method_of_std_allocates(&ty, name)
    }
}

/// The macros of a body, as [`BodyCall`] takes them.
fn local_macros(all: &[Rc<LocalMacro>]) -> Vec<(&str, &TokenStream)> {
    let all = all.iter();
    all.map(|one| (one.name.as_str(), &one.rules)).collect()
}

/// The code of a macro as a text of its own. Tokens of the rules or of the arguments may be in it
/// more than once: here, each has a position of its own.
///
/// `None`, if the text cannot be read, is not expected. Written as text, tokens that were read from
/// a text are separated as they were there. Only the expansion of a macro puts others next to one
/// another, and it separates a `/` from what follows, which could start a comment.
fn as_text(code: &TokenStream) -> Option<TokenStream> {
    code.to_string().parse().ok()
}

/// Collects the identifiers among some tokens, in order.
fn ident_tokens(tokens: TokenStream, idents: &mut Vec<Ident>) {
    for token in tokens {
        match token {
            TokenTree::Group(group) => ident_tokens(group.stream(), idents),
            TokenTree::Ident(ident) => idents.push(ident),
            _ => {}
        }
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

fn is_punct(token: Option<&TokenTree>, ch: char) -> bool {
    matches!(token, Some(TokenTree::Punct(p)) if p.as_char() == ch)
}

/// Whether an expression can start here: after a value, `<` is a comparison.
fn starts_value(tokens: &[TokenTree], at: usize) -> bool {
    match at.checked_sub(1).map(|before| &tokens[before]) {
        None => true,
        Some(TokenTree::Punct(p)) => !matches!(p.as_char(), ':' | '<' | '?'),
        Some(TokenTree::Ident(ident)) => {
            matches!(
                ident.to_string().as_str(),
                "return" | "in" | "if" | "match" | "while" | "break" | "else"
            )
        }
        Some(TokenTree::Group(group)) => group.delimiter() == Delimiter::Brace,
        Some(TokenTree::Literal(_)) => false,
    }
}

/// The segments of a path and the index where it ends: `a::b::<T>::c`, and `<a::T<U> as Trait>::c`
/// as `T::c`.
fn read_path(tokens: &[TokenTree], from: usize) -> (Vec<String>, usize) {
    let mut path = Vec::new();
    let mut at = from;
    if is_punct(tokens.get(at), '<') {
        let end = skip_angles(tokens, at);
        while let Some(TokenTree::Punct(p)) = tokens.get(at) {
            if !matches!(p.as_char(), '<' | '&') {
                break;
            }
            at += 1;
        }
        if let Some(TokenTree::Ident(_)) = tokens.get(at) {
            path = read_path(tokens, at).0;
        } else {
            // `<[T]>::to_vec`
            path.push("_".to_string());
        }
        at = end;
    } else if let Some(TokenTree::Ident(ident)) = tokens.get(at) {
        path.push(ident.to_string());
        at += 1;
    }
    while is_punct(tokens.get(at), ':') && is_punct(tokens.get(at + 1), ':') {
        match tokens.get(at + 2) {
            Some(TokenTree::Ident(ident)) => {
                path.push(ident.to_string());
                at += 3;
            }
            Some(TokenTree::Punct(p)) if p.as_char() == '<' => at = skip_angles(tokens, at + 2),
            _ => break,
        }
    }
    (path, at)
}

/// The index after the `>` that closes the `<` at `from`.
fn skip_angles(tokens: &[TokenTree], from: usize) -> usize {
    let mut depth = 0usize;
    for (at, token) in tokens.iter().enumerate().skip(from) {
        if is_punct(Some(token), '<') {
            depth += 1;
        } else if is_punct(Some(token), '>') && !is_punct(tokens.get(at.wrapping_sub(1)), '-') {
            depth -= 1;
            if depth == 0 {
                return at + 1;
            }
        }
    }
    tokens.len()
}

/// Collects the `use`s of a body, and the names that its `let`s, loops and closures bind.
pub fn uses_and_names(tokens: TokenStream, uses: &mut Imports, names: &mut BTreeSet<String>) {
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
fn pattern_names(tokens: TokenStream, names: &mut BTreeSet<String>) {
    for token in tokens {
        match token {
            TokenTree::Group(group) => pattern_names(group.stream(), names),
            TokenTree::Ident(ident) => {
                names.insert(ident.to_string());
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
