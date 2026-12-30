//! `#[no_alloc]`: a function that allocates nothing on the heap, itself or through the functions
//! that it calls ([`E0404`](crate::domain::code::RsfxCode::E0404)). An allocating function need
//! not declare it: the bodies of the program are analyzed.
//!
//! A body is analyzed as tokens, so that no form of expression and no argument of a macro is
//! missed. Not followed: the handler of an effect, a closure that is passed in, an operator, and
//! code outside the program other than the names in `allocates` and `method_allocates`.

use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};

use proc_macro2::{Delimiter, TokenStream, TokenTree};

use crate::domain::ast::{Attr, ContractKind, Diagnostic, Effect, Program};
use crate::domain::code::RsfxCode;
use crate::domain::macros::{BodyCall, DEFINITION_LEN, local_definition};
use crate::domain::rule_scope::RuleScope;
use crate::domain::symbols::{
    ARRAY, Found, Imports, Placed, Receiver, SLICE, Symbols, Ty, names_passed, params_of,
};
use crate::domain::types::{ReturnTypes, infer_types};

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
        let mut uses = Imports::default();
        let mut names = BTreeSet::new();
        uses_and_names(tokens.clone(), &mut uses, &mut names);
        let params = params_of(func);
        for param in &params.typed {
            pattern_names(quote::ToTokens::to_token_stream(&param.pat), &mut names);
        }
        let mut bounds = placed.bounds.clone();
        bounds.extend(params.bounds);
        let receivers = infer_types(placed, &uses, self.symbols, &self.returns).receivers;
        let mut scan = Scan {
            bodies: self,
            module: &placed.module,
            owner: placed.owner.as_deref(),
            uses,
            names,
            bounds,
            receivers,
            local: Vec::new(),
            in_macro: false,
            macros: BTreeSet::new(),
            facts: Facts::default(),
        };
        scan.tokens(tokens, Lines::From(func.body_span.line));
        // The `requires` are checked on each call, so they count too.
        for contract in func
            .contracts
            .iter()
            .filter(|c| c.kind == ContractKind::Requires)
        {
            scan.receivers.clear();
            if let Ok(tokens) = contract.expr.parse() {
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

struct Scan<'a> {
    bodies: &'a Bodies<'a>,
    module: &'a str,
    owner: Option<&'a str>,
    /// The `use`s in the body.
    uses: Imports,
    /// The names that the body and its parameters bind.
    names: BTreeSet<String>,
    bounds: HashMap<String, Ty>,
    /// The types of the method receivers, keyed by the position of the method name.
    receivers: BTreeMap<usize, Ty>,
    /// The macros of the body that may lead to a `cfg`: each is analyzed where it is called. The
    /// rules of any other one are analyzed where it is defined, like the code around it.
    local: Vec<(String, TokenStream)>,
    /// Whether the tokens are the code of a macro: a call there is not expanded, and all the rules
    /// of its macro are analyzed.
    in_macro: bool,
    /// The paths of the macros of the program whose rules are being analyzed.
    macros: BTreeSet<Vec<String>>,
    facts: Facts,
}

impl Scan<'_> {
    fn tokens(&mut self, tokens: TokenStream, lines: Lines) {
        let tokens: Vec<TokenTree> = tokens.into_iter().collect();
        let mut at = 0;
        while at < tokens.len() {
            if let Some((name, rules)) = local_definition(&tokens[at..])
                && !self.in_macro
                && self.define(name, rules)
            {
                at += DEFINITION_LEN;
                continue;
            }
            let (path, end) = match &tokens[at] {
                TokenTree::Group(group) => {
                    self.tokens(group.stream(), lines);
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

    fn path(&mut self, tokens: &[TokenTree], at: usize, path: &[String], end: usize, lines: Lines) {
        let Some(last) = path.last() else { return };
        let line = lines.of(&tokens[end - 1]);
        let is_called = matches!(tokens.get(end), Some(TokenTree::Group(group)) if group.delimiter() == Delimiter::Parenthesis);
        let before = at.checked_sub(1).map(|before| &tokens[before]);
        if is_punct(before, '.') && !is_punct(at.checked_sub(2).map(|before| &tokens[before]), '.')
        {
            if is_called {
                let place = tokens[at].span().byte_range().start;
                let ty = match lines {
                    Lines::From(_) => self.receivers.get(&place).cloned(),
                    Lines::At(_) => None,
                };
                self.method(ty, last, line);
            }
            return;
        }
        if is_punct(tokens.get(end), '!') && !is_punct(tokens.get(end + 1), '=') {
            let args = match tokens.get(end + 1) {
                Some(TokenTree::Group(args)) => args.stream(),
                _ => TokenStream::new(),
            };
            self.macro_call(path, last, &args, line);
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
        let is_reference = path.len() > 1
            || is_called
            || (is_value(before) && is_value(tokens.get(end)) && !self.names.contains(last));
        if !is_reference {
            return;
        }
        let found = self.expand(path);
        let candidates = self.bodies.functions(&found, self.owner, &self.bounds);
        let shown = path.join("::");
        let of_type = match path {
            [.., ty, name] if name == "clone" => Some((ty, name)),
            _ => None,
        };
        if !candidates.is_empty() {
            self.facts.calls.push(Call {
                shown,
                line,
                candidates,
                is_receiver_known: true,
            });
        } else if let Some((ty, _)) = of_type {
            let ty = match (ty.as_str(), self.owner) {
                ("Self", Some(owner)) => owner,
                (ty, _) => ty,
            };
            let ty = self.bodies.symbols.resolve_type(Ty::named(ty), self.module);
            self.clone_of(&ty, shown, line);
        } else if found.iter().any(|found| self.allocates(found)) {
            self.facts.allocates.push((shown, line));
        }
    }

    fn method(&mut self, ty: Option<Ty>, name: &str, line: usize) {
        let ty = ty.filter(Ty::is_known);
        if let Some(ty) = &ty {
            // `Option::cloned` clones the referent of its payload.
            let inside = ty.payload().filter(|_| name == "cloned");
            if name == "clone" || inside.is_some() {
                self.clone_of(inside.as_ref().unwrap_or(ty), format!(".{name}()"), line);
                return;
            }
        }
        let candidates = self.bodies.methods(ty.as_ref().map(Ty::pointee), name);
        if ty.is_some() && !candidates.is_empty() {
            let shown = format!(".{name}()");
            self.facts.calls.push(Call {
                shown,
                line,
                candidates,
                is_receiver_known: true,
            });
        } else if method_allocates(name)
            || ty
                .as_ref()
                .is_some_and(|ty| method_of_std_allocates(&ty.pointee().name, name))
        {
            self.facts.allocates.push((format!(".{name}()"), line));
        } else if !candidates.is_empty() && !is_std_method_name(name) {
            let shown = format!(".{name}()");
            self.facts.calls.push(Call {
                shown,
                line,
                candidates,
                is_receiver_known: false,
            });
        }
    }

    /// Records the allocation or the calls of a clone, which depend only on the type.
    fn clone_of(&mut self, ty: &Ty, shown: String, line: usize) {
        let mut clones = Vec::new();
        if let Some(allocation) =
            self.bodies
                .clone_allocation(&ty.clone().owned(), &mut BTreeSet::new(), &mut clones)
        {
            self.facts
                .allocates
                .push((format!("{shown}` of `{allocation}"), line));
        } else if !clones.is_empty() {
            self.facts.calls.push(Call {
                shown,
                line,
                candidates: clones,
                is_receiver_known: true,
            });
        }
    }

    /// Adds a macro of the body. Returns whether it is analyzed where it is called.
    fn define(&mut self, name: String, rules: TokenStream) -> bool {
        // It shadows an earlier one of its name.
        self.local.retain(|(other, _)| *other != name);
        let local = local_macros(&self.local);
        let may_reach_cfg = self.bodies.symbols.may_reach_cfg(&BodyCall {
            path: &[],
            args: &rules,
            module: self.module,
            local: &local,
        });
        if may_reach_cfg {
            self.local.push((name, rules));
        }
        may_reach_cfg
    }

    /// Analyzes what a macro call does. Its arguments are analyzed with the rest of the tokens.
    fn macro_call(&mut self, path: &[String], name: &str, args: &TokenStream, line: usize) {
        let symbols = self.bodies.symbols;
        let mut local = self.local.iter();
        let own = local.find(|(name, _)| matches!(path, [only] if only == name));
        let own = own.map(|(_, rules)| rules);
        let Some(rules) = own.or_else(|| symbols.macro_rules(path, self.module)) else {
            if matches!(name, "vec" | "format") {
                self.facts.allocates.push((format!("{name}!"), line));
            }
            return;
        };
        let rules = rules.clone();
        // What it generates, if that may depend on a `#[cfg(..)]`, or else all its rules.
        let code = match self.in_macro {
            true => None,
            false => symbols.code_of_call(&BodyCall {
                path,
                args,
                module: self.module,
                local: &local_macros(&self.local),
            }),
        };
        if let Some(code) = code {
            for one in code {
                // The names of this body are in scope only in the arguments.
                let mut names = names_passed(args, &one);
                names.retain(|name| self.names.contains(name));
                self.code_of_macro(one.code, names, line);
            }
        } else if self.macros.insert(path.to_vec()) {
            self.code_of_macro(rules, BTreeSet::new(), line);
            // Removed so that each call is analyzed; a recursive call inside it is skipped.
            self.macros.remove(path);
        }
    }

    /// Analyzes the code of a macro that is called on this line. Of the names of this body, only
    /// `names` are in scope there.
    fn code_of_macro(&mut self, code: TokenStream, names: BTreeSet<String>, line: usize) {
        let mut inside = Scan {
            bodies: self.bodies,
            // Names in the code are resolved where the macro is called.
            module: self.module,
            owner: None,
            uses: Imports::default(),
            names,
            bounds: HashMap::new(),
            receivers: BTreeMap::new(),
            local: Vec::new(),
            in_macro: true,
            macros: self.macros.clone(),
            facts: Facts::default(),
        };
        inside.tokens(code, Lines::At(line));
        let facts = inside.facts;
        self.facts.allocates.extend(facts.allocates);
        self.facts.calls.extend(facts.calls);
    }

    fn expand(&self, path: &[String]) -> Vec<Found> {
        self.bodies
            .symbols
            .expand_with(path, self.module, &self.uses)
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
fn local_macros(all: &[(String, TokenStream)]) -> Vec<(&str, &TokenStream)> {
    let all = all.iter();
    all.map(|(name, rules)| (name.as_str(), rules)).collect()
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
