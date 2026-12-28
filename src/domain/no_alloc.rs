//! `#[no_alloc]`: a function that allocates nothing on the heap, by itself or through what it
//! calls (`E0404`). Who allocates need not say so: the bodies of the program are read.
//!
//! A body is read as tokens, so that no form of expression and no argument of a macro is left
//! out. Not followed: a handler behind its effect, a closure that is handed in, an operator, and
//! what is not of the program beyond the names in `allocates` and `method_allocates`.

use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};

use proc_macro2::{Delimiter, TokenStream, TokenTree};

use crate::domain::ast::{Attr, ContractKind, Diagnostic, Effect, FnDecl, Item, Program};
use crate::domain::macros::expanded;
use crate::domain::symbols::{
    ARRAY, Found, Imports, Placed, Receiver, SLICE, Symbols, Ty, params_of, submodule,
};
use crate::domain::types::{Place, Returns, read};

pub fn check_no_alloc(program: &Program, symbols: &Symbols, diagnostics: &mut Vec<Diagnostic>) {
    let mut modules = BTreeSet::new();
    marked_modules(program, "", false, &mut modules);
    if modules.is_empty() && !has_marked(program) {
        return;
    }
    // What macros make is read here only: the other checks say where they cannot follow one.
    let program = &expanded(program, symbols);
    let symbols = &Symbols::of(program);
    let (code, _) = symbols.code_of(program);
    let returns = ProgramReturns::new(code, symbols);
    let marked: Vec<bool> = returns
        .iter_placed()
        .map(|placed| modules.contains(&placed.module) || is_marked(&placed.func))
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

fn is_marked(func: &FnDecl) -> bool {
    func.attrs.iter().any(Attr::is_no_alloc)
}

fn has_marked(program: &Program) -> bool {
    program.items.iter().any(|item| match item {
        Item::Function(func) => is_marked(func),
        Item::ImplBlock(block) => block.methods.iter().any(is_marked),
        Item::ModInline { program, .. } => has_marked(program),
        _ => false,
    })
}

fn marked_modules(program: &Program, module: &str, marked: bool, out: &mut BTreeSet<String>) {
    if marked {
        out.insert(module.to_string());
    }
    for item in &program.items {
        if let Item::ModInline {
            name,
            contract,
            program,
            ..
        } = item
        {
            marked_modules(
                program,
                &submodule(module, name),
                marked || contract.no_alloc,
                out,
            );
        }
    }
}

/// Shared [`Returns`] implementation resolving function and method return types across a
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

    /// The functions a path may name: those of the first place it leads to that has any.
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
                let ty = self.symbols.settle(ty, &place.module);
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

    /// The methods a call on a value may mean.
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

    /// What all of these functions give back, where it is the same.
    fn what_they_give(&self, all: &[usize], on: Option<&Ty>) -> Option<Ty> {
        let mut each = all
            .iter()
            .map(|at| self.symbols.full_return(&self.entries[*at].placed, on));
        let first = each.next()??;
        each.all(|other| other.as_ref() == Some(&first))
            .then_some(first)
    }
}

impl Returns for ProgramReturns<'_> {
    fn of_path(
        &self,
        found: &[Found],
        owner: Option<&str>,
        bounds: &HashMap<String, Ty>,
    ) -> Option<Ty> {
        self.what_they_give(&self.functions(found, owner, bounds), None)
    }

    fn of_method(&self, on: &Ty, name: &str) -> Option<Ty> {
        self.what_they_give(&self.methods(Some(on), name), Some(on))
    }
}

struct Bodies<'a> {
    returns: ProgramReturns<'a>,
    /// It is checked itself, so who calls it need not look into it.
    marked: Vec<bool>,
    facts: Vec<OnceCell<Facts>>,
    symbols: &'a Symbols,
}

/// What a body does, by itself and through others.
#[derive(Default)]
struct Facts {
    allocates: Vec<(String, usize)>,
    calls: Vec<Call>,
}

struct Call {
    shown: String,
    line: usize,
    /// The functions it may be, by their place among the nodes.
    may_be: Vec<usize>,
    /// Whether the type of the value is known: without it, any method of the name may be meant.
    is_sure: bool,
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
        let mut say = |what: String, line: usize| {
            let message = format!("function `{}` is marked `#[no_alloc]` {what}", func.name);
            diagnostics.push(Diagnostic::new("E0404", message, line).in_file(file));
        };
        if func.effects.contains(&Effect::Alloc) {
            say("but declares `Alloc` effect".to_string(), func.span.line);
        }
        let facts = self.facts(at);
        for (what, line) in &facts.allocates {
            say(
                format!("and cannot perform heap allocation `{what}`"),
                *line,
            );
        }
        for call in &facts.calls {
            if let Some(way) = self.way_to_heap(&call.may_be) {
                let may = if call.is_sure {
                    ""
                } else {
                    " (the type of the value is not known here, and one of the methods of that name does)"
                };
                say(
                    format!(
                        "and cannot call `{}`, which allocates: {way}{may}",
                        call.shown
                    ),
                    call.line,
                );
            }
        }
    }

    /// The shortest way from one of these functions to an allocation, in words.
    fn way_to_heap(&self, from: &[usize]) -> Option<String> {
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
            let end = if placed.func.effects.contains(&Effect::Alloc) {
                Some(format!(
                    "declares `Alloc` ({})",
                    place(placed.func.span.line)
                ))
            } else {
                facts
                    .allocates
                    .first()
                    .map(|(what, line)| format!("`{what}` ({})", place(*line)))
            };
            if let Some(end) = end {
                let mut way = vec![end];
                let mut step = Some(at);
                while let Some(at) = step {
                    way.push(format!("`{}`", self.name(at)));
                    step = before[&at];
                }
                way.reverse();
                return Some(way.join(" -> "));
            }
            for to in facts.calls.iter().flat_map(|call| &call.may_be) {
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
        let place = Place {
            func,
            module: &placed.module,
            owner: placed.owner.as_deref(),
            uses: &uses,
            bounds: &bounds,
        };
        let receivers = read(place, self.symbols, &self.returns).receivers;
        let mut scan = Scan {
            bodies: self,
            module: &placed.module,
            owner: placed.owner.as_deref(),
            uses,
            names,
            bounds,
            receivers,
            macros: BTreeSet::new(),
            facts: Facts::default(),
        };
        scan.tokens(tokens, Lines::From(func.body_span.line));
        // What it requires is checked each time it is called.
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

    /// The functions a path may name: those of the first place it leads to that has any.
    fn functions(
        &self,
        found: &[Found],
        owner: Option<&str>,
        bounds: &HashMap<String, Ty>,
    ) -> Vec<usize> {
        self.returns.functions(found, owner, bounds)
    }

    /// The methods a call on a value may mean.
    fn methods(&self, ty: Option<&Ty>, name: &str) -> Vec<usize> {
        self.returns.methods(ty, name)
    }

    /// What a clone of a value of this type allocates for: the type itself, or the field that
    /// holds such a one. The `clone`s of the program it calls go to `calls`.
    fn held_by(
        &self,
        ty: &Ty,
        seen: &mut BTreeSet<String>,
        calls: &mut Vec<usize>,
    ) -> Option<String> {
        // Of a reference that is held, only the reference is cloned.
        if ty.by_ref {
            return None;
        }
        let name = ty.name.as_str();
        if !self.symbols.types.contains(name) {
            return if ty.is_wrapper() || ty.is_tuple() || name == ARRAY {
                ty.args.iter().find_map(|ty| self.held_by(ty, seen, calls))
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
        let ways = self
            .symbols
            .ways(ty)
            .into_iter()
            .flatten()
            .map(|(way, _)| format!("{name}::{way}"));
        for owner in std::iter::once(name.to_string()).chain(ways) {
            for field in self.symbols.fields_of(&owner) {
                let ty = self.symbols.full_field(&owner, field, Some(ty));
                if let Some(what) = ty.and_then(|ty| self.held_by(&ty, seen, calls)) {
                    return Some(format!("{owner}.{field}: {what}"));
                }
            }
        }
        None
    }
}

/// Whether it is a function of this type, or of an `impl` of this trait. What stands behind an
/// effect is not looked at: which handler it is, is said elsewhere.
fn of_placed(placed: &Placed<'_>, owner: &str) -> bool {
    placed.owner.as_deref() == Some(owner)
        || (placed.handles.is_none() && placed.trait_name.as_deref() == Some(owner))
}

/// Which line of the source a token is on.
#[derive(Clone, Copy)]
enum Lines {
    /// The text starts on this one.
    From(usize),
    /// All of it counts as this one: a macro, where it is called.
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
    /// What the body and its parameters give a name to.
    names: BTreeSet<String>,
    bounds: HashMap<String, Ty>,
    /// What methods are called on, by the place of the method's name.
    receivers: BTreeMap<usize, Ty>,
    /// The macros of the program that were read already.
    macros: BTreeSet<String>,
    facts: Facts,
}

impl Scan<'_> {
    fn tokens(&mut self, tokens: TokenStream, lines: Lines) {
        let tokens: Vec<TokenTree> = tokens.into_iter().collect();
        let mut at = 0;
        while at < tokens.len() {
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
                // `<Vec<u64>>::new`, where no comparison can stand.
                TokenTree::Punct(p) if p.as_char() == '<' && starts_value(&tokens, at) => {
                    read_path(&tokens, at)
                }
                _ => {
                    at += 1;
                    continue;
                }
            };
            self.path(&tokens, at, &path, end, lines);
            // What stands between `<` and `>` is types.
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
            self.macro_call(last, line);
            return;
        }
        // `fn name(..)` in a body is no call.
        if matches!(before, Some(TokenTree::Ident(before)) if before == "fn") {
            return;
        }
        // A function that is handed on is called by who takes it.
        let is_value = |token: Option<&TokenTree>| match token {
            None => true,
            Some(TokenTree::Punct(p)) => matches!(p.as_char(), ',' | '=' | ';'),
            Some(_) => false,
        };
        let is_known = path.len() > 1
            || is_called
            || (is_value(before) && is_value(tokens.get(end)) && !self.names.contains(last));
        if !is_known {
            return;
        }
        let found = self.expand(path);
        let may_be = self.bodies.functions(&found, self.owner, &self.bounds);
        let shown = path.join("::");
        let of_type = match path {
            [.., ty, name] if name == "clone" => Some((ty, name)),
            _ => None,
        };
        if !may_be.is_empty() {
            self.facts.calls.push(Call {
                shown,
                line,
                may_be,
                is_sure: true,
            });
        } else if let Some((ty, _)) = of_type {
            let ty = match (ty.as_str(), self.owner) {
                ("Self", Some(owner)) => owner,
                (ty, _) => ty,
            };
            let ty = self.bodies.symbols.settle(Ty::named(ty), self.module);
            self.clone_of(&ty, shown, line);
        } else if found.iter().any(|found| self.allocates(found)) {
            self.facts.allocates.push((shown, line));
        }
    }

    fn method(&mut self, ty: Option<Ty>, name: &str, line: usize) {
        let ty = ty.filter(Ty::is_known);
        if let Some(ty) = &ty {
            // `Option::cloned` clones what it refers to.
            let inside = ty.payload().filter(|_| name == "cloned");
            if name == "clone" || inside.is_some() {
                self.clone_of(inside.as_ref().unwrap_or(ty), format!(".{name}()"), line);
                return;
            }
        }
        let may_be = self.bodies.methods(ty.as_ref().map(Ty::pointee), name);
        if ty.is_some() && !may_be.is_empty() {
            let shown = format!(".{name}()");
            self.facts.calls.push(Call {
                shown,
                line,
                may_be,
                is_sure: true,
            });
        } else if method_allocates(name)
            || ty
                .as_ref()
                .is_some_and(|ty| method_of_std_allocates(&ty.pointee().name, name))
        {
            self.facts.allocates.push((format!(".{name}()"), line));
        } else if !may_be.is_empty() && !is_everywhere(name) {
            let shown = format!(".{name}()");
            self.facts.calls.push(Call {
                shown,
                line,
                may_be,
                is_sure: false,
            });
        }
    }

    /// What cloning a value does is known by its type alone.
    fn clone_of(&mut self, ty: &Ty, shown: String, line: usize) {
        let mut may_be = Vec::new();
        if let Some(what) =
            self.bodies
                .held_by(&ty.clone().owned(), &mut BTreeSet::new(), &mut may_be)
        {
            self.facts
                .allocates
                .push((format!("{shown}` of `{what}"), line));
        } else if !may_be.is_empty() {
            self.facts.calls.push(Call {
                shown,
                line,
                may_be,
                is_sure: true,
            });
        }
    }

    /// Its arguments are read with the rest; here is what it does with them.
    fn macro_call(&mut self, name: &str, line: usize) {
        if let Some((module, tokens)) = self.bodies.symbols.macro_rules(name) {
            if self.macros.insert(name.to_string()) {
                let mut inside = Scan {
                    bodies: self.bodies,
                    module,
                    owner: None,
                    uses: Imports::default(),
                    names: BTreeSet::new(),
                    bounds: HashMap::new(),
                    receivers: BTreeMap::new(),
                    macros: self.macros.clone(),
                    facts: Facts::default(),
                };
                inside.tokens(tokens.clone(), Lines::At(line));
                let facts = inside.facts;
                self.facts.allocates.extend(facts.allocates);
                self.facts.calls.extend(facts.calls);
                // Once for each call of it, and once inside itself.
                self.macros.remove(name);
            }
        } else if matches!(name, "vec" | "format") {
            self.facts.allocates.push((format!("{name}!"), line));
        }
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
            .settle(Ty::named(ty), &found.module)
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

/// The types of the standard library whose clone is a new piece of the heap (`Rc` and `Arc` only
/// count).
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

/// Methods whose names say too little: they count on these types alone.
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
            // The stable ones: `sort_unstable` needs no room.
            | "sort" | "sort_by" | "sort_by_key" | "sort_by_cached_key"
    )
}

/// Methods of slices, texts, numbers, options and iterators. On a value whose type is not known
/// they are taken for those: any program has a `get` of its own somewhere.
fn is_everywhere(name: &str) -> bool {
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

/// Whether a value starts here: after a value, `<` compares.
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

/// The names of a path and where it ends: `a::b::<T>::c`, and `<a::T<U> as Trait>::c` as `T::c`.
fn read_path(tokens: &[TokenTree], from: usize) -> (Vec<String>, usize) {
    let mut path = Vec::new();
    let mut at = from;
    if is_punct(tokens.get(at), '<') {
        let end = after_angles(tokens, at);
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
            Some(TokenTree::Punct(p)) if p.as_char() == '<' => at = after_angles(tokens, at + 2),
            _ => break,
        }
    }
    (path, at)
}

/// Behind the `>` of the `<` that stands here.
fn after_angles(tokens: &[TokenTree], from: usize) -> usize {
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

/// The `use`s of a body, and the names its `let`s, loops and closures give.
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

/// Every name in a pattern that is not of a type or a constant.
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
            diags.iter().all(|d| d.code == "E0404"),
            "unexpected diagnostics: {diags:?}"
        );
        assert!(
            diags.len() >= 2,
            "expected E0404 for vec! and Alloc effect/call, got {diags:?}"
        );
    }

    /// What is said of `hot`, which is `#[no_alloc]` and has this body.
    fn said(body: &str) -> Vec<String> {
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
        for (body, what) in [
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
            // Through what it calls.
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
            // Through closures, patterns and places in a container.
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
                "the type of the value is not known here",
            ),
        ] {
            let said = said(body);
            assert!(
                said.len() == 1 && said[0].starts_with("E0404") && said[0].contains(what),
                "{body}: {said:?}"
            );
        }
    }

    #[test]
    fn what_allocates_nothing_is_left_alone() {
        for body in [
            "far::plain(n); round(n);",
            // Its own `push`, on its own type.
            "ring.push(n); ring.read(); Ring::own();",
            "let _ = NAME.as_bytes().get(1);",
            "ring.area(); shape.twice(); any.twice();",
            "twice!(n);",
            "n.clone(); text.clone(); point.clone(); cheap.clone(); of_n.clone(); any.clone();",
            // Only counted, or only the reference.
            "shared.clone(); Arc::clone(&shared); seen.clone(); maybe.clone();",
            "v.iter().map(|n| n.clone()).max(); for n in v.iter() { n.clone(); } v[0].clone();",
            "if let Some((n, _)) = pairs.first() { n.clone(); } map.iter().for_each(|(k, _)| drop(k.clone()));",
            "names.iter().map(|name| name.as_str()).map(|name| name.clone()).max();",
            // The name of the outer one stands for something else inside.
            "let name = n; names.iter().for_each(|_| drop(name.clone()));",
            "v.sort_unstable(); v.len(); map.get(&n); v.swap(0, 1); v.pop();",
            // It is said where that function stands.
            "checked(n);",
            // A name is no call.
            "let deep = n; f(deep); let _ = deep < n && n > 1;",
            "let push = n; let _ = push + 1;",
            // What a handler does, and what is handed in, is of who gives it.
            "Store::put(n); f(n);",
            "assert!(n != 1, \"vec![1]\"); let _ = |vec: u64| vec != 1;",
        ] {
            assert_eq!(said(body), Vec::<String>::new(), "{body}");
        }
    }

    #[test]
    fn a_type_that_a_macro_makes_is_known() {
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
        let said: Vec<(usize, bool)> = diags
            .iter()
            .map(|d| {
                (
                    d.line,
                    d.message.contains("String`") || d.message.contains("format!"),
                )
            })
            .collect();
        assert_eq!(
            said,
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
        let found: Vec<(&str, usize)> = diags.iter().map(|d| (d.code.as_str(), d.line)).collect();
        assert_eq!(found, [("E0404", 5), ("E0404", 8)], "{diags:?}");
    }
}
