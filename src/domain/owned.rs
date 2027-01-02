//! `#[owns(Root, Type, ..)]` on a `mod`: the types of an aggregate, of which only that module, and
//! its nested modules, may construct any but the root.
//!
//! ```text
//! #[owns(..)] --> check_ownership_graphs --> Owners: the declaration of each owned type, with the
//!                   |                        modules that own it
//!                   +--> E0406
//! all the code of the program --> names::read --> Constructions: each path in an expression
//!                                   --> Scopes::constructed: the declaration of the type of the
//!                                       value that it makes, in Owners --> E0405
//! ```
//!
//! ## What constructs a value
//!
//! ```text
//! T { .. }, T(..), T           a struct, by its literal, its constructor or its name
//! map(T)                       a tuple struct: its constructor, passed on as a function
//! E::V { .. }, E::V(..), E::V  an enum, by any of its variants
//! Self { .. }                  the type of the `impl`
//! ```
//!
//! A type is told by its declaration, whatever a `use` or a `type` calls it. A type of the same name
//! in another module or in a function body is another type.
//!
//! These do not construct a value: a pattern, the left side of an assignment, a function of the type
//! (`T::new(..)`), and a unit variant or a unit struct that is only compared: an operand of `==` or
//! `!=`, or one of the two values of `assert_eq!` and the like.
//!
//! Checked is all the code of the program: the bodies of functions and methods, with or without an
//! ABI, in an `impl` of a trait and in a trait, the values of a `const` and a `static`, also in
//! `thread_local!`, the contracts, and the expressions in types and in the discriminants of an
//! `enum`. The code that a macro of the program generates counts as written at the call: all of this
//! is read with it in the place of the call
//! ([`ExpandedBody`](crate::domain::expanded_body::ExpandedBody)), or as a text of its own
//! ([`call_code`](crate::domain::call_code)). The message names the macro for code in its rules.
//!
//! ## Diagnostics
//!
//! - [`E0405`](crate::domain::code::RsfxCode::E0405): fix by calling a function of the module that
//!   owns the type.
//! - [`E0406`](crate::domain::code::RsfxCode::E0406): fix by naming one root, and the types that it
//!   contains.
//!
//! ## Limitations
//!
//! Not checked are the arguments of a macro of another crate, which may use them as a pattern, and
//! the code of a macro of the program that `rsfx` cannot expand.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use proc_macro2::Span;
use quote::ToTokens;
use syn::spanned::Spanned;
use syn::visit::{self, Visit};

use crate::domain::ast::{Diagnostic, FnDecl, Item, Program};
use crate::domain::callees::{Callees, Known};
use crate::domain::changes::in_impl;
use crate::domain::code::RsfxCode;
use crate::domain::expanded_body::{Code, CodeOfFn, LinesInFile, Location, SourcePlace, TextKind};
use crate::domain::members::{Environment, Members};
use crate::domain::names::{self, Context, Name, Role};
use crate::domain::scopes::{Construction, Scopes};
use crate::domain::symbols::{
    Home, Imports, Open, Placed, Symbols, Ty, contracts_with_args, head_of, is_within, macro_at,
    names_of, params_of, submodule,
};
use crate::domain::types::{
    Around, Asking, BodyTypes, Passed, Returns, infer_call, infer_expanded,
};
use crate::domain::word::Word;

/// The declaration of a type: its module and its name.
type Key = (String, Word);

/// The modules that own each type. Several may own one: each of them may construct it.
type Owners = BTreeMap<Key, BTreeSet<String>>;

/// Enforces `#[owns(..)]` on an expanded program.
pub(crate) fn check_owned(callees: &Callees<'_>, diagnostics: &mut Vec<Diagnostic>) {
    let (program, symbols) = (callees.program(), callees.symbols());
    let mut owners = Owners::new();
    check_ownership_graphs(
        program,
        "",
        program.file.as_deref(),
        symbols,
        &mut owners,
        diagnostics,
    );
    if owners.is_empty() {
        return;
    }
    let (code, _) = symbols.code_of(program);
    let returns = Returns::Callees(Asking::new(callees, Known::All));
    // The contracts are read with their function, which tells what the parameters are.
    for placed in code.iter().filter(|placed| !placed.is_contract) {
        check_code(placed, &owners, symbols, returns, diagnostics);
    }
    check_declarations(program, "", &owners, symbols, returns, diagnostics);
}

// ---- the attribute ----

/// The names in an `#[owns(..)]`, each with the declaration that it refers to (`None`: none that is
/// known).
struct Listed<'a> {
    symbols: &'a Symbols,
    module: &'a str,
    names: BTreeMap<&'a Word, Option<Key>>,
}

impl<'a> Listed<'a> {
    fn new(owns: &'a BTreeSet<Word>, module: &'a str, symbols: &'a Symbols) -> Self {
        let mut listed = Self {
            symbols,
            module,
            names: BTreeMap::new(),
        };
        for name in owns {
            let path: Vec<Word> = name.written().split("::").map(Word::from_source).collect();
            let key = listed.key_of(&path);
            listed.names.insert(name, key);
        }
        listed
    }

    /// The declaration that a path written in the module refers to.
    fn key_of(&self, path: &[Word]) -> Option<Key> {
        match self.symbols.home_of(path, self.module, &Imports::default()) {
            Home::Own { module, name } => Some((module, name)),
            _ => None,
        }
    }

    /// The listed names of the type that a path refers to. Where neither is resolved, the last name
    /// of the path decides.
    fn named_by(&self, path: &[Word]) -> impl Iterator<Item = &'a Word> {
        let key = self.key_of(path);
        let last = path.last();
        let names = self.names.iter().filter(move |(name, known)| match known {
            Some(_) => **known == key,
            None => key.is_none() && last.is_some_and(|last| last == **name),
        });
        names.map(|(name, _)| *name)
    }
}

/// Checks that each `#[owns(..)]` forms a DAG with one root, and adds the other types to `owners`.
fn check_ownership_graphs(
    program: &Program,
    parent_path: &str,
    within_file: Option<&str>,
    symbols: &Symbols,
    owners: &mut Owners,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let file = program.file.as_deref().or(within_file);
    for item in &program.items {
        let Item::ModInline {
            name,
            contract,
            program: sub,
            span,
            ..
        } = item
        else {
            continue;
        };
        let mod_path = submodule(parent_path, name.key());
        let sub_file = sub.file.as_deref().or(file);

        if let Some(owns) = &contract.owns
            && !owns.is_empty()
        {
            let listed = Listed::new(owns, &mod_path, symbols);
            match root_of(sub, &listed) {
                Ok(root) => {
                    let root_key = &listed.names[root];
                    for key in listed.names.values().filter(|key| *key != root_key) {
                        let Some(key) = key else { continue };
                        let modules = owners.entry(key.clone()).or_default();
                        modules.insert(mod_path.clone());
                    }
                }
                Err(problem) => {
                    let message = format!("module `{mod_path}` {problem}");
                    let diagnostic = Diagnostic::new(RsfxCode::E0406, message, span.line);
                    diagnostics.push(diagnostic.in_file(sub_file));
                }
            }
        }

        check_ownership_graphs(sub, &mod_path, sub_file, symbols, owners, diagnostics);
    }
}

/// The aggregate root among the listed names, or why there is not exactly one.
fn root_of<'a>(program: &Program, listed: &Listed<'a>) -> Result<&'a Word, String> {
    let edges = extract_ownership_edges(program, listed);
    if let Some(cycle) = find_ownership_cycle(listed, &edges) {
        return Err(format!(
            "has cyclic `#[owns(...)]` ownership: {}",
            cycle
                .iter()
                .map(|name| name.written())
                .collect::<Vec<_>>()
                .join(" -> ")
        ));
    }
    let contained: BTreeSet<&Word> = edges.values().flatten().copied().collect();
    let names = listed.names.keys().copied();
    let roots: Vec<&Word> = names.filter(|name| !contained.contains(name)).collect();
    match roots.as_slice() {
        [root] => Ok(root),
        _ => Err(format!(
            "must have exactly one aggregate root in `#[owns(...)]`, found {} ({})",
            roots.len(),
            roots
                .iter()
                .map(|name| name.written())
                .collect::<Vec<_>>()
                .join(", ")
        )),
    }
}

/// Which listed types the fields of each listed type contain.
type Edges<'a> = BTreeMap<&'a Word, BTreeSet<&'a Word>>;

fn extract_ownership_edges<'a>(program: &Program, listed: &Listed<'a>) -> Edges<'a> {
    let mut edges = Edges::new();
    for item in &program.items {
        let raw = match item {
            Item::RawRust { text, .. } => text.as_str(),
            Item::LinearStruct(decl, _) => decl.raw_struct.as_str(),
            _ => continue,
        };
        // The expansion of a macro may be several items.
        let Ok(parsed) = syn::parse_str::<syn::File>(raw) else {
            continue;
        };
        for item in parsed.items {
            let (owner, generics, fields) = match item {
                syn::Item::Struct(s) => (s.ident, s.generics, vec![s.fields]),
                syn::Item::Enum(e) => {
                    let variants = e.variants.into_iter();
                    let fields = variants.map(|variant| variant.fields).collect();
                    (e.ident, e.generics, fields)
                }
                _ => continue,
            };
            let params: Vec<Word> = generics
                .type_params()
                .map(|param| Word::of(&param.ident))
                .collect();
            let mut targets = BTreeSet::new();
            for field in fields.iter().flatten() {
                collect_owned_type_refs(&field.ty, listed, &params, &mut targets);
            }
            for owner in listed.named_by(&[Word::of(&owner)]) {
                edges.entry(owner).or_default().extend(&targets);
            }
        }
    }
    edges
}

/// Adds the listed types in the type of a field. `params` are the type parameters of its struct.
fn collect_owned_type_refs<'a>(
    ty: &syn::Type,
    listed: &Listed<'a>,
    params: &[Word],
    out: &mut BTreeSet<&'a Word>,
) {
    match ty {
        syn::Type::Path(tp) => {
            let path = names_of(&tp.path);
            let is_param = matches!(path.as_slice(), [name] if params.contains(name));
            if !is_param {
                out.extend(listed.named_by(&path));
            }
            if let Some(last) = tp.path.segments.last()
                && let syn::PathArguments::AngleBracketed(args) = &last.arguments
            {
                for arg in &args.args {
                    if let syn::GenericArgument::Type(inner) = arg {
                        collect_owned_type_refs(inner, listed, params, out);
                    }
                }
            }
        }
        syn::Type::Tuple(t) => {
            for elem in &t.elems {
                collect_owned_type_refs(elem, listed, params, out);
            }
        }
        syn::Type::Array(a) => collect_owned_type_refs(&a.elem, listed, params, out),
        syn::Type::Slice(s) => collect_owned_type_refs(&s.elem, listed, params, out),
        syn::Type::Paren(p) => collect_owned_type_refs(&p.elem, listed, params, out),
        syn::Type::Group(g) => collect_owned_type_refs(&g.elem, listed, params, out),
        _ => {}
    }
}

fn find_ownership_cycle<'a>(listed: &Listed<'a>, edges: &Edges<'a>) -> Option<Vec<&'a Word>> {
    // 0 = unvisited, 1 = visiting, 2 = done
    let mut color: BTreeMap<&Word, u8> = listed.names.keys().map(|name| (*name, 0)).collect();
    let mut stack = Vec::new();
    for start in listed.names.keys().copied() {
        if color[start] == 0
            && let Some(cycle) = dfs_cycle(start, edges, &mut color, &mut stack)
        {
            return Some(cycle);
        }
    }
    None
}

fn dfs_cycle<'a>(
    node: &'a Word,
    edges: &Edges<'a>,
    color: &mut BTreeMap<&'a Word, u8>,
    stack: &mut Vec<&'a Word>,
) -> Option<Vec<&'a Word>> {
    color.insert(node, 1);
    stack.push(node);
    for next in edges.get(node).into_iter().flatten().copied() {
        match color.get(next).copied().unwrap_or(0) {
            1 => {
                let pos = stack.iter().position(|&n| n == next).unwrap_or(0);
                let mut cycle = stack[pos..].to_vec();
                cycle.push(next);
                return Some(cycle);
            }
            0 => {
                if let Some(cycle) = dfs_cycle(next, edges, color, stack) {
                    return Some(cycle);
                }
            }
            _ => {}
        }
    }
    stack.pop();
    color.insert(node, 2);
    None
}

// ---- the code ----

/// Checks the body of a function, or the value of a `const` or a `static`, and its contracts.
fn check_code(
    placed: &Placed<'_>,
    owners: &Owners,
    symbols: &Symbols,
    returns: Returns<'_>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let func = &*placed.func;
    let mut bounds = placed.bounds.clone();
    bounds.extend(params_of(func).bounds);
    let members = Members::default();
    let open = symbols.open_effects(func, &placed.module);
    let environment = Environment {
        symbols,
        module: &placed.module,
        returns,
        members: &members,
        open: &open,
    };
    let around = Around {
        owner: placed.owner_type(),
        bounds,
        ..Around::default()
    };
    let mut constructions = Constructions::new(owners, &placed.module);
    let mut read = |placed: &Placed<'_>, kind: TextKind| {
        // A text that cannot be parsed is reported elsewhere.
        if let Some(code) = symbols.expanded_body(placed) {
            let types = Rc::new(infer_expanded(&code, placed, symbols, returns));
            let code = Rc::new(CodeOfFn::new(placed, code, kind));
            constructions.read(&code, types, &around, environment);
        }
    };
    read(placed, TextKind::Body);
    for (number, contract) in contracts_with_args(placed).iter().enumerate() {
        read(contract, TextKind::Contract(number));
    }
    let subject = if placed.nameless {
        format!("the value of `{}`", func.name.written())
    } else {
        format!("function `{}`", func.name.written())
    };
    let file = symbols.file_of(&placed.module);
    report(constructions.found, &subject, file, diagnostics);
}

fn report(
    found: Vec<Construct<'_>>,
    subject: &str,
    file: Option<&str>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    for Construct { name, by, site } in found {
        let by: Vec<String> = by.iter().map(|module| format!("`{module}`")).collect();
        let modules = if by.len() == 1 { "module" } else { "modules" };
        let message = format!(
            "{subject} constructs owned type `{}` outside its owning {modules} {}",
            name.written(),
            by.join(", ")
        );
        let mut diagnostic = Diagnostic::new(RsfxCode::E0405, message, site.line).in_file(file);
        diagnostic.name_macro(site.macro_name.as_deref());
        diagnostics.push(diagnostic);
    }
}

// ---- the code in types ----

/// Checks the code outside of every body and value: in the types of the declarations, such as the
/// length of an array in a signature, and the discriminants of the `enum`s.
fn check_declarations(
    program: &Program,
    module: &str,
    owners: &Owners,
    symbols: &Symbols,
    returns: Returns<'_>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let (members, open) = (Members::default(), Open::new());
    let environment = Environment {
        symbols,
        module,
        returns,
        members: &members,
        open: &open,
    };
    let mut check = |all: Declarations<'_>,
                     lines: LinesInFile,
                     expanded_from: &dyn Fn(Span) -> Option<String>| {
        for declared in all.found {
            let Declared {
                subject,
                owner,
                text,
                span,
            } = declared;
            let code = Code {
                text: &text,
                module,
                unexpanded: None,
            };
            // It was parsed with the declaration.
            let Some(code) = symbols.expanded_code(&code) else {
                continue;
            };
            let lines = match lines {
                LinesInFile::From(first) => LinesInFile::From(first + span.start().line - 1),
                LinesInFile::At(line) => LinesInFile::At(line),
            };
            // No variable is in scope there.
            let around = Around {
                owner,
                ..Around::default()
            };
            let scopes = Scopes::within(symbols, module, code.text(), &around.scopes);
            let (in_rules, values) = (Passed::new(), BTreeMap::new());
            let (types, _) = infer_call(&code, &around, &in_rules, scopes, returns, &values);
            let code = Rc::new(CodeOfFn::of_declaration(code, lines, expanded_from(span)));
            let mut constructions = Constructions::new(owners, module);
            constructions.read(&code, Rc::new(types), &around, environment);
            let file = symbols.file_of(module);
            report(constructions.found, &subject, file, diagnostics);
        }
    };
    for item in &program.items {
        let mut all = Declarations::new(symbols, module);
        match item {
            Item::Function(func) => {
                all.function(func);
                check(all, LinesInFile::At(func.span.line), &|_| None);
            }
            Item::ImplBlock(block) => {
                all.text(&format!("{} {{}}", block.header));
                let header = syn::parse_str::<syn::ItemImpl>(&format!("{} {{}}", block.header));
                let owner = header.ok().map(|header| all.type_of(&header.self_ty));
                check(all, LinesInFile::From(block.span.line), &|_| None);
                for func in &block.methods {
                    let mut all = Declarations::new(symbols, module);
                    all.owner.clone_from(&owner);
                    all.function(func);
                    check(all, LinesInFile::At(func.span.line), &|_| None);
                }
                for member in &block.raw_items {
                    let mut all = Declarations::new(symbols, module);
                    all.owner.clone_from(&owner);
                    all.source = in_impl(&member.text);
                    // Text that cannot be parsed is reported elsewhere, here and below.
                    if let Ok(read) = syn::parse_str::<syn::ItemImpl>(&all.source) {
                        read.items.iter().for_each(|item| all.visit_impl_item(item));
                    }
                    let from = |_| {
                        member
                            .expanded_from
                            .as_ref()
                            .map(|one| one.written().to_string())
                    };
                    check(all, LinesInFile::From(member.span.line), &from);
                }
            }
            Item::RawRust {
                text,
                span,
                expanded_from,
                members_from,
                ..
            } => {
                all.text(text);
                let from = |at| {
                    let whole = expanded_from.as_ref();
                    let from = whole.or_else(|| macro_at(members_from, at));
                    from.map(|one| one.written().to_string())
                };
                check(all, LinesInFile::From(span.line), &from);
            }
            Item::EffectTrait(decl) => {
                all.text(&decl.raw_trait);
                let from =
                    |at| macro_at(&decl.members_from, at).map(|one| one.written().to_string());
                check(all, LinesInFile::From(decl.span.line), &from);
            }
            Item::LinearStruct(decl, _) | Item::EffectStruct(decl) => {
                all.text(&decl.raw_struct);
                check(all, LinesInFile::From(decl.span.line), &|_| None);
            }
            Item::ModInline { .. } | Item::ModDecl { .. } | Item::EffectAlias(_) => {}
        }
    }
    for item in &program.items {
        if let Item::ModInline { name, program, .. } = item {
            let inner = submodule(module, name.key());
            check_declarations(program, &inner, owners, symbols, returns, diagnostics);
        }
    }
}

/// An expression in a declaration.
struct Declared {
    /// What has it, as the diagnostics show it.
    subject: String,
    /// The type that `Self` refers to.
    owner: Option<Ty>,
    /// The expression as written, as the value of a block.
    text: String,
    /// Where it is in [`Declarations::source`].
    span: Span,
}

/// Collects the outermost expressions of declarations, except the bodies and the values that
/// [`Symbols::code_of`] returns.
struct Declarations<'a> {
    symbols: &'a Symbols,
    module: &'a str,
    /// The text that is read.
    source: String,
    subject: String,
    owner: Option<Ty>,
    found: Vec<Declared>,
}

impl<'a> Declarations<'a> {
    fn new(symbols: &'a Symbols, module: &'a str) -> Self {
        Self {
            symbols,
            module,
            source: String::new(),
            subject: String::new(),
            owner: None,
            found: Vec::new(),
        }
    }

    fn type_of(&self, ty: &syn::Type) -> Ty {
        self.symbols.resolve_type(Ty::of(ty), self.module)
    }

    fn text(&mut self, text: &str) {
        if let Ok(file) = syn::parse_str::<syn::File>(text) {
            self.source = text.to_string();
            self.visit_file(&file);
        }
    }

    fn function(&mut self, func: &FnDecl) {
        self.source = head_of(func);
        if let Ok(head) = syn::parse_str::<syn::ItemFn>(&self.source) {
            self.subject = format!("function `{}`", func.name.written());
            visit::visit_signature(self, &head.sig);
        }
    }

    fn declaration_of(&mut self, name: &syn::Ident) {
        self.subject = format!("the declaration of `{}`", Word::of(name).written());
    }
}

impl<'ast> Visit<'ast> for Declarations<'_> {
    fn visit_expr(&mut self, expr: &'ast syn::Expr) {
        let span = expr.span();
        let written = self.source.get(span.byte_range()).map(str::to_string);
        let written = written.unwrap_or_else(|| expr.to_token_stream().to_string());
        self.found.push(Declared {
            subject: self.subject.clone(),
            owner: self.owner.clone(),
            // In parentheses, it is an expression also where it would start a statement.
            text: format!("{{({written})}}"),
            span,
        });
    }

    fn visit_item(&mut self, item: &'ast syn::Item) {
        match item {
            syn::Item::Struct(item) => self.declaration_of(&item.ident),
            syn::Item::Enum(item) => self.declaration_of(&item.ident),
            syn::Item::Union(item) => self.declaration_of(&item.ident),
            syn::Item::Type(item) => self.declaration_of(&item.ident),
            syn::Item::Trait(item) => self.declaration_of(&item.ident),
            _ => {}
        }
        visit::visit_item(self, item);
    }

    fn visit_item_impl(&mut self, block: &'ast syn::ItemImpl) {
        let owner = self.type_of(&block.self_ty);
        self.subject = format!("the `impl` of `{owner}`");
        self.owner = Some(owner);
        visit::visit_item_impl(self, block);
        self.owner = None;
    }

    fn visit_signature(&mut self, sig: &'ast syn::Signature) {
        let name = format!("function `{}`", Word::of(&sig.ident).written());
        let outer = std::mem::replace(&mut self.subject, name);
        visit::visit_signature(self, sig);
        self.subject = outer;
    }

    fn visit_item_const(&mut self, item: &'ast syn::ItemConst) {
        self.declaration_of(&item.ident);
        self.visit_type(&item.ty);
    }

    fn visit_item_static(&mut self, item: &'ast syn::ItemStatic) {
        self.declaration_of(&item.ident);
        self.visit_type(&item.ty);
    }

    fn visit_impl_item_const(&mut self, item: &'ast syn::ImplItemConst) {
        self.declaration_of(&item.ident);
        self.visit_type(&item.ty);
    }

    fn visit_impl_item_type(&mut self, item: &'ast syn::ImplItemType) {
        self.declaration_of(&item.ident);
        self.visit_type(&item.ty);
    }

    fn visit_trait_item_const(&mut self, item: &'ast syn::TraitItemConst) {
        self.declaration_of(&item.ident);
        self.visit_type(&item.ty);
    }

    fn visit_block(&mut self, _: &'ast syn::Block) {}

    fn visit_pat(&mut self, _: &'ast syn::Pat) {}

    fn visit_macro(&mut self, _: &'ast syn::Macro) {}

    fn visit_attribute(&mut self, _: &'ast syn::Attribute) {}
}

// ---- what constructs a value ----

/// Where a value of an owned type is constructed outside of the modules that own the type.
struct Construct<'a> {
    /// The name of the type.
    name: &'a Word,
    by: &'a BTreeSet<String>,
    site: Location,
}

/// Gathers the constructions of owned types from the names in some code of `module`.
struct Constructions<'a> {
    owners: &'a Owners,
    module: &'a str,
    /// Those of `found` ([`Location::place`]): the code of a macro may be read more than once.
    places: BTreeSet<(TextKind, SourcePlace)>,
    found: Vec<Construct<'a>>,
}

impl<'a> Constructions<'a> {
    fn new(owners: &'a Owners, module: &'a str) -> Self {
        Self {
            owners,
            module,
            places: BTreeSet::new(),
            found: Vec::new(),
        }
    }

    /// Adds those in some code with these types.
    fn read(
        &mut self,
        code: &Rc<CodeOfFn>,
        types: Rc<BodyTypes>,
        around: &Around,
        environment: Environment<'_>,
    ) {
        names::read(
            code,
            types,
            around,
            environment,
            &mut |name, context, site| {
                // A function of the type is not a constructor.
                if let Name::Path { path, role, .. } = name {
                    self.add(path, role, context, site);
                }
            },
        );
    }

    fn add(&mut self, path: &[Word], role: Role, context: &Context<'_, '_>, site: Location) {
        let Some(Home::Own { module, name }) = made(path, role, context).map(|ty| ty.home) else {
            return;
        };
        let Some(((_, name), by)) = self.owners.get_key_value(&(module, name)) else {
            return;
        };
        if by.iter().any(|owner| is_within(self.module, owner)) {
            return;
        }
        if self.places.insert(site.place) {
            self.found.push(Construct { name, by, site });
        }
    }
}

/// The type of the value that an expression makes with a path in this role.
fn made(path: &[Word], role: Role, context: &Context<'_, '_>) -> Option<Ty> {
    let by = |by| context.scopes.constructed(path, by, context.owner);
    match role {
        // A constructor passed on as a function: what calls it makes the value.
        Role::Makes(Construction::Value) => {
            by(Construction::Value).or_else(|| by(Construction::Call))
        }
        Role::Makes(how @ (Construction::Literal | Construction::Call)) => by(how),
        Role::Compared | Role::Unknown => None,
    }
}

#[cfg(test)]
mod tests {
    use crate::domain::code::RsfxCode;
    use crate::domain::effect_check::check_effects;
    use crate::domain::parser::parse_program;

    #[test]
    fn derives_aggregate_root_from_owns_and_blocks_external_construction() {
        let src = r#"
#[owns(Ledger, Record)]
mod deciding {
    pub struct Record { pub id: u64 }
    pub struct Ledger { pub records: Vec<Record> }

    pub fn ok_inside() -> Ledger {
        Ledger { records: vec![Record { id: 1 }] }
    }
}

mod outsider {
    use crate::deciding::Record;
    pub fn bad_outside() -> Record {
        Record { id: 99 }
    }
}
"#;
        let program = parse_program(src).unwrap();
        let diags = check_effects(&program);
        assert_eq!(diags.len(), 1, "unexpected diagnostics: {diags:?}");
        assert_eq!(diags[0].code, RsfxCode::E0405);
        assert!(diags[0].message.contains("Record"));
    }

    #[test]
    fn rejects_cyclic_and_multi_root_ownership_graphs() {
        let cyclic = r#"
#[owns(A, B)]
mod bad_cycle {
    pub struct A { pub b: Box<B> }
    pub struct B { pub a: Box<A> }
}
"#;
        let diags = check_effects(&parse_program(cyclic).unwrap());
        assert_eq!(diags.len(), 1, "unexpected diagnostics: {diags:?}");
        assert_eq!(diags[0].code, RsfxCode::E0406);
        assert!(diags[0].message.contains("cyclic"));

        let multi_root = r#"
#[owns(Ledger, Orphan)]
mod bad_roots {
    pub struct Ledger { pub id: u64 }
    pub struct Orphan { pub id: u64 }
}
"#;
        let diags = check_effects(&parse_program(multi_root).unwrap());
        assert_eq!(diags.len(), 1, "unexpected diagnostics: {diags:?}");
        assert_eq!(diags[0].code, RsfxCode::E0406);
        assert!(diags[0].message.contains("exactly one aggregate root"));
    }
}
