//! `#[deps(a, b)]` on a `mod`: the other modules of the program that the module, and its nested
//! modules, may use ([`E0402`](crate::domain::code::RsfxCode::E0402)). `#[deps()]` allows none. A
//! nested module must satisfy the `#[deps(..)]` of every enclosing module, also when it has one of
//! its own: its own list can narrow the allowed modules, and never widen them.
//!
//! Each list is checked separately. For one list, a path is judged by the first module it enters
//! that is not exempt. Exempt are the module of the attribute, its nested modules, and its
//! enclosing modules up to the root. So two nested modules of `app` need no entry in the list of
//! `app` to use each other, but one that has its own list needs the other in that list. The list
//! names a module by the last segment of its path.
//! [`Symbols::reach`](crate::domain::symbols::Symbols::reach) resolves where a path leads, through
//! the `use`s on the way:
//!
//! ```text
//! a path in the module --> for each enclosing list, the innermost first:
//!     what does it resolve to? --+-- exempt, std, another crate --> allowed
//!                                +-- an unresolved name ----------> no diagnostic
//!                                +-- module M ---+-- listed --> allowed
//!                                                +-- else ----> E0402
//! ```
//!
//! ## What is checked
//!
//! Every `use`; the paths in types, expressions, patterns and bounds, wherever they occur: the
//! signatures and bodies of functions, contracts, structs, enums, traits, `impl`s, `type`s,
//! `const`s and `static`s; a `with`, and an alias, that names an alias by its path; the arguments
//! of macros; and `macro_rules!`, which counts as code of the module that defines it.
//!
//! A `use` of a forbidden module is reported once for each list, at the `use`, and not where the
//! imported name is used inside the module of that list. A name imported by a `use` outside that
//! module is reported where it is used.
//!
//! A `use` of an exempt module is resolved further: `s::low::f` after `use super as s;` resolves to
//! `low`. The `use`s of the enclosing modules are resolved too: `crate::f`, where the root has
//! `use low::f;`, resolves to `low`, and so does a name that `use super::*;` imports from there. An
//! item that a listed module re-exports (`pub use`) counts as an item of that module.
//!
//! A single-segment path is ignored where it names a local value (`let low = ..`), or a function, a
//! constant or a `static` declared in a body. A type parameter, and another item declared in a
//! body, shadows a module, also at the start of a longer path. An item declared in a block, and a
//! name that a `use` in it imports, is in scope in that block. A name with a capital letter in a
//! pattern is a constant or a unit struct.
//!
//! ## What is not checked
//!
//! The names of effects (`with { Store }`), of their states, and of aliases without a path, because
//! they name no module; attributes and `pub(in ..)`; the input of `quote!` and similar macros;
//! paths that start with `::`, or with the name of an `extern crate self as me;`; and the
//! expansions of macros of other crates.
//!
//! ## Fix
//!
//! Go through a listed module, or list the module that the message names. If the list that forbids
//! it belongs to an enclosing module, the message names that module, and the entry belongs there.

use std::collections::BTreeSet;

use proc_macro2::{Delimiter, Group, Spacing, Span, TokenStream, TokenTree};
use syn::visit::Visit;

use crate::domain::ast::{AliasUse, Diagnostic, FnDecl, Item, Program};
use crate::domain::body::parse_body;
use crate::domain::code::RsfxCode;
use crate::domain::macro_args::{Matches, macro_args, matches_args};
use crate::domain::macros::is_quote;
use crate::domain::symbols::{Imports, Last, Reach, Symbols, bare, foreign_item, submodule};

/// Enforce `#[deps(..)]` across the program.
pub fn check_deps(program: &Program, symbols: &Symbols, diagnostics: &mut Vec<Diagnostic>) {
    check_module(program, "", &[], symbols, diagnostics);
}

/// A `#[deps(..)]` that applies to some code: the module that has the attribute, and its list.
#[derive(Clone, Copy)]
struct Deps<'a> {
    home: &'a str,
    listed: &'a BTreeSet<String>,
}

fn check_module(
    program: &Program,
    module: &str,
    // The lists of the module and of its enclosing modules, the outermost first.
    lists: &[Deps<'_>],
    symbols: &Symbols,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let mut reported = BTreeSet::new();
    for &deps in lists.iter().rev() {
        let mut walk = Walk {
            symbols,
            module,
            deps,
            file: symbols.file_of(module),
            uses: Imports::default(),
            line: 1,
            declared: Vec::new(),
            values: Vec::new(),
            bound: Vec::new(),
            usings: BTreeSet::new(),
            reported: &mut reported,
            diagnostics: &mut *diagnostics,
        };
        program.items.iter().for_each(|item| walk.item(item));
    }
    for item in &program.items {
        if let Item::ModInline {
            name,
            contract,
            program: sub,
            ..
        } = item
        {
            let child = submodule(module, name);
            let mut child_lists = lists.to_vec();
            child_lists.extend(contract.allowed_deps.as_ref().map(|listed| Deps {
                home: &child,
                listed,
            }));
            check_module(sub, &child, &child_lists, symbols, diagnostics);
        }
    }
}

/// Whether `#[deps(..)]` lists the module: by its last name.
fn is_listed(module: &str, listed: &BTreeSet<String>) -> bool {
    let name = bare(last_name(module));
    listed.iter().any(|one| bare(one) == name)
}

fn last_name(module: &str) -> &str {
    module.rsplit("::").next().unwrap_or(module)
}

/// Returns the name as this check compares it ([`bare`]).
fn name_of(ident: &syn::Ident) -> String {
    bare(&ident.to_string()).to_string()
}

/// A segment of a path, with its line in the file.
type Name = (String, usize);

/// Traverses the code of one module to check it against one of the lists that apply to it.
struct Walk<'a> {
    symbols: &'a Symbols,
    module: &'a str,
    deps: Deps<'a>,
    file: Option<&'a str>,
    /// The `use`s of the blocks that enclose the current node.
    uses: Imports,
    /// The line in the file of the first line of the text being traversed.
    line: usize,
    /// The names that shadow a module at the start of a path here: type parameters, and the items
    /// declared in the enclosing blocks, except [`Self::values`].
    declared: Vec<String>,
    /// The functions, constants and `static`s declared in the enclosing blocks: they shadow a name
    /// in value position, and cannot start a longer path.
    values: Vec<String>,
    /// The names of the local bindings.
    bound: Vec<String>,
    /// The position of each `let` of the body that is a `using`.
    usings: BTreeSet<usize>,
    /// The diagnostics reported so far, by line and message, to report each once per line. The
    /// walks of one module share it.
    reported: &'a mut BTreeSet<(usize, String)>,
    diagnostics: &'a mut Vec<Diagnostic>,
}

impl Walk<'_> {
    fn item(&mut self, item: &Item) {
        match item {
            // The check of the code reports a parse error in these two.
            Item::RawRust { text, span, .. } => {
                self.line = span.line;
                if let Ok(file) = syn::parse_str::<syn::File>(text) {
                    self.visit_file(&file);
                }
            }
            Item::EffectTrait(decl) => {
                self.line = decl.span.line;
                if let Ok(file) = syn::parse_str::<syn::File>(&decl.raw_trait) {
                    self.visit_file(&file);
                }
                for method in &decl.methods {
                    self.line = method.span.line;
                    self.alias_uses(&method.alias_uses);
                }
            }
            Item::LinearStruct(decl, _) | Item::EffectStruct(decl) => {
                self.line = decl.span.line;
                match syn::parse_str::<syn::File>(&decl.raw_struct) {
                    Ok(file) => self.visit_file(&file),
                    Err(error) => self.unreadable(&error),
                }
            }
            Item::ImplBlock(block) => {
                self.line = block.span.line;
                let mark = self.declared.len();
                match syn::parse_str::<syn::ItemImpl>(&format!("{} {{}}", block.header)) {
                    Ok(header) => {
                        self.visit_item_impl(&header);
                        self.declare_params(&header.generics);
                    }
                    Err(error) => self.unreadable(&error),
                }
                for member in &block.raw_items {
                    self.line = member.span.line;
                    let text = format!("impl T {{ {} }}", member.text);
                    // The check of the code reports a parse error.
                    if let Ok(read) = syn::parse_str::<syn::ItemImpl>(&text) {
                        read.items
                            .iter()
                            .for_each(|item| self.visit_impl_item(item));
                    }
                }
                block
                    .methods
                    .iter()
                    .for_each(|method| self.function_decl(method));
                self.declared.truncate(mark);
            }
            Item::Function(func) => self.function_decl(func),
            Item::EffectAlias(decl) => {
                self.line = decl.span.line;
                self.alias_uses(&decl.alias_uses);
            }
            // A nested module is checked separately.
            Item::ModDecl { .. } | Item::ModInline { .. } => {}
        }
    }

    /// Checks a function that rsfx parses itself: the parts of its signature are stored separately,
    /// each with its first line. `rustc` reports a part that does not parse.
    fn function_decl(&mut self, func: &FnDecl) {
        let (declared, bound) = (self.declared.len(), self.bound.len());
        self.line = func.head_span.line;
        let generics = format!("fn f{}() {{}}", func.generics);
        if let Ok(read) = syn::parse_str::<syn::ItemFn>(&generics) {
            self.declare_params(&read.sig.generics);
            self.visit_generics(&read.sig.generics);
        }
        self.alias_uses(&func.alias_uses);
        self.line = func.params_span.line;
        let params = format!("fn f{} {{}}", func.params);
        if let Ok(read) = syn::parse_str::<syn::ItemFn>(&params) {
            read.sig
                .inputs
                .iter()
                .for_each(|input| self.visit_fn_arg(input));
        }
        if let Some(returns) = &func.return_type
            && let Ok(read) = syn::parse_str::<syn::ItemFn>(&format!("fn f() -> {returns} {{}}"))
        {
            self.line = func.return_span.line;
            self.visit_return_type(&read.sig.output);
            if let Some(clause) = &read.sig.generics.where_clause {
                // A `where` clause parsed separately has its own line, which the text does not
                // record.
                if let Some(where_span) = func.where_span {
                    let at = clause.where_token.span.start().line;
                    self.line = where_span.line.saturating_sub(at.saturating_sub(1));
                }
                self.visit_where_clause(clause);
            }
        }
        // A contract may refer to `result`.
        self.bound.push("result".to_string());
        for contract in &func.contracts {
            self.line = contract.span.line;
            if let Ok(expr) = syn::parse_str::<syn::Expr>(&contract.expr_without_old()) {
                self.visit_expr(&expr);
            }
        }
        self.bound.pop();
        self.line = func.body_span.line;
        // The parser has already parsed each body.
        if let Ok(body) = parse_body(&func.body, func.body_span.line) {
            self.usings = body.usings.keys().copied().collect();
            self.visit_block(&body.block);
            self.usings.clear();
        }
        self.declared.truncate(declared);
        self.bound.truncate(bound);
    }

    /// Records the name that an item in a block declares, or the names that its `use` imports.
    fn declare_item(&mut self, item: &syn::Item) {
        let name = match item {
            syn::Item::Const(item) => return self.values.push(name_of(&item.ident)),
            syn::Item::Fn(item) => return self.values.push(name_of(&item.sig.ident)),
            syn::Item::Static(item) => return self.values.push(name_of(&item.ident)),
            // `use ::name;` refers to another crate.
            syn::Item::Use(item) if item.leading_colon.is_none() => {
                return self.uses.add(&item.tree, &mut Vec::new());
            }
            syn::Item::Enum(item) => &item.ident,
            syn::Item::Mod(item) => &item.ident,
            syn::Item::Struct(item) => &item.ident,
            syn::Item::Trait(item) => &item.ident,
            syn::Item::TraitAlias(item) => &item.ident,
            syn::Item::Type(item) => &item.ident,
            syn::Item::Union(item) => &item.ident,
            _ => return,
        };
        self.declared.push(name_of(name));
    }

    /// Records the type and const parameters of some generics, which shadow modules.
    fn declare_params(&mut self, generics: &syn::Generics) {
        let types = generics.type_params().map(|param| name_of(&param.ident));
        let consts = generics.const_params().map(|param| name_of(&param.ident));
        self.declared.extend(types.chain(consts));
    }

    /// Runs `visit` with the parameters of `generics` in scope.
    fn with_generics(&mut self, generics: &syn::Generics, visit: impl FnOnce(&mut Self)) {
        let mark = self.declared.len();
        self.declare_params(generics);
        visit(self);
        self.declared.truncate(mark);
    }

    /// Checks the path of each alias that a `with` names by its path (`with crate::low::A`).
    fn alias_uses(&mut self, uses: &[AliasUse]) {
        for one in uses {
            let module = one.module.split("::").filter(|name| !name.is_empty());
            let path = std::iter::once("crate")
                .chain(module)
                .chain([last_name(&one.written)]);
            let names: Vec<Name> = path.map(|name| (name.to_string(), self.line)).collect();
            self.references(&names);
        }
    }

    fn line_of(&self, span: Span) -> usize {
        self.line + span.start().line.saturating_sub(1)
    }

    fn report(&mut self, code: RsfxCode, message: String, line: usize) {
        if self.reported.insert((line, message.clone())) {
            let diagnostic = Diagnostic::new(code, message, line);
            self.diagnostics.push(diagnostic.in_file(self.file));
        }
    }

    /// Reports a parse error in an item that no other check parses.
    fn unreadable(&mut self, error: &syn::Error) {
        let message = format!("rsfx cannot parse this item, so it cannot check it: {error}");
        let line = self.line_of(error.span());
        self.report(RsfxCode::E0001, message, line);
    }

    /// Returns the unlisted module that a path resolves into, and whether it gets there through a
    /// `use`.
    fn forbidden(&self, names: &[Name], last: Last) -> Option<(String, bool)> {
        let path: Vec<String> = names.iter().map(|(name, _)| name.clone()).collect();
        let home = self.deps.home;
        match self
            .symbols
            .reach(&path, self.module, &self.uses, home, last)
        {
            Reach::Outside { module, by_use } if !is_listed(&module, self.deps.listed) => {
                Some((module, by_use))
            }
            Reach::Outside { .. } | Reach::Free | Reach::Unknown => None,
        }
    }

    /// Reports `E0402` for a path, at the line of the segment that names the module, or else of its
    /// first segment.
    fn report_forbidden(&mut self, verb: &str, names: &[Name], module: &str, by_use: bool) {
        let here = last_name(self.module);
        let short = last_name(module);
        let via = if by_use {
            let written: Vec<&str> = names.iter().map(|(name, _)| name.as_str()).collect();
            format!(", which `{}` resolves to", written.join("::"))
        } else {
            String::new()
        };
        let home = self.deps.home;
        let owner = if home == self.module {
            String::new()
        } else {
            format!(" of `{home}`")
        };
        let list = if short == module {
            String::new()
        } else {
            format!("; list it as `{short}`")
        };
        let message = format!(
            "module `{here}` {verb} forbidden module `{module}`{via} (not listed in `#[deps(...)]`{owner}{list})"
        );
        let segment = names.iter().find(|(name, _)| name == bare(short));
        let line = segment
            .or_else(|| names.first())
            .map_or(self.line, |(_, line)| *line);
        self.report(RsfxCode::E0402, message, line);
    }

    /// Checks a path that is not in a `use` against the list.
    fn references(&mut self, names: &[Name]) {
        if let Some((module, by_use)) = self.forbidden(names, Last::Item) {
            self.report_forbidden("references", names, &module, by_use);
        }
    }

    /// Checks a path parsed by `syn`. `is_value`: it is in value position.
    fn check_path(&mut self, path: &syn::Path, is_value: bool) {
        // `::name` refers to another crate.
        if path.leading_colon.is_some() {
            return;
        }
        let names: Vec<Name> = path
            .segments
            .iter()
            .map(|segment| {
                let ident = &segment.ident;
                (name_of(ident), self.line_of(ident.span()))
            })
            .collect();
        let Some((first, _)) = names.first() else {
            return;
        };
        let alone = names.len() == 1;
        if alone && (first == "self" || first == "Self") {
            return;
        }
        let is_value = alone && is_value;
        if self.declared.contains(first)
            || (is_value && (self.bound.contains(first) || self.values.contains(first)))
        {
            return;
        }
        self.references(&names);
    }

    /// Checks a path that may be qualified: `<T>::name` is resolved through the type, so it is not
    /// checked as a path.
    fn qualified<'ast>(
        &mut self,
        qself: Option<&'ast syn::QSelf>,
        path: &'ast syn::Path,
        is_value: bool,
    ) {
        if let Some(qself) = qself {
            self.visit_type(&qself.ty);
        }
        if qself.is_none_or(|qself| qself.position > 0) {
            self.check_path(path, is_value);
        }
        syn::visit::visit_path(self, path);
    }

    /// Checks each path of a `use`, and reports each module once.
    fn use_tree(&mut self, tree: &syn::UseTree) {
        let mut leaves = Vec::new();
        leaves_of(tree, &mut Vec::new(), &mut leaves);
        let mut modules = BTreeSet::new();
        for leaf in leaves {
            let names: Vec<Name> = leaf
                .iter()
                .map(|ident| (name_of(ident), self.line_of(ident.span())))
                .collect();
            if names
                .first()
                .is_none_or(|(first, _)| self.declared.contains(first))
            {
                continue;
            }
            if let Some((module, by_use)) = self.forbidden(&names, Last::Module)
                && modules.insert(module.clone())
            {
                self.report_forbidden("imports", &names, &module, by_use);
            }
        }
    }

    /// Checks tokens that are not parsed as code: the `use`s, and the paths of two or more
    /// segments.
    fn tokens(&mut self, tokens: TokenStream) {
        let tokens: Vec<TokenTree> = tokens.into_iter().collect();
        let mut at = 0;
        while let Some(token) = tokens.get(at) {
            at += 1;
            match token {
                TokenTree::Group(group) => self.tokens(group.stream()),
                // Attributes are skipped.
                TokenTree::Punct(hash) if hash.as_char() == '#' => {
                    let bang = usize::from(is_punct(tokens.get(at), '!'));
                    if matches!(tokens.get(at + bang), Some(TokenTree::Group(body)) if body.delimiter() == Delimiter::Bracket)
                    {
                        at += bang + 1;
                    }
                }
                TokenTree::Ident(word) if word == "pub" => {
                    if matches!(tokens.get(at), Some(TokenTree::Group(group)) if is_pub_in(group)) {
                        at += 1;
                    }
                }
                TokenTree::Ident(word) if word == "use" => at += self.use_in_tokens(&tokens[at..]),
                TokenTree::Ident(word)
                    if is_quote(&word.to_string()) && is_punct(tokens.get(at), '!') =>
                {
                    at += 2;
                }
                TokenTree::Ident(_) => at = self.path_in_tokens(&tokens, at - 1),
                _ => {}
            }
        }
    }

    /// Checks the `use` declaration whose tree starts `rest`, the tokens after the keyword `use`.
    /// Returns the number of tokens consumed: 0 if they are not a use tree, and are then checked as
    /// other tokens.
    fn use_in_tokens(&mut self, rest: &[TokenTree]) -> usize {
        let Some(end) = rest.iter().position(|token| is_punct(Some(token), ';')) else {
            return 0;
        };
        // `use ::name;` refers to another crate.
        if is_punct(rest.first(), ':') {
            return end + 1;
        }
        // `$crate` is `crate`.
        let tree: TokenStream = rest[..end]
            .iter()
            .enumerate()
            .filter(|(at, token)| {
                !(is_punct(Some(token), '$')
                    && matches!(rest.get(at + 1), Some(TokenTree::Ident(word)) if word == "crate"))
            })
            .map(|(_, token)| token.clone())
            .collect();
        match syn::parse2::<syn::UseTree>(tree) {
            Ok(tree) => {
                self.use_tree(&tree);
                end + 1
            }
            Err(_) => 0,
        }
    }

    /// Checks the path `a::b::..` that starts at `start`. Returns the index after it.
    fn path_in_tokens(&mut self, tokens: &[TokenTree], start: usize) -> usize {
        let mut names: Vec<Name> = Vec::new();
        let mut at = start;
        while let Some(TokenTree::Ident(name)) = tokens.get(at) {
            names.push((name_of(name), self.line_of(name.span())));
            at += 1;
            if !is_separator(tokens, at) || !matches!(tokens.get(at + 2), Some(TokenTree::Ident(_)))
            {
                break;
            }
            at += 2;
        }
        // After a `::`, the path refers to another crate or continues tokens that are not read;
        // after a `$` it is a metavariable of the rule, except `$crate`.
        let behind_separator = start >= 2 && is_separator(tokens, start - 2);
        let is_fragment = start >= 1
            && is_punct(tokens.get(start - 1), '$')
            && names.first().is_some_and(|(first, _)| first != "crate");
        let is_path = names.len() > 1 && !behind_separator && !is_fragment;
        if is_path
            && names
                .first()
                .is_some_and(|(first, _)| !self.declared.contains(first))
        {
            self.references(&names);
        }
        at
    }
}

fn is_punct(token: Option<&TokenTree>, ch: char) -> bool {
    matches!(token, Some(TokenTree::Punct(p)) if p.as_char() == ch)
}

/// Whether there is a `::` at `at`.
fn is_separator(tokens: &[TokenTree], at: usize) -> bool {
    let joined = matches!(tokens.get(at), Some(TokenTree::Punct(p)) if p.as_char() == ':' && p.spacing() == Spacing::Joint);
    joined && is_punct(tokens.get(at + 1), ':')
}

/// Whether the group is the `(in ..)` of a `pub(in ..)`.
fn is_pub_in(group: &Group) -> bool {
    let first = group.stream().into_iter().next();
    group.delimiter() == Delimiter::Parenthesis
        && matches!(first, Some(TokenTree::Ident(word)) if word == "in")
}

/// Collects every path of a use tree: groups `{..}` are flattened, `*` and `self` stand for the
/// path before them, and a renamed item keeps its original name, not the one after `as`.
fn leaves_of(tree: &syn::UseTree, prefix: &mut Vec<syn::Ident>, leaves: &mut Vec<Vec<syn::Ident>>) {
    let named = |prefix: &[syn::Ident], name: &syn::Ident| {
        let mut leaf = prefix.to_vec();
        if name != "self" {
            leaf.push(name.clone());
        }
        leaf
    };
    match tree {
        syn::UseTree::Path(path) => {
            prefix.push(path.ident.clone());
            leaves_of(&path.tree, prefix, leaves);
            prefix.pop();
        }
        syn::UseTree::Name(name) => leaves.push(named(prefix, &name.ident)),
        syn::UseTree::Rename(name) => leaves.push(named(prefix, &name.ident)),
        syn::UseTree::Glob(_) => leaves.push(prefix.clone()),
        syn::UseTree::Group(group) => {
            for tree in &group.items {
                leaves_of(tree, prefix, leaves);
            }
        }
    }
}

impl Walk<'_> {
    /// Checks a function parsed by `syn`: its bindings are local to it.
    fn function<'ast>(&mut self, sig: &'ast syn::Signature, block: Option<&'ast syn::Block>) {
        self.with_generics(&sig.generics, |walk| {
            let outer = std::mem::take(&mut walk.bound);
            walk.visit_signature(sig);
            if let Some(block) = block {
                walk.visit_block(block);
            }
            walk.bound = outer;
        });
    }
}

impl<'ast> Visit<'ast> for Walk<'_> {
    fn visit_attribute(&mut self, _: &'ast syn::Attribute) {}

    fn visit_visibility(&mut self, _: &'ast syn::Visibility) {}

    fn visit_path(&mut self, path: &'ast syn::Path) {
        self.check_path(path, false);
        syn::visit::visit_path(self, path);
    }

    fn visit_expr_path(&mut self, expr: &'ast syn::ExprPath) {
        self.qualified(expr.qself.as_ref(), &expr.path, true);
    }

    fn visit_type_path(&mut self, ty: &'ast syn::TypePath) {
        self.qualified(ty.qself.as_ref(), &ty.path, false);
    }

    fn visit_expr_struct(&mut self, expr: &'ast syn::ExprStruct) {
        self.qualified(expr.qself.as_ref(), &expr.path, false);
        for field in &expr.fields {
            self.visit_expr(&field.expr);
        }
        if let Some(rest) = &expr.rest {
            self.visit_expr(rest);
        }
    }

    fn visit_pat_struct(&mut self, pat: &'ast syn::PatStruct) {
        self.qualified(pat.qself.as_ref(), &pat.path, false);
        for field in &pat.fields {
            self.visit_pat(&field.pat);
        }
    }

    fn visit_pat_tuple_struct(&mut self, pat: &'ast syn::PatTupleStruct) {
        self.qualified(pat.qself.as_ref(), &pat.path, false);
        for part in &pat.elems {
            self.visit_pat(part);
        }
    }

    fn visit_pat_ident(&mut self, pat: &'ast syn::PatIdent) {
        let name = name_of(&pat.ident);
        // A constant or a unit struct, as `verus_lower` treats it, not a new binding.
        if name.starts_with(char::is_uppercase) {
            if !self.declared.contains(&name) && !self.values.contains(&name) {
                let line = self.line_of(pat.ident.span());
                self.references(&[(name, line)]);
            }
        } else {
            self.bound.push(name);
        }
        if let Some((_, pat)) = &pat.subpat {
            self.visit_pat(pat);
        }
    }

    /// An item in a block is in scope in the whole block, also before its declaration, and not
    /// after the block.
    fn visit_block(&mut self, block: &'ast syn::Block) {
        let (bound, declared) = (self.bound.len(), self.declared.len());
        let values = self.values.len();
        let items = block.stmts.iter().filter_map(|stmt| match stmt {
            syn::Stmt::Item(item) => Some(item),
            _ => None,
        });
        let has_use = items.clone().any(|item| matches!(item, syn::Item::Use(_)));
        let outer = has_use.then(|| self.uses.clone());
        items.for_each(|item| self.declare_item(item));
        syn::visit::visit_block(self, block);
        self.bound.truncate(bound);
        self.declared.truncate(declared);
        self.values.truncate(values);
        if let Some(outer) = outer {
            self.uses = outer;
        }
    }

    fn visit_local(&mut self, local: &'ast syn::Local) {
        // The initializer is checked before the pattern binds its names.
        if let Some(init) = &local.init {
            self.visit_expr(&init.expr);
            if let Some((_, diverge)) = &init.diverge {
                self.visit_expr(diverge);
            }
        }
        // `using Effect = ..;`: the name of an effect names no module.
        if !self
            .usings
            .contains(&local.let_token.span.byte_range().start)
        {
            self.visit_pat(&local.pat);
        }
    }

    fn visit_arm(&mut self, arm: &'ast syn::Arm) {
        let mark = self.bound.len();
        syn::visit::visit_arm(self, arm);
        self.bound.truncate(mark);
    }

    fn visit_expr_closure(&mut self, expr: &'ast syn::ExprClosure) {
        let mark = self.bound.len();
        syn::visit::visit_expr_closure(self, expr);
        self.bound.truncate(mark);
    }

    fn visit_expr_let(&mut self, expr: &'ast syn::ExprLet) {
        self.visit_expr(&expr.expr);
        self.visit_pat(&expr.pat);
    }

    fn visit_expr_if(&mut self, expr: &'ast syn::ExprIf) {
        let mark = self.bound.len();
        self.visit_expr(&expr.cond);
        self.visit_block(&expr.then_branch);
        self.bound.truncate(mark);
        if let Some((_, other)) = &expr.else_branch {
            self.visit_expr(other);
        }
    }

    fn visit_expr_while(&mut self, expr: &'ast syn::ExprWhile) {
        let mark = self.bound.len();
        self.visit_expr(&expr.cond);
        self.visit_block(&expr.body);
        self.bound.truncate(mark);
    }

    fn visit_expr_for_loop(&mut self, expr: &'ast syn::ExprForLoop) {
        self.visit_expr(&expr.expr);
        let mark = self.bound.len();
        self.visit_pat(&expr.pat);
        self.visit_block(&expr.body);
        self.bound.truncate(mark);
    }

    fn visit_item_use(&mut self, item: &'ast syn::ItemUse) {
        // `use ::name;` refers to another crate.
        if item.leading_colon.is_none() {
            self.use_tree(&item.tree);
        }
    }

    fn visit_foreign_item(&mut self, item: &'ast syn::ForeignItem) {
        syn::visit::visit_foreign_item(self, &foreign_item(item));
    }

    fn visit_foreign_item_fn(&mut self, item: &'ast syn::ForeignItemFn) {
        self.function(&item.sig, None);
    }

    fn visit_item_fn(&mut self, item: &'ast syn::ItemFn) {
        self.function(&item.sig, Some(&item.block));
    }

    fn visit_impl_item_fn(&mut self, item: &'ast syn::ImplItemFn) {
        self.function(&item.sig, Some(&item.block));
    }

    fn visit_trait_item_fn(&mut self, item: &'ast syn::TraitItemFn) {
        self.function(&item.sig, item.default.as_ref());
    }

    fn visit_item_struct(&mut self, item: &'ast syn::ItemStruct) {
        self.with_generics(&item.generics, |walk| {
            syn::visit::visit_item_struct(walk, item);
        });
    }

    fn visit_item_enum(&mut self, item: &'ast syn::ItemEnum) {
        self.with_generics(&item.generics, |walk| {
            syn::visit::visit_item_enum(walk, item);
        });
    }

    fn visit_item_union(&mut self, item: &'ast syn::ItemUnion) {
        self.with_generics(&item.generics, |walk| {
            syn::visit::visit_item_union(walk, item);
        });
    }

    fn visit_item_trait(&mut self, item: &'ast syn::ItemTrait) {
        self.with_generics(&item.generics, |walk| {
            syn::visit::visit_item_trait(walk, item);
        });
    }

    fn visit_item_type(&mut self, item: &'ast syn::ItemType) {
        self.with_generics(&item.generics, |walk| {
            syn::visit::visit_item_type(walk, item);
        });
    }

    fn visit_trait_item_type(&mut self, item: &'ast syn::TraitItemType) {
        self.with_generics(&item.generics, |walk| {
            syn::visit::visit_trait_item_type(walk, item);
        });
    }

    fn visit_impl_item_type(&mut self, item: &'ast syn::ImplItemType) {
        self.with_generics(&item.generics, |walk| {
            syn::visit::visit_impl_item_type(walk, item);
        });
    }

    fn visit_item_impl(&mut self, item: &'ast syn::ItemImpl) {
        self.with_generics(&item.generics, |walk| {
            syn::visit::visit_item_impl(walk, item);
        });
    }

    fn visit_macro(&mut self, mac: &'ast syn::Macro) {
        let name = mac.path.segments.last();
        let name = name.map(|last| last.ident.to_string()).unwrap_or_default();
        // A single-segment name may be a macro of any crate.
        if mac.path.segments.len() > 1 {
            self.check_path(&mac.path, false);
        }
        if is_quote(&name) {
            return;
        }
        if name == "macro_rules" {
            self.tokens(mac.tokens.clone());
            return;
        }
        if name == "matches"
            && let Some(Matches { value, pat, guard }) = matches_args(mac)
        {
            self.visit_expr(&value);
            let mark = self.bound.len();
            self.visit_pat(&pat);
            if let Some(guard) = &guard {
                self.visit_expr(guard);
            }
            self.bound.truncate(mark);
            return;
        }
        match macro_args(&name, mac) {
            Some(args) => args.iter().for_each(|arg| self.visit_expr(arg)),
            None => self.tokens(mac.tokens.clone()),
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::domain::code::RsfxCode;
    use crate::domain::effect_check::check_effects;
    use crate::domain::parser::parse_program;

    #[test]
    fn enforces_module_deps_direction_contract() {
        let src = r#"
mod domain {
    pub struct Order { pub id: u64 }
}

mod adapter {
    pub fn save(_id: u64) {}
}

#[deps(domain)]
mod app {
    use crate::domain::Order;
    use crate::adapter::save;

    pub fn run(o: Order) {
        save(o.id);
    }
}
"#;
        let program = parse_program(src).unwrap();
        let diags = check_effects(&program);
        assert_eq!(diags.len(), 1, "unexpected diagnostics: {diags:?}");
        assert_eq!(diags[0].code, RsfxCode::E0402);
        assert!(diags[0].message.contains("adapter"));
    }
}
