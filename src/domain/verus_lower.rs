//! Lowers the functions with contracts (`requires` / `ensures`) to one Verus program, in their
//! modules and `impl`s, with only the types and constants that they need.
//!
//! For a function without a contract that one of them calls, Verus is given only the signature
//! (`#[verifier::external_body]`): Verus verifies one function at a time and knows the others only
//! by their contracts. Nothing is assumed about its return value, and its body is not verified
//! (`external_body`).
//!
//! A function that Verus cannot handle is left out, because it would prevent the verification of
//! all the others; each one is reported with the reason (`Uncovered`). This module finds the reasons
//! that are visible in the program itself. When Verus rejects a construct with an error, rsfx runs
//! it again without the part that contains the construct (`Refused`).

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::ops::Range;

use proc_macro2::{Delimiter, TokenStream, TokenTree};
use quote::ToTokens;
use serde::Serialize;
use syn::spanned::Spanned;
use syn::visit::Visit;

use crate::domain::ast::{
    Contract, ContractKind, Diagnostic, FnDecl, ImplBlock, Item, Old, Olds, Program,
};
use crate::domain::body::parse_body;
use crate::domain::flow::read;
use crate::domain::macros::Configured;
use crate::domain::no_alloc::uses_and_names;
use crate::domain::std_effects::is_prelude;
use crate::domain::symbols::{
    Callee, Found, Imports, Open, Placed, Receiver, Symbols, is_std, params_of, submodule,
};
use crate::domain::types::BodyTypes;
use crate::domain::word::{Word, is_name, joined};

/// Generated Verus verification source.
#[derive(Debug, Clone)]
pub struct LoweredVerus {
    text: Text,
    pub verified_functions: Vec<String>,
    /// The functions without a contract that those call, lowered as `external_body`.
    pub external_body: Vec<String>,
    pub uncovered: Vec<Uncovered>,
}

impl LoweredVerus {
    pub fn code(&self) -> &str {
        &self.text.code
    }

    /// Returns the source of a line of the code.
    pub fn source(&self, line: usize) -> Option<&Source> {
        self.text.sources.get(&line)
    }
}

/// A function whose contract is not in the Verus program.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Uncovered {
    pub function: String,
    pub reason: String,
    pub file: Option<String>,
    pub line: usize,
}

impl std::fmt::Display for Uncovered {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let file = self.file.as_deref().unwrap_or("(line");
        let end = if self.file.is_some() { "" } else { ")" };
        write!(
            f,
            "NOT COVERED {} {file}:{}{end}: {}",
            self.function, self.line, self.reason
        )
    }
}

/// Lowers the functions with contracts; each is either covered or listed as uncovered.
pub fn lower_to_verus(configured: &Configured<'_>, refused: &Refused) -> LoweredVerus {
    let symbols = Symbols::of(configured);
    // A needed type may come from a macro expansion.
    let program = &*configured.expanded;
    let mut scope = Scope {
        symbols: &symbols,
        items: HashMap::new(),
        functions: BTreeSet::new(),
        methods: BTreeSet::new(),
        uncontracted: BTreeMap::new(),
        refused,
    };
    scope.collect(program, "");
    let (contracted, uncontracted): (Vec<Candidate<'_>>, Vec<Candidate<'_>>) =
        functions_of(program, "", &symbols)
            .into_iter()
            .partition(|one| one.placed.func.requires_and_ensures().next().is_some());
    scope.uncontracted = uncontracted
        .into_iter()
        .map(|one| (one.key(), one))
        .collect();
    let mut covered = Vec::new();
    let mut uncovered = Vec::new();
    for one in &contracted {
        match scope.needs_of(one) {
            Ok(needs) => covered.push((one, needs)),
            Err(reason) => uncovered.push(one.uncovered(reason, &symbols)),
        }
    }
    // A caller of an uncovered function is uncovered, too.
    loop {
        let has: BTreeSet<Key> = covered.iter().map(|(one, _)| one.key()).collect();
        let (stays, goes): (Vec<_>, Vec<_>) = covered
            .into_iter()
            .partition(|(_, needs)| needs.calls.is_subset(&has));
        covered = stays;
        if goes.is_empty() {
            break;
        }
        for (one, needs) in goes {
            let missing = needs
                .calls
                .difference(&has)
                .next()
                .map(Key::to_string)
                .unwrap_or_default();
            uncovered.push(one.uncovered(
                format!("it calls `{missing}`, which is not covered itself"),
                &symbols,
            ));
        }
    }
    uncovered.sort_by(|a, b| (&a.file, a.line).cmp(&(&b.file, b.line)));

    let external_body: BTreeSet<Key> = covered
        .iter()
        .flat_map(|(_, needs)| needs.external_body.iter().cloned())
        .collect();
    let mut output = Output {
        scope: &scope,
        functions: covered
            .iter()
            .map(|(one, _)| one.key())
            .chain(external_body.iter().cloned())
            .collect(),
        items: covered
            .iter()
            .flat_map(|(_, needs)| needs.items.iter().cloned())
            .collect(),
        modules: covered
            .iter()
            .flat_map(|(_, needs)| needs.modules.iter().cloned())
            .collect(),
    };
    output.add_enclosing_modules(program);
    let mut text = Text {
        line: 1,
        ..Text::default()
    };
    text.push("// Generated by rsfx compiler (Verus Layer 2 target)\n");
    text.push("use vstd::prelude::*;\n\nverus! {\n\n");
    output.module(program, "", &mut text);
    text.push("} // verus!\n");
    // Verus treats the file as a binary crate, which needs a `main`.
    if !output.functions.iter().any(|key| key.is_main()) {
        text.push("\nfn main() {}\n");
    }
    LoweredVerus {
        text,
        verified_functions: covered
            .iter()
            .map(|(one, _)| one.key().to_string())
            .collect(),
        external_body: external_body.iter().map(Key::to_string).collect(),
        uncovered,
    }
}

/// The path that identifies a function.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Key {
    module: String,
    owner: Option<Word>,
    name: Word,
}

impl Key {
    fn is_main(&self) -> bool {
        self.module.is_empty() && self.owner.is_none() && self.name == "main"
    }
}

impl std::fmt::Display for Key {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let parts = [
            &*self.module,
            self.owner.as_ref().map_or("", Word::written),
            self.name.written(),
        ];
        let parts: Vec<&str> = parts.into_iter().filter(|part| !part.is_empty()).collect();
        f.write_str(&parts.join("::"))
    }
}

/// A function that rsfx has parsed, which may be given to Verus.
struct Candidate<'a> {
    placed: Placed<'a>,
    /// The `impl` it is in.
    header: Option<String>,
}

impl Candidate<'_> {
    fn key(&self) -> Key {
        key_of(&self.placed)
    }

    fn uncovered(&self, reason: String, symbols: &Symbols) -> Uncovered {
        Uncovered {
            function: self.key().to_string(),
            reason,
            file: symbols.file_of(&self.placed.module).map(str::to_string),
            line: self.placed.func.span.line,
        }
    }
}

fn key_of(placed: &Placed<'_>) -> Key {
    Key {
        module: placed.module.clone(),
        owner: placed.owner.clone(),
        name: placed.func.name.clone(),
    }
}

/// The functions that may be given to Verus: not those in the Rust that rsfx passes through.
fn functions_of<'a>(program: &'a Program, module: &str, symbols: &Symbols) -> Vec<Candidate<'a>> {
    let mut all = Vec::new();
    for item in &program.items {
        match item {
            Item::Function(func) => all.push(Candidate {
                placed: Placed::function(func, module),
                header: None,
            }),
            Item::ImplBlock(block) => {
                let header = Some(header_of(block));
                let methods = symbols.methods_of(block, module).into_iter();
                all.extend(methods.map(|placed| Candidate {
                    placed,
                    header: header.clone(),
                }));
            }
            Item::ModInline { name, program, .. } => {
                all.extend(functions_of(
                    program,
                    &submodule(module, name.key()),
                    symbols,
                ));
            }
            _ => {}
        }
    }
    all
}

/// The header of an `impl` without its attributes.
fn header_of(block: &ImplBlock) -> String {
    match syn::parse_str::<syn::ItemImpl>(&format!("{} {{}}", block.header)) {
        Ok(item) => without_attrs(&block.header, &item.attrs),
        Err(_) => block.header.clone(),
    }
}

/// What a name declared in a module refers to.
enum Kind {
    /// A type, an alias or a constant, with the text that Verus is given.
    Item(String),
    /// An item that Verus is not given, by its kind.
    Other(&'static str),
}

struct Scope<'a> {
    symbols: &'a Symbols,
    items: HashMap<(String, Word), Kind>,
    /// Every function of the program.
    functions: BTreeSet<Key>,
    /// The functions without a contract, whose signature Verus may be given.
    uncontracted: BTreeMap<Key, Candidate<'a>>,
    /// The names of all methods of the program.
    methods: BTreeSet<Word>,
    refused: &'a Refused,
}

/// The other items that a function depends on.
#[derive(Default)]
struct Needs {
    calls: BTreeSet<Key>,
    /// The functions without a contract that it calls.
    external_body: BTreeSet<Key>,
    items: BTreeSet<(String, Word)>,
    /// The modules that its paths go through.
    modules: BTreeSet<String>,
}

/// The context of a piece of code, and the names in it that do not refer to items.
struct Context<'n> {
    module: &'n str,
    owner: Option<&'n Word>,
    uses: &'n Imports,
    own: &'n BTreeSet<Word>,
}

impl Scope<'_> {
    fn collect(&mut self, program: &Program, module: &str) {
        for item in &program.items {
            match item {
                Item::RawRust { text, .. } => self.collect_raw(text, module),
                Item::LinearStruct(decl, _) => self.collect_raw(&decl.raw_struct, module),
                Item::EffectStruct(decl) => {
                    self.add(module, &decl.name, Kind::Other("struct of ports"))
                }
                Item::EffectTrait(decl) => self.add(module, &decl.name, Kind::Other("trait")),
                Item::ModInline { name, program, .. } => {
                    self.collect(program, &submodule(module, name.key()))
                }
                _ => {}
            }
        }
        if module.is_empty() {
            let (code, _) = self.symbols.code_of(program);
            for placed in code.iter().filter(|placed| !placed.nameless) {
                if params_of(&placed.func).receiver != Receiver::None {
                    self.methods.insert(placed.func.name.clone());
                }
                self.functions.insert(key_of(placed));
            }
        }
    }

    fn add(&mut self, module: &str, name: &Word, kind: Kind) {
        self.items.insert((module.to_string(), name.clone()), kind);
    }

    fn collect_raw(&mut self, text: &str, module: &str) {
        let Ok(file) = syn::parse_str::<syn::File>(text) else {
            return;
        };
        for item in &file.items {
            let source = &text[item.span().byte_range()];
            let base = item.span().byte_range().start;
            let item_kind = |attrs: Vec<&syn::Attribute>| {
                Kind::Item(make_pub(strip_attrs(source, base, &attrs)))
            };
            match item {
                syn::Item::Struct(item) => {
                    let attrs = item
                        .attrs
                        .iter()
                        .chain(item.fields.iter().flat_map(|field| &field.attrs));
                    self.add(module, &Word::of(&item.ident), item_kind(attrs.collect()));
                }
                syn::Item::Enum(item) => {
                    let inner = item.variants.iter().flat_map(|variant| {
                        variant
                            .attrs
                            .iter()
                            .chain(variant.fields.iter().flat_map(|field| &field.attrs))
                    });
                    self.add(
                        module,
                        &Word::of(&item.ident),
                        item_kind(item.attrs.iter().chain(inner).collect()),
                    );
                }
                syn::Item::Const(item) => {
                    let text = strip_attrs(source, base, &item.attrs.iter().collect::<Vec<_>>());
                    self.add(
                        module,
                        &Word::of(&item.ident),
                        Kind::Item(make_pub(with_static(text))),
                    );
                }
                syn::Item::Type(item) => {
                    self.add(
                        module,
                        &Word::of(&item.ident),
                        item_kind(item.attrs.iter().collect()),
                    );
                }
                syn::Item::Static(item) => {
                    self.add(module, &Word::of(&item.ident), Kind::Other("static"))
                }
                syn::Item::Union(item) => {
                    self.add(module, &Word::of(&item.ident), Kind::Other("union"))
                }
                syn::Item::Trait(item) => {
                    self.add(module, &Word::of(&item.ident), Kind::Other("trait"))
                }
                _ => {}
            }
        }
    }

    fn needs_of(&self, candidate: &Candidate<'_>) -> Result<Needs, String> {
        let placed = &candidate.placed;
        let func = &*placed.func;
        self.check_eligible(candidate)?;
        let body =
            parse_body(&func.body, func.body_span.line).map_err(|error| error.to_string())?;
        if !body.usings.is_empty() || !body.with_closures.is_empty() {
            return Err("it provides an effect handler with `using` or `with`".to_string());
        }
        let mut uses = Imports::default();
        uses_and_names(tokens_of(&func.body)?, &mut uses, &mut BTreeSet::new());
        let mut own = own_names(candidate)?;
        PatternNames(&mut own).visit_block(&body.block);
        let context = Context {
            module: &placed.module,
            owner: placed.owner.as_ref(),
            uses: &uses,
            own: &own,
        };
        let mut needs = Needs::default();
        self.scan_signature(candidate, &mut needs)?;
        let muts = MutParams::of(func);
        for contract in func.requires_and_ensures() {
            // A call in the definition of a constant is not a call by the contract.
            let items = self.items.keys().cloned().collect();
            let mut own_calls = Needs {
                items,
                ..Needs::default()
            };
            let tokens = tokens_of(&contract.expr_without_old())?;
            self.scan(tokens.clone(), &context, None, &mut own_calls)?;
            self.scan(tokens, &context, None, &mut needs)?;
            if let Some(called) = own_calls
                .calls
                .iter()
                .chain(&own_calls.external_body)
                .next()
            {
                return Err(format!(
                    "its contract calls `{called}`, which is not a `spec` function"
                ));
            }
            for_verus(contract, &muts)?;
        }
        if let Some(reason) = self.error_conversion(placed, &tokens_of(&func.body)?) {
            return Err(reason);
        }
        let reading = read(placed, self.symbols);
        self.scan(tokens_of(&func.body)?, &context, Some(&reading), &mut needs)?;
        Ok(needs)
    }

    /// Checks whether Verus may be given the function at all, or returns why not.
    fn check_eligible(&self, candidate: &Candidate<'_>) -> Result<(), String> {
        let placed = &candidate.placed;
        let func = &*placed.func;
        if let Some(why) = self
            .refused
            .of_function(func, self.symbols.file_of(&placed.module))
        {
            return Err(why);
        }
        if let Some(why) = self.refused.rejected.get(&Part::Function(candidate.key())) {
            return Err(why.clone());
        }
        if let Some(effect) = func.effects.iter().next() {
            let open = self.symbols.open_effects(func, &placed.module);
            let effect = self.symbols.shown(effect, &open);
            return Err(format!("it has the effect `{effect}`"));
        }
        if placed.of_trait {
            return Err("it is a method of a trait".to_string());
        }
        if func.qualifiers.is_async {
            return Err("it is `async`".to_string());
        }
        Ok(())
    }

    /// Adds the items that the signature of a function depends on.
    fn scan_signature(&self, candidate: &Candidate<'_>, needs: &mut Needs) -> Result<(), String> {
        let (placed, own) = (&candidate.placed, own_names(candidate)?);
        let (uses, owner) = (&Imports::default(), placed.owner.as_ref());
        let context = Context {
            module: &placed.module,
            owner,
            uses,
            own: &own,
        };
        let func = &*placed.func;
        let header = candidate.header.as_deref().unwrap_or_default();
        let returns = func.return_type.as_deref().unwrap_or_default();
        for text in [header, &func.generics, &func.params, returns] {
            self.scan(tokens_of(text)?, &context, None, needs)?;
        }
        Ok(())
    }

    /// Adds everything that the names in a piece of code depend on. `reading` has the types in the
    /// code, if it is a function body.
    fn scan(
        &self,
        tokens: TokenStream,
        context: &Context<'_>,
        reading: Option<&BodyTypes>,
        needs: &mut Needs,
    ) -> Result<(), String> {
        let tokens: Vec<TokenTree> = tokens.into_iter().collect();
        let punct = |at: usize, ch: char| matches!(tokens.get(at), Some(TokenTree::Punct(p)) if p.as_char() == ch);
        let mut at = 0;
        while at < tokens.len() {
            let first = match &tokens[at] {
                TokenTree::Group(group) => {
                    self.scan(group.stream(), context, reading, needs)?;
                    at += 1;
                    continue;
                }
                TokenTree::Ident(ident) if !(at > 0 && punct(at - 1, '\'')) => ident,
                _ => {
                    at += 1;
                    continue;
                }
            };
            let after_dot = at > 0 && punct(at - 1, '.') && !(at > 1 && punct(at - 2, '.'));
            let mut path = vec![Word::of(first)];
            at += 1;
            while punct(at, ':') && punct(at + 1, ':') {
                let Some(TokenTree::Ident(next)) = tokens.get(at + 2) else {
                    break;
                };
                path.push(Word::of(next));
                at += 3;
            }
            if after_dot {
                let is_call = matches!(tokens.get(at), Some(TokenTree::Group(_))) || punct(at, ':');
                if let Some(reading) = reading.filter(|_| is_call) {
                    self.method(first, reading, needs)?;
                }
            } else if punct(at, '=')
                && !punct(at + 1, '=')
                && path[0].key().starts_with(char::is_uppercase)
            {
                // `Iterator<Item = T>`
            } else if punct(at, '!') && !punct(at + 1, '=') && !is_keyword(path[0].key()) {
                if path.last().is_none_or(|name| name != "vec") {
                    return Err(format!("it uses `{}!`", joined(&path)));
                }
            } else if !(punct(at, ':')
                && !punct(at + 1, ':')
                && path.len() == 1
                && reading.is_some())
            {
                let is_call = matches!(tokens.get(at), Some(TokenTree::Group(args))
                    if args.delimiter() == Delimiter::Parenthesis);
                self.path(path, is_call, context, needs)?;
            }
        }
        Ok(())
    }

    fn method(
        &self,
        name: &proc_macro2::Ident,
        reading: &BodyTypes,
        needs: &mut Needs,
    ) -> Result<(), String> {
        let called = Word::of(name);
        let Some(on) = reading.receivers.get(&name.span().byte_range().start) else {
            return if self.methods.contains(&called) {
                Err(format!(
                    "it calls `{}` on a value whose type rsfx cannot infer",
                    called.written()
                ))
            } else {
                Ok(())
            };
        };
        match self.symbols.method(Some(on), &called) {
            Callee::Known(sig) => self.call(
                Key {
                    module: sig.module.clone(),
                    owner: sig.owner.clone(),
                    name: sig.name.clone(),
                },
                needs,
            ),
            Callee::Ambiguous => Err(format!(
                "it calls `{}`, which has more than one definition",
                called.written()
            )),
            Callee::Std(effect) => {
                // The caller has no `with`, so no type parameter appears in one.
                let effect = self.symbols.shown(&effect, &Open::new());
                Err(format!(
                    "it calls `{}`, which has the effect `{effect}`",
                    called.written()
                ))
            }
            Callee::Unknown => {
                let on = on.pointee();
                let derived = matches!(
                    called.key(),
                    "clone"
                        | "eq"
                        | "ne"
                        | "cmp"
                        | "partial_cmp"
                        | "hash"
                        | "borrow"
                        | "as_ref"
                        | "into"
                );
                if self.symbols.is_program_type(on) && !derived {
                    return Err(format!(
                        "it calls `{}` on `{}`, a method that comes from a trait",
                        called.written(),
                        on.name.written()
                    ));
                }
                Ok(())
            }
        }
    }

    /// Returns why a `?` in the body may convert an error through an `impl From` of the program.
    fn error_conversion(&self, placed: &Placed<'_>, body: &TokenStream) -> Option<String> {
        let error = self
            .symbols
            .full_return(placed, None)?
            .args
            .get(1)?
            .name
            .clone();
        let mut from = self.functions.iter();
        let from = from.any(|key| key.owner.as_ref() == Some(&error) && key.name == "from");
        (from && has_question(body)).then(|| {
            format!(
                "its `?` may convert an error into `{}` through `From`",
                error.written()
            )
        })
    }

    fn call(&self, key: Key, needs: &mut Needs) -> Result<(), String> {
        let Some(callee) = self.uncontracted.get(&key) else {
            needs.calls.insert(key);
            return Ok(());
        };
        if needs.external_body.contains(&key) {
            return Ok(());
        }
        let signature = self
            .check_eligible(callee)
            .and_then(|()| self.scan_signature(callee, needs));
        signature.map_err(|reason| format!("it calls `{key}`: {reason}"))?;
        needs.external_body.insert(key);
        Ok(())
    }

    fn path(
        &self,
        mut path: Vec<Word>,
        is_call: bool,
        context: &Context<'_>,
        needs: &mut Needs,
    ) -> Result<(), String> {
        if path[0] == "Self" {
            match context.owner {
                Some(owner) => path[0] = owner.clone(),
                None => return Ok(()),
            }
        } else if context.own.contains(&path[0]) {
            // `let reach = reach(doing);`
            let found = self
                .symbols
                .expand_with(&path, context.module, context.uses);
            let functions = found
                .into_iter()
                .filter(|found| is_call && found.path.len() == 1);
            let mut functions = functions.map(|found| Key {
                module: found.module,
                owner: None,
                name: found.path[0].clone(),
            });
            return match functions.find(|key| self.functions.contains(key)) {
                Some(key) => self.call(key, needs),
                None => Ok(()),
            };
        }
        // A field or a Rust keyword, a name of a body's own `use`, or one of its functions.
        let is_type = path[0].key().starts_with(|ch: char| ch.is_uppercase());
        self.add_modules(&path, context.module, needs);
        // An alias is written out too, along with its target.
        for Found { module, path, .. } in self.symbols.expand_to_alias(&path, context.module) {
            let key = (module, path[0].clone());
            if self.symbols.is_alias(&key)
                && let Some(kind) = self.items.get(&key)
            {
                self.item(key, kind, needs)?;
                if path.len() == 1 {
                    return Ok(());
                }
                break;
            }
        }
        let found = self
            .symbols
            .expand_with(&path, context.module, context.uses);
        for Found {
            module,
            path: found,
            ..
        } in &found
        {
            let key = (module.clone(), found[0].clone());
            if let Some(kind) = self.items.get(&key) {
                self.item(key, kind, needs)?;
                let Some(name) = found.get(1) else {
                    return Ok(());
                };
                let of_found = crate::domain::symbols::TypeRef {
                    name: found[0].clone(),
                    home: crate::domain::symbols::Home::Unknown,
                };
                if self.symbols.has_variant(&of_found, name) {
                    return Ok(());
                }
                let mut of_type = self.functions.iter();
                let of_type =
                    of_type.find(|key| key.owner.as_ref() == Some(&found[0]) && key.name == *name);
                return match of_type {
                    Some(key) => self.call(key.clone(), needs),
                    None => Err(format!(
                        "it uses `{}`, which comes from a trait or is an associated item of an `impl`",
                        joined(&path)
                    )),
                };
            }
            let function = Key {
                module: module.clone(),
                owner: None,
                name: found[0].clone(),
            };
            if found.len() == 1 && self.functions.contains(&function) {
                return self.call(function, needs);
            }
        }
        let outside = found
            .iter()
            .map(|found| &found.path)
            .find(|path| path.len() > 1);
        match outside {
            Some(path) if !is_std(path[0].key()) && is_crate(path[0].key()) => Err(format!(
                "it uses `{}`, which is from another crate",
                joined(path)
            )),
            // It may come from a macro expansion.
            None if (is_type && !is_prelude(path[0].key()))
                || (is_call
                    && !is_type
                    && path.len() == 1
                    && !is_keyword(path[0].key())
                    && path[0] != "drop") =>
            {
                Err(format!(
                    "it uses `{}`, which rsfx cannot resolve",
                    joined(&path)
                ))
            }
            _ => Ok(()),
        }
    }

    /// Adds an item, and what it depends on itself.
    fn item(&self, key: (String, Word), kind: &Kind, needs: &mut Needs) -> Result<(), String> {
        let text = match kind {
            Kind::Item(text) => text,
            Kind::Other(kind) => {
                return Err(format!("it uses the {kind} `{}`", key.1.written()));
            }
        };
        if let Some(why) = self.refused.rejected.get(&Part::Item(key.clone())) {
            let name = key.1.written();
            return Err(format!("in `{name}`, which it depends on: {why}"));
        }
        if !needs.items.insert(key.clone()) {
            return Ok(());
        }
        let tokens = tokens_of(text)?;
        let mut own = BTreeSet::from([key.1.clone()]);
        generic_names(&tokens, &mut own);
        let (module, uses) = (&*key.0, &Imports::default());
        let context = Context {
            module,
            owner: Some(&key.1),
            uses,
            own: &own,
        };
        // The names of the variants are not type names.
        let tokens = match syn::parse_str::<syn::ItemEnum>(text) {
            Ok(item) => {
                let mut types = item.generics.to_token_stream();
                item.generics.where_clause.to_tokens(&mut types);
                for field in item.variants.iter().flat_map(|variant| &variant.fields) {
                    field.ty.to_tokens(&mut types);
                }
                types
            }
            Err(_) => without_attr_tokens(tokens),
        };
        self.scan(tokens, &context, None, needs).map_err(|reason| {
            let name = key.1.written();
            format!("in `{name}`, which it depends on: {reason}")
        })
    }

    /// Adds the modules that a path goes through.
    fn add_modules(&self, path: &[Word], module: &str, needs: &mut Needs) {
        for end in 1..path.len() {
            needs.modules.extend(self.module_at(&path[..end], module));
        }
    }

    /// The module of the program that a path names.
    fn module_at(&self, path: &[Word], module: &str) -> Option<String> {
        const INSIDE: &str = "{inside}";
        let mut path = path.to_vec();
        path.push(Word::from_source(INSIDE));
        let found = self.symbols.expand(&path, module);
        found
            .into_iter()
            .find(|found| found.path == [INSIDE])
            .map(|found| found.module)
    }
}

/// The parts of the program that are written for Verus.
struct Output<'a> {
    scope: &'a Scope<'a>,
    functions: BTreeSet<Key>,
    items: BTreeSet<(String, Word)>,
    modules: BTreeSet<String>,
}

impl Output<'_> {
    /// Adds the modules that enclose the written items, and those that their `use`s go through.
    fn add_enclosing_modules(&mut self, program: &Program) {
        self.modules
            .extend(self.functions.iter().map(|key| key.module.clone()));
        self.modules
            .extend(self.items.iter().map(|(module, _)| module.clone()));
        loop {
            let mut all = self.modules.clone();
            for module in &self.modules {
                let mut outer = module.as_str();
                while let Some((parent, _)) = outer.rsplit_once("::") {
                    all.insert(parent.to_string());
                    outer = parent;
                }
            }
            self.used(program, "", &mut all);
            if all == self.modules {
                return;
            }
            self.modules = all;
        }
    }

    fn used(&self, program: &Program, module: &str, all: &mut BTreeSet<String>) {
        for item in &program.items {
            match item {
                Item::RawRust { text, .. } if self.modules.contains(module) => {
                    for one in uses_in(text).iter().filter(|one| self.is_used(one, module)) {
                        for end in 1..=one.import.path().len() {
                            all.extend(self.scope.module_at(&one.import.path()[..end], module));
                        }
                    }
                }
                Item::ModInline { name, program, .. } => {
                    self.used(program, &submodule(module, name.key()), all)
                }
                _ => {}
            }
        }
    }

    /// Whether a `use` imports something that is written, or something from the standard library.
    fn is_used(&self, one: &Use, module: &str) -> bool {
        let path = one.import.path();
        if path.first().is_some_and(|root| is_std(root.key())) {
            return self.functions.iter().any(|key| key.module == module)
                || self.items.iter().any(|(of, _)| of == module);
        }
        if let Some(inside) = self.scope.module_at(path, module)
            && self.modules.contains(&inside)
        {
            return true;
        }
        match &one.import {
            // The module is not in the Verus program.
            Import::Glob { .. } => false,
            Import::Named { path, .. } => self.found(path, module).iter().any(|found| {
                let [name, rest @ ..] = found.path.as_slice() else {
                    return false;
                };
                let function = Key {
                    module: found.module.clone(),
                    owner: None,
                    name: name.clone(),
                };
                self.items.contains(&(found.module.clone(), name.clone()))
                    || (rest.is_empty() && self.functions.contains(&function))
            }),
        }
    }

    fn found(&self, path: &[Word], module: &str) -> Vec<Found> {
        let symbols = self.scope.symbols;
        let mut found = symbols.expand_to_alias(path, module);
        found.extend(symbols.expand(path, module));
        found
    }

    fn module(&self, program: &Program, module: &str, out: &mut Text) {
        let file = self.scope.symbols.file_of(module);
        for item in &program.items {
            match item {
                Item::RawRust { text, .. } => {
                    for one in uses_in(text).iter().filter(|one| self.is_used(one, module)) {
                        out.push(&format!("{one}\n\n"));
                    }
                    let names = syn::parse_str::<syn::File>(text)
                        .map(|file| file.items)
                        .unwrap_or_default();
                    names
                        .iter()
                        .filter_map(name_of)
                        .for_each(|name| self.item(module, &name, out));
                }
                Item::LinearStruct(decl, _) => self.item(module, &decl.name, out),
                Item::Function(func) => {
                    let key = key_of(&Placed::function(func, module));
                    if self.functions.contains(&key) {
                        out.part(Part::Function(key), |out| emit_fn(func, file, out));
                        out.push("\n");
                    }
                }
                Item::ImplBlock(block) => {
                    let methods = self.scope.symbols.methods_of(block, module).into_iter();
                    let methods = methods.filter(|placed| self.functions.contains(&key_of(placed)));
                    let methods: Vec<Placed<'_>> = methods.collect();
                    if !methods.is_empty() {
                        out.push(&format!("{} {{\n\n", header_of(block)));
                        for placed in methods {
                            let part = Part::Function(key_of(&placed));
                            out.part(part, |out| emit_fn(&placed.func, file, out));
                            out.push("\n");
                        }
                        out.push("}\n\n");
                    }
                }
                Item::ModInline {
                    visibility,
                    name,
                    program,
                    ..
                } => {
                    let inner = submodule(module, name.key());
                    if self.modules.contains(&inner) {
                        out.push(&format!(
                            "{visibility}mod {} {{\n\nuse vstd::prelude::*;\n\n",
                            name.written()
                        ));
                        self.module(program, &inner, out);
                        out.push(&format!("}} // mod {}\n\n", name.written()));
                    }
                }
                _ => {}
            }
        }
    }

    fn item(&self, module: &str, name: &Word, out: &mut Text) {
        let key = (module.to_string(), name.clone());
        if self.items.contains(&key)
            && let Some(Kind::Item(text)) = self.scope.items.get(&key)
        {
            out.part(Part::Item(key), |out| out.push(text));
            out.push("\n\n");
        }
    }
}

/// The names of the parameters of a function through which it may modify data of its caller.
#[derive(Default)]
struct MutParams {
    /// The parameters that are a `&mut` reference.
    whole: BTreeSet<Word>,
    /// Those with a `&mut` somewhere in their type (`Option<&mut T>`).
    within: BTreeSet<Word>,
}

impl MutParams {
    fn of(func: &FnDecl) -> Self {
        let params = params_of(func);
        let mut muts = Self::default();
        if params.changes_self {
            muts.whole.insert(Word::from_source("self"));
        }
        for param in &params.typed {
            let is_whole =
                matches!(&*param.ty, syn::Type::Reference(ty) if ty.mutability.is_some());
            match &*param.pat {
                syn::Pat::Ident(pat) if is_whole && pat.subpat.is_none() => {
                    muts.whole.insert(Word::of(&pat.ident));
                }
                pat if contains_mut_ref(&param.ty) => PatternNames(&mut muts.within).visit_pat(pat),
                _ => {}
            }
        }
        muts
    }
}

/// Whether a type contains a `&mut`.
fn contains_mut_ref(ty: &syn::Type) -> bool {
    struct Finder(bool);
    impl<'ast> Visit<'ast> for Finder {
        fn visit_type_reference(&mut self, ty: &'ast syn::TypeReference) {
            self.0 |= ty.mutability.is_some();
            syn::visit::visit_type_reference(self, ty);
        }
    }
    let mut finder = Finder(false);
    finder.visit_type(ty);
    finder.0
}

/// One place where a contract names an argument.
#[derive(Debug, Clone)]
struct Place {
    at: Range<usize>,
    /// `S { n }`: the field name must be written when the value is no longer just that name.
    shorthand: bool,
}

/// Returns the places where `expr` names one of the arguments `of`, or why they cannot be found.
fn names_at(expr: &str, of: &BTreeSet<Word>) -> Result<Vec<Place>, String> {
    if !of.iter().any(|name| names(expr, name)) {
        return Ok(Vec::new());
    }
    let expr = syn::parse_str::<syn::Expr>(expr.trim_end_matches(','))
        .map_err(|_| "its contract cannot be parsed".to_string())?;
    let mut finder = ArgumentFinder {
        of,
        places: Vec::new(),
        in_pattern: None,
        in_macro: None,
    };
    finder.visit_expr(&expr);
    if let Some(name) = finder.in_pattern {
        return Err(format!(
            "a pattern in its contract binds the name of its argument `{}`",
            name.written()
        ));
    }
    if let Some(name) = finder.in_macro {
        let name = name.written();
        return Err(format!("its contract uses `{name}` inside a macro"));
    }
    finder.places.sort_by_key(|place| place.at.start);
    Ok(finder.places)
}

/// The visitor of [`names_at`].
struct ArgumentFinder<'n> {
    of: &'n BTreeSet<Word>,
    places: Vec<Place>,
    /// An argument whose name a pattern binds to something else.
    in_pattern: Option<Word>,
    /// An argument among the tokens of a macro call, which cannot be analyzed.
    in_macro: Option<Word>,
}

impl ArgumentFinder<'_> {
    /// The range of the name, if the expression is exactly the name of an argument.
    fn argument(&self, expr: &syn::ExprPath) -> Option<Range<usize>> {
        let name = expr.path.get_ident()?;
        (expr.qself.is_none() && self.of.contains(&Word::of(name)))
            .then(|| name.span().byte_range())
    }
}

impl<'ast> Visit<'ast> for ArgumentFinder<'_> {
    fn visit_expr_path(&mut self, expr: &'ast syn::ExprPath) {
        if let Some(at) = self.argument(expr) {
            self.places.push(Place {
                at,
                shorthand: false,
            });
        }
        syn::visit::visit_expr_path(self, expr);
    }

    fn visit_field_value(&mut self, field: &'ast syn::FieldValue) {
        if field.colon_token.is_none()
            && let syn::Expr::Path(path) = &field.expr
            && let Some(at) = self.argument(path)
        {
            self.places.push(Place {
                at,
                shorthand: true,
            });
        } else {
            syn::visit::visit_field_value(self, field);
        }
    }

    fn visit_pat_ident(&mut self, pat: &'ast syn::PatIdent) {
        let name = Word::of(&pat.ident);
        if self.of.contains(&name) {
            self.in_pattern.get_or_insert(name);
        }
        syn::visit::visit_pat_ident(self, pat);
    }

    fn visit_macro(&mut self, mac: &'ast syn::Macro) {
        let tokens = mac.tokens.to_string();
        if let Some(name) = self.of.iter().find(|name| names(&tokens, name)) {
            self.in_macro.get_or_insert_with(|| name.clone());
        }
    }
}

/// Lowers a contract to Verus, or returns why it cannot be lowered. In an `ensures`, a `&mut`
/// argument in `muts` denotes its referent after the body, as in the check at run time: Verus writes
/// that as `final(..)`. Inside an `old(..)` it denotes the value before the call, and Verus applies
/// `old(..)` to the argument alone: `old(v.len())` becomes `(old(v).len())`. A `requires` refers to
/// the value on entry, as in Verus. The result has the same number of lines.
fn for_verus(contract: &Contract, muts: &MutParams) -> Result<String, String> {
    let mut text = contract.expr.clone();
    if contract.kind != ContractKind::Ensures {
        return Ok(text);
    }
    let olds = match &contract.olds {
        Olds::Before(olds) => olds.as_slice(),
        Olds::Misused(_) => return Err("its contract has a misused `old(..)`".to_string()),
    };
    let mut edits: Vec<(Range<usize>, String)> = Vec::new();
    for old in olds {
        // For a `&mut` inside another type, how Verus writes the value before and after the call
        // depends on the type.
        if let Some(place) = names_at(&contract.expr[old.inner.clone()], &muts.within)?.first() {
            let name = &contract.expr[old.inner.clone()][place.at.clone()];
            return Err(format!(
                "its contract has an `old(..)` of `{name}`, which contains a `&mut`"
            ));
        }
        let word = old.whole.start..old.whole.start + Old::WORD.len();
        edits.push((word, String::new()));
        // Drop the trailing comma, if any.
        let end = old.inner.end..old.whole.end;
        let lines = contract.expr[end.clone()].matches('\n').count();
        edits.push((end, format!("{})", "\n".repeat(lines))));
    }
    for place in names_at(&contract.expr_without_old(), &muts.whole)? {
        let is_before = olds.iter().any(|old| old.inner.contains(&place.at.start));
        let when = if is_before { Old::WORD } else { "final" };
        let name = &contract.expr[place.at.clone()];
        let replacement = match place.shorthand {
            true => format!("{name}: {when}({name})"),
            false => format!("{when}({name})"),
        };
        edits.push((place.at, replacement));
    }
    edits.sort_by_key(|(at, _)| at.start);
    for (at, replacement) in edits.into_iter().rev() {
        text.replace_range(at, &replacement);
    }
    Ok(text)
}

fn emit_fn(func: &FnDecl, file: Option<&str>, out: &mut Text) {
    let of = |kind: ContractKind| {
        let contracts = func
            .contracts
            .iter()
            .filter(move |contract| contract.kind == kind);
        contracts.collect::<Vec<_>>()
    };
    let (requires, ensures) = (of(ContractKind::Requires), of(ContractKind::Ensures));
    let (returns, bounds) = func.return_type.as_deref().map_or((None, ""), |text| {
        let (ty, bounds) = text.split_at(where_at(text).unwrap_or(text.len()));
        (Some(ty.trim()), bounds)
    });
    let ret = match returns {
        // The return value is named only when a contract refers to it.
        Some(ty)
            if ensures
                .iter()
                .any(|one| names(&one.expr, &Word::from_source("result"))) =>
        {
            format!(" -> (result: {ty})")
        }
        Some(ty) => format!(" -> {ty}"),
        None => String::new(),
    };
    let at = |line: usize, in_contract: bool| Source {
        file: file.map(str::to_string),
        line,
        in_contract,
    };
    let head = func.head_span.line;
    let (visibility, qualifiers) = (&func.visibility, func.qualifiers);
    let is_seen = func.requires_and_ensures().next().is_some();
    if !is_seen {
        out.push("#[verifier::external_body]\n");
    }
    // Verus does not accept `mut self`; the `mut` makes no difference to a caller.
    let params = match func
        .params
        .trim_start_matches(['(', ' ', '\n'])
        .strip_prefix("mut self")
    {
        Some(rest) if !is_seen => format!("(self{rest}"),
        _ => func.params.clone(),
    };
    out.from(
        &format!(
            "{visibility}{qualifiers}fn {}{}{params}{ret}\n",
            func.name.written(),
            func.generics
        ),
        at(head, false),
    );
    if !bounds.is_empty() {
        out.from(&format!("{}\n", bounds.trim_end()), at(head, false));
    }
    let muts = MutParams::of(func);
    for (word, contracts) in [("requires", requires), ("ensures", ensures)] {
        if !contracts.is_empty() {
            out.push(&format!("    {word}\n"));
            for one in contracts {
                // A contract that cannot be lowered belongs to a function that is not given to
                // Verus.
                let expr = for_verus(one, &muts).unwrap_or_else(|_| one.expr.clone());
                out.from(
                    &format!("        {},\n", expr.trim_end_matches(',')),
                    at(one.span.line, true),
                );
            }
        }
    }
    if is_seen {
        out.from(&func.body, at(func.body_span.line, false));
    } else {
        out.push("{ unimplemented!() }");
    }
    out.push("\n");
}

/// The source of a line of the generated code.
#[derive(Debug, Clone)]
pub struct Source {
    pub file: Option<String>,
    pub line: usize,
    pub in_contract: bool,
}

/// The generated code, with the source and the part of its lines.
#[derive(Debug, Clone, Default)]
struct Text {
    code: String,
    line: usize,
    sources: BTreeMap<usize, Source>,
    /// The lines of each function and item.
    parts: Vec<(Range<usize>, Part)>,
}

impl Text {
    fn push(&mut self, text: &str) {
        self.line += text.matches('\n').count();
        self.code.push_str(text);
    }

    /// Appends text whose first line comes from `first`, and the others from the lines after it.
    fn from(&mut self, text: &str, first: Source) {
        for offset in 0..text.lines().count() {
            self.sources.insert(
                self.line + offset,
                Source {
                    line: first.line + offset,
                    ..first.clone()
                },
            );
        }
        self.push(text);
    }

    fn part(&mut self, part: Part, write: impl FnOnce(&mut Self)) {
        let start = self.line;
        write(self);
        self.parts.push((start..self.line + 1, part));
    }
}

/// A piece of the generated code that can be left out.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Part {
    Function(Key),
    /// By module and name.
    Item((String, Word)),
}

/// The parts that are left out in any case, with the reasons.
#[derive(Debug, Clone, Default)]
pub struct Refused {
    /// The parts that Verus rejected, with its error message.
    rejected: BTreeMap<Part, String>,
    /// The errors of rsfx itself: a function that is already wrong is not worth verifying.
    diagnostics: Vec<Diagnostic>,
}

impl Refused {
    pub fn by_rsfx(diagnostics: &[Diagnostic]) -> Self {
        Self {
            diagnostics: diagnostics
                .iter()
                .filter(|d| d.is_error())
                .cloned()
                .collect(),
            ..Self::default()
        }
    }

    /// Returns the reason to leave out a function of this file that rsfx reports an error in.
    fn of_function(&self, func: &FnDecl, file: Option<&str>) -> Option<String> {
        let end = func.body_span.line + func.body.matches('\n').count();
        let mut in_file = self
            .diagnostics
            .iter()
            .filter(|d| d.file.as_deref() == file);
        let found = in_file.find(|d| (func.span.line..=end).contains(&d.line))?;
        Some(format!(
            "rsfx reports {} at line {}",
            found.code, found.line
        ))
    }

    /// Leaves out the part that contains this line. Returns `false` if no part that can be left out
    /// contains it.
    pub fn add(&mut self, lowered: &LoweredVerus, line: usize, why: &str) -> bool {
        let mut parts = lowered.text.parts.iter();
        let Some((_, part)) = parts.find(|(lines, _)| lines.contains(&line)) else {
            return false;
        };
        self.rejected
            .entry(part.clone())
            .or_insert_with(|| why.to_string());
        true
    }
}

/// One import of a `use`.
struct Use {
    visibility: String,
    import: Import,
}

enum Import {
    /// A name, with its alias when `as` renames it.
    Named { path: Vec<Word>, here: Option<Word> },
    /// A glob import (`::*`).
    Glob { path: Vec<Word> },
}

impl Import {
    fn path(&self) -> &[Word] {
        match self {
            Self::Named { path, .. } | Self::Glob { path } => path,
        }
    }
}

impl std::fmt::Display for Use {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let path = joined(self.import.path());
        write!(f, "{}use {path}", self.visibility)?;
        match &self.import {
            Import::Glob { .. } => f.write_str("::*;"),
            Import::Named {
                here: Some(here), ..
            } => write!(f, " as {};", here.written()),
            Import::Named { here: None, .. } => f.write_str(";"),
        }
    }
}

fn uses_in(text: &str) -> Vec<Use> {
    let mut all = Vec::new();
    for item in syn::parse_str::<syn::File>(text)
        .map(|file| file.items)
        .unwrap_or_default()
    {
        let syn::Item::Use(item) = item else {
            continue;
        };
        let visibility = match &item.vis {
            syn::Visibility::Inherited => String::new(),
            vis => format!("{} ", &text[vis.span().byte_range()]),
        };
        let mut imports = Imports::default();
        imports.add(&item.tree, &mut Vec::new());
        let mut names: Vec<_> = imports.names.into_iter().collect();
        names.sort();
        for (here, path) in names {
            let here = Some(here).filter(|here| path.last() != Some(here));
            all.push(Use {
                visibility: visibility.clone(),
                import: Import::Named { path, here },
            });
        }
        for path in imports.globs {
            all.push(Use {
                visibility: visibility.clone(),
                import: Import::Glob { path },
            });
        }
    }
    all
}

fn name_of(item: &syn::Item) -> Option<Word> {
    match item {
        syn::Item::Struct(item) => Some(Word::of(&item.ident)),
        syn::Item::Enum(item) => Some(Word::of(&item.ident)),
        syn::Item::Const(item) => Some(Word::of(&item.ident)),
        syn::Item::Type(item) => Some(Word::of(&item.ident)),
        _ => None,
    }
}

fn tokens_of(text: &str) -> Result<TokenStream, String> {
    text.parse()
        .map_err(|error: proc_macro2::LexError| error.to_string())
}

/// Collects the type parameters that follow the name of an item, or that start the tokens: they do
/// not refer to items.
fn generic_names(tokens: &TokenStream, names: &mut BTreeSet<Word>) {
    let mut depth = 0usize;
    let mut starts = false;
    for token in tokens.clone() {
        match token {
            TokenTree::Punct(p) => match p.as_char() {
                '<' => {
                    depth += 1;
                    starts = depth == 1;
                }
                '>' => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        return;
                    }
                }
                ',' => starts = depth == 1,
                '\'' => {}
                '=' | ':' | ';' if depth == 0 => return,
                _ => starts = false,
            },
            TokenTree::Ident(name) if starts && name != "const" => {
                names.insert(Word::of(&name));
                starts = false;
            }
            TokenTree::Group(body) if depth == 0 && body.delimiter() == Delimiter::Brace => return,
            _ => {}
        }
    }
}

/// Collects the names that patterns bind.
struct PatternNames<'n>(&'n mut BTreeSet<Word>);

impl<'ast> Visit<'ast> for PatternNames<'_> {
    fn visit_pat_ident(&mut self, pat: &'ast syn::PatIdent) {
        let name = Word::of(&pat.ident);
        // `None` and `MOST` in a pattern bind no new names.
        if name.key().starts_with(|ch: char| !ch.is_uppercase()) {
            self.0.insert(name);
        }
        syn::visit::visit_pat_ident(self, pat);
    }

    /// The names of the items declared in a body are local to it.
    fn visit_item(&mut self, item: &'ast syn::Item) {
        let function = match item {
            syn::Item::Fn(item) => Some(Word::of(&item.sig.ident)),
            _ => None,
        };
        self.0.extend(function.or_else(|| name_of(item)));
        syn::visit::visit_item(self, item);
    }
}

/// The names that a signature declares: its type parameters and its parameters.
fn own_names(candidate: &Candidate<'_>) -> Result<BTreeSet<Word>, String> {
    let mut own = BTreeSet::from([Word::from_source("result")]);
    let header = candidate.header.as_deref().unwrap_or_default();
    if let Some(generics) = header
        .strip_prefix("impl")
        .filter(|rest| rest.trim_start().starts_with('<'))
    {
        generic_names(&tokens_of(generics)?, &mut own);
    }
    let func = &candidate.placed.func;
    generic_names(&tokens_of(&func.generics)?, &mut own);
    for param in params_of(func).typed {
        PatternNames(&mut own).visit_pat(&param.pat);
    }
    Ok(own)
}

fn has_question(tokens: &TokenStream) -> bool {
    tokens.clone().into_iter().any(|token| match token {
        TokenTree::Group(group) => has_question(&group.stream()),
        TokenTree::Punct(p) => p.as_char() == '?',
        _ => false,
    })
}

/// The byte position of the `where` clause that follows a type.
pub fn where_at(text: &str) -> Option<usize> {
    let tokens: TokenStream = text.parse().ok()?;
    let mut idents = tokens.into_iter().filter_map(|token| match token {
        TokenTree::Ident(word) if word == "where" => Some(word.span().byte_range().start),
        _ => None,
    });
    idents.next()
}

/// Whether an expression contains this identifier.
pub fn names(expr: &str, name: &Word) -> bool {
    fn within(tokens: TokenStream, name: &Word) -> bool {
        tokens.into_iter().any(|token| match token {
            TokenTree::Group(group) => within(group.stream(), name),
            TokenTree::Ident(word) => Word::of(&word) == *name,
            _ => false,
        })
    }
    expr.parse().is_ok_and(|tokens| within(tokens, name))
}

/// Whether the first name of a path that leaves the program names a crate, not a type.
fn is_crate(name: &str) -> bool {
    let is_primitive = matches!(
        name,
        "bool"
            | "char"
            | "str"
            | "u8"
            | "u16"
            | "u32"
            | "u64"
            | "u128"
            | "usize"
            | "i8"
            | "i16"
            | "i32"
            | "i64"
            | "i128"
            | "isize"
            | "f32"
            | "f64"
            | "vstd"
    );
    !is_primitive && name.starts_with(|ch: char| ch.is_lowercase())
}

/// Whether a name is a Rust keyword that may come before a `(`.
fn is_keyword(name: &str) -> bool {
    matches!(
        name,
        "if" | "while"
            | "match"
            | "return"
            | "in"
            | "as"
            | "let"
            | "mut"
            | "ref"
            | "move"
            | "for"
            | "else"
            | "break"
            | "fn"
            | "pub"
            | "impl"
            | "dyn"
            | "where"
            | "const"
            | "unsafe"
            | "loop"
            | "crate"
            | "super"
            | "self"
    )
}

/// The built-in derives of Rust.
const DERIVES: [&str; 9] = [
    "Clone",
    "Copy",
    "Debug",
    "Default",
    "PartialEq",
    "Eq",
    "PartialOrd",
    "Ord",
    "Hash",
];

fn without_attrs(text: &str, attrs: &[syn::Attribute]) -> String {
    let end = attrs
        .iter()
        .map(|attr| attr.span().byte_range().end)
        .max()
        .unwrap_or(0);
    text[end..].trim().to_string()
}

/// The text of an item without its attributes, except the built-in derives and `#[default]`. The
/// text starts at the byte position `base`.
fn strip_attrs(text: &str, base: usize, attrs: &[&syn::Attribute]) -> String {
    let mut out = String::new();
    let mut done = 0;
    let mut attrs = attrs.to_vec();
    attrs.sort_by_key(|attr| attr.span().byte_range().start);
    for attr in attrs {
        let place = attr.span().byte_range();
        out.push_str(&text[done..place.start - base]);
        done = place.end - base;
        if is_name(attr.path(), "default") {
            out.push_str("#[default]");
        } else if is_name(attr.path(), "derive") {
            let mut kept = Vec::new();
            let _ = attr.parse_nested_meta(|meta| {
                let name = meta.path.segments.last().map(|last| Word::of(&last.ident));
                let name = name.filter(|name| DERIVES.contains(&name.key()));
                kept.extend(name.map(|name| name.written().to_string()));
                Ok(())
            });
            if !kept.is_empty() {
                out.push_str(&format!("#[derive({})]", kept.join(", ")));
            }
        }
    }
    out.push_str(&text[done..]);
    let lines = out
        .lines()
        .map(str::trim_end)
        .filter(|line| !line.trim().is_empty());
    lines.collect::<Vec<_>>().join("\n")
}

/// Writes `'static` in the references of a constant's type, because Verus does not infer it.
fn with_static(mut text: String) -> String {
    struct Elided(Vec<usize>);
    impl<'ast> Visit<'ast> for Elided {
        fn visit_type_reference(&mut self, ty: &'ast syn::TypeReference) {
            if ty.lifetime.is_none() {
                self.0.push(ty.and_token.span().byte_range().end);
            }
            syn::visit::visit_type_reference(self, ty);
        }
    }
    let mut elided = Elided(Vec::new());
    if let Ok(item) = syn::parse_str::<syn::ItemConst>(&text) {
        elided.visit_type(&item.ty);
    }
    for at in elided.0.into_iter().rev() {
        text.insert_str(at, "'static ");
    }
    text
}

/// Makes an item and its fields `pub`: the contract of a public function may not refer to a private
/// item, and visibility makes no difference to a proof.
fn make_pub(mut text: String) -> String {
    let Ok(item) = syn::parse_str::<syn::Item>(&text) else {
        return text;
    };
    let mut places: Vec<(&syn::Visibility, usize)> = Vec::new();
    let start = |tokens: &dyn ToTokens| tokens.span().byte_range().start;
    match &item {
        syn::Item::Const(item) => places.push((&item.vis, start(&item.const_token))),
        syn::Item::Type(item) => places.push((&item.vis, start(&item.type_token))),
        syn::Item::Enum(item) => places.push((&item.vis, start(&item.enum_token))),
        syn::Item::Struct(item) => {
            places.push((&item.vis, start(&item.struct_token)));
            places.extend(item.fields.iter().map(|field| match &field.ident {
                Some(name) => (&field.vis, start(name)),
                None => (&field.vis, start(&field.ty)),
            }));
        }
        _ => {}
    }
    for (visibility, name) in places.into_iter().rev() {
        let from = if matches!(visibility, syn::Visibility::Inherited) {
            name
        } else {
            start(visibility)
        };
        text.replace_range(from..name, "pub ");
    }
    text
}

/// Removes the attributes from a token stream.
fn without_attr_tokens(tokens: TokenStream) -> TokenStream {
    let mut out = Vec::new();
    let mut tokens = tokens.into_iter().peekable();
    while let Some(token) = tokens.next() {
        if matches!(&token, TokenTree::Punct(hash) if hash.as_char() == '#')
            && matches!(tokens.peek(), Some(TokenTree::Group(_)))
        {
            tokens.next();
            continue;
        }
        out.push(token);
    }
    out.into_iter().collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::parser::parse_program;

    fn lowered(src: &str) -> LoweredVerus {
        let program = parse_program(src).unwrap();
        lower_to_verus(&Configured::of(&program, None), &Refused::default())
    }

    #[test]
    fn lowers_contracted_functions_into_verus_block_and_skips_uncontracted() {
        let lowered = lowered(
            r#"
fn safe_add(a: u64, b: u64) -> u64
    with {}
    requires a <= 1000
    requires b <= 1000
    ensures result == a + b
{
    a + b
}

fn main() with { Console } {
    println!("{}", safe_add(10, 20));
}
"#,
        );
        assert_eq!(lowered.verified_functions, vec!["safe_add"]);
        assert!(lowered.uncovered.is_empty());
        assert!(lowered.code().contains("use vstd::prelude::*;"));
        assert!(lowered.code().contains("verus! {"));
        assert!(
            lowered
                .code()
                .contains("fn safe_add(a: u64, b: u64) -> (result: u64)")
        );
        assert!(
            lowered
                .code()
                .contains("requires\n        a <= 1000,\n        b <= 1000,")
        );
        assert!(lowered.code().contains("ensures\n        result == a + b,"));
        assert!(!lowered.code().contains("println"));
    }

    #[test]
    fn in_an_ensures_a_mut_argument_denotes_the_value_after_the_body() {
        for (source, written) in [
            (
                "fn f(n: &mut u32) ensures *n > 0 { *n = 1; }",
                "    ensures\n        *final(n) > 0,\n",
            ),
            (
                "struct S { n: u64 }\nimpl S { fn f(&mut self, n: u64) ensures self.n == n { self.n = n; } }",
                "    ensures\n        final(self).n == n,\n",
            ),
            (
                "fn f(v: &mut Vec<u64>) ensures v.len() == 1 { v.clear(); v.push(1); }",
                "    ensures\n        final(v).len() == 1,\n",
            ),
            (
                "fn f(v: &mut Vec<u64>, x: u64) ensures v[0] == x { v.insert(0, x); }",
                "    ensures\n        final(v)[0] == x,\n",
            ),
            (
                "fn f(a: &mut u32, b: &mut u32) ensures *a == *b { *a = *b; }",
                "    ensures\n        *final(a) == *final(b),\n",
            ),
            (
                "struct S<T> { n: T }\nfn f(n: &mut u32) ensures *(S { n }).n == 0 { *n = 0; }",
                "    ensures\n        *(S { n: final(n) }).n == 0,\n",
            ),
            (
                "fn f(n: &mut u32, most: u32)\n    ensures *n > 0\n        && *n <= most\n{ *n = most; }",
                "    ensures\n        *final(n) > 0\n        && *final(n) <= most,\n",
            ),
            (
                "fn f(n: &mut u32) requires *n < 10 ensures *n < 11 { *n += 1; }",
                "    requires\n        *n < 10,\n    ensures\n        *final(n) < 11,\n",
            ),
            (
                "fn f(n: &u32, m: u32) -> u32 ensures result == *n + m { *n + m }",
                "    ensures\n        result == *n + m,\n",
            ),
        ] {
            let lowered = lowered(source);
            assert!(lowered.uncovered.is_empty(), "{source}");
            assert!(
                lowered.code().contains(written),
                "{source}: {}",
                lowered.code()
            );
        }
    }

    #[test]
    fn an_ensures_whose_mut_argument_cannot_be_found_is_uncovered() {
        for (contract, reason) in [
            (
                "(match *n { n => n > 0 })",
                "a pattern in its contract binds the name of its argument `n`",
            ),
            (
                "[1].iter().all(|n: &u32| *n > 0) && *n > 0",
                "a pattern in its contract binds the name of its argument `n`",
            ),
            (
                "vec![*n].len() == 1",
                "its contract uses `n` inside a macro",
            ),
            ("*n > 0 ==> *n > 1", "its contract cannot be parsed"),
        ] {
            let lowered = lowered(&format!(
                "fn f(n: &mut u32)\n    ensures {contract}\n{{}}\n"
            ));
            let reasons: Vec<&str> = lowered
                .uncovered
                .iter()
                .map(|one| one.reason.as_str())
                .collect();
            assert_eq!(reasons, [reason], "{contract}");
        }
    }

    #[test]
    fn an_uncovered_function_is_reported_with_the_reason() {
        let reason_of_f = |body: &str| {
            let src = format!(
                r#"
use serde_json::Value;
#[effect]
trait Clock {{ fn now(&self) -> u64; }}
trait Size {{ fn size(&self) -> u64; }}
struct Foreign {{ v: Value }}
struct Own {{ n: u64 }}
impl Own {{ fn get(&self) -> u64 {{ self.n }} }}
impl Size for Own {{ fn size(&self) -> u64 requires self.n > 0 {{ self.n }} }}
fn plain(n: u64) -> u64 {{ n }}
fn proved(n: u64) -> u64 ensures result == n {{ n }}
{body}
"#
            );
            let lowered = lowered(&src);
            let of_f = lowered
                .uncovered
                .into_iter()
                .find(|one| one.function == "f");
            of_f.map(|one| one.reason).unwrap_or_default()
        };
        for (body, reason) in [
            (
                "fn f(n: u64) -> u64 with { Clock } ensures result >= n { n + Clock::now() }",
                "it has the effect `Clock`",
            ),
            // The program has an effect of that name, which these are not.
            (
                "fn f(n: u64) -> u64 with { std::Clock } ensures result == n { n }",
                "it has the effect `std::Clock`",
            ),
            (
                "fn f(t: &std::time::Instant) requires true { t.elapsed(); }",
                "it calls `elapsed`, which has the effect `std::Clock`",
            ),
            ("fn f(n: u64) -> u64 ensures result == n { plain(n) }", ""),
            ("fn f(o: &Own) -> u64 ensures result == o.n { o.get() }", ""),
            (
                "fn f(n: u64) requires n > 0 { loud(n) }\nfn loud(n: u64) with { Console } { println!(\"{n}\"); }",
                "it calls `loud`: it has the effect `Console`",
            ),
            (
                "fn f(n: u64) requires n > 0 { foreign(n); }\nfn foreign(n: u64) -> Foreign { loop {} }",
                "it calls `foreign`: in `Foreign`, which it depends on: it uses `serde_json::Value`, which is from another crate",
            ),
            (
                "fn f(n: u64) -> u64 ensures result == proved(n) { n }",
                "its contract calls `proved`, which is not a `spec` function",
            ),
            (
                "fn f(n: u64) -> String ensures result.len() > 0 { format!(\"{n}\") }",
                "it uses `format!`",
            ),
            (
                "fn f(v: &Foreign) requires true {}",
                "in `Foreign`, which it depends on: it uses `serde_json::Value`, which is from another crate",
            ),
            (
                "fn f<S: Size>(s: &S) requires true {}",
                "it uses the trait `Size`",
            ),
            (
                "fn f(n: u64) -> u64 ensures result == n { g(n) }\nfn g(n: u64) -> u64 ensures result == n { format!(\"\"); n }",
                "it calls `g`, which is not covered itself",
            ),
            ("fn f(n: u64) -> u64 ensures result == n { proved(n) }", ""),
        ] {
            assert_eq!(reason_of_f(body), reason, "{body}");
        }
    }
}
