//! `#[seal_fields(Type::field, ..)]` on a `mod`: only that module, and those inside of it, use the
//! field of a value ([`E0412`](crate::domain::code::RsfxCode::E0412)). Rust ties the visibility of
//! a field to the module of its struct; this leaves a field to another one, such as the text of an
//! attribute to the module that says what it means.
//!
//! ```text
//! x.text                    uses it: to read, to borrow, to assign, to call a method on
//! Attr { text, .. }         as a pattern, uses it; with `text: _` or without `text` it does not
//! Attr { text: s }          as an expression makes a value, and is free to all
//! ```
//!
//! Looked at are the bodies of functions and methods, contracts, the values of `const` and
//! `static`, and `macro_rules!`: what a macro is made of belongs to the module that defines it.
//!
//! ## Whose field it is
//!
//! A pattern says so by its path. For `x.text` the type of `x` is read as far as that goes
//! without the compiler (`types`), and followed to the module that declares it, so a field of
//! the same name of another struct is told apart, also where the two structs have one name.
//! [`E0412`](crate::domain::code::RsfxCode::E0412) is said where the struct is known to be the
//! sealed one, and nothing where it is known to be another. Between the two,
//! [`W0405`](crate::domain::code::RsfxCode::W0405) is said.
//!
//! ## Diagnostics
//!
//! - [`E0412`](crate::domain::code::RsfxCode::E0412): fix by asking the module: call a function
//!   of it.
//! - [`E0413`](crate::domain::code::RsfxCode::E0413): fix by naming a field of a struct of the
//!   program (`Type::field`), on a `mod`, and in one module alone.
//! - [`W0405`](crate::domain::code::RsfxCode::W0405): fix by writing the type
//!   (`let x: Type = ..`).
//!
//! ## Limitations
//!
//! What `#[derive(..)]` makes is not looked at: it copies, compares or shows the field, and does
//! not say what it means. A type that is declared inside of a function is taken for one of the
//! same name outside of it.

use std::collections::{BTreeMap, BTreeSet};

use proc_macro2::{Delimiter, Span as ProcSpan, TokenStream, TokenTree};
use syn::spanned::Spanned;
use syn::visit::Visit;
use syn::{Expr, Pat};

use crate::domain::ast::{About, Diagnostic, FnDecl, Item, Program, SealedField, Span};
use crate::domain::body::parse_body;
use crate::domain::code::RsfxCode;
use crate::domain::flow::{Matches, macro_args, matches_args};
use crate::domain::no_alloc::ProgramReturns;
use crate::domain::parser::{is_seal_fields, seal_fields};
use crate::domain::symbols::{
    Home, Imports, Placed, Symbols, Ty, contracts_with_args, is_within, names_of, params_of,
    submodule,
};
use crate::domain::types::{self, RANGE, Reading, member};

/// A field of a struct, known by the module that declares the struct.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct FieldKey {
    module: String,
    of: String,
    field: String,
}

/// The sealed fields, each with the module it is left to.
type Seals = BTreeMap<FieldKey, String>;

/// Enforce `#[seal_fields(..)]` across the program.
pub fn check_seal_fields(program: &Program, symbols: &Symbols, diagnostics: &mut Vec<Diagnostic>) {
    let mut seals = Seals::new();
    let mut contested = BTreeSet::new();
    read_seals(
        program,
        "",
        symbols,
        &mut seals,
        &mut contested,
        diagnostics,
    );
    // Neither of two modules has the field to itself.
    seals.retain(|key, _| !contested.contains(key));
    if seals.is_empty() {
        return;
    }
    let (code, _) = symbols.code_of(program);
    let returns = ProgramReturns::new(code.clone(), symbols);
    for placed in code.iter().filter(|placed| !placed.is_contract) {
        check_code(placed, &seals, symbols, &returns, diagnostics);
        for contract in contracts_with_args(placed) {
            check_code(&contract, &seals, symbols, &returns, diagnostics);
        }
    }
    check_macros(program, "", &seals, symbols, diagnostics);
}

// ---- the attribute ----

fn read_seals(
    program: &Program,
    module: &str,
    symbols: &Symbols,
    seals: &mut Seals,
    contested: &mut BTreeSet<FieldKey>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let file = symbols.file_of(module);
    let mut say = |about: About, message: String, line: usize| {
        let said = Diagnostic::new(RsfxCode::E0413, message, line);
        diagnostics.push(said.in_file(file).about(about));
    };
    for item in &program.items {
        for line in misplaced(item) {
            let message = "`#[seal_fields(..)]` stands on a `mod` alone".to_string();
            say(About::Code, message, line);
        }
        let Item::ModInline {
            name,
            contract,
            span,
            ..
        } = item
        else {
            continue;
        };
        let owner = submodule(module, name);
        for sealed in &contract.seal_fields {
            let fields = match sealed {
                Ok(fields) => fields,
                Err(why) => {
                    let message = format!(
                        "module `{owner}` has a malformed `#[seal_fields(..)]`: {why}; write `#[seal_fields(Type::field)]`"
                    );
                    say(About::Code, message, span.line);
                    continue;
                }
            };
            for sealed in fields {
                match key_of(sealed, &owner, symbols) {
                    Ok(key) => {
                        let first = seals.entry(key.clone()).or_insert_with(|| owner.clone());
                        if *first != owner {
                            let message = format!(
                                "modules `{first}` and `{owner}` both seal `{}::{}`: a field is left to one module",
                                key.of, key.field
                            );
                            say(About::Code, message, span.line);
                            contested.insert(key);
                        }
                    }
                    Err(why) => {
                        let message = format!(
                            "module `{owner}` seals `{}::{}`, but {why}",
                            sealed.of.join("::"),
                            sealed.field
                        );
                        say(About::Name, message, span.line);
                    }
                }
            }
        }
    }
    for item in &program.items {
        if let Item::ModInline { name, program, .. } = item {
            let inner = submodule(module, name);
            read_seals(program, &inner, symbols, seals, contested, diagnostics);
        }
    }
}

/// The field a `#[seal_fields(..)]` of `owner` names, or why it names none.
fn key_of(sealed: &SealedField, owner: &str, symbols: &Symbols) -> Result<FieldKey, String> {
    let shown = sealed.of.join("::");
    let home = symbols.home_of(&sealed.of, owner, &Imports::default());
    let Home::Own { module, name } = home else {
        return Err(format!(
            "`{shown}` leads to no struct of the program from inside of the module"
        ));
    };
    let Some(fields) = symbols.fields_at(&module, &name) else {
        return Err(format!("`{shown}` is no struct"));
    };
    if !fields.contains(&sealed.field) {
        return Err(format!("the struct has no field `{}`", sealed.field));
    }
    Ok(FieldKey {
        module,
        of: name,
        field: sealed.field.clone(),
    })
}

/// The lines of the `#[seal_fields(..)]`s on what is no module.
fn misplaced(item: &Item) -> Vec<usize> {
    struct Attrs(Vec<usize>);
    impl<'ast> Visit<'ast> for Attrs {
        fn visit_attribute(&mut self, attr: &'ast syn::Attribute) {
            if is_seal_fields(attr) {
                self.0.push(attr.span().start().line);
            }
        }
    }
    let of_fn = |func: &FnDecl| -> Vec<usize> {
        let sealing = func.attrs.iter().filter(|a| seal_fields(&a.text).is_some());
        sealing.map(|attr| attr.span.line).collect()
    };
    let in_text = |text: &str, span: &Span| -> Vec<usize> {
        let mut attrs = Attrs(Vec::new());
        if let Ok(file) = syn::parse_str::<syn::File>(text) {
            attrs.visit_file(&file);
        }
        attrs.0.iter().map(|line| span.line + line - 1).collect()
    };
    match item {
        Item::Function(func) => of_fn(func),
        Item::ImplBlock(block) => {
            let of_block = in_text(&format!("{} {{}}", block.header), &block.span);
            let of_methods = block.methods.iter().flat_map(of_fn);
            of_block.into_iter().chain(of_methods).collect()
        }
        Item::RawRust { text, span, .. } => in_text(text, span),
        Item::LinearStruct(decl, _) | Item::EffectStruct(decl) => {
            in_text(&decl.raw_struct, &decl.span)
        }
        _ => Vec::new(),
    }
}

// ---- the code ----

fn check_code(
    placed: &Placed<'_>,
    seals: &Seals,
    symbols: &Symbols,
    returns: &ProgramReturns<'_>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    if holds_all(&placed.module, seals) {
        return;
    }
    let func = &*placed.func;
    // A body that cannot be read is said elsewhere.
    let Ok(body) = parse_body(&func.body, func.body_span.line) else {
        return;
    };
    let uses = types::uses_in(func);
    let mut scan = Scan {
        seals,
        symbols,
        module: &placed.module,
        owner_home: &placed.owner_home,
        reading: types::read_placed(placed, &uses, symbols, returns),
        uses,
        line_of: Lines::Of(func.span.line),
        what: if placed.nameless {
            format!("the value of `{}`", func.name)
        } else {
            format!("function `{}`", func.name)
        },
        said: BTreeSet::new(),
    };
    if !placed.is_contract {
        // The head is put together anew when it is read: its lines are not those of the file.
        for param in &params_of(func).typed {
            scan.visit_pat(&param.pat);
        }
    }
    scan.line_of = Lines::From(func.body_span.line);
    scan.visit_block(&body.block);
    scan.finish(diagnostics);
}

/// What a `macro_rules!` is made of is the code of the module it stands in, wherever it is
/// called. Those inside of functions are met there.
fn check_macros(
    program: &Program,
    module: &str,
    seals: &Seals,
    symbols: &Symbols,
    diagnostics: &mut Vec<Diagnostic>,
) {
    for item in &program.items {
        match item {
            Item::RawRust { text, span, .. } if !holds_all(module, seals) => {
                let items = syn::parse_str::<syn::File>(text).map(|file| file.items);
                for item in items.unwrap_or_default() {
                    let syn::Item::Macro(item) = item else {
                        continue;
                    };
                    let Some(name) = &item.ident else { continue };
                    let mut scan = Scan {
                        seals,
                        symbols,
                        module,
                        owner_home: &Home::Unknown,
                        reading: Reading::default(),
                        uses: Imports::default(),
                        line_of: Lines::From(span.line),
                        what: format!("macro `{name}`"),
                        said: BTreeSet::new(),
                    };
                    scan.tokens(item.mac.tokens.clone());
                    scan.finish(diagnostics);
                }
            }
            Item::ModInline { name, program, .. } => {
                let inner = submodule(module, name);
                check_macros(program, &inner, seals, symbols, diagnostics);
            }
            _ => {}
        }
    }
}

fn holds_all(module: &str, seals: &Seals) -> bool {
    seals.values().all(|owner| is_within(module, owner))
}

#[derive(Clone, Copy)]
enum Lines {
    /// All of it counts as on this line.
    Of(usize),
    /// Its first line is this one.
    From(usize),
}

/// Whose field is used.
enum Whose<'a> {
    /// The sealed one, that this module has.
    Sealed(&'a FieldKey, &'a str),
    Other,
    Unknown,
}

/// Where rsfx could not tell whose field it is.
#[derive(Clone, Copy)]
enum Unsure {
    /// `x.field`, by the type of `x`.
    Value,
    /// `Name { field, .. }`, by the name.
    Pattern,
    /// In what a macro is given, or made of.
    Macro,
}

struct Scan<'a> {
    seals: &'a Seals,
    symbols: &'a Symbols,
    module: &'a str,
    owner_home: &'a Home,
    uses: Imports,
    reading: Reading,
    line_of: Lines,
    /// What the code is, as a diagnostic says it.
    what: String,
    /// Once for each line: by line, code and message.
    said: BTreeSet<(usize, bool, String)>,
}

impl<'a> Scan<'a> {
    fn finish(self, diagnostics: &mut Vec<Diagnostic>) {
        let file = self.symbols.file_of(self.module);
        for (line, is_sure, message) in self.said {
            let said = if is_sure {
                Diagnostic::new(RsfxCode::E0412, message, line)
            } else {
                Diagnostic::new(RsfxCode::W0405, message, line)
            };
            diagnostics.push(said.in_file(file));
        }
    }

    fn line(&self, span: ProcSpan) -> usize {
        match self.line_of {
            Lines::Of(line) => line,
            Lines::From(first) => first + span.start().line.saturating_sub(1),
        }
    }

    /// The module the code stands in, as a diagnostic says it.
    fn place(&self) -> String {
        if self.module.is_empty() {
            "the crate root".to_string()
        } else {
            format!("module `{}`", self.module)
        }
    }

    /// The seals that this code is outside of.
    fn closed(&self) -> impl Iterator<Item = (&'a FieldKey, &'a str)> {
        let module = self.module;
        self.seals
            .iter()
            .map(|(key, owner)| (key, owner.as_str()))
            .filter(move |(_, owner)| !is_within(module, owner))
    }

    fn sealed(&mut self, key: &FieldKey, owner: &str, span: ProcSpan) {
        let message = format!(
            "{} in {} uses the field `{}::{}`, which `#[seal_fields(..)]` leaves to module `{owner}`",
            self.what,
            self.place(),
            key.of,
            key.field
        );
        self.said.insert((self.line(span), true, message));
    }

    /// A field of the name of a sealed one, of what is not known.
    fn unsure(&mut self, field: &str, why: Unsure, span: ProcSpan) {
        let all: Vec<_> = self
            .closed()
            .filter(|(key, _)| key.field == field)
            .collect();
        for (key, owner) in all {
            let hint = match why {
                Unsure::Value => {
                    "rsfx cannot tell the type of the value; write it (`let x: Type = ..`)"
                }
                Unsure::Pattern => "rsfx cannot tell the type of the pattern; bring it in by `use`",
                Unsure::Macro => {
                    "rsfx cannot tell what the macro does with it; take the value out of the macro"
                }
            };
            let message = format!(
                "{} in {} may use the field `{}::{field}`, which `#[seal_fields(..)]` leaves to module `{owner}`: {hint}",
                self.what,
                self.place(),
                key.of
            );
            self.said.insert((self.line(span), false, message));
        }
    }

    fn of_home(&self, home: &Home, field: &str) -> Whose<'a> {
        match home {
            Home::Own { module, name } => {
                let mut closed = self.closed();
                if let Some((key, owner)) = closed
                    .find(|(key, _)| key.module == *module && key.of == *name && key.field == field)
                {
                    return Whose::Sealed(key, owner);
                }
                match self.symbols.fields_at(module, name) {
                    Some(fields) if fields.iter().any(|one| one == field) => Whose::Other,
                    // Through a `Deref`, to what is not known.
                    _ => Whose::Unknown,
                }
            }
            Home::Outside => Whose::Other,
            Home::Unknown | Home::Written(_) | Home::Bound(_) => Whose::Unknown,
        }
    }

    /// Whose field `field` of a value of this type is.
    fn whose(&self, ty: Option<&Ty>, field: &str) -> Whose<'a> {
        let Some(ty) = ty.map(Ty::pointee) else {
            return Whose::Unknown;
        };
        if ty.is_tuple() || ty.name == RANGE {
            return Whose::Other;
        }
        // What is of another crate may give what it holds, as a guard does.
        if ty.home == Home::Outside && ty.args.iter().any(|arg| self.holds_sealed(arg, field)) {
            return Whose::Unknown;
        }
        self.of_home(&ty.home, field)
    }

    fn holds_sealed(&self, ty: &Ty, field: &str) -> bool {
        matches!(self.of_home(&ty.home, field), Whose::Sealed(..))
            || ty.args.iter().any(|arg| self.holds_sealed(arg, field))
    }

    /// A value of what `path` names is taken apart, and these of its fields are looked at.
    fn taken_apart(&mut self, path: &syn::Path, fields: Vec<(String, ProcSpan)>) {
        let names = names_of(path);
        let home = match names.as_slice() {
            [this] if this == "Self" => self.owner_home.clone(),
            names => self.symbols.home_of(names, self.module, &self.uses),
        };
        for (field, span) in fields {
            match self.of_home(&home, &field) {
                Whose::Sealed(key, owner) => self.sealed(key, owner, span),
                Whose::Unknown if home == Home::Unknown && self.may_be_sealed(&names, &field) => {
                    self.unsure(&field, Unsure::Pattern, span);
                }
                Whose::Unknown | Whose::Other => {}
            }
        }
    }

    /// Whether a path that leads nowhere has the name of the struct of a sealed field, and is no
    /// variant.
    fn may_be_sealed(&self, names: &[String], field: &str) -> bool {
        let found = self.symbols.expand_with(names, self.module, &self.uses);
        self.symbols.variant_among(&found, None).is_none()
            && self.closed().any(|(key, _)| {
                key.field == field
                    && names
                        .last()
                        .is_some_and(|last| *last == key.of || last == "Self")
            })
    }

    /// The fields of a tuple struct by the place of the parts of a pattern of it; what stands
    /// behind `..` is counted from the end.
    fn by_place<'p, T: Spanned + 'p>(
        &self,
        path: &syn::Path,
        parts: impl Iterator<Item = &'p T>,
        kind: impl Fn(&T) -> Part,
    ) -> Vec<(String, ProcSpan)> {
        let home = self
            .symbols
            .home_of(&names_of(path), self.module, &self.uses);
        let home = if path.is_ident("Self") {
            self.owner_home
        } else {
            &home
        };
        let count = match home {
            Home::Own { module, name } => self.symbols.fields_at(module, name).map(<[_]>::len),
            _ => None,
        };
        let parts: Vec<_> = parts.map(|part| (kind(part), part.span())).collect();
        let rest = parts.iter().position(|(kind, _)| *kind == Part::Rest);
        let given = parts.len() - usize::from(rest.is_some());
        // One of another length is of another type, that the function declares itself.
        if count.is_some_and(|count| given > count || (rest.is_none() && given < count)) {
            return Vec::new();
        }
        let count = count.unwrap_or(given);
        let place = |at: usize| match rest {
            Some(rest) if at > rest => count - (parts.len() - at),
            _ => at,
        };
        let named = parts.iter().enumerate();
        named
            .filter(|(_, (kind, _))| *kind == Part::Looked)
            .map(|(at, (_, span))| (place(at).to_string(), *span))
            .collect()
    }

    /// The left side of `Attr { text, .. } = a`, or the same where a macro takes a pattern.
    fn assigned(&mut self, expr: &Expr) {
        match expr {
            Expr::Struct(of) => {
                let looked = of
                    .fields
                    .iter()
                    .filter(|f| !matches!(f.expr, Expr::Infer(_)));
                let looked = looked.map(|f| (member(&f.member), f.member.span()));
                self.taken_apart(&of.path, looked.collect());
                of.fields.iter().for_each(|f| self.assigned(&f.expr));
            }
            Expr::Call(call) => {
                if let Expr::Path(path) = &*call.func {
                    let looked = self.by_place(&path.path, call.args.iter(), |arg| match arg {
                        Expr::Infer(_) => Part::Skipped,
                        Expr::Range(range) if range.start.is_none() && range.end.is_none() => {
                            Part::Rest
                        }
                        _ => Part::Looked,
                    });
                    self.taken_apart(&path.path, looked);
                }
                call.args.iter().for_each(|arg| self.assigned(arg));
            }
            Expr::Tuple(parts) => parts.elems.iter().for_each(|part| self.assigned(part)),
            Expr::Array(parts) => parts.elems.iter().for_each(|part| self.assigned(part)),
            Expr::Paren(inner) => self.assigned(&inner.expr),
            _ => self.visit_expr(expr),
        }
    }

    /// Tokens that are read as no code: `.field`, and `Type { .. field .. }`.
    fn tokens(&mut self, tokens: TokenStream) {
        let tokens: Vec<TokenTree> = tokens.into_iter().collect();
        for (at, token) in tokens.iter().enumerate() {
            let next = tokens.get(at + 1);
            match token {
                TokenTree::Group(group) => self.tokens(group.stream()),
                // `..name` is a range.
                TokenTree::Punct(dot)
                    if dot.as_char() == '.'
                        && !matches!(at.checked_sub(1).map(|at| &tokens[at]), Some(TokenTree::Punct(p)) if p.as_char() == '.') =>
                {
                    let is_call = matches!(tokens.get(at + 2), Some(TokenTree::Group(group)) if group.delimiter() == Delimiter::Parenthesis)
                        || matches!((tokens.get(at + 2), tokens.get(at + 3)), (Some(TokenTree::Punct(a)), Some(TokenTree::Punct(b))) if a.as_char() == ':' && b.as_char() == ':');
                    match next {
                        Some(TokenTree::Ident(field)) if !is_call => {
                            self.unsure(&field.to_string(), Unsure::Macro, field.span());
                        }
                        // `x.0.1` has the number `0.1`.
                        Some(TokenTree::Literal(number)) => {
                            for field in number.to_string().split('.') {
                                self.unsure(field, Unsure::Macro, number.span());
                            }
                        }
                        _ => {}
                    }
                }
                TokenTree::Ident(name) => {
                    let Some(TokenTree::Group(group)) = next else {
                        continue;
                    };
                    if group.delimiter() == Delimiter::Brace {
                        for token in group.stream() {
                            if let TokenTree::Ident(field) = token
                                && self
                                    .closed()
                                    .any(|(key, _)| field == key.field && name == &key.of)
                            {
                                self.unsure(&field.to_string(), Unsure::Macro, field.span());
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }
}

/// A part of the pattern of a tuple struct.
#[derive(PartialEq, Eq)]
enum Part {
    Looked,
    /// `_`
    Skipped,
    /// `..`
    Rest,
}

/// The macros that give tokens back as they are: a `.field` in them is no use of a field here.
fn is_quote(name: &str) -> bool {
    matches!(
        name,
        "quote" | "quote_spanned" | "parse_quote" | "parse_quote_spanned" | "stringify"
    )
}

/// The macros of the standard library that take expressions, and no pattern.
fn takes_values(name: &str) -> bool {
    matches!(
        name,
        "vec"
            | "format"
            | "print"
            | "println"
            | "eprint"
            | "eprintln"
            | "write"
            | "writeln"
            | "format_args"
            | "dbg"
            | "panic"
            | "todo"
            | "unimplemented"
            | "unreachable"
            | "assert"
            | "assert_eq"
            | "assert_ne"
            | "debug_assert"
            | "debug_assert_eq"
            | "debug_assert_ne"
    )
}

impl<'ast> Visit<'ast> for Scan<'_> {
    fn visit_expr_field(&mut self, expr: &'ast syn::ExprField) {
        let field = member(&expr.member);
        let span = expr.member.span();
        match self.whose(self.reading.expr(expr.base.span()), &field) {
            Whose::Sealed(key, owner) => self.sealed(key, owner, span),
            Whose::Unknown => self.unsure(&field, Unsure::Value, span),
            Whose::Other => {}
        }
        syn::visit::visit_expr_field(self, expr);
    }

    fn visit_pat_struct(&mut self, pat: &'ast syn::PatStruct) {
        let looked = pat.fields.iter();
        let looked = looked.filter(|field| !matches!(*field.pat, Pat::Wild(_)));
        let looked = looked.map(|field| (member(&field.member), field.member.span()));
        self.taken_apart(&pat.path, looked.collect());
        syn::visit::visit_pat_struct(self, pat);
    }

    fn visit_pat_tuple_struct(&mut self, pat: &'ast syn::PatTupleStruct) {
        let looked = self.by_place(&pat.path, pat.elems.iter(), |part| match part {
            Pat::Wild(_) => Part::Skipped,
            Pat::Rest(_) => Part::Rest,
            _ => Part::Looked,
        });
        self.taken_apart(&pat.path, looked);
        syn::visit::visit_pat_tuple_struct(self, pat);
    }

    fn visit_expr_assign(&mut self, expr: &'ast syn::ExprAssign) {
        self.assigned(&expr.left);
        self.visit_expr(&expr.right);
    }

    fn visit_expr_struct(&mut self, expr: &'ast syn::ExprStruct) {
        // `Attr { text, .. }` with nothing behind the `..` makes no value.
        if expr.dot2_token.is_some() && expr.rest.is_none() {
            self.assigned(&Expr::Struct(expr.clone()));
        } else {
            syn::visit::visit_expr_struct(self, expr);
        }
    }

    fn visit_macro(&mut self, mac: &'ast syn::Macro) {
        let name = mac.path.segments.last();
        let name = name.map(|last| last.ident.to_string()).unwrap_or_default();
        if is_quote(&name) {
            return;
        }
        if name == "matches"
            && let Some(Matches { value, pat, guard }) = matches_args(mac)
        {
            self.visit_expr(&value);
            self.visit_pat(&pat);
            guard.iter().for_each(|guard| self.visit_expr(guard));
            return;
        }
        match macro_args(&name, mac).filter(|_| name != "macro_rules") {
            Some(args) if takes_values(&name) => args.iter().for_each(|arg| self.visit_expr(arg)),
            Some(args) => {
                for arg in &args {
                    self.visit_expr(arg);
                    // It may take the argument for a pattern, or for a value to make.
                    if let Expr::Struct(of) = arg
                        && of.dot2_token.is_none()
                    {
                        self.tokens(quote::ToTokens::to_token_stream(of));
                    }
                }
            }
            None => self.tokens(mac.tokens.clone()),
        }
    }
}
