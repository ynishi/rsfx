use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

use anyhow::{Result, bail};
use syn::ext::IdentExt;
use syn::parse::{ParseStream, Parser as _};
use syn::punctuated::Punctuated;
use syn::spanned::Spanned;

use crate::domain::ast::{
    Attr, Contract, ContractKind, DocComment, Effect, EffectAliasDecl, EffectGrade, EffectMethod,
    EffectSet, EffectSpec, EffectTraitDecl, FnDecl, ImplBlock, Item, LinearMark, MockDecl, MockOf,
    ModuleContract, Olds, Program, Qualifiers, RawMember, SealedField, Span, StateTransition,
    StructDecl, Visibility,
};
use crate::domain::body::{Body, parse_body};
use crate::domain::cfg;
use crate::domain::changes::IN_IMPL;
use crate::domain::contract_check::{NO_CONTRACT_ATTR, is_no_contract, passed_functions};

/// Parse an `.rsfx` source file into effect aliases, effect traits, linear structs,
/// top-level functions, and pass-through Rust items. It resolves no effect or alias names:
/// [`effect_names::resolve`](crate::domain::effect_names::resolve) does that once the whole program
/// is loaded.
pub fn read_source(source: &str) -> Result<Program> {
    let items = Parser::new(source).parse_items(false)?;
    let mut program = Program {
        file: None,
        items,
        mocks: Vec::new(),
        shadowed_effects: BTreeMap::new(),
    };
    collect_mocks(&mut program);
    Ok(program)
}

/// The syntax of rsfx in a source that is not Rust, with its position. The parser records it where
/// it parses it.
#[derive(Debug, Clone)]
pub enum Syntax {
    Clauses(Clauses),
    /// `type Name = { .. };`
    EffectAlias {
        /// From `{` to `}`.
        at: Range<usize>,
        row: Row,
        has_semicolon: bool,
    },
    Attr(RowAttr),
    /// `using [mut] Name = ..`
    Using {
        word: Range<usize>,
        name: String,
        name_at: usize,
    },
    /// The `with` of `with |..| ..`.
    WithClosure {
        word: Range<usize>,
    },
}

impl Syntax {
    pub fn starts_at(&self) -> usize {
        match self {
            Self::Clauses(clauses) => clauses.region.start,
            Self::EffectAlias { at, .. } => at.start,
            Self::Attr(attr) => attr.at.start,
            Self::Using { word, .. } | Self::WithClosure { word } => word.start,
        }
    }
}

/// The clauses of a function that has at least one.
#[derive(Debug, Clone)]
pub struct Clauses {
    /// From the end of the last token of the signature to the `{` or the `;`. A `where` that is
    /// written before the return type ends belongs to the signature.
    pub region: Range<usize>,
    /// The end of the function: after its body or its `;`.
    pub end: usize,
    /// In the order written.
    pub all: Vec<Clause>,
    /// The `where` clauses in the region.
    pub wheres: Vec<Range<usize>>,
    /// The attributes of the function that name `rustfmt`, each as an outer attribute.
    pub skip: Vec<String>,
}

#[derive(Debug, Clone)]
pub enum Clause {
    With {
        at: Range<usize>,
        row: Row,
    },
    /// `requires`, `ensures` or `covers`, with one expression or several.
    Contract {
        at: Range<usize>,
        kind: ContractKind,
        exprs: Vec<Range<usize>>,
    },
}

impl Clause {
    pub fn at(&self) -> &Range<usize> {
        match self {
            Self::With { at, .. } | Self::Contract { at, .. } => at,
        }
    }
}

/// An attribute with arguments that Rust may not accept in an attribute: `#[allow_effects(..)]`,
/// `#[seal_fields(..)]` or `#[transition(..)]`.
#[derive(Debug, Clone)]
pub struct RowAttr {
    pub at: Range<usize>,
    pub kind: RowAttrKind,
    /// The name of the module or the method that has it.
    pub on: String,
    pub args: Row,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RowAttrKind {
    AllowEffects,
    SealFields,
    Transition,
}

impl RowAttrKind {
    pub fn name(self) -> &'static str {
        match self {
            Self::AllowEffects => "allow_effects",
            Self::SealFields => "seal_fields",
            Self::Transition => "transition",
        }
    }

    /// The text between the parentheses of an attribute, or `None` if it is not of this kind.
    fn args_of(self, attr: &str) -> Option<&str> {
        let after = attr.strip_prefix("#[")?.strip_prefix(self.name())?;
        after.strip_prefix('(')?.strip_suffix(")]")
    }
}

/// The effects of a `with` or an alias, or the arguments of a [`RowAttr`].
#[derive(Debug, Clone)]
pub enum Row {
    /// `with Alias`
    Alias(String),
    /// Each entry as written, but with normal spacing.
    Entries(Vec<String>),
    /// The whole text with its brackets, because there is a comment in it, or because its arguments
    /// cannot be parsed.
    Verbatim(String),
}

/// Reads the positions of the syntax of rsfx in a source, in their order.
pub fn read_syntax(source: &str) -> Result<Vec<Syntax>> {
    let mut parser = Parser::new(source);
    parser.parse_items(false)?;
    let mut syntax = parser.syntax;
    syntax.sort_by_key(Syntax::starts_at);
    Ok(syntax)
}

/// Returns the position of each comment in a text, including the doc comments.
pub fn comments(text: &str) -> Vec<Range<usize>> {
    let mut parser = Parser::new(text);
    let mut found = Vec::new();
    while !parser.is_eof() {
        let start = parser.pos;
        if parser.rest().starts_with("//") {
            parser.consume_line_comment();
        } else if parser.rest().starts_with("/*") {
            parser.consume_block_comment();
        } else {
            if !parser.consume_opaque().unwrap_or(false) {
                parser.bump();
            }
            continue;
        }
        found.push(start..parser.pos);
    }
    found
}

/// Whether [`read_source`] parses this function of plain Rust into a [`FnDecl`], where it is an item
/// or a member of `block`. Any other function stays in the text of the raw Rust.
pub fn parses_function(sig: &syn::Signature, block: Option<&syn::ItemImpl>) -> bool {
    // It parses the `impl` of a trait only if that uses the syntax of rsfx.
    let is_in_trait_impl = block.is_some_and(|block| block.trait_.is_some());
    let head = quote::ToTokens::to_token_stream(sig).to_string();
    !is_in_trait_impl && Parser::new(&head).looks_like_fn_decl()
}

/// Runs [`read_source`] on a single-file program and resolves its names.
#[cfg(test)]
pub fn parse_program(source: &str) -> Result<Program> {
    let mut program = read_source(source)?;
    crate::domain::effect_names::resolve(&mut program);
    crate::domain::old::resolve(&mut program);
    Ok(program)
}

/// Removes the `#[mock(..)]` of every type from its Rust source text and records it in
/// [`Program::mocks`].
fn collect_mocks(program: &mut Program) {
    let mut mocks = Vec::new();
    for item in &mut program.items {
        match item {
            Item::ModInline { program, .. } => collect_mocks(program),
            Item::RawRust {
                text,
                blanked,
                span,
                ..
            } if text.contains("#[mock") => {
                let Ok(file) = syn::parse_file(text) else {
                    continue;
                };
                for item in &file.items {
                    let (attrs, name) = match item {
                        syn::Item::Struct(item) => (&item.attrs, &item.ident),
                        syn::Item::Enum(item) => (&item.attrs, &item.ident),
                        _ => continue,
                    };
                    for mark in attrs.iter().filter(|attr| attr.path().is_ident("mock")) {
                        mocks.push(MockDecl {
                            ty: name.to_string(),
                            of: parse_mock(mark),
                            cfg: cfg::text_of(attrs),
                            span: Span::new(span.line + mark.span().start().line - 1),
                        });
                        blank_mark(text, mark.span().byte_range(), blanked);
                    }
                }
            }
            _ => {}
        }
    }
    program.mocks.extend(mocks);
}

/// Parses the argument of a `#[mock(..)]`.
fn parse_mock(mark: &syn::Attribute) -> MockOf {
    if let syn::Meta::Path(_) = mark.meta {
        return MockOf::Nothing;
    }
    let paths =
        match mark.parse_args_with(Punctuated::<syn::Path, syn::Token![,]>::parse_terminated) {
            Ok(paths) => paths,
            Err(error) => return MockOf::Malformed(error.to_string()),
        };
    let mut segments = paths.iter().flat_map(|path| &path.segments);
    if segments.any(|segment| !segment.arguments.is_none()) {
        return MockOf::Malformed("an effect takes no type arguments".to_string());
    }
    let last = |path: &syn::Path| path.segments.last().map(|last| last.ident.to_string());
    let names: Vec<String> = paths.iter().filter_map(last).collect();
    match names.is_empty() {
        true => MockOf::Nothing,
        false => MockOf::Effects(names),
    }
}

/// Whether a doc comment is outer (documents the following item) or inner (documents the enclosing
/// item).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DocStyle {
    Outer,
    Inner,
}

/// A doc comment at a position where rsfx cannot preserve it.
struct MisplacedDoc {
    kind: MisplacedKind,
    span: Span,
}

enum MisplacedKind {
    /// An inner doc comment after a member of its `impl`.
    AfterMember,
    /// An inner doc comment between an outer doc comment and the member that it documents.
    AfterOuterDoc,
    /// An outer doc comment with no member after it in its `impl`.
    DocumentsNothing,
    /// An inner doc comment between or after attributes.
    AfterAttribute,
}

impl MisplacedKind {
    fn message(&self) -> &'static str {
        match self {
            Self::AfterMember => "an inner doc comment must precede the members of its `impl`",
            Self::AfterOuterDoc => "an inner doc comment cannot follow an outer doc comment",
            Self::DocumentsNothing => "this doc comment documents nothing",
            Self::AfterAttribute => "an inner doc comment cannot follow an attribute",
        }
    }
}

struct Parser<'a> {
    src: &'a str,
    pos: usize,
    line: usize,
    /// Recorded during parsing and reported by [`Parser::parse_items`]. Entries recorded by a
    /// lookahead parser are discarded with it.
    misplaced: Vec<MisplacedDoc>,
    /// Recorded and discarded like `misplaced`, with positions in the whole source.
    syntax: Vec<Syntax>,
    /// The position of `src` in the whole source.
    base: usize,
}

impl<'a> Parser<'a> {
    fn new(src: &'a str) -> Self {
        Self {
            src,
            pos: 0,
            line: 1,
            misplaced: Vec::new(),
            syntax: Vec::new(),
            base: 0,
        }
    }

    /// Converts a range of `src` into one of the whole source.
    fn in_source(&self, at: Range<usize>) -> Range<usize> {
        self.base + at.start..self.base + at.end
    }

    /// Records the clauses of a function, if it has any.
    fn record_clauses(&mut self, clauses: Clauses) {
        if !clauses.all.is_empty() {
            self.syntax.push(Syntax::Clauses(clauses));
        }
    }

    fn record_attrs(&mut self, attrs: Vec<RowAttr>, on: &str) {
        self.syntax.extend(attrs.into_iter().map(|attr| {
            Syntax::Attr(RowAttr {
                on: on.to_string(),
                ..attr
            })
        }));
    }

    /// Records the syntax of rsfx in a body whose `{` is at `body_at`.
    fn record_body(&mut self, body: &Body, body_at: usize) {
        let at = self.base + body_at;
        for (start, using) in &body.usings {
            self.syntax.push(Syntax::Using {
                word: at + start..at + start + "using".len(),
                name: using.name.clone(),
                name_at: at + using.name_at,
            });
        }
        for start in body.with_closures.values() {
            self.syntax.push(Syntax::WithClosure {
                word: at + start..at + start + "with".len(),
            });
        }
    }

    /// Parses items up to the end of the text, or to the `}` of the enclosing module.
    fn parse_items(&mut self, in_module: bool) -> Result<Vec<Item>> {
        let mut items = Vec::new();
        loop {
            self.skip_ws_and_non_doc_comments();
            if self.is_eof() || (in_module && self.peek_char() == Some('}')) {
                return Ok(items);
            }
            // An inner doc comment documents the enclosing item and stays in place.
            if self.doc_style() == Some(DocStyle::Inner) {
                let (at, line) = (self.pos, self.current_line());
                items.push(raw_item(Vec::new(), self.consume_inner_doc(), at, line));
                continue;
            }
            // Outer doc comments belong to the item that follows them.
            let mut docs = Vec::new();
            self.consume_outer_docs(&mut docs);
            if self.is_eof() || (in_module && self.peek_char() == Some('}')) {
                // Keep them, so that rustc reports that they document nothing.
                if let Some(line) = docs.first().map(|doc| doc.span.line) {
                    items.push(raw_item(docs, String::new(), self.pos, line));
                }
                return Ok(items);
            }
            let start_line = self.current_line();
            let mut item = if self.looks_like_mod_decl() {
                self.parse_mod_decl(start_line)?
            } else if self.looks_like_inline_mod() {
                self.parse_inline_mod(start_line)?
            } else if self.looks_like_effect_alias() {
                Item::EffectAlias(self.parse_effect_alias(start_line)?)
            } else if self.looks_like_effect_struct() {
                Item::EffectStruct(self.parse_marked_struct(start_line, "#[effect]")?.0)
            } else if self.looks_like_effect_trait() {
                Item::EffectTrait(self.parse_effect_trait()?)
            } else if self.looks_like_linear_struct() {
                {
                    let (decl, mark) = self.parse_marked_struct(start_line, "#[linear")?;
                    Item::LinearStruct(decl, mark)
                }
            } else if self.looks_like_inherent_impl() || self.looks_like_rsfx_trait_impl() {
                Item::ImplBlock(self.parse_impl(start_line)?)
            } else if self.looks_like_fn_decl() {
                Item::Function(self.parse_fn_decl(start_line)?)
            } else {
                let at = self.pos;
                raw_item(Vec::new(), self.consume_raw_item(), at, start_line)
            };
            if let Some(doc) = self.misplaced.first() {
                bail!("line {}: {}", doc.span.line, doc.kind.message());
            }
            prepend_docs(&mut item, docs);
            items.push(item);
        }
    }

    /// Returns the style of the doc comment that starts here, or `None` if none does. All doc
    /// comment detection goes through this method.
    fn doc_style(&self) -> Option<DocStyle> {
        let rest = self.rest();
        if rest.starts_with("//!") || rest.starts_with("/*!") {
            Some(DocStyle::Inner)
        } else if rest
            .strip_prefix("///")
            .is_some_and(|rest| !rest.starts_with('/'))
            || rest
                .strip_prefix("/**")
                .is_some_and(|rest| !rest.starts_with(['*', '/']))
        {
            Some(DocStyle::Outer)
        } else {
            None
        }
    }

    /// Consumes the doc comment that starts here and returns its source text.
    fn consume_doc(&mut self) -> DocComment {
        let (start, line) = (self.pos, self.line);
        if self.rest().starts_with("//") {
            self.consume_line_comment();
        } else {
            self.consume_block_comment();
        }
        DocComment {
            text: self.src[start..self.pos].trim_end_matches('\r').to_string(),
            span: Span::new(line),
        }
    }

    /// Appends to `docs` the outer doc comments from here on, skipping blank lines and other
    /// comments. It stops at the first other token or inner doc comment.
    fn consume_outer_docs(&mut self, docs: &mut Vec<DocComment>) {
        loop {
            self.skip_ws_and_non_doc_comments();
            if self.doc_style() != Some(DocStyle::Outer) {
                return;
            }
            docs.push(self.consume_doc());
        }
    }

    /// Consumes the inner doc comment that starts here and returns it as source text of the
    /// enclosing item. Consecutive `//!` lines form one text.
    fn consume_inner_doc(&mut self) -> String {
        let mut text = self.consume_doc().text;
        while text.starts_with("//") {
            let mut ahead = self.lookahead();
            ahead.bump();
            while matches!(ahead.peek_char(), Some(' ' | '\t')) {
                ahead.bump();
            }
            if !(ahead.rest().starts_with("//") && ahead.doc_style() == Some(DocStyle::Inner)) {
                break;
            }
            let next = ahead.consume_doc();
            text.push('\n');
            text.push_str(&next.text);
            (self.pos, self.line) = (ahead.pos, ahead.line);
        }
        text
    }

    /// Consumes the inner attribute that starts here and returns it as an outer attribute.
    fn consume_inner_attr(&mut self) -> Option<Attr> {
        let start_line = self.line;
        let mut ahead = self.lookahead();
        for mark in ['#', '!'] {
            if ahead.peek_char() != Some(mark) {
                return None;
            }
            ahead.bump();
            ahead.skip_ws_and_comments();
        }
        if ahead.peek_char() != Some('[') {
            return None;
        }
        let span = Span::new(start_line);
        // An unclosed one is left for the code that parses the body.
        let brackets = ahead.consume_balanced('[', ']').ok()?;
        (self.pos, self.line) = (ahead.pos, ahead.line);
        Some(Attr {
            text: format!("#{brackets}"),
            span,
            is_inner: true,
        })
    }

    /// Skips whitespace and non-doc comments.
    fn skip_ws_and_non_doc_comments(&mut self) {
        self.skip_ws_and(false);
    }

    /// Whether an inline `mod name { ... }` starts here, with or without attributes.
    fn looks_like_inline_mod(&self) -> bool {
        let mut ahead = self.lookahead();
        ahead.consume_attrs().is_ok()
            && ahead.consume_visibility().is_ok()
            && ahead.consume_keyword("mod")
            && ahead.parse_ident().is_ok()
            && {
                ahead.skip_ws_and_comments();
                ahead.peek_char() == Some('{')
            }
    }

    fn parse_inline_mod(&mut self, start_line: usize) -> Result<Item> {
        let mut docs = Vec::new();
        let raw_attrs = self.consume_item_attrs(&mut docs)?;
        let (attrs, contract, row_attrs) = extract_module_contract(&raw_attrs, start_line)?;
        let visibility = self.consume_visibility()?;
        self.consume_keyword("mod");
        let name = self.parse_ident()?;
        self.record_attrs(row_attrs, &name);
        self.skip_ws_and_comments();
        self.bump();
        let items = self.parse_items(true)?;
        if self.bump() != Some('}') {
            bail!("line {start_line}: unclosed `mod {name}`");
        }
        Ok(Item::ModInline {
            docs,
            attrs,
            visibility,
            name,
            contract,
            program: Program {
                file: None,
                items,
                mocks: Vec::new(),
                shadowed_effects: BTreeMap::new(),
            },
            span: Span::new(start_line),
        })
    }

    fn is_eof(&self) -> bool {
        self.pos >= self.src.len()
    }

    fn rest(&self) -> &'a str {
        &self.src[self.pos..]
    }

    fn current_line(&self) -> usize {
        self.line
    }

    fn peek_char(&self) -> Option<char> {
        self.rest().chars().next()
    }

    fn bump(&mut self) -> Option<char> {
        let ch = self.peek_char()?;
        self.pos += ch.len_utf8();
        if ch == '\n' {
            self.line += 1;
        }
        Some(ch)
    }

    /// Skips whitespace and all comments, including doc comments.
    fn skip_ws_and_comments(&mut self) {
        self.skip_ws_and(true);
    }

    fn skip_ws_and(&mut self, docs_too: bool) {
        loop {
            while self.peek_char().is_some_and(char::is_whitespace) {
                self.bump();
            }
            if !docs_too && self.doc_style().is_some() {
                return;
            }
            if self.rest().starts_with("//") {
                self.consume_line_comment();
            } else if self.rest().starts_with("/*") {
                self.consume_block_comment();
            } else {
                return;
            }
        }
    }

    /// Consumes the `//` comment that starts here, up to the end of its line.
    fn consume_line_comment(&mut self) {
        while self.peek_char().is_some_and(|ch| ch != '\n') {
            self.bump();
        }
    }

    /// Consumes the `/* .. */` comment that starts here; block comments may be nested.
    fn consume_block_comment(&mut self) {
        let mut depth = 0usize;
        while !self.is_eof() {
            if self.rest().starts_with("/*") {
                depth += 1;
                self.bump_bytes(2);
            } else if self.rest().starts_with("*/") {
                depth -= 1;
                self.bump_bytes(2);
                if depth == 0 {
                    break;
                }
            } else {
                self.bump();
            }
        }
    }

    fn starts_with_keyword(&self, kw: &str) -> bool {
        let rest = self.rest();
        if !rest.starts_with(kw) {
            return false;
        }
        match rest[kw.len()..].chars().next() {
            None => true,
            Some(ch) => !is_ident_continue(ch),
        }
    }

    /// Whether the position is not inside an identifier: the end of an identifier (`starts_with`)
    /// is not a keyword.
    fn is_at_word_start(&self) -> bool {
        !self.src[..self.pos].ends_with(is_ident_continue)
    }

    /// Detect `mod foo;` / `pub mod foo;` external module declarations, with attributes or without.
    fn looks_like_mod_decl(&self) -> bool {
        let mut ahead = self.lookahead();
        ahead.consume_attrs().is_ok()
            && ahead.consume_visibility().is_ok()
            && ahead.consume_keyword("mod")
            && ahead.parse_ident().is_ok()
            && {
                ahead.skip_ws_and_comments();
                ahead.peek_char() == Some(';')
            }
    }

    fn parse_mod_decl(&mut self, start_line: usize) -> Result<Item> {
        let mut docs = Vec::new();
        let raw_attrs = self.consume_item_attrs(&mut docs)?;
        let (attrs, contract, row_attrs) = extract_module_contract(&raw_attrs, start_line)?;
        let visibility = self.consume_visibility()?;
        self.skip_ws_and_comments();
        if !self.consume_keyword("mod") {
            bail!("line {}: expected `mod`", self.line);
        }
        let name = self.parse_ident()?;
        self.record_attrs(row_attrs, &name);
        self.skip_ws_and_comments();
        if self.bump() != Some(';') {
            bail!("line {}: expected `;` after `mod {name}`", self.line);
        }
        Ok(Item::ModDecl {
            docs,
            attrs,
            visibility,
            name,
            contract,
            missing: None,
            span: Span::new(start_line),
        })
    }

    /// Detect `type Name = { ... };` (distinct from standard Rust `type Name = Target;`).
    fn looks_like_effect_alias(&self) -> bool {
        let mut s = self.rest();
        if let Some(after_pub) = s.strip_prefix("pub")
            && after_pub.chars().next().is_some_and(char::is_whitespace)
        {
            s = after_pub.trim_start();
        }
        if !s.starts_with("type")
            || s["type".len()..]
                .chars()
                .next()
                .is_none_or(is_ident_continue)
        {
            return false;
        }
        let after_type = s["type".len()..].trim_start();
        let Some((_, rhs)) = after_type.split_once('=') else {
            return false;
        };
        rhs.trim_start().starts_with('{')
    }

    fn parse_effect_alias(&mut self, start_line: usize) -> Result<EffectAliasDecl> {
        let _ = self.consume_keyword("pub");
        self.skip_ws_and_comments();
        if !self.consume_keyword("type") {
            bail!("line {}: expected `type`", self.line);
        }
        let name = self.parse_ident()?;
        self.skip_ws_and_comments();
        if self.bump() != Some('=') {
            bail!("line {}: expected `=` in effect alias `{name}`", self.line);
        }
        let raw_effects = self.consume_balanced('{', '}')?;
        let at = self.in_source(self.pos - raw_effects.len()..self.pos);
        self.skip_ws_and_comments();
        let has_semicolon = self.peek_char() == Some(';');
        if has_semicolon {
            self.bump();
        }
        let (effects, entries) =
            parse_effect_set_inner(&raw_effects[1..raw_effects.len() - 1], start_line)?;
        self.syntax.push(Syntax::EffectAlias {
            at,
            row: row_of(&raw_effects, Row::Entries(entries)),
            has_semicolon,
        });
        Ok(EffectAliasDecl {
            name,
            effects,
            unresolved: Vec::new(),
            alias_uses: Vec::new(),
            span: Span::new(start_line),
        })
    }

    /// `#[effect]` may appear before or after other attributes.
    fn looks_like_effect_struct(&self) -> bool {
        let mut ahead = self.lookahead();
        ahead
            .consume_attrs()
            .is_ok_and(|attrs| attrs.iter().any(|attr| attr.text == "#[effect]"))
            && ahead.consume_visibility().is_ok()
            && ahead.consume_keyword("struct")
    }

    fn looks_like_effect_trait(&self) -> bool {
        self.rest().starts_with("#[effect]")
    }

    /// `#[linear]` may appear before or after other attributes (`#[derive(Debug)]`).
    fn looks_like_linear_struct(&self) -> bool {
        self.lookahead()
            .consume_attrs()
            .is_ok_and(|attrs| attrs.iter().any(|attr| is_linear_mark(&attr.text)))
    }

    fn lookahead(&self) -> Parser<'a> {
        Parser {
            src: self.src,
            pos: self.pos,
            line: self.line,
            misplaced: Vec::new(),
            syntax: Vec::new(),
            base: self.base,
        }
    }

    /// Consumes the outer attribute (`#[...]`) that starts here, if one does.
    fn consume_attr(&mut self) -> Result<Option<Attr>> {
        if !self.rest().starts_with("#[") {
            return Ok(None);
        }
        let line = self.line;
        self.bump();
        let text = format!("#{}", self.consume_balanced('[', ']')?);
        Ok(Some(Attr {
            text,
            span: Span::new(line),
            is_inner: false,
        }))
    }

    /// Consumes the outer attributes at the current position, but not the item after them. It skips
    /// all comments between and after them, including doc comments.
    fn consume_attrs(&mut self) -> Result<Vec<Attr>> {
        let mut attrs = Vec::new();
        while let Some(attr) = self.consume_attr()? {
            attrs.push(attr);
            self.skip_ws_and_comments();
        }
        Ok(attrs)
    }

    /// Consumes the attributes of an item that rsfx parses (`fn`, `impl`, `mod`), and returns each
    /// with its position in the whole source. [`Parser::consume_docs_after_attr`] reads the doc
    /// comments between and after them.
    fn consume_item_attrs(
        &mut self,
        docs: &mut Vec<DocComment>,
    ) -> Result<Vec<(Attr, Range<usize>)>> {
        let mut attrs = Vec::new();
        loop {
            let start = self.pos;
            let Some(attr) = self.consume_attr()? else {
                return Ok(attrs);
            };
            attrs.push((attr, self.in_source(start..self.pos)));
            self.consume_docs_after_attr(docs);
        }
    }

    /// After an attribute, appends the outer doc comments to `docs`; an inner doc comment there is
    /// misplaced.
    fn consume_docs_after_attr(&mut self, docs: &mut Vec<DocComment>) {
        loop {
            self.consume_outer_docs(docs);
            if self.doc_style() != Some(DocStyle::Inner) {
                return;
            }
            let span = self.consume_doc().span;
            self.misplaced.push(MisplacedDoc {
                kind: MisplacedKind::AfterAttribute,
                span,
            });
        }
    }

    /// Consumes `pub` or `pub(...)`, if present.
    fn consume_visibility(&mut self) -> Result<Visibility> {
        if !self.consume_keyword("pub") {
            return Ok(Visibility::Private);
        }
        self.skip_ws_and_comments();
        if self.peek_char() != Some('(') {
            return Ok(Visibility::Public);
        }
        let limit = self.consume_balanced('(', ')')?;
        self.skip_ws_and_comments();
        Ok(Visibility::Restricted(limit))
    }

    /// Consumes the qualifiers between the visibility of a function and its `fn`.
    fn consume_qualifiers(&mut self) -> Qualifiers {
        let mut word = |qualifier: &str| {
            let is_there = self.consume_keyword(qualifier);
            if is_there {
                self.skip_ws_and_comments();
            }
            is_there
        };
        Qualifiers {
            is_const: word("const"),
            is_async: word("async"),
            is_unsafe: word("unsafe"),
        }
    }

    fn parse_effect_trait(&mut self) -> Result<EffectTraitDecl> {
        for _ in "#[effect]".chars() {
            self.bump();
        }
        let mut docs = Vec::new();
        self.consume_docs_after_attr(&mut docs);
        let trait_start = self.pos;
        let trait_line = self.line;

        let _ = self.consume_visibility()?;
        self.skip_ws_and_comments();
        if !self.consume_keyword("trait") {
            bail!("line {}: expected `trait` after `#[effect]`", self.line);
        }
        let name = self.parse_ident()?;

        while !self.is_eof() && self.peek_char() != Some('{') {
            self.bump();
        }
        let body = self.consume_balanced('{', '}')?;
        let text = &self.src[trait_start..self.pos];
        let inside = text.len() - body.len() + 1..text.len() - 1;
        let base = self.base + trait_start;
        let EffectTraitText {
            raw_trait,
            blanked,
            methods,
            syntax,
        } = read_effect_trait(text, inside, trait_line, base)?;
        self.syntax.extend(syntax);

        Ok(EffectTraitDecl {
            docs,
            effect: Effect::Custom(name.clone()),
            name,
            raw_trait,
            raw_at: trait_start,
            methods,
            blanked,
            members_from: Vec::new(),
            span: Span::new(trait_line),
        })
    }

    /// Parses a struct with an rsfx attribute, with the options of its `#[linear(..)]` if it has
    /// one.
    fn parse_marked_struct(
        &mut self,
        start_line: usize,
        mark: &str,
    ) -> Result<(StructDecl, LinearMark)> {
        let start = self.pos;
        // Each with its range in the text that starts here.
        let mut attrs = Vec::new();
        loop {
            let at = self.pos - start;
            let Some(attr) = self.consume_attr()? else {
                break;
            };
            attrs.push((attr.text, at..self.pos - start));
            self.skip_ws_and_comments();
        }
        let is_mark = |attr: &str| {
            if mark == "#[linear" {
                is_linear_mark(attr)
            } else {
                attr == mark
            }
        };
        let mut linear = LinearMark::default();
        for (attr, _) in attrs
            .iter()
            .filter(|(attr, _)| is_mark(attr) && mark == "#[linear")
        {
            let Some(options) = linear_mark(attr) else {
                bail!(
                    "line {start_line}: invalid attribute `{attr}`: write `#[linear]`, or add `or_error`, `ghost` or both, as in `#[linear(ghost, or_error)]`"
                );
            };
            linear.or_error |= options.or_error;
            linear.ghost |= options.ghost;
        }
        if attrs
            .iter()
            .any(|(attr, _)| !is_mark(attr) && is_linear_mark(attr))
        {
            bail!("line {start_line}: a struct cannot be both `#[linear]` and `#[effect]`");
        }

        let _ = self.consume_visibility()?;
        if !self.consume_keyword("struct") {
            bail!("line {}: expected `struct` after the attribute", self.line);
        }
        let name = self.parse_ident()?;

        while !self.is_eof() {
            match self.peek_char() {
                Some('{') => {
                    let _ = self.consume_balanced('{', '}')?;
                    break;
                }
                Some('(') => {
                    let _ = self.consume_balanced('(', ')')?;
                }
                Some(';') => {
                    self.bump();
                    break;
                }
                _ => {
                    self.bump();
                }
            }
        }

        // Rust has no such attribute.
        let mut raw_struct = self.src[start..self.pos].to_string();
        let mut blanked = BTreeSet::new();
        for (_, at) in attrs.iter().filter(|(attr, _)| is_mark(attr)) {
            blank_mark(&mut raw_struct, at.clone(), &mut blanked);
        }
        let decl = StructDecl {
            docs: Vec::new(),
            name,
            raw_struct,
            blanked,
            span: Span::new(start_line),
        };
        Ok((decl, linear))
    }

    /// Detect inherent `impl Type { ... }` (excluding trait impls `impl Trait for Type { ... }`).
    fn looks_like_inherent_impl(&self) -> bool {
        let mut ahead = self.lookahead();
        if ahead.consume_attrs().is_err() || !ahead.starts_with_keyword("impl") {
            return false;
        }
        let header = ahead.consume_impl_header();
        ahead.peek_char() == Some('{') && !header.split_whitespace().any(|tok| tok == "for")
    }

    /// Whether an `impl Trait for Type { ... }` starts here that uses rsfx-specific syntax: a method
    /// has a `with` or a contract, or its body has a `using` or a `with` closure.
    fn looks_like_rsfx_trait_impl(&self) -> bool {
        let mut ahead = self.lookahead();
        if ahead.consume_attrs().is_err() || !ahead.starts_with_keyword("impl") {
            return false;
        }
        self.lookahead().parse_impl(self.line).is_ok_and(|block| {
            block.methods.iter().any(|method| {
                method.declares
                    || !method.contracts.is_empty()
                    || parse_body(&method.body, 1)
                        .is_ok_and(|body| !body.usings.is_empty() || !body.with_closures.is_empty())
            })
        })
    }

    fn parse_impl(&mut self, start_line: usize) -> Result<ImplBlock> {
        let mut docs = Vec::new();
        let attrs = self.consume_item_attrs(&mut docs)?;
        let mut header: Vec<String> = attrs.into_iter().map(|(attr, _)| attr.text).collect();
        header.push(self.consume_impl_header());
        let header = header.join("\n");
        if self.bump() != Some('{') {
            bail!("line {}: expected `{{` in impl block", self.line);
        }

        let mut inner_docs = Vec::new();
        let mut methods = Vec::new();
        let mut raw_items = Vec::new();
        // Whether a member was parsed, after which no inner doc comment may come; an inner
        // attribute is not a member.
        let mut has_member = false;
        loop {
            let mut member_docs = Vec::new();
            loop {
                self.consume_outer_docs(&mut member_docs);
                if self.doc_style() != Some(DocStyle::Inner) {
                    break;
                }
                let doc = self.consume_doc();
                let kind = if has_member {
                    MisplacedKind::AfterMember
                } else if !member_docs.is_empty() {
                    MisplacedKind::AfterOuterDoc
                } else {
                    inner_docs.push(doc);
                    continue;
                };
                self.misplaced.push(MisplacedDoc {
                    kind,
                    span: doc.span,
                });
            }
            if self.is_eof() {
                bail!("line {}: unclosed impl block", start_line);
            }
            if self.peek_char() == Some('}') {
                self.bump();
                if let Some(doc) = member_docs.last() {
                    self.misplaced.push(MisplacedDoc {
                        kind: MisplacedKind::DocumentsNothing,
                        span: doc.span,
                    });
                }
                break;
            }
            let m_line = self.current_line();
            if self.looks_like_fn_decl() {
                let mut method = self.parse_fn_decl(m_line)?;
                member_docs.append(&mut method.docs);
                method.docs = member_docs;
                methods.push(method);
                has_member = true;
            } else {
                let text = self.consume_raw_item();
                has_member |= !text.starts_with("#![");
                raw_items.push(RawMember {
                    docs: member_docs,
                    text,
                    expanded_from: None,
                    span: Span::new(m_line),
                });
            }
        }

        Ok(ImplBlock {
            docs,
            inner_docs,
            header,
            methods,
            raw_items,
            span: Span::new(start_line),
        })
    }

    /// Consumes the header of an `impl` up to its `{` and returns it without comments. The newlines
    /// of each comment are kept, so that the text after it stays on the same line.
    fn consume_impl_header(&mut self) -> String {
        let mut header = String::new();
        while let Some(ch) = self.peek_char().filter(|ch| *ch != '{') {
            let start = self.pos;
            if self.consume_opaque().unwrap_or(false) {
                let text = &self.src[start..self.pos];
                if text.starts_with('/') {
                    header.push(' ');
                    header.extend(text.chars().filter(|ch| *ch == '\n'));
                } else {
                    header.push_str(text);
                }
                continue;
            }
            self.bump();
            header.push(ch);
        }
        header.trim().to_string()
    }

    fn looks_like_fn_decl(&self) -> bool {
        let mut ahead = self.lookahead();
        ahead.consume_attrs().is_ok() && ahead.consume_visibility().is_ok() && {
            let _ = ahead.consume_qualifiers();
            ahead.starts_with_keyword("fn")
        }
    }

    fn consume_keyword(&mut self, kw: &str) -> bool {
        if self.starts_with_keyword(kw) {
            for _ in kw.chars() {
                self.bump();
            }
            true
        } else {
            false
        }
    }

    fn parse_ident(&mut self) -> Result<String> {
        self.skip_ws_and_comments();
        let start = self.pos;
        if self
            .rest()
            .strip_prefix("r#")
            .is_some_and(|rest| rest.starts_with(is_ident_start))
        {
            self.bump_bytes(2);
        }
        match self.peek_char() {
            Some(ch) if is_ident_start(ch) => {
                self.bump();
                while let Some(c) = self.peek_char() {
                    if is_ident_continue(c) {
                        self.bump();
                    } else {
                        break;
                    }
                }
                Ok(self.src[start..self.pos].to_string())
            }
            _ => bail!("line {}: expected identifier", self.line),
        }
    }

    fn consume_balanced(&mut self, open: char, close: char) -> Result<String> {
        self.skip_ws_and_comments();
        if self.peek_char() != Some(open) {
            bail!("line {}: expected '{open}'", self.line);
        }
        let start = self.pos;
        let mut depth = 0usize;
        while let Some(ch) = self.peek_char() {
            if self.consume_opaque()? {
                continue;
            }
            if open == '<' && self.rest().starts_with("->") {
                self.bump();
                self.bump();
                continue;
            }
            self.bump();
            if ch == open {
                depth += 1;
            } else if ch == close {
                depth -= 1;
                if depth == 0 {
                    return Ok(self.src[start..self.pos].to_string());
                }
            }
        }
        bail!("line {}: unclosed '{open}'", self.line)
    }

    /// Consumes a comment or a literal, if one starts here: brackets and quotes inside it have no
    /// meaning outside it.
    fn consume_opaque(&mut self) -> Result<bool> {
        let rest = self.rest();
        if rest.starts_with("//") || rest.starts_with("/*") {
            self.skip_ws_and_comments();
            return Ok(true);
        }
        if rest.starts_with('"') {
            self.consume_string_literal()?;
            return Ok(true);
        }
        // `r"..."`, `r#"..."#` (not the end of a longer name).
        let after_name = self.src[..self.pos].ends_with(|c: char| is_ident_continue(c) && c != 'b');
        if !after_name && let Some(raw) = rest.strip_prefix('r') {
            let text = raw.trim_start_matches('#');
            let hashes = &raw[..raw.len() - text.len()];
            if let Some(text) = text.strip_prefix('"') {
                let close = format!("\"{hashes}");
                let Some(end) = text.find(&close) else {
                    bail!("line {}: unterminated raw string literal", self.line);
                };
                let whole = rest.len() - text.len() + end + close.len();
                self.bump_bytes(whole);
                return Ok(true);
            }
        }
        // A character, not a lifetime: `'x'`, `'\n'`.
        if let Some(inner) = rest.strip_prefix('\'') {
            let mut chars = inner.char_indices();
            let first = chars.next().map(|(_, c)| c);
            let second = chars.next();
            let end = match (first, second) {
                (Some('\\'), Some((at, escaped))) => {
                    let from = at + escaped.len_utf8();
                    inner[from..].find('\'').map(|end| from + end)
                }
                (Some(_), Some((at, '\''))) => Some(at),
                _ => None,
            };
            if let Some(end) = end {
                self.bump_bytes(1 + end + 1);
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn bump_bytes(&mut self, len: usize) {
        let end = self.pos + len;
        while self.pos < end && self.bump().is_some() {}
    }

    fn consume_string_literal(&mut self) -> Result<()> {
        if self.bump() != Some('"') {
            bail!("line {}: expected string literal", self.line);
        }
        while let Some(ch) = self.bump() {
            if ch == '\\' {
                self.bump();
            } else if ch == '"' {
                return Ok(());
            }
        }
        bail!("line {}: unterminated string literal", self.line)
    }

    fn parse_fn_decl(&mut self, start_line: usize) -> Result<FnDecl> {
        let mut docs = Vec::new();
        let attrs = self.consume_item_attrs(&mut docs)?;
        let mut attrs: Vec<Attr> = attrs.into_iter().map(|(attr, _)| attr).collect();
        let head_line = self.line;
        let visibility = self.consume_visibility()?;
        let qualifiers = self.consume_qualifiers();
        if !self.consume_keyword("fn") {
            bail!("line {}: expected 'fn'", self.line);
        }
        let name = self.parse_ident()?;
        self.skip_ws_and_comments();
        let generics = if self.peek_char() == Some('<') {
            self.consume_balanced('<', '>')?
        } else {
            String::new()
        };
        self.skip_ws_and_comments();
        let params_line = self.line;
        let params = self.consume_balanced('(', ')')?;
        let mut signature_end = self.pos;
        self.skip_ws_and_comments();

        let mut return_line = head_line;
        let mut return_type = if self.rest().starts_with("->") {
            self.bump();
            self.bump();
            self.skip_ws_and_comments();
            return_line = self.line;
            let at = self.consume_until_header_clause(true)?;
            signature_end = at.end;
            Some(self.src[at].to_string())
        } else {
            None
        };

        let mut effects = EffectSet::empty();
        let mut declares = false;
        let mut effect_aliases = Vec::new();
        let mut contracts = Vec::new();
        let mut where_line = None;
        let mut clauses = Vec::new();
        let mut wheres = Vec::new();

        loop {
            self.skip_ws_and_comments();
            let start = self.pos;
            if let Some(clause) = self.consume_with(&mut effects, &mut effect_aliases)? {
                declares = true;
                clauses.push(clause);
            } else if self.starts_with_keyword("where") {
                // It is appended to the return type, even when none is written.
                where_line.get_or_insert(self.line);
                let at = self.consume_until_header_clause(true)?;
                wheres.push(self.in_source(at.clone()));
                let bounds = &self.src[at];
                let returns = return_type.as_deref().unwrap_or("()");
                return_type = Some(format!("{returns} {bounds}"));
            } else if let Some(kind) = ContractKind::ALL
                .into_iter()
                .find(|kind| self.consume_keyword(kind.word()))
            {
                let (parsed, clause) = self.consume_contracts(kind, start)?;
                contracts.extend(parsed);
                clauses.push(clause);
            } else {
                break;
            }
        }

        self.skip_ws_and_comments();
        let (body_at, body_start_line) = (self.pos, self.line);
        let mut body = self.consume_balanced('{', '}')?;
        let (inner_docs, inner_attrs) = take_inner(&mut body, body_start_line);
        attrs.extend(inner_attrs);
        let parsed = parse_body(&body, body_start_line)?;
        self.record_clauses(Clauses {
            region: self.in_source(signature_end..body_at),
            end: self.base + self.pos,
            all: clauses,
            wheres,
            skip: attrs
                .iter()
                .filter(|attr| names_rustfmt(&attr.text))
                .map(|attr| attr.text.clone())
                .collect(),
        });
        self.record_body(&parsed, body_at);

        Ok(FnDecl {
            docs,
            inner_docs,
            attrs,
            visibility,
            qualifiers,
            name,
            generics,
            params,
            return_type,
            effects,
            declares,
            effect_aliases,
            unresolved: Vec::new(),
            alias_uses: Vec::new(),
            contracts,
            body,
            body_at,
            params_span: Span::new(params_line),
            return_span: Span::new(return_line),
            where_span: where_line.map(Span::new),
            body_span: Span::new(body_start_line),
            head_span: Span::new(head_line),
            span: Span::new(start_line),
        })
    }

    /// Parses the text after a contract keyword, which starts at `start`: one expression, or several
    /// separated by commas.
    fn consume_contracts(
        &mut self,
        kind: ContractKind,
        start: usize,
    ) -> Result<(Vec<Contract>, Clause)> {
        self.skip_ws_and_comments();
        let line = self.line;
        let at = self.consume_until_header_clause(false)?;
        let text = &self.src[at.clone()];
        let clause = |exprs: Vec<Range<usize>>| Clause::Contract {
            at: self.in_source(start..at.end),
            kind,
            exprs,
        };
        if text.ends_with(';') {
            bail!(
                "line {line}: a contract takes no `;`: remove it, so that the body or the next clause follows directly"
            );
        }
        type Listed = syn::punctuated::Punctuated<syn::Expr, syn::Token![,]>;
        let one = |expr: &str, line: usize| Contract {
            kind,
            expr: expr.to_string(),
            span: Span::new(line),
            olds: Olds::default(),
        };
        // An expression that cannot be parsed is reported by the code that parses it later.
        let listed = Listed::parse_terminated.parse_str(text).unwrap_or_default();
        if listed.len() < 2 && !listed.trailing_punct() {
            let whole = self.in_source(at.clone());
            return Ok((vec![one(text, line)], clause(vec![whole])));
        }
        let of = |expr: &syn::Expr| {
            let span = expr.span();
            one(&text[span.byte_range()], line + span.start().line - 1)
        };
        let place = |expr: &syn::Expr| {
            let span = expr.span().byte_range();
            self.in_source(at.start + span.start..at.start + span.end)
        };
        let places = listed.iter().map(place).collect();
        Ok((listed.iter().map(of).collect(), clause(places)))
    }

    /// Consumes `with { .. }` or `with Alias`, if present.
    fn consume_with(
        &mut self,
        effects: &mut EffectSet,
        aliases: &mut Vec<String>,
    ) -> Result<Option<Clause>> {
        let start = self.pos;
        if !self.consume_keyword("with") {
            return Ok(None);
        }
        let row_start = self.pos;
        self.skip_ws_and_comments();
        let row = if self.peek_char() == Some('{') {
            let raw_effects = self.consume_balanced('{', '}')?;
            let inner = &raw_effects[1..raw_effects.len() - 1];
            let (declared, entries) = parse_effect_set_inner(inner, self.line)?;
            effects.extend_from(&declared);
            Row::Entries(entries)
        } else {
            let path = self.parse_path()?;
            aliases.push(path.clone());
            Row::Alias(path)
        };
        Ok(Some(Clause::With {
            at: self.in_source(start..self.pos),
            row: row_of(self.src[row_start..self.pos].trim(), row),
        }))
    }

    /// Parses a path of `::`-separated identifiers.
    fn parse_path(&mut self) -> Result<String> {
        let mut path = self.parse_ident()?;
        loop {
            let mut ahead = self.lookahead();
            ahead.skip_ws_and_comments();
            if !ahead.rest().starts_with("::") {
                return Ok(path);
            }
            ahead.bump_bytes(2);
            let segment = ahead.parse_ident()?;
            path = format!("{path}::{segment}");
            (self.pos, self.line) = (ahead.pos, ahead.line);
        }
    }

    /// Consumes the return type of a trait method (and its `where` clause), up to its `with`, its
    /// `;` or its body. Returns it with the position after its last token.
    fn consume_type_in_trait(&mut self) -> Result<(String, usize)> {
        self.skip_ws_and_comments();
        let start = self.pos;
        let mut end = start;
        let mut depth = 0usize;
        while let Some(ch) = self.peek_char() {
            if depth == 0
                && (matches!(ch, ';' | '{')
                    || (self.is_at_word_start() && self.starts_with_keyword("with")))
            {
                break;
            }
            let is_comment = self.rest().starts_with("//") || self.rest().starts_with("/*");
            if self.consume_opaque()? {
                if !is_comment {
                    end = self.pos;
                }
                continue;
            }
            self.bump();
            if !ch.is_whitespace() {
                end = self.pos;
            }
            match ch {
                '(' | '[' => depth += 1,
                ')' | ']' => depth = depth.saturating_sub(1),
                _ => {}
            }
        }
        Ok((self.src[start..self.pos].trim().to_string(), end))
    }

    /// Whether a clause of a function signature starts here. `before` is the preceding text: a type
    /// if `in_type`, otherwise the expressions of a contract. The other keywords are reserved for
    /// clauses; `covers` may also be an identifier of the program. It is an identifier if `before`
    /// is incomplete (`x == covers`), or if it ends an expression or the expression continues after
    /// it ([`Parser::is_identifier`]).
    fn starts_clause(&self, before: &str, in_type: bool) -> bool {
        let is_clause = |kind: ContractKind| {
            self.starts_with_keyword(kind.word())
                && match kind {
                    ContractKind::Requires | ContractKind::Ensures => true,
                    ContractKind::Covers => {
                        !self.is_identifier(kind.word().len(), in_type)
                            && is_complete(before, in_type)
                    }
                }
        };
        self.is_at_word_start()
            && (self.starts_with_keyword("with") || ContractKind::ALL.into_iter().any(is_clause))
    }

    /// Whether the word of length `len` here is an identifier, judged by the text after it: the
    /// signature ends or its next clause starts, or the expression continues
    /// ([`continues_expression`]). In a type, a `(` after the word means that it is not one.
    fn is_identifier(&self, len: usize, in_type: bool) -> bool {
        let mut ahead = self.lookahead();
        ahead.bump_bytes(len);
        let after = ahead.rest();
        if in_type && after.starts_with('(') {
            return false;
        }
        ahead.skip_ws_and_comments();
        let ends = ahead.peek_char() == Some('{')
            || ["requires", "ensures", "with", "where"]
                .iter()
                .any(|word| ahead.starts_with_keyword(word));
        ends || continues_expression(after, ahead.rest())
    }

    /// Consumes a type or the expressions of a contract, up to the next clause or the body. Returns
    /// its range in `src`, without the whitespace and the comments around it.
    fn consume_until_header_clause(&mut self, track_angles: bool) -> Result<Range<usize>> {
        self.skip_ws_and_comments();
        let start = self.pos;
        // The end of the text without a trailing comment, which would comment out any text appended
        // to it.
        let mut end = start;
        let mut paren_depth = 0usize;
        let mut angle_depth = 0usize;
        while !self.is_eof() {
            if paren_depth == 0
                && angle_depth == 0
                && (self.peek_char() == Some('{')
                    || self.starts_clause(&self.src[start..end], track_angles))
            {
                break;
            }
            let is_comment = self.rest().starts_with("//") || self.rest().starts_with("/*");
            if self.consume_opaque()? {
                if !is_comment {
                    end = self.pos;
                }
                continue;
            }
            if track_angles && self.rest().starts_with("->") {
                self.bump_bytes(2);
                end = self.pos;
                continue;
            }
            let ch = self.bump();
            if ch.is_some_and(|ch| !ch.is_whitespace()) {
                end = self.pos;
            }
            match ch {
                Some('(') => paren_depth += 1,
                Some(')') => paren_depth = paren_depth.saturating_sub(1),
                Some('<') if track_angles => angle_depth += 1,
                Some('>') if track_angles => angle_depth = angle_depth.saturating_sub(1),
                _ => {}
            }
        }
        // It starts after the whitespace, and ends with a token.
        if start == end {
            bail!("line {}: expected expression or type", self.line);
        }
        Ok(start..end)
    }

    /// Consumes an item that rsfx passes through: up to its `;`, or to the `}` of its block. Only a
    /// `;` ends an item that may contain braces before it (`use a::{b, c};`,
    /// `const A: T = T { .. };`).
    fn consume_raw_item(&mut self) -> String {
        let start = self.pos;
        if self.rest().starts_with("#![") {
            self.bump();
            self.bump();
            let _ = self.consume_balanced('[', ']');
            return self.src[start..self.pos].to_string();
        }
        let mut ahead = self.lookahead();
        let to_semicolon = ahead.consume_attrs().is_ok()
            && ahead.consume_visibility().is_ok()
            && ["use", "const", "static", "type"]
                .iter()
                .any(|kw| ahead.starts_with_keyword(kw));
        let mut depth = 0usize;
        while let Some(ch) = self.peek_char() {
            if self.consume_opaque().unwrap_or(false) {
                continue;
            }
            self.bump();
            match ch {
                '{' | '(' | '[' => depth += 1,
                '}' | ')' | ']' => {
                    depth = depth.saturating_sub(1);
                    if ch == '}' && depth == 0 && !to_semicolon {
                        break;
                    }
                }
                ';' if depth == 0 => break,
                _ => {}
            }
        }
        self.src[start..self.pos].to_string()
    }
}

/// Whether a part of a function signature parses as complete: with `in_type`, a type with its
/// `where` clause or a `where` clause alone; otherwise the expressions of a contract.
fn is_complete(text: &str, in_type: bool) -> bool {
    type Listed = syn::punctuated::Punctuated<syn::Expr, syn::Token![,]>;
    // `syn` reads the bounds of a type also with a `+` at the end.
    if text.trim().is_empty() || text.trim_end().ends_with('+') {
        return false;
    }
    if !in_type {
        return Listed::parse_terminated.parse_str(text).is_ok();
    }
    let arrow = match text.split_whitespace().next() {
        Some("where") => "",
        _ => "->",
    };
    syn::parse_str::<syn::ItemFn>(&format!("fn f() {arrow} {text} {{}}")).is_ok()
}

/// Whether an expression that starts with an identifier continues after it: `after` is the text
/// after the identifier, and `next` is that text from its first token on.
fn continues_expression(after: &str, next: &str) -> bool {
    if after.starts_with(['(', '[', '.', ',']) || after.starts_with("::") {
        return true;
    }
    let is_cast = next
        .strip_prefix("as")
        .is_some_and(|rest| !rest.starts_with(is_ident_continue));
    // No expression starts with one of these.
    if is_cast
        || ["=", "!=", ">", "<=", "+", "/", "%", "^", "?"]
            .iter()
            .any(|operator| next.starts_with(operator))
    {
        return true;
    }
    // An expression may start with these (`covers *n > 0`): as binary operators they come directly
    // after the identifier, or are followed by whitespace.
    let operand = next.trim_start_matches(['-', '*', '&', '|', '<']);
    operand.len() < next.len()
        && (next.len() == after.len() || operand.starts_with(char::is_whitespace))
}

/// Splits the attributes of a module into those that rsfx passes through, its contract, and the
/// positions of those with a [`Row`], whose `on` is left empty.
fn extract_module_contract(
    attrs: &[(Attr, Range<usize>)],
    line: usize,
) -> Result<(String, ModuleContract, Vec<RowAttr>)> {
    let mut pass_through = Vec::new();
    let mut contract = ModuleContract::default();
    let mut row_attrs = Vec::new();
    let mut record = |at: &Range<usize>, kind: RowAttrKind, args: Row| {
        row_attrs.push(RowAttr {
            at: at.clone(),
            kind,
            on: String::new(),
            args,
        });
    };

    for (attr, at) in attrs {
        let trimmed = attr.text.trim();
        if let Some(inner) = RowAttrKind::AllowEffects.args_of(trimmed) {
            let (parsed, entries) = parse_effect_set_inner(inner, line)?;
            let args = row_of(trimmed, Row::Entries(entries));
            record(at, RowAttrKind::AllowEffects, args);
            match &mut contract.allow_effects {
                Some(existing) => existing.extend_from(&parsed),
                None => contract.allow_effects = Some(parsed),
            }
        } else if let Some(inner) = trimmed
            .strip_prefix("#[deps(")
            .and_then(|s| s.strip_suffix(")]"))
        {
            let deps = contract.allowed_deps.get_or_insert_with(BTreeSet::new);
            for part in inner.split(',') {
                let name = part.trim();
                if !name.is_empty() {
                    deps.insert(name.to_string());
                }
            }
        } else if let Some(inner) = trimmed
            .strip_prefix("#[owns(")
            .and_then(|s| s.strip_suffix(")]"))
        {
            let owned = contract.owns.get_or_insert_with(BTreeSet::new);
            for part in inner.split(',') {
                let name = part.trim();
                if !name.is_empty() {
                    owned.insert(name.to_string());
                }
            }
        } else if trimmed == "#[require_contracts]" {
            contract.require_contracts = true;
        } else if attr.is_no_alloc() {
            contract.no_alloc = true;
        } else if attr.is_no_swallow() {
            contract.no_swallow = true;
        } else if attr.is_no_wildcard_match() {
            contract.no_wildcard_match = true;
        } else if let Some(sealed) = seal_fields(&attr.text) {
            let args = match &sealed {
                Ok(fields) => Row::Entries(fields.iter().map(SealedField::path).collect()),
                Err(_) => Row::Verbatim(trimmed.to_string()),
            };
            record(at, RowAttrKind::SealFields, row_of(trimmed, args));
            contract.seal_fields.push(sealed);
        } else {
            pass_through.push(attr.text.clone());
        }
    }

    Ok((pass_through.join("\n"), contract, row_attrs))
}

/// The row of a text that was parsed: `parsed`, or the text itself if there is a comment in it.
fn row_of(text: &str, parsed: Row) -> Row {
    if comments(text).is_empty() {
        parsed
    } else {
        Row::Verbatim(text.to_string())
    }
}

/// Whether an attribute may keep `rustfmt` from formatting its item (`#[rustfmt::skip]`,
/// `#[cfg_attr(rustfmt, rustfmt_skip)]`).
fn names_rustfmt(attr: &str) -> bool {
    attr.contains("rustfmt")
}

/// Returns the fields a `#[seal_fields(Type::field, ..)]` names, or the error (`None`: it is another
/// attribute).
pub fn seal_fields(attr: &str) -> Option<Result<Vec<SealedField>, String>> {
    if !attr.contains(RowAttrKind::SealFields.name()) {
        return None;
    }
    let attrs = syn::Attribute::parse_outer.parse_str(attr).ok()?;
    let attr = attrs.iter().find(|attr| is_seal_fields(attr))?;
    let fields = |input: ParseStream<'_>| {
        Punctuated::<_, syn::Token![,]>::parse_terminated_with(input, sealed_field)
    };
    Some(match &attr.meta {
        syn::Meta::List(list) => match fields.parse2(list.tokens.clone()) {
            Ok(fields) if fields.is_empty() => Err("it names no field".to_string()),
            Ok(fields) => Ok(fields.into_iter().collect::<Vec<SealedField>>()),
            Err(error) => Err(error.to_string()),
        },
        _ => Err("it names no field".to_string()),
    })
}

pub fn is_seal_fields(attr: &syn::Attribute) -> bool {
    attr.path().is_ident(RowAttrKind::SealFields.name())
}

/// `path::Type::field`, or `path::Type::0`.
fn sealed_field(input: ParseStream<'_>) -> syn::Result<SealedField> {
    let mut of = vec![syn::Ident::parse_any(input)?.to_string()];
    loop {
        if of.len() == 1 || input.peek(syn::Token![::]) {
            input.parse::<syn::Token![::]>()?;
        } else {
            let field = of.pop().unwrap_or_default();
            return Ok(SealedField { of, field });
        }
        if input.peek(syn::LitInt) {
            let field = input.parse::<syn::Index>()?.index.to_string();
            return Ok(SealedField { of, field });
        }
        of.push(syn::Ident::parse_any(input)?.to_string());
    }
}

/// Creates an item that rsfx passes through unchanged. Its text starts at the byte offset `text_at`.
fn raw_item(docs: Vec<DocComment>, text: String, text_at: usize, line: usize) -> Item {
    Item::RawRust {
        docs,
        text,
        text_at,
        blanked: BTreeSet::new(),
        expanded_from: None,
        members_from: Vec::new(),
        span: Span::new(line),
    }
}

/// Prepends the doc comments before an item to those found inside its signature.
fn prepend_docs(item: &mut Item, mut docs: Vec<DocComment>) {
    let own = match item {
        Item::ModDecl { docs, .. } | Item::ModInline { docs, .. } | Item::RawRust { docs, .. } => {
            docs
        }
        Item::EffectTrait(decl) => &mut decl.docs,
        Item::LinearStruct(decl, _) | Item::EffectStruct(decl) => &mut decl.docs,
        Item::ImplBlock(block) => &mut block.docs,
        Item::Function(func) => &mut func.docs,
        // An alias is not emitted to Rust.
        Item::EffectAlias(_) => return,
    };
    docs.append(own);
    *own = docs;
}

/// Removes the inner doc comments and inner attributes at the start of a body and returns them:
/// they belong to the function, and rsfx inserts its own code before the body. An attribute is
/// returned as the equivalent outer one (`#![allow(..)]` as `#[allow(..)]`). Blanks replace them,
/// so that the text after them keeps its position.
fn take_inner(body: &mut String, line: usize) -> (Vec<DocComment>, Vec<Attr>) {
    let mut docs = Vec::new();
    let mut attrs = Vec::new();
    let mut places = Vec::new();
    {
        let mut parser = Parser::new(body);
        parser.line = line;
        // Its `{`.
        parser.bump();
        loop {
            parser.skip_ws_and_non_doc_comments();
            let start = parser.pos;
            if parser.doc_style() == Some(DocStyle::Inner) {
                docs.push(parser.consume_doc());
            } else if let Some(attr) = parser.consume_inner_attr() {
                if is_doc_attr(&attr.text) {
                    docs.push(DocComment {
                        text: format!("#!{}", &attr.text[1..]),
                        span: attr.span,
                    });
                } else {
                    attrs.push(attr);
                }
            } else {
                break;
            }
            places.push(start..parser.pos);
        }
    }
    for place in places {
        blank_out(body, place);
    }
    (docs, attrs)
}

fn is_doc_attr(text: &str) -> bool {
    let Some(rest) = text.strip_prefix("#[") else {
        return false;
    };
    let Some(after) = rest.trim_start().strip_prefix("doc") else {
        return false;
    };
    after
        .chars()
        .next()
        .is_some_and(|ch| !unicode_ident::is_xid_continue(ch))
}

/// Returns the effects, and each entry as written but with normal spacing.
fn parse_effect_set_inner(inner: &str, line: usize) -> Result<(EffectSet, Vec<String>)> {
    let mut effects = EffectSet::empty();
    let mut entries = Vec::new();
    for part in split_top_level_commas(inner) {
        let trimmed = part.trim();
        if !trimmed.is_empty() {
            let (spec, entry) = parse_effect_spec(trimmed, line)?;
            effects.insert_spec(spec);
            entries.push(entry);
        }
    }
    Ok((effects, entries))
}

fn parse_effect_spec(raw: &str, line: usize) -> Result<(EffectSpec, String)> {
    let trimmed = raw.trim();
    let (is_mut, s) = if let Some(after_mut) = trimmed.strip_prefix("mut") {
        if after_mut.chars().next().is_some_and(char::is_whitespace) {
            (true, after_mut.trim_start())
        } else {
            (false, trimmed)
        }
    } else {
        (false, trimmed)
    };
    let mut name_end = s.len();
    for (idx, ch) in s.char_indices() {
        if ch == '[' || ch == '(' {
            name_end = idx;
            break;
        }
    }
    let name = s[..name_end].trim();
    if name.is_empty() {
        bail!("line {line}: empty effect name in `{raw}`");
    }
    let segments: Vec<&str> = name.split("::").map(str::trim).collect();
    let name = segments.join("::");
    let mut entry = format!("{}{name}", if is_mut { "mut " } else { "" });
    let mut rest = s[name_end..].trim();
    let mut grade = EffectGrade::Any;
    let mut transition = None;

    while !rest.is_empty() {
        if let Some(after) = rest.strip_prefix('[') {
            let Some((inner, tail)) = after.split_once(']') else {
                bail!("line {line}: unclosed `[` in effect spec `{raw}`");
            };
            let g = inner.trim();
            grade = if g == "*" {
                EffectGrade::Any
            } else {
                let n: usize = g
                    .parse()
                    .map_err(|_| anyhow::anyhow!("line {line}: invalid effect grade `{g}`"))?;
                EffectGrade::Exact(n)
            };
            entry.push_str(&format!("[{g}]"));
            rest = tail.trim();
        } else if let Some(after) = rest.strip_prefix('(') {
            let Some((inner, tail)) = after.split_once(')') else {
                bail!("line {line}: unclosed `(` in effect spec `{raw}`");
            };
            let states = parse_transition(inner, line)?;
            entry.push_str(&format!("({})", transition_entry(&states)));
            transition = Some(states);
            rest = tail.trim();
        } else {
            bail!("line {line}: unexpected trailing tokens `{rest}` in effect spec `{raw}`");
        }
    }

    let spec = EffectSpec {
        effect: Effect::parse(&name),
        is_mut,
        grade,
        transition,
    };
    Ok((spec, entry))
}

/// A transition as written, but with normal spacing around the `->`. The whitespace in the name of a
/// state is part of the name.
fn transition_entry(states: &StateTransition) -> String {
    format!("{} -> {}", states.from, states.to)
}

fn parse_transition(raw: &str, line: usize) -> Result<StateTransition> {
    let Some((from, to)) = raw.split_once("->") else {
        bail!("line {line}: expected `Pre -> Post` transition, got `{raw}`");
    };
    let from = from.trim().to_string();
    let to = to.trim().to_string();
    if from.is_empty() || to.is_empty() {
        bail!("line {line}: incomplete state transition `{raw}`");
    }
    Ok(StateTransition { from, to })
}

fn split_top_level_commas(input: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut start = 0usize;
    let mut paren = 0usize;
    let mut bracket = 0usize;
    for (idx, ch) in input.char_indices() {
        match ch {
            '(' => paren += 1,
            ')' => paren = paren.saturating_sub(1),
            '[' => bracket += 1,
            ']' => bracket = bracket.saturating_sub(1),
            ',' if paren == 0 && bracket == 0 => {
                parts.push(&input[start..idx]);
                start = idx + 1;
            }
            _ => {}
        }
    }
    parts.push(&input[start..]);
    parts
}

/// Replaces an rsfx attribute in Rust source text with blanks. The text keeps its length and its
/// lines. `blanked` records the lines whose blanks are not to be emitted: the lines that start with
/// these blanks, and, if the attribute leaves its last line empty, the empty lines that follow,
/// which would separate a doc comment from its item.
fn blank_mark(text: &mut String, mark: Range<usize>, blanked: &mut BTreeSet<usize>) {
    let before = &text[..mark.start];
    let first = before.matches('\n').count();
    let last = first + text[mark.clone()].matches('\n').count();
    let starts_its_line = before
        .rsplit('\n')
        .next()
        .is_none_or(|head| head.trim().is_empty());
    blank_out(text, mark);
    let from = if starts_its_line { first } else { first + 1 };
    blanked.extend(from..=last);
    let behind = text.lines().skip(last);
    let empty = behind.take_while(|line| line.trim().is_empty()).count();
    blanked.extend(last..last + empty);
}

/// Blanks, as [`blank_mark`] does, the `#[no_contract]` of each function that rsfx reads in Rust
/// that it passes through ([`passed_functions`]). `rustc` does not know the attribute. With
/// `in_impl`, `text` is a member of an `impl`.
pub fn blank_no_contract(text: &mut String, blanked: &mut BTreeSet<usize>, in_impl: bool) {
    if !text.contains(NO_CONTRACT_ATTR) {
        return;
    }
    let prefix = if in_impl { IN_IMPL } else { "" };
    let suffix = if in_impl { "}" } else { "" };
    // The check reports what cannot be parsed.
    let Ok(file) = syn::parse_str::<syn::File>(&format!("{prefix}{text}{suffix}")) else {
        return;
    };
    let functions = passed_functions(&file.items);
    let attrs = functions.iter().flat_map(|func| &func.attrs);
    for attr in attrs.filter(|attr| is_no_contract(attr)) {
        let at = attr.span().byte_range();
        blank_mark(
            text,
            at.start - prefix.len()..at.end - prefix.len(),
            blanked,
        );
    }
}

/// Replaces a range of a text with blanks.
fn blank_out(text: &mut String, piece: Range<usize>) {
    let blanks = blank(&text[piece.clone()]);
    text.replace_range(piece, &blanks);
}

/// Returns blanks of the same byte length as `text`, keeping its newlines.
fn blank(text: &str) -> String {
    let blanks = |ch: char| {
        if ch == '\n' {
            "\n".into()
        } else {
            " ".repeat(ch.len_utf8())
        }
    };
    text.chars().map(blanks).collect()
}

/// What [`read_effect_trait`] reads.
struct EffectTraitText {
    /// The trait as Rust.
    raw_trait: String,
    /// The lines that [`blank_mark`] records.
    blanked: BTreeSet<usize>,
    methods: Vec<EffectMethod>,
    syntax: Vec<Syntax>,
}

/// Reads a trait and its methods, however they are split over lines. `body` is the range of the text
/// inside the trait's braces, and `base` the position of the text in the whole source.
fn read_effect_trait(
    text: &str,
    body: Range<usize>,
    first_line: usize,
    base: usize,
) -> Result<EffectTraitText> {
    let line_at = |at: usize| first_line + text[..at].matches('\n').count();
    let mut parser = Parser::new(&text[..body.end]);
    parser.base = base;
    parser.bump_bytes(body.start);
    // The rsfx-specific syntax: its attributes and `with` clauses.
    let mut marks = Vec::new();
    let mut clauses = Vec::new();
    let mut methods = Vec::new();

    loop {
        parser.skip_ws_and_comments();
        if parser.is_eof() {
            break;
        }
        let mut transition = None;
        let mut row_attrs = Vec::new();
        let mut skip = Vec::new();
        loop {
            parser.skip_ws_and_comments();
            let start = parser.pos;
            if !parser.rest().starts_with("#[") {
                break;
            }
            parser.bump();
            let attr = format!("#{}", parser.consume_balanced('[', ']')?);
            if let Some(states) = RowAttrKind::Transition.args_of(&attr) {
                let states = parse_transition(states, line_at(start))?;
                let entries = vec![transition_entry(&states)];
                row_attrs.push(RowAttr {
                    at: parser.in_source(start..parser.pos),
                    kind: RowAttrKind::Transition,
                    on: String::new(),
                    args: row_of(&attr, Row::Entries(entries)),
                });
                transition = Some(states);
                marks.push(start..parser.pos);
            } else if names_rustfmt(&attr) {
                skip.push(attr);
            }
        }
        let start = parser.pos;
        let _ = parser.consume_visibility()?;
        let _ = parser.consume_qualifiers();
        if !parser.consume_keyword("fn") {
            // An associated type or const.
            let _ = parser.consume_raw_item();
            parser.record_attrs(row_attrs, "");
            continue;
        }
        let name = parser.parse_ident()?;
        parser.record_attrs(row_attrs, &name);
        parser.skip_ws_and_comments();
        let generics = if parser.peek_char() == Some('<') {
            parser.consume_balanced('<', '>')?
        } else {
            String::new()
        };
        let params = parser.consume_balanced('(', ')')?;
        let params_end = parser.pos - 1;
        let mut signature_end = parser.pos;
        parser.skip_ws_and_comments();
        let mut return_type = None;
        if parser.rest().starts_with("->") {
            parser.bump_bytes(2);
            let (returns, end) = parser.consume_type_in_trait()?;
            return_type = Some(returns);
            signature_end = end;
        } else if parser.starts_with_keyword("where") {
            (_, signature_end) = parser.consume_type_in_trait()?;
        }
        let mut effects = EffectSet::empty();
        let mut effect_aliases = Vec::new();
        parser.skip_ws_and_comments();
        let mut own_clauses = Vec::new();
        loop {
            let clause = parser.pos;
            let Some(with) = parser.consume_with(&mut effects, &mut effect_aliases)? else {
                break;
            };
            own_clauses.push(with);
            clauses.push(clause..parser.pos);
            parser.skip_ws_and_comments();
        }
        let declares = !own_clauses.is_empty();
        let region = parser.in_source(signature_end..parser.pos);
        let body_range = if parser.peek_char() == Some('{') {
            let body_start = parser.pos;
            let body_line = line_at(body_start);
            let body = parser.consume_balanced('{', '}')?;
            let parsed = parse_body(&body, body_line)?;
            parser.record_body(&parsed, body_start);
            Some(body_start..parser.pos)
        } else {
            let _ = parser.consume_raw_item();
            None
        };
        // A `where` after the last `with` is not in the region, so it stays in the signature.
        parser.record_clauses(Clauses {
            region,
            end: base + parser.pos,
            all: own_clauses,
            wheres: Vec::new(),
            skip,
        });
        methods.push(EffectMethod {
            name,
            generics,
            takes_mut: params.contains("&mut self"),
            return_type,
            transition,
            effects,
            effect_aliases,
            unresolved: Vec::new(),
            alias_uses: Vec::new(),
            params_end,
            declares,
            body_range,
            span: Span::new(line_at(start)),
        });
    }
    let mut raw = text.to_string();
    for clause in clauses {
        blank_out(&mut raw, clause);
    }
    let mut blanked = BTreeSet::new();
    for mark in marks {
        blank_mark(&mut raw, mark, &mut blanked);
    }
    Ok(EffectTraitText {
        raw_trait: raw,
        blanked,
        methods,
        syntax: parser.syntax,
    })
}

/// Whether it is `#[linear]`, with or without arguments.
fn is_linear_mark(attr: &str) -> bool {
    attr.strip_prefix("#[linear")
        .is_some_and(|rest| rest.starts_with([']', '(', ' ']))
}

/// Parses the options of an attribute that [`is_linear_mark`] accepts. `None`: an option is
/// unknown or duplicated.
fn linear_mark(attr: &str) -> Option<LinearMark> {
    let text: String = attr.split_whitespace().collect();
    let mut mark = LinearMark::default();
    if text == "#[linear]" {
        return Some(mark);
    }
    let words = text.strip_prefix("#[linear(")?.strip_suffix(")]")?;
    for word in words.strip_suffix(',').unwrap_or(words).split(',') {
        let flag = match word {
            "or_error" => &mut mark.or_error,
            "ghost" => &mut mark.ghost,
            _ => return None,
        };
        if std::mem::replace(flag, true) {
            return None;
        }
    }
    Some(mark)
}

fn is_ident_start(ch: char) -> bool {
    unicode_ident::is_xid_start(ch) || ch == '_'
}

pub fn is_ident_continue(ch: char) -> bool {
    unicode_ident::is_xid_continue(ch)
}

/// The keywords of Rust, with the reserved ones, but without `Self`.
pub const KEYWORDS: [&str; 51] = [
    "abstract", "as", "async", "await", "become", "box", "break", "const", "continue", "crate",
    "do", "dyn", "else", "enum", "extern", "false", "final", "fn", "for", "gen", "if", "impl",
    "in", "let", "loop", "macro", "match", "mod", "move", "mut", "override", "priv", "pub", "ref",
    "return", "self", "static", "struct", "super", "trait", "true", "try", "type", "typeof",
    "unsafe", "unsized", "use", "virtual", "where", "while", "yield",
];

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn visibility_and_qualifiers_round_trip() {
        let heads = |source: &str| -> Vec<(Visibility, Qualifiers)> {
            let program = parse_program(source).unwrap();
            let functions = program.items.iter().flat_map(|item| match item {
                Item::Function(func) => std::slice::from_ref(func),
                Item::ImplBlock(block) => block.methods.as_slice(),
                _ => &[],
            });
            functions
                .map(|func| (func.visibility.clone(), func.qualifiers))
                .collect()
        };
        let limited = |limit: &str| Visibility::Restricted(limit.to_string());
        let words = |is_const, is_async, is_unsafe| Qualifiers {
            is_const,
            is_async,
            is_unsafe,
        };
        for (source, visibility, qualifiers, written) in [
            (
                "pub(crate) const unsafe fn f() {}",
                limited("(crate)"),
                words(true, false, true),
                "pub(crate) const unsafe ",
            ),
            (
                "pub async fn f() {}",
                Visibility::Public,
                words(false, true, false),
                "pub async ",
            ),
            (
                "pub ( crate ) fn f() {}",
                limited("( crate )"),
                words(false, false, false),
                "pub( crate ) ",
            ),
            (
                "fn f() {}",
                Visibility::Private,
                words(false, false, false),
                "",
            ),
            (
                "struct S;\nimpl S {\n    pub(super) unsafe fn m(&self) {}\n}",
                limited("(super)"),
                words(false, false, true),
                "pub(super) unsafe ",
            ),
        ] {
            assert_eq!(
                heads(source),
                [(visibility.clone(), qualifiers)],
                "{source}"
            );
            assert_eq!(format!("{visibility}{qualifiers}"), written, "{source}");
        }
    }

    #[test]
    fn a_linear_attribute_sets_the_options_of_its_struct() {
        let mark = |marks: &str| match &parse_program(&format!("{marks}\nstruct P;\n")) {
            Ok(program) => match program.items.as_slice() {
                [Item::LinearStruct(_, mark)] => Some((mark.or_error, mark.ghost)),
                _ => None,
            },
            Err(_) => None,
        };
        assert_eq!(mark("#[linear]"), Some((false, false)));
        assert_eq!(mark("#[linear(or_error)]"), Some((true, false)));
        assert_eq!(mark("#[linear(ghost)]"), Some((false, true)));
        for both in [
            "#[linear(ghost, or_error)]",
            "#[linear(or_error, ghost,)]",
            "#[linear(ghost)]\n#[linear(or_error)]",
        ] {
            assert_eq!(mark(both), Some((true, true)), "{both}");
        }
        for wrong in [
            "#[linear(sometimes)]",
            "#[linear(ghost, sometimes)]",
            "#[linear(ghost, ghost)]",
            "#[linear()]",
            "#[linear(,)]",
            "#[linear]\n#[effect]",
        ] {
            assert_eq!(mark(wrong), None, "{wrong}");
        }
    }
}
