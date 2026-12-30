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
use crate::domain::body::parse_body;
use crate::domain::cfg;

/// Read an `.rsfx` source file into effect aliases, effect traits, linear structs,
/// top-level functions, and pass-through Rust items. No name of an effect or an alias is settled:
/// [`effect_names::resolve`](crate::domain::effect_names::resolve) does that once the whole program
/// is there.
pub fn read_source(source: &str) -> Result<Program> {
    let items = Parser::new(source).parse_items(false)?;
    let mut program = Program {
        file: None,
        items,
        mocks: Vec::new(),
        taken: BTreeMap::new(),
    };
    note_mocks(&mut program);
    Ok(program)
}

/// [`read_source`] of a program that is one text, with its names settled.
#[cfg(test)]
pub fn parse_program(source: &str) -> Result<Program> {
    let mut program = read_source(source)?;
    crate::domain::effect_names::resolve(&mut program);
    crate::domain::old::resolve(&mut program);
    Ok(program)
}

/// Take the `#[mock(..)]` of every type out of its text, which is Rust's, and keep it beside.
fn note_mocks(program: &mut Program) {
    let mut mocks = Vec::new();
    for item in &mut program.items {
        match item {
            Item::ModInline { program, .. } => note_mocks(program),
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
                            of: read_mock(mark),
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

/// What a `#[mock(..)]` says.
fn read_mock(mark: &syn::Attribute) -> MockOf {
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

/// Which way a doc comment documents: what follows it, or what it stands in.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DocStyle {
    Outer,
    Inner,
}

/// A doc comment that stands where rsfx cannot keep it.
struct MisplacedDoc {
    kind: MisplacedKind,
    span: Span,
}

enum MisplacedKind {
    /// An inner one behind a member of its `impl`.
    BehindMember,
    /// An inner one between an outer one and the member that one documents.
    BehindOuterDoc,
    /// An outer one with no member behind it in its `impl`.
    DocumentsNothing,
    /// An inner one between or behind attributes.
    BehindAttribute,
}

impl MisplacedKind {
    fn said(&self) -> &'static str {
        match self {
            Self::BehindMember => "an inner doc comment stands before the members of its `impl`",
            Self::BehindOuterDoc => "an inner doc comment cannot follow an outer doc comment",
            Self::DocumentsNothing => "this doc comment documents nothing",
            Self::BehindAttribute => "an inner doc comment cannot follow an attribute",
        }
    }
}

struct Parser<'a> {
    src: &'a str,
    pos: usize,
    line: usize,
    /// Noted on the way, and said by [`Parser::parse_items`]: what a parser that only looks ahead
    /// notes goes away with it.
    misplaced: Vec<MisplacedDoc>,
}

impl<'a> Parser<'a> {
    fn new(src: &'a str) -> Self {
        Self {
            src,
            pos: 0,
            line: 1,
            misplaced: Vec::new(),
        }
    }

    /// Items up to the end of the text, or to the `}` of the module they are in.
    fn parse_items(&mut self, in_module: bool) -> Result<Vec<Item>> {
        let mut items = Vec::new();
        loop {
            self.skip_ws_and_non_doc_comments();
            if self.is_eof() || (in_module && self.peek_char() == Some('}')) {
                return Ok(items);
            }
            // An inner doc comment documents what it stands in, and stays where it is.
            if self.doc_style() == Some(DocStyle::Inner) {
                let line = self.current_line();
                items.push(raw_item(Vec::new(), self.consume_inner_doc(), line));
                continue;
            }
            // Outer doc comments belong to the item that follows them.
            let mut docs = Vec::new();
            self.consume_outer_docs(&mut docs);
            if self.is_eof() || (in_module && self.peek_char() == Some('}')) {
                // They are kept, for rustc to say that they document nothing.
                if let Some(line) = docs.first().map(|doc| doc.span.line) {
                    items.push(raw_item(docs, String::new(), line));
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
                raw_item(Vec::new(), self.consume_raw_item(), start_line)
            };
            if let Some(doc) = self.misplaced.first() {
                bail!("line {}: {}", doc.span.line, doc.kind.said());
            }
            prepend_docs(&mut item, docs);
            items.push(item);
        }
    }

    /// Whether a doc comment starts here, and which way it documents. Every reading of what is a
    /// doc comment goes through here.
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

    /// The doc comment that starts here, as it is written.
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

    /// Add to `docs` the outer doc comments from here on, passing over blank lines and other
    /// comments. It stops at what is neither.
    fn consume_outer_docs(&mut self, docs: &mut Vec<DocComment>) {
        loop {
            self.skip_ws_and_non_doc_comments();
            if self.doc_style() != Some(DocStyle::Outer) {
                return;
            }
            docs.push(self.consume_doc());
        }
    }

    /// The inner doc comment that starts here, as text of what it stands in. `//!` lines that
    /// follow each other are one text.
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

    /// The inner attribute that starts here, as the outer one.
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
        // One that is not closed is left for who reads the body.
        let said = ahead.consume_balanced('[', ']').ok()?;
        (self.pos, self.line) = (ahead.pos, ahead.line);
        Some(Attr {
            text: format!("#{said}"),
            span,
            is_inner: true,
        })
    }

    /// Skip whitespace and the comments that are no doc comments.
    fn skip_ws_and_non_doc_comments(&mut self) {
        self.skip_ws_and(false);
    }

    /// `mod name { ... }`, with attributes or without.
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
        let (attrs, contract) = extract_module_contract(&raw_attrs, start_line)?;
        let visibility = self.consume_visibility()?;
        self.consume_keyword("mod");
        let name = self.parse_ident()?;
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
                taken: BTreeMap::new(),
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

    /// Skip whitespace and every comment, doc comments too.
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

    /// Consume the `//` comment that starts here, up to the end of its line.
    fn consume_line_comment(&mut self) {
        while self.peek_char().is_some_and(|ch| ch != '\n') {
            self.bump();
        }
    }

    /// Consume the `/* .. */` comment that starts here; a comment may be inside a comment.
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

    /// Whether no name goes on here: a keyword at the end of one (`starts_with`) is none.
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
        let (attrs, contract) = extract_module_contract(&raw_attrs, start_line)?;
        let visibility = self.consume_visibility()?;
        self.skip_ws_and_comments();
        if !self.consume_keyword("mod") {
            bail!("line {}: expected `mod`", self.line);
        }
        let name = self.parse_ident()?;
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
        self.skip_ws_and_comments();
        if self.peek_char() == Some(';') {
            self.bump();
        }
        let effects = parse_effect_set_inner(&raw_effects[1..raw_effects.len() - 1], start_line)?;
        Ok(EffectAliasDecl {
            name,
            effects,
            unresolved: Vec::new(),
            alias_uses: Vec::new(),
            span: Span::new(start_line),
        })
    }

    /// `#[effect]` may stand before or after other attributes, too.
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

    /// `#[linear]` may stand before or after other attributes (`#[derive(Debug)]`).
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
        }
    }

    /// The outer attribute (`#[...]`) that starts here, if one does.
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

    /// Consume the outer attributes the parser is at, without what follows them. The comments
    /// between and behind them are passed over, doc comments too.
    fn consume_attrs(&mut self) -> Result<Vec<Attr>> {
        let mut attrs = Vec::new();
        while let Some(attr) = self.consume_attr()? {
            attrs.push(attr);
            self.skip_ws_and_comments();
        }
        Ok(attrs)
    }

    /// The attributes of an item that rsfx takes apart (`fn`, `impl`, `mod`). The doc comments
    /// between and behind them are read by [`Parser::consume_docs_behind_attr`].
    fn consume_item_attrs(&mut self, docs: &mut Vec<DocComment>) -> Result<Vec<Attr>> {
        let mut attrs = Vec::new();
        while let Some(attr) = self.consume_attr()? {
            attrs.push(attr);
            self.consume_docs_behind_attr(docs);
        }
        Ok(attrs)
    }

    /// Behind an attribute, the outer doc comments join `docs`; an inner one there is misplaced.
    fn consume_docs_behind_attr(&mut self, docs: &mut Vec<DocComment>) {
        loop {
            self.consume_outer_docs(docs);
            if self.doc_style() != Some(DocStyle::Inner) {
                return;
            }
            let span = self.consume_doc().span;
            self.misplaced.push(MisplacedDoc {
                kind: MisplacedKind::BehindAttribute,
                span,
            });
        }
    }

    /// Consume `pub` or `pub(...)`, where one stands.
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
        Ok(Visibility::Limited(limit))
    }

    /// Consume the words between the visibility of a function and its `fn`.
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
        self.consume_docs_behind_attr(&mut docs);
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
        let (raw_trait, blanked, methods) = read_effect_trait(text, inside, trait_line)?;

        Ok(EffectTraitDecl {
            docs,
            effect: Effect::Custom(name.clone()),
            name,
            raw_trait,
            methods,
            blanked,
            span: Span::new(trait_line),
        })
    }

    /// With what its `#[linear(..)]` says, where it has one.
    fn parse_marked_struct(
        &mut self,
        start_line: usize,
        mark: &str,
    ) -> Result<(StructDecl, LinearMark)> {
        let start = self.pos;
        // Each with where it stands in the text that starts here.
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
            let Some(said) = linear_mark(attr) else {
                bail!(
                    "line {start_line}: `{attr}` is no mark of a linear struct: write `#[linear]`, or with `or_error`, `ghost` or both, as `#[linear(ghost, or_error)]`"
                );
            };
            linear.or_error |= said.or_error;
            linear.ghost |= said.ghost;
        }
        if attrs
            .iter()
            .any(|(attr, _)| !is_mark(attr) && is_linear_mark(attr))
        {
            bail!("line {start_line}: a struct cannot be both `#[linear]` and `#[effect]`");
        }

        let _ = self.consume_visibility()?;
        if !self.consume_keyword("struct") {
            bail!("line {}: expected `struct` after its mark", self.line);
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

        // Rust has no such mark.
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

    /// An `impl Trait for Type { ... }` that Rust alone could not read: a method has a `with`
    /// or a contract, or its body a `using`.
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
        let mut header: Vec<String> = attrs.into_iter().map(|attr| attr.text).collect();
        header.push(self.consume_impl_header());
        let header = header.join("\n");
        if self.bump() != Some('{') {
            bail!("line {}: expected `{{` in impl block", self.line);
        }

        let mut inner_docs = Vec::new();
        let mut methods = Vec::new();
        let mut raw_items = Vec::new();
        // Whether a member stands there that no inner doc comment may follow; an inner attribute
        // is none.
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
                    MisplacedKind::BehindMember
                } else if !member_docs.is_empty() {
                    MisplacedKind::BehindOuterDoc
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
                    made_by: None,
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

    /// `impl .. for ..`, up to its `{`, without the comments in it: of one, the ends of its lines
    /// stay, so that what is behind it is on the line it was on.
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

    /// Consume a comment or a literal, whose brackets and quotes mean nothing outside it.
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
        let mut attrs = self.consume_item_attrs(&mut docs)?;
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
        self.skip_ws_and_comments();

        let mut return_line = head_line;
        let mut return_type = if self.rest().starts_with("->") {
            self.bump();
            self.bump();
            self.skip_ws_and_comments();
            return_line = self.line;
            Some(self.consume_until_header_clause(true)?)
        } else {
            None
        };

        let mut effects = EffectSet::empty();
        let mut declares = false;
        let mut effect_aliases = Vec::new();
        let mut contracts = Vec::new();
        let mut where_line = None;

        loop {
            self.skip_ws_and_comments();
            if self.consume_with(&mut effects, &mut effect_aliases)? {
                declares = true;
            } else if self.starts_with_keyword("where") {
                // It is kept behind the type that is returned, also where none is written.
                where_line.get_or_insert(self.line);
                let bounds = self.consume_until_header_clause(true)?;
                let returns = return_type.as_deref().unwrap_or("()");
                return_type = Some(format!("{returns} {bounds}"));
            } else if let Some(kind) = ContractKind::ALL
                .into_iter()
                .find(|kind| self.consume_keyword(kind.word()))
            {
                contracts.extend(self.consume_contracts(kind)?);
            } else {
                break;
            }
        }

        self.skip_ws_and_comments();
        let body_start_line = self.line;
        let mut body = self.consume_balanced('{', '}')?;
        let (inner_docs, inner_attrs) = take_inner(&mut body, body_start_line);
        attrs.extend(inner_attrs);
        parse_body(&body, body_start_line)?;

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
            params_span: Span::new(params_line),
            return_span: Span::new(return_line),
            where_span: where_line.map(Span::new),
            body_span: Span::new(body_start_line),
            head_span: Span::new(head_line),
            span: Span::new(start_line),
        })
    }

    /// What stands behind the word of a contract: one expression, or some with commas between.
    fn consume_contracts(&mut self, kind: ContractKind) -> Result<Vec<Contract>> {
        self.skip_ws_and_comments();
        let line = self.line;
        let text = self.consume_until_header_clause(false)?;
        if text.ends_with(';') {
            bail!(
                "line {line}: a contract ends without `;`: the body or the next clause follows it"
            );
        }
        type Listed = syn::punctuated::Punctuated<syn::Expr, syn::Token![,]>;
        let one = |expr: &str, line: usize| Contract {
            kind,
            expr: expr.to_string(),
            span: Span::new(line),
            olds: Olds::default(),
        };
        // One that cannot be read is said by who reads it as code.
        let listed = Listed::parse_terminated
            .parse_str(&text)
            .unwrap_or_default();
        if listed.len() < 2 && !listed.trailing_punct() {
            return Ok(vec![one(&text, line)]);
        }
        let of = |expr: &syn::Expr| {
            let span = expr.span();
            one(&text[span.byte_range()], line + span.start().line - 1)
        };
        Ok(listed.iter().map(of).collect())
    }

    /// `with { .. }` or `with Alias`, if one stands here.
    fn consume_with(&mut self, effects: &mut EffectSet, aliases: &mut Vec<String>) -> Result<bool> {
        if !self.consume_keyword("with") {
            return Ok(false);
        }
        self.skip_ws_and_comments();
        if self.peek_char() == Some('{') {
            let raw_effects = self.consume_balanced('{', '}')?;
            let inner = &raw_effects[1..raw_effects.len() - 1];
            effects.extend_from(&parse_effect_set_inner(inner, self.line)?);
        } else {
            aliases.push(self.parse_path()?);
        }
        Ok(true)
    }

    /// A name, with the `::` segments in front of its last one.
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

    /// The type a method of a trait returns (and its `where` clause): up to its `with`, its `;`
    /// or its body.
    fn consume_type_in_trait(&mut self) -> Result<String> {
        self.skip_ws_and_comments();
        let start = self.pos;
        let mut depth = 0usize;
        while let Some(ch) = self.peek_char() {
            if depth == 0
                && (matches!(ch, ';' | '{')
                    || (self.is_at_word_start() && self.starts_with_keyword("with")))
            {
                break;
            }
            if self.consume_opaque()? {
                continue;
            }
            match self.bump() {
                Some('(' | '[') => depth += 1,
                Some(')' | ']') => depth = depth.saturating_sub(1),
                _ => {}
            }
        }
        Ok(self.src[start..self.pos].trim().to_string())
    }

    /// Whether a clause of a head starts here, with `before` in front of it: a type where
    /// `in_type`, and else the expressions of a contract. The other words are kept for clauses;
    /// `covers` may be a name of the program, and is one where what is before it does not end yet
    /// (`x == covers`), or where it ends an expression or one goes on behind it
    /// ([`Parser::is_name_before`]).
    fn starts_clause(&self, before: &str, in_type: bool) -> bool {
        let is_clause = |kind: ContractKind| {
            self.starts_with_keyword(kind.word())
                && match kind {
                    ContractKind::Requires | ContractKind::Ensures => true,
                    ContractKind::Covers => {
                        !self.is_name_before(kind.word().len(), in_type)
                            && is_whole(before, in_type)
                    }
                }
        };
        self.is_at_word_start()
            && (self.starts_with_keyword("with") || ContractKind::ALL.into_iter().any(is_clause))
    }

    /// Whether a word of this length that stands here is a name, by what is behind it: the head
    /// ends there or has its next clause, or an expression goes on ([`goes_on`]). No type goes on
    /// with a `(` behind such a name.
    fn is_name_before(&self, len: usize, in_type: bool) -> bool {
        let mut ahead = self.lookahead();
        ahead.bump_bytes(len);
        let behind = ahead.rest();
        if in_type && behind.starts_with('(') {
            return false;
        }
        ahead.skip_ws_and_comments();
        let ends = ahead.peek_char() == Some('{')
            || ["requires", "ensures", "with", "where"]
                .iter()
                .any(|word| ahead.starts_with_keyword(word));
        ends || goes_on(behind, ahead.rest())
    }

    fn consume_until_header_clause(&mut self, track_angles: bool) -> Result<String> {
        self.skip_ws_and_comments();
        let start = self.pos;
        // Up to here without a comment at the end, which would hide what is written behind it.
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
        let text = self.src[start..end].trim().to_string();
        if text.is_empty() {
            bail!("line {}: expected expression or type", self.line);
        }
        Ok(text)
    }

    /// Consume an item that rsfx passes on: up to its `;`, or to the `}` of its block. Only a
    /// `;` ends what may have braces before it (`use a::{b, c};`, `const A: T = T { .. };`).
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

/// Whether a text of a head can be read as it stands: a type with its `where`, or a `where` alone,
/// and else the expressions of a contract.
fn is_whole(text: &str, in_type: bool) -> bool {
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

/// Whether an expression that starts with a name goes on with the text behind the name: `next` is
/// that text from its first token on.
fn goes_on(behind: &str, next: &str) -> bool {
    if behind.starts_with(['(', '[', '.', ',']) || behind.starts_with("::") {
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
    // One may start with these (`covers *n > 0`): between two values they stand right behind the
    // name, or have a blank behind them.
    let after = next.trim_start_matches(['-', '*', '&', '|', '<']);
    after.len() < next.len()
        && (next.len() == behind.len() || after.starts_with(char::is_whitespace))
}

fn extract_module_contract(attrs: &[Attr], line: usize) -> Result<(String, ModuleContract)> {
    let mut pass_through = Vec::new();
    let mut contract = ModuleContract::default();

    for attr in attrs {
        let trimmed = attr.text.trim();
        if let Some(inner) = trimmed
            .strip_prefix("#[allow_effects(")
            .and_then(|s| s.strip_suffix(")]"))
        {
            let parsed = parse_effect_set_inner(inner, line)?;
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
            contract.seal_fields.push(sealed);
        } else {
            pass_through.push(attr.text.clone());
        }
    }

    Ok((pass_through.join("\n"), contract))
}

/// What a `#[seal_fields(Type::field, ..)]` names, or what is wrong with it (`None`: it is another
/// attribute).
pub fn seal_fields(attr: &str) -> Option<Result<Vec<SealedField>, String>> {
    if !attr.contains(SEAL_FIELDS) {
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

const SEAL_FIELDS: &str = "seal_fields";

pub fn is_seal_fields(attr: &syn::Attribute) -> bool {
    attr.path().is_ident(SEAL_FIELDS)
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

/// An item that rsfx passes on as it is.
fn raw_item(docs: Vec<DocComment>, text: String, line: usize) -> Item {
    Item::RawRust {
        docs,
        text,
        blanked: BTreeSet::new(),
        made_by: None,
        span: Span::new(line),
    }
}

/// Put the doc comments that stand before an item in front of those found inside its head.
fn prepend_docs(item: &mut Item, mut docs: Vec<DocComment>) {
    let own = match item {
        Item::ModDecl { docs, .. } | Item::ModInline { docs, .. } | Item::RawRust { docs, .. } => {
            docs
        }
        Item::EffectTrait(decl) => &mut decl.docs,
        Item::LinearStruct(decl, _) | Item::EffectStruct(decl) => &mut decl.docs,
        Item::ImplBlock(block) => &mut block.docs,
        Item::Function(func) => &mut func.docs,
        // An alias is not in the Rust.
        Item::EffectAlias(_) => return,
    };
    docs.append(own);
    *own = docs;
}

/// Take the inner doc comments and the inner attributes at the start of a body out of it: they
/// belong to the function, and rsfx writes code of its own before the body. An attribute is given
/// back as the outer one that says the same (`#![allow(..)]` as `#[allow(..)]`). Blanks stay in
/// their place, so that what follows keeps its place.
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

fn parse_effect_set_inner(inner: &str, line: usize) -> Result<EffectSet> {
    let mut effects = EffectSet::empty();
    for part in split_top_level_commas(inner) {
        let trimmed = part.trim();
        if !trimmed.is_empty() {
            effects.insert_spec(parse_effect_spec(trimmed, line)?);
        }
    }
    Ok(effects)
}

fn parse_effect_spec(raw: &str, line: usize) -> Result<EffectSpec> {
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
            rest = tail.trim();
        } else if let Some(after) = rest.strip_prefix('(') {
            let Some((inner, tail)) = after.split_once(')') else {
                bail!("line {line}: unclosed `(` in effect spec `{raw}`");
            };
            transition = Some(parse_transition(inner, line)?);
            rest = tail.trim();
        } else {
            bail!("line {line}: unexpected trailing tokens `{rest}` in effect spec `{raw}`");
        }
    }

    let segments: Vec<&str> = name.split("::").map(str::trim).collect();
    Ok(EffectSpec {
        effect: Effect::parse(&segments.join("::")),
        is_mut,
        grade,
        transition,
    })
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

/// Take a mark of rsfx out of a text that goes to Rust. The text keeps its length and its
/// lines. Noted in `blanked`, so that the blanks are not written: the lines that start with what
/// the mark leaves, and, where it leaves its last line empty, the empty lines that follow, which
/// would stand between a doc comment and what it documents.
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

/// Blanks in place of a piece of a text.
fn blank_out(text: &mut String, piece: Range<usize>) {
    let blanks = blank(&text[piece.clone()]);
    text.replace_range(piece, &blanks);
}

/// Blanks for a piece of text; the lines stay as they are.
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

/// The trait as Rust, the lines of it that [`blank_mark`] notes, and its methods, however they
/// are laid out over lines. `body` is where the text inside the trait's braces is.
fn read_effect_trait(
    text: &str,
    body: Range<usize>,
    first_line: usize,
) -> Result<(String, BTreeSet<usize>, Vec<EffectMethod>)> {
    let line_at = |at: usize| first_line + text[..at].matches('\n').count();
    let mut parser = Parser::new(&text[..body.end]);
    parser.bump_bytes(body.start);
    // What only rsfx reads: its marks, and its `with` clauses.
    let mut marks = Vec::new();
    let mut clauses = Vec::new();
    let mut methods = Vec::new();

    loop {
        parser.skip_ws_and_comments();
        if parser.is_eof() {
            break;
        }
        let mut transition = None;
        loop {
            parser.skip_ws_and_comments();
            let start = parser.pos;
            if !parser.rest().starts_with("#[") {
                break;
            }
            parser.bump();
            let attr = parser.consume_balanced('[', ']')?;
            if let Some(states) = attr
                .strip_prefix("[transition(")
                .and_then(|s| s.strip_suffix(")]"))
            {
                transition = Some(parse_transition(states, line_at(start))?);
                marks.push(start..parser.pos);
            }
        }
        let start = parser.pos;
        let _ = parser.consume_visibility()?;
        let _ = parser.consume_qualifiers();
        if !parser.consume_keyword("fn") {
            // An associated type or const.
            let _ = parser.consume_raw_item();
            continue;
        }
        let name = parser.parse_ident()?;
        parser.skip_ws_and_comments();
        let generics = if parser.peek_char() == Some('<') {
            parser.consume_balanced('<', '>')?
        } else {
            String::new()
        };
        let params = parser.consume_balanced('(', ')')?;
        let params_end = parser.pos - 1;
        parser.skip_ws_and_comments();
        let mut return_type = None;
        if parser.rest().starts_with("->") {
            parser.bump_bytes(2);
            return_type = Some(parser.consume_type_in_trait()?);
        } else if parser.starts_with_keyword("where") {
            parser.consume_type_in_trait()?;
        }
        let mut effects = EffectSet::empty();
        let mut effect_aliases = Vec::new();
        parser.skip_ws_and_comments();
        let mut declares = false;
        loop {
            let clause = parser.pos;
            if !parser.consume_with(&mut effects, &mut effect_aliases)? {
                break;
            }
            declares = true;
            clauses.push(clause..parser.pos);
            parser.skip_ws_and_comments();
        }
        let body_range = if parser.peek_char() == Some('{') {
            let body_start = parser.pos;
            let body_line = line_at(body_start);
            let body = parser.consume_balanced('{', '}')?;
            parse_body(&body, body_line)?;
            Some(body_start..parser.pos)
        } else {
            let _ = parser.consume_raw_item();
            None
        };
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
    Ok((raw, blanked, methods))
}

/// `#[linear]`, with an argument or without.
fn is_linear_mark(attr: &str) -> bool {
    attr.strip_prefix("#[linear")
        .is_some_and(|rest| rest.starts_with([']', '(', ' ']))
}

/// What a mark that [`is_linear_mark`] says; `None`: a word there is not known, or stands twice.
fn linear_mark(attr: &str) -> Option<LinearMark> {
    let text: String = attr.split_whitespace().collect();
    let mut mark = LinearMark::default();
    if text == "#[linear]" {
        return Some(mark);
    }
    let words = text.strip_prefix("#[linear(")?.strip_suffix(")]")?;
    for word in words.strip_suffix(',').unwrap_or(words).split(',') {
        let said = match word {
            "or_error" => &mut mark.or_error,
            "ghost" => &mut mark.ghost,
            _ => return None,
        };
        if std::mem::replace(said, true) {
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_head_of_a_function_is_read_as_values_that_write_it_back() {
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
        let limited = |limit: &str| Visibility::Limited(limit.to_string());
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
    fn a_linear_mark_says_what_its_struct_is() {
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
