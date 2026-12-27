use std::collections::{BTreeSet, HashMap};

use anyhow::{Result, bail};
use syn::parse::Parser as _;
use syn::spanned::Spanned;

use crate::domain::ast::{
    Contract, ContractKind, Effect, EffectAliasDecl, EffectGrade, EffectMethod, EffectSet,
    EffectSpec, EffectTraitDecl, FnDecl, ImplBlock, Item, MockDecl, ModuleContract, Program, Span,
    StateTransition, StructDecl,
};
use crate::domain::body::parse_body;

/// Parse an `.rsfx` source file into effect aliases, effect traits, linear structs,
/// top-level functions, and pass-through Rust items.
pub fn parse_program(source: &str) -> Result<Program> {
    let items = Parser::new(source).parse_items(false)?;

    // Second pass: expand effect aliases.
    let mut program = Program {
        file: None,
        items,
        mocks: Vec::new(),
    };
    resolve_program_symbols(&mut program);
    Ok(program)
}

/// Take the `#[mock(..)]` of every type out of its text, which is Rust's, and keep it beside.
fn note_mocks(program: &mut Program) {
    let mut mocks = Vec::new();
    for item in &mut program.items {
        match item {
            Item::ModInline { program, .. } => note_mocks(program),
            Item::RawRust { text, span } if text.contains("#[mock") => {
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
                        type Names = syn::punctuated::Punctuated<syn::Path, syn::Token![,]>;
                        let names = mark
                            .parse_args_with(Names::parse_terminated)
                            .unwrap_or_default();
                        let last = |path: &syn::Path| {
                            path.segments.last().map(|last| last.ident.to_string())
                        };
                        mocks.push(MockDecl {
                            ty: name.to_string(),
                            effects: names.iter().filter_map(last).collect(),
                            cfg: crate::domain::own_types::cfgs(attrs),
                            span: Span::new(span.line + mark.span().start().line - 1),
                        });
                        let marked = mark.span().byte_range();
                        // What stands behind it stays where it is.
                        let blank = text[marked.clone()]
                            .bytes()
                            .map(|byte| if byte == b'\n' { '\n' } else { ' ' });
                        let blank: String = blank.collect();
                        text.replace_range(marked, &blank);
                    }
                }
            }
            _ => {}
        }
    }
    program.mocks.extend(mocks);
}

/// Expand effect aliases across a single or multi-module program,
/// scoping each alias to the module that declares it.
pub fn resolve_program_symbols(program: &mut Program) {
    note_mocks(program);
    let mut alias_map: HashMap<(String, String), EffectSet> = HashMap::new();
    collect_aliases(program, "", &mut alias_map);
    apply_aliases(program, "", &alias_map);
}

fn collect_aliases(
    program: &Program,
    module: &str,
    alias_map: &mut HashMap<(String, String), EffectSet>,
) {
    for item in &program.items {
        match item {
            Item::EffectAlias(decl) => {
                alias_map.insert(
                    (module.to_string(), decl.name.clone()),
                    decl.effects.clone(),
                );
            }
            Item::ModInline { name, program, .. } => {
                let child = join_mod_path(module, name);
                collect_aliases(program, &child, alias_map);
            }
            _ => {}
        }
    }
}

fn apply_aliases(
    program: &mut Program,
    module: &str,
    alias_map: &HashMap<(String, String), EffectSet>,
) {
    for item in &mut program.items {
        match item {
            Item::Function(func) => resolve_fn_aliases(func, module, alias_map),
            Item::ImplBlock(block) => {
                for method in &mut block.methods {
                    resolve_fn_aliases(method, module, alias_map);
                }
            }
            Item::EffectTrait(decl) => {
                for method in &mut decl.methods {
                    resolve_effects(
                        &mut method.effects,
                        &mut method.effect_aliases,
                        module,
                        alias_map,
                    );
                }
            }
            Item::ModInline {
                name,
                contract,
                program,
                ..
            } => {
                let child = join_mod_path(module, name);
                resolve_module_contract_aliases(contract, &child, alias_map);
                apply_aliases(program, &child, alias_map);
            }
            _ => {}
        }
    }
}

fn join_mod_path(parent: &str, child: &str) -> String {
    if parent.is_empty() {
        child.to_string()
    } else {
        format!("{parent}::{child}")
    }
}

/// Resolve an effect alias name in `current_mod`:
/// 1. Qualified name (`mod::Alias` or `crate::mod::Alias`)
/// 2. Current module, walking up to ancestor modules and root (`""`)
/// 3. Unique match across sibling modules (for `ports.rsfx` style shared aliases)
fn lookup_alias<'a>(
    alias_map: &'a HashMap<(String, String), EffectSet>,
    current_mod: &str,
    name: &str,
) -> Option<&'a EffectSet> {
    if let Some((prefix, short)) = name.rsplit_once("::") {
        let mod_path = prefix.strip_prefix("crate::").unwrap_or(prefix);
        return alias_map.get(&(mod_path.to_string(), short.to_string()));
    }

    let mut scope = current_mod;
    loop {
        if let Some(found) = alias_map.get(&(scope.to_string(), name.to_string())) {
            return Some(found);
        }
        if scope.is_empty() {
            break;
        }
        scope = scope.rsplit_once("::").map_or("", |(parent, _)| parent);
    }

    let mut matches = alias_map
        .iter()
        .filter(|((_, alias), _)| alias == name)
        .map(|(_, set)| set);
    let first = matches.next()?;
    if matches.next().is_none() {
        Some(first)
    } else {
        None
    }
}

fn resolve_module_contract_aliases(
    contract: &mut ModuleContract,
    module: &str,
    alias_map: &HashMap<(String, String), EffectSet>,
) {
    let Some(allow) = &mut contract.allow_effects else {
        return;
    };
    let mut rebuilt = EffectSet::empty();
    for spec in allow.specs() {
        if let Effect::Custom(name) = &spec.effect
            && let Some(aliased) = lookup_alias(alias_map, module, name)
        {
            rebuilt.extend_from(aliased);
            continue;
        }
        rebuilt.insert_spec(spec.clone());
    }
    *allow = rebuilt;
}

fn resolve_fn_aliases(
    func: &mut FnDecl,
    module: &str,
    alias_map: &HashMap<(String, String), EffectSet>,
) {
    resolve_effects(
        &mut func.effects,
        &mut func.effect_aliases,
        module,
        alias_map,
    );
}

fn resolve_effects(
    effects: &mut EffectSet,
    aliases: &mut Vec<String>,
    module: &str,
    alias_map: &HashMap<(String, String), EffectSet>,
) {
    aliases.retain(|name| match lookup_alias(alias_map, module, name) {
        Some(aliased) => {
            effects.extend_from(aliased);
            false
        }
        None => true,
    });
    let is_alias = |effect: &Effect| matches!(effect, Effect::Custom(name) if lookup_alias(alias_map, module, name).is_some());
    if effects.iter().any(is_alias) {
        let mut rebuilt = EffectSet::empty();
        for spec in effects.specs() {
            match &spec.effect {
                Effect::Custom(name) => {
                    if let Some(aliased) = lookup_alias(alias_map, module, name) {
                        rebuilt.extend_from(aliased);
                    } else {
                        rebuilt.insert_spec(spec.clone());
                    }
                }
                _ => rebuilt.insert_spec(spec.clone()),
            }
        }
        *effects = rebuilt;
    }
}

struct Parser<'a> {
    src: &'a str,
    pos: usize,
    line: usize,
}

impl<'a> Parser<'a> {
    fn new(src: &'a str) -> Self {
        Self {
            src,
            pos: 0,
            line: 1,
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
            // Inner doc comments (`//! ...`) belong to the enclosing module/crate.
            if self.looks_like_inner_doc_comment() {
                let doc_line = self.current_line();
                let doc = self.consume_doc_comment_lines("//!");
                items.push(Item::RawRust {
                    text: doc,
                    span: Span::new(doc_line),
                });
                continue;
            }
            // Outer doc comments (`/// ...`, not `////`) attach to the immediately following item.
            let doc_line = self.current_line();
            let doc_prefix = if self.looks_like_outer_doc_comment() {
                let docs = self.consume_doc_comment_lines("///");
                self.skip_ws_and_non_doc_comments();
                Some(docs)
            } else {
                None
            };
            if self.is_eof() || (in_module && self.peek_char() == Some('}')) {
                if let Some(docs) = doc_prefix {
                    items.push(Item::RawRust {
                        text: docs,
                        span: Span::new(doc_line),
                    });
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
                Item::EffectStruct(self.parse_marked_struct(start_line, "#[effect]")?)
            } else if self.looks_like_effect_trait() {
                Item::EffectTrait(self.parse_effect_trait()?)
            } else if self.looks_like_linear_struct() {
                Item::LinearStruct(self.parse_marked_struct(start_line, "#[linear")?)
            } else if self.looks_like_inherent_impl() || self.looks_like_rsfx_trait_impl() {
                Item::ImplBlock(self.parse_impl(start_line)?)
            } else if self.looks_like_fn_decl() {
                Item::Function(self.parse_fn_decl(start_line)?)
            } else {
                Item::RawRust {
                    text: self.consume_raw_item(),
                    span: Span::new(start_line),
                }
            };
            if let Some(docs) = doc_prefix {
                attach_outer_doc(&mut item, &docs, doc_line);
            }
            items.push(item);
        }
    }

    fn looks_like_inner_doc_comment(&self) -> bool {
        self.rest().starts_with("//!")
    }

    fn looks_like_outer_doc_comment(&self) -> bool {
        let rest = self.rest();
        rest.starts_with("///") && !rest.starts_with("////")
    }

    fn consume_doc_comment_lines(&mut self, prefix: &str) -> String {
        let mut lines = Vec::new();
        loop {
            let matches = if prefix == "///" {
                self.looks_like_outer_doc_comment()
            } else {
                self.rest().starts_with(prefix)
            };
            if !matches {
                break;
            }
            let line_start = self.pos;
            while let Some(ch) = self.bump() {
                if ch == '\n' {
                    break;
                }
            }
            let raw = self.src[line_start..self.pos].trim_end_matches(['\r', '\n']);
            lines.push(raw.to_string());
            // Skip indentation before checking whether the next line continues the doc block.
            let saved_pos = self.pos;
            let saved_line = self.line;
            while let Some(ch) = self.peek_char() {
                if ch == ' ' || ch == '\t' {
                    self.bump();
                } else {
                    break;
                }
            }
            let next_matches = if prefix == "///" {
                self.looks_like_outer_doc_comment()
            } else {
                self.rest().starts_with(prefix)
            };
            if !next_matches {
                self.pos = saved_pos;
                self.line = saved_line;
                break;
            }
        }
        lines.join("\n")
    }

    /// Skip whitespace and non-doc comments (`//`, `////`, `/* ... */`), leaving `///` and `//!`.
    fn skip_ws_and_non_doc_comments(&mut self) {
        loop {
            let before = self.pos;
            while let Some(ch) = self.peek_char() {
                if ch.is_whitespace() {
                    self.bump();
                } else {
                    break;
                }
            }
            if self.rest().starts_with("//")
                && !self.looks_like_outer_doc_comment()
                && !self.looks_like_inner_doc_comment()
            {
                while let Some(ch) = self.bump() {
                    if ch == '\n' {
                        break;
                    }
                }
            } else if self.rest().starts_with("/*") {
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
            if self.pos == before {
                break;
            }
        }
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
        let raw_attrs = self.consume_attrs()?;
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
            attrs,
            visibility,
            name,
            contract,
            program: Program {
                file: None,
                items,
                mocks: Vec::new(),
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

    fn skip_ws_and_comments(&mut self) {
        loop {
            let before = self.pos;
            while let Some(ch) = self.peek_char() {
                if ch.is_whitespace() {
                    self.bump();
                } else {
                    break;
                }
            }
            if self.rest().starts_with("//") {
                while let Some(ch) = self.bump() {
                    if ch == '\n' {
                        break;
                    }
                }
            } else if self.rest().starts_with("/*") {
                // A comment may be inside a comment.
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
            if self.pos == before {
                break;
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
        let raw_attrs = self.consume_attrs()?;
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
            span: Span::new(start_line),
        })
    }

    /// `#[effect]` may stand before or after other attributes, too.
    fn looks_like_effect_struct(&self) -> bool {
        let mut ahead = self.lookahead();
        ahead
            .consume_attrs()
            .is_ok_and(|attrs| attrs.iter().any(|attr| attr == "#[effect]"))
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
            .is_ok_and(|attrs| attrs.iter().any(|attr| is_linear_mark(attr)))
    }

    fn lookahead(&self) -> Parser<'a> {
        Parser {
            src: self.src,
            pos: self.pos,
            line: self.line,
        }
    }

    /// Consume the outer attributes the parser is at (`#[...]`), without what follows them.
    fn consume_attrs(&mut self) -> Result<Vec<String>> {
        let mut attrs = Vec::new();
        while self.rest().starts_with("#[") {
            self.bump();
            attrs.push(format!("#{}", self.consume_balanced('[', ']')?));
            self.skip_ws_and_comments();
        }
        Ok(attrs)
    }

    /// Consume `pub` or `pub(...)`; the text comes with a trailing space, or is empty.
    fn consume_visibility(&mut self) -> Result<String> {
        if !self.consume_keyword("pub") {
            return Ok(String::new());
        }
        self.skip_ws_and_comments();
        let mut visibility = "pub".to_string();
        if self.peek_char() == Some('(') {
            visibility.push_str(&self.consume_balanced('(', ')')?);
            self.skip_ws_and_comments();
        }
        visibility.push(' ');
        Ok(visibility)
    }

    /// Consume everything before `fn`: visibility and qualifiers.
    fn consume_fn_qualifiers(&mut self) -> Result<String> {
        let mut text = self.consume_visibility()?;
        for qualifier in ["const", "async", "unsafe"] {
            if self.consume_keyword(qualifier) {
                text.push_str(qualifier);
                text.push(' ');
                self.skip_ws_and_comments();
            }
        }
        Ok(text)
    }

    fn parse_effect_trait(&mut self) -> Result<EffectTraitDecl> {
        for _ in "#[effect]".chars() {
            self.bump();
        }
        self.skip_ws_and_comments();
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
        let (raw_trait, methods) = read_effect_trait(text, inside, trait_line)?;

        Ok(EffectTraitDecl {
            effect: Effect::parse(&name),
            name,
            raw_trait,
            methods,
            doc_lines: 0,
            doc_gap: 0,
            span: Span::new(trait_line),
        })
    }

    fn parse_marked_struct(&mut self, start_line: usize, mark: &str) -> Result<StructDecl> {
        let start = self.pos;
        let mut attrs = self.consume_attrs()?;
        let is_mark = |attr: &str| {
            if mark == "#[linear" {
                is_linear_mark(attr)
            } else {
                attr == mark
            }
        };
        let mut or_error = false;
        for attr in attrs
            .iter()
            .filter(|attr| is_mark(attr) && mark == "#[linear")
        {
            match attr.split_whitespace().collect::<String>().as_str() {
                "#[linear]" => {}
                "#[linear(or_error)]" => or_error = true,
                _ => bail!(
                    "line {start_line}: `{attr}` is neither `#[linear]` nor `#[linear(or_error)]`"
                ),
            }
        }
        // Rust has no such mark; its line stays, so that those behind it are where they were.
        let mut raw_struct = self.src[start..self.pos].to_string();
        for mark in attrs.iter().filter(|attr| is_mark(attr)) {
            raw_struct = raw_struct.replacen(mark.as_str(), &blank(mark), 1);
        }
        attrs.retain(|attr| !is_mark(attr));
        if attrs.iter().any(|attr| is_linear_mark(attr)) {
            bail!("line {start_line}: a struct cannot be both `#[linear]` and `#[effect]`");
        }
        let struct_start = self.pos;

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

        raw_struct.push_str(&self.src[struct_start..self.pos]);
        Ok(StructDecl {
            name,
            raw_struct,
            or_error,
            doc_lines: 0,
            doc_gap: 0,
            span: Span::new(start_line),
        })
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
        let attrs = self.consume_attrs()?;
        let mut header = attrs;
        header.push(self.consume_impl_header());
        let header = header.join("\n");
        if self.bump() != Some('{') {
            bail!("line {}: expected `{{` in impl block", self.line);
        }

        let mut methods = Vec::new();
        let mut raw_items = Vec::new();
        loop {
            self.skip_ws_and_comments();
            if self.is_eof() {
                bail!("line {}: unclosed impl block", start_line);
            }
            if self.peek_char() == Some('}') {
                self.bump();
                break;
            }
            let m_line = self.current_line();
            if self.looks_like_fn_decl() {
                methods.push(self.parse_fn_decl(m_line)?);
            } else {
                raw_items.push((self.consume_raw_item(), Span::new(m_line)));
            }
        }

        Ok(ImplBlock {
            header,
            methods,
            raw_items,
            span: Span::new(start_line),
        })
    }

    /// `impl .. for ..`, up to its `{`, without the comments in it.
    fn consume_impl_header(&mut self) -> String {
        let mut header = String::new();
        while let Some(ch) = self.peek_char().filter(|ch| *ch != '{') {
            let start = self.pos;
            if self.consume_opaque().unwrap_or(false) {
                let text = &self.src[start..self.pos];
                header.push_str(if text.starts_with('/') { " " } else { text });
                continue;
            }
            self.bump();
            header.push(ch);
        }
        header.trim().to_string()
    }

    fn looks_like_fn_decl(&self) -> bool {
        let mut ahead = self.lookahead();
        ahead.consume_attrs().is_ok()
            && ahead.consume_fn_qualifiers().is_ok()
            && ahead.starts_with_keyword("fn")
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
        let attrs = self.consume_attrs()?.join("\n");
        let visibility = self.consume_fn_qualifiers()?;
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
        let params = self.consume_balanced('(', ')')?;
        self.skip_ws_and_comments();

        let mut return_type = if self.rest().starts_with("->") {
            self.bump();
            self.bump();
            Some(self.consume_until_header_clause(true)?)
        } else {
            None
        };

        let mut effects = EffectSet::empty();
        let mut declares = false;
        let mut effect_aliases = Vec::new();
        let mut contracts = Vec::new();

        loop {
            self.skip_ws_and_comments();
            if self.consume_with(&mut effects, &mut effect_aliases)? {
                declares = true;
            } else if self.starts_with_keyword("where") {
                // It is kept behind the type that is returned, also where none is written.
                let bounds = self.consume_until_header_clause(true)?;
                let returns = return_type.as_deref().unwrap_or("()");
                return_type = Some(format!("{returns} {bounds}"));
            } else if self.consume_keyword("requires") {
                contracts.extend(self.consume_contracts(ContractKind::Requires)?);
            } else if self.consume_keyword("ensures") {
                contracts.extend(self.consume_contracts(ContractKind::Ensures)?);
            } else {
                break;
            }
        }

        self.skip_ws_and_comments();
        let body_start_line = self.line;
        let body = self.consume_balanced('{', '}')?;
        parse_body(&body, body_start_line)?;

        Ok(FnDecl {
            attrs,
            visibility,
            name,
            generics,
            params,
            return_type,
            effects,
            declares,
            effect_aliases,
            contracts,
            body,
            body_span: Span::new(body_start_line),
            span: Span::new(start_line),
        })
    }

    /// What stands behind `requires` or `ensures`: one expression, or some with commas between.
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
            aliases.push(self.parse_ident()?);
        }
        Ok(true)
    }

    /// The type a method of a trait returns (and its `where` clause): up to its `with`, its `;`
    /// or its body.
    fn consume_type_in_trait(&mut self) -> Result<String> {
        self.skip_ws_and_comments();
        let start = self.pos;
        let mut depth = 0usize;
        while let Some(ch) = self.peek_char() {
            if depth == 0 && (matches!(ch, ';' | '{') || self.starts_with_keyword("with")) {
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
                    || self.starts_with_keyword("with")
                    || self.starts_with_keyword("requires")
                    || self.starts_with_keyword("ensures"))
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

fn extract_module_contract(attrs: &[String], line: usize) -> Result<(String, ModuleContract)> {
    let mut pass_through = Vec::new();
    let mut contract = ModuleContract::default();

    for attr in attrs {
        let trimmed = attr.trim();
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
        } else if trimmed == "#[no_alloc]" {
            contract.no_alloc = true;
        } else {
            pass_through.push(attr.clone());
        }
    }

    Ok((pass_through.join("\n"), contract))
}

/// Put the doc comment an item has before its text. What is read or said line by line counts from
/// the comment then, with the lines between the two.
fn attach_outer_doc(item: &mut Item, docs: &str, doc_line: usize) {
    let whole = |target: &mut String, span: &mut Span| {
        let between = (span.line - doc_line).saturating_sub(docs.lines().count());
        let before = format!("{docs}\n{}", "\n".repeat(between));
        target.insert_str(0, &before);
        span.line = doc_line;
        before.len()
    };
    let tight =
        |target: &mut String, span: &mut Span, doc_lines: &mut usize, doc_gap: &mut usize| {
            let trimmed_leading = target.trim_start_matches([' ', '\t', '\r', '\n']);
            let removed = target.len() - trimmed_leading.len();
            let removed_newlines = target[..removed].matches('\n').count();
            if removed > 0 {
                target.drain(..removed);
            }
            let dlines = docs.lines().count();
            let between = (span.line - doc_line).saturating_sub(dlines);
            *doc_lines = dlines;
            *doc_gap = between + removed_newlines;
            let before = format!("{docs}\n");
            target.insert_str(0, &before);
            span.line = doc_line;
            (before.len(), removed)
        };
    let prepend = |target: &mut String| {
        if target.is_empty() {
            *target = docs.to_string();
        } else {
            *target = format!("{docs}\n{target}");
        }
    };
    match item {
        Item::Function(func) => prepend(&mut func.attrs),
        Item::ModDecl { attrs, .. } | Item::ModInline { attrs, .. } => prepend(attrs),
        Item::EffectTrait(decl) => {
            let (added, removed) = tight(
                &mut decl.raw_trait,
                &mut decl.span,
                &mut decl.doc_lines,
                &mut decl.doc_gap,
            );
            decl.methods.iter_mut().for_each(|method| {
                method.params_end = method.params_end + added - removed;
                if let Some(range) = &mut method.body_range {
                    range.start = range.start + added - removed;
                    range.end = range.end + added - removed;
                }
            });
        }
        Item::LinearStruct(decl) | Item::EffectStruct(decl) => {
            tight(
                &mut decl.raw_struct,
                &mut decl.span,
                &mut decl.doc_lines,
                &mut decl.doc_gap,
            );
        }
        Item::ImplBlock(block) => prepend(&mut block.header),
        Item::RawRust { text, span } => {
            whole(text, span);
        }
        Item::EffectAlias(_) => {}
    }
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

    Ok(EffectSpec {
        effect: Effect::parse(name),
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

/// Blanks in place of a piece of text; the lines stay as they are.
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

/// The trait as Rust, and its methods, however they are laid out over lines. `body` is where
/// the text inside the trait's braces is.
fn read_effect_trait(
    text: &str,
    body: std::ops::Range<usize>,
    first_line: usize,
) -> Result<(String, Vec<EffectMethod>)> {
    let line_at = |at: usize| first_line + text[..at].matches('\n').count();
    let mut parser = Parser::new(&text[..body.end]);
    parser.bump_bytes(body.start);
    let mut hidden = Vec::new();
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
                hidden.push(start..parser.pos);
            }
        }
        let start = parser.pos;
        let _ = parser.consume_fn_qualifiers()?;
        if !parser.consume_keyword("fn") {
            // An associated type or const.
            let _ = parser.consume_raw_item();
            continue;
        }
        let name = parser.parse_ident()?;
        parser.skip_ws_and_comments();
        if parser.peek_char() == Some('<') {
            parser.consume_balanced('<', '>')?;
        }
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
            hidden.push(clause..parser.pos);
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
            takes_mut: params.contains("&mut self"),
            return_type,
            transition,
            effects,
            effect_aliases,
            params_end,
            declares,
            body_range,
            span: Span::new(line_at(start)),
        });
    }
    let mut raw = String::with_capacity(text.len());
    let mut done = 0;
    for piece in hidden {
        raw.push_str(&text[done..piece.start]);
        raw.push_str(&blank(&text[piece.clone()]));
        done = piece.end;
    }
    raw.push_str(&text[done..]);
    Ok((raw, methods))
}

/// `#[linear]`, with an argument or without.
fn is_linear_mark(attr: &str) -> bool {
    attr.strip_prefix("#[linear")
        .is_some_and(|rest| rest.starts_with([']', '(', ' ']))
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
    fn a_linear_mark_is_one_of_two() {
        let or_error = |mark: &str| match &parse_program(&format!("{mark}\nstruct P;\n")) {
            Ok(program) => match program.items.as_slice() {
                [Item::LinearStruct(decl)] => Some(decl.or_error),
                _ => None,
            },
            Err(_) => None,
        };
        assert_eq!(or_error("#[linear]"), Some(false));
        assert_eq!(or_error("#[linear(or_error)]"), Some(true));
        assert_eq!(or_error("#[linear(sometimes)]"), None);
        assert_eq!(or_error("#[linear]\n#[effect]"), None);
    }
}
