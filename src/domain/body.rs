//! Parses a function body as Rust syntax.
//!
//! rsfx adds two forms to a body: `using [mut] Effect = expr;` and `with |..| expr`. [`as_rust`]
//! replaces them with Rust (`let [mut] Effect = expr;`, `|..| expr`) before `syn` parses the code.
//! Every token keeps its span, so the spans of the tree are positions in the original text. The same
//! is done for the code of a macro, which may have such a form from its arguments.

use std::collections::BTreeMap;
use std::ops::Range;

use anyhow::{Result, anyhow};
use proc_macro2::{Delimiter, Group, Ident, Span, TokenStream, TokenTree};

use crate::domain::word::Word;

/// `using [mut] Effect = expr;`
#[derive(Debug, Clone)]
pub struct Using {
    /// The name as written. [`Symbols::used_as`](crate::domain::symbols::Symbols::used_as)
    /// returns its effect.
    pub name: Word,
    pub name_at: usize,
    pub is_mut: bool,
    /// From `using` to `=`, both included.
    pub header: Range<usize>,
}

pub struct Body {
    pub block: syn::Block,
    /// Keyed by the position of `using` (of `let`, in the tree).
    pub usings: BTreeMap<usize, Using>,
    /// The position of `with`, keyed by the position of the closure's first `|`.
    pub with_closures: BTreeMap<usize, usize>,
}

/// Parses each `{ .. }` among the tokens of a macro that is a block, and returns the tokens with
/// `{}` in the place of each. A block inside another one is only part of that one.
pub fn take_blocks(tokens: TokenStream, blocks: &mut Vec<syn::Block>) -> TokenStream {
    let tokens: Vec<TokenTree> = tokens.into_iter().collect();
    let mut rest = TokenStream::new();
    for (at, token) in tokens.iter().enumerate() {
        let TokenTree::Group(group) = token else {
            rest.extend([token.clone()]);
            continue;
        };
        let may_be_block = group.delimiter() == Delimiter::Brace && !is_item_body(&tokens[..at]);
        let block = may_be_block
            .then(|| syn::parse2::<syn::Block>(TokenStream::from(token.clone())))
            .and_then(|block| block.ok());
        let inside = match block {
            Some(block) => {
                blocks.push(block);
                TokenStream::new()
            }
            // Such as the arms of a `match`: there may be blocks in it.
            None => take_blocks(group.stream(), blocks),
        };
        rest.extend([TokenTree::Group(Group::new(group.delimiter(), inside))]);
    }
    rest
}

/// Whether the `{ .. }` after these tokens has the members of an `impl` or a trait, or the items of
/// a `mod`: these could be parsed as a block, but are not in scope as the items of one.
fn is_item_body(before: &[TokenTree]) -> bool {
    let item = before.iter().rev().take_while(|token| match token {
        TokenTree::Punct(p) => p.as_char() != ';',
        TokenTree::Group(group) => group.delimiter() != Delimiter::Brace,
        _ => true,
    });
    let words = item.filter_map(|token| match token {
        TokenTree::Ident(word) => Some(word.to_string()),
        _ => None,
    });
    let is_qualifier = |word: &str| matches!(word, "pub" | "unsafe" | "default" | "auto");
    // From the last one to the first.
    let first = words.filter(|word| !is_qualifier(word)).last();
    first.is_some_and(|word| matches!(word.as_str(), "impl" | "trait" | "mod"))
}

/// Parses a body (`{ ... }`) whose `{` is on `first_line`.
pub fn parse_body(source: &str, first_line: usize) -> Result<Body> {
    let at = |span: Span, message: String| {
        anyhow!("line {}: {message}", first_line + span.start().line - 1)
    };
    let tokens: TokenStream = source
        .parse()
        .map_err(|e: proc_macro2::LexError| at(e.span(), e.to_string()))?;
    body_of(tokens).map_err(|e| at(e.span(), e.to_string()))
}

/// The same for the tokens of a body.
pub fn body_of(tokens: TokenStream) -> syn::Result<Body> {
    let code = as_rust(without_inner_attrs(tokens));
    let block = syn::parse2(code.tokens.clone())?;
    Ok(code.with_block(block))
}

/// Removes `#![allow(..)]` at the start of a body: a block expression cannot have it.
fn without_inner_attrs(body: TokenStream) -> TokenStream {
    let mut tokens = body.into_iter();
    let Some(TokenTree::Group(group)) = tokens.next() else {
        return tokens.collect();
    };
    let inside: Vec<TokenTree> = group.stream().into_iter().collect();
    let is_attr = |part: &&[TokenTree]| {
        matches!(part, [TokenTree::Punct(hash), TokenTree::Punct(bang), TokenTree::Group(meta)]
            if hash.as_char() == '#' && bang.as_char() == '!' && meta.delimiter() == Delimiter::Bracket)
    };
    let attrs = inside.chunks(3).take_while(is_attr).count();
    let inside = inside.into_iter().skip(3 * attrs).collect();
    std::iter::once(with_tokens(&group, inside))
        .chain(tokens)
        .collect()
}

/// The same group with other tokens in it.
fn with_tokens(group: &Group, inside: TokenStream) -> TokenTree {
    let mut new = Group::new(group.delimiter(), inside);
    new.set_span(group.span());
    TokenTree::Group(new)
}

/// Code without the two forms of rsfx.
#[derive(Default)]
pub struct AsRust {
    pub tokens: TokenStream,
    /// [`Body::usings`]
    usings: BTreeMap<usize, Using>,
    /// [`Body::with_closures`]
    with_closures: BTreeMap<usize, usize>,
}

/// Replaces each `using` with a `let`, and removes each `with` before a closure. What starts one of
/// the forms is told by the tokens beside it, so a variable or a function may have these names.
pub fn as_rust(tokens: TokenStream) -> AsRust {
    let mut code = AsRust::default();
    code.tokens = match may_have_forms(&tokens) {
        true => code.read(tokens),
        false => tokens,
    };
    code
}

/// Whether one of the words that start a form is among these tokens.
fn may_have_forms(tokens: &TokenStream) -> bool {
    tokens.clone().into_iter().any(|token| match token {
        TokenTree::Group(group) => may_have_forms(&group.stream()),
        TokenTree::Ident(word) => word == "with" || word == "using",
        _ => false,
    })
}

impl AsRust {
    /// The body with this tree, and with what was replaced in the code.
    pub fn with_block(self, block: syn::Block) -> Body {
        Body {
            block,
            usings: self.usings,
            with_closures: self.with_closures,
        }
    }

    /// Returns the tokens as Rust, and records what was replaced.
    fn read(&mut self, tokens: TokenStream) -> TokenStream {
        let all: Vec<TokenTree> = tokens.into_iter().collect();
        let mut rust = Vec::with_capacity(all.len());
        for (at, token) in all.iter().enumerate() {
            match token {
                TokenTree::Group(group) => {
                    let count = self.usings.len() + self.with_closures.len();
                    let inside = self.read(group.stream());
                    let is_same = count == self.usings.len() + self.with_closures.len();
                    rust.push(match is_same {
                        true => token.clone(),
                        false => with_tokens(group, inside),
                    });
                }
                TokenTree::Ident(word) if word == "with" && self.take_with(&all, at) => {}
                TokenTree::Ident(word) if word == "using" && self.take_using(&all, at) => {
                    rust.push(TokenTree::Ident(Ident::new("let", word.span())));
                }
                _ => rust.push(token.clone()),
            }
        }
        rust.into_iter().collect()
    }

    /// Records the `with` at this index if it belongs to a closure. Returns whether it does.
    fn take_with(&mut self, tokens: &[TokenTree], at: usize) -> bool {
        let Some(TokenTree::Punct(bar)) = tokens.get(at + 1) else {
            return false;
        };
        let is_closure = bar.as_char() == '|';
        if is_closure {
            let with = tokens[at].span().byte_range().start;
            let bar = bar.span().byte_range().start;
            self.with_closures.insert(bar, with);
        }
        is_closure
    }

    /// The same for a `using` that starts a statement.
    fn take_using(&mut self, tokens: &[TokenTree], at: usize) -> bool {
        let starts_statement = match at.checked_sub(1).map(|before| &tokens[before]) {
            None => true,
            Some(TokenTree::Punct(p)) => p.as_char() == ';',
            Some(TokenTree::Group(g)) => g.delimiter() == Delimiter::Brace,
            Some(_) => false,
        };
        let is_mut = matches!(tokens.get(at + 1), Some(TokenTree::Ident(id)) if id == "mut");
        let name_at = at + 1 + usize::from(is_mut);
        let (Some(TokenTree::Ident(name)), Some(TokenTree::Punct(eq))) =
            (tokens.get(name_at), tokens.get(name_at + 1))
        else {
            return false;
        };
        let is_using = starts_statement && eq.as_char() == '=';
        if is_using {
            let start = tokens[at].span().byte_range().start;
            let using = Using {
                name: Word::of(name),
                name_at: name.span().byte_range().start,
                is_mut,
                header: start..eq.span().byte_range().end,
            };
            self.usings.insert(start, using);
        }
        is_using
    }
}

#[cfg(test)]
mod tests {
    use quote::ToTokens;

    use super::*;

    /// The code of a macro is read as a written body is.
    #[test]
    fn the_two_forms_are_replaced_in_the_same_way_everywhere() {
        for (written, expected, usings, closures) in [
            ("{ go(with |n| n) }", "{ go(|n| n) }", 0, 1),
            ("{ go(with |n: u8, m| n) }", "{ go(|n: u8, m| n) }", 0, 1),
            ("{ a; using mut A = b; c }", "{ a; let mut A = b; c }", 1, 0),
            // A name, and no form of rsfx.
            ("{ with(1) + using(2) }", "{ with(1) + using(2) }", 0, 0),
            (
                "{ let with = 1; with + 1 }",
                "{ let with = 1; with + 1 }",
                0,
                0,
            ),
            ("{ using = 2; using }", "{ using = 2; using }", 0, 0),
        ] {
            let text = |code: &str| code.parse::<TokenStream>().unwrap().to_string();
            let body = parse_body(written, 1).unwrap();
            let code = as_rust(written.parse().unwrap());
            assert_eq!(body.block.to_token_stream().to_string(), text(expected));
            assert_eq!(code.tokens.to_string(), text(expected));
            assert_eq!(body.usings.len(), usings, "{written}");
            assert_eq!(body.with_closures.len(), closures, "{written}");
        }
        // A `with` before a `|` always starts a closure.
        let or = "{ with | n }";
        assert!(parse_body(or, 1).is_err());
        assert!(syn::parse2::<syn::Block>(as_rust(or.parse().unwrap()).tokens).is_err());
    }

    #[test]
    fn every_token_keeps_its_position() {
        let written = "{ #![allow(x)] using A = b; go(with |n| n) }";
        let body = parse_body(written, 1).unwrap();
        assert!(body.usings.contains_key(&written.find("using").unwrap()));
        let bar = written.find('|').unwrap();
        let with = written.find("with").unwrap();
        assert_eq!(body.with_closures.get(&bar), Some(&with));
        let brace = body.block.brace_token.span;
        assert_eq!(brace.open().byte_range().start, 0);
        assert_eq!(brace.close().byte_range().end, written.len());
    }
}
