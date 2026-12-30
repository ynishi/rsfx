//! Parses a function body as Rust syntax.
//!
//! rsfx adds two forms to a body: `using [mut] Effect = expr;` and `with |..| expr`. Each is
//! overwritten with Rust of the same length (`let   [mut] Effect = expr;`, `     |..| expr`)
//! before `syn` parses it, so every span of the tree is also a position in the original text.

use std::collections::BTreeMap;
use std::ops::Range;

use anyhow::{Result, anyhow};
use proc_macro2::{Delimiter, Span, TokenStream, TokenTree};

/// `using [mut] Effect = expr;`
#[derive(Debug, Clone)]
pub struct Using {
    /// The name as written. [`Symbols::used_as`](crate::domain::symbols::Symbols::used_as)
    /// returns its effect.
    pub name: String,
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

/// Parses a body (`{ ... }`) whose `{` is on `first_line`.
pub fn parse_body(source: &str, first_line: usize) -> Result<Body> {
    let at = |span: Span, message: String| {
        anyhow!("line {}: {message}", first_line + span.start().line - 1)
    };
    let tokens: TokenStream = source
        .parse()
        .map_err(|e: proc_macro2::LexError| at(e.span(), e.to_string()))?;
    let mut masked = source.as_bytes().to_vec();
    let mut usings = BTreeMap::new();
    let mut with_closures = BTreeMap::new();
    blank_inner_attrs(tokens.clone(), &mut masked);
    mask(tokens, &mut masked, &mut usings, &mut with_closures);
    let masked = String::from_utf8(masked)?;
    let block = syn::parse_str(&masked).map_err(|e| at(e.span(), e.to_string()))?;
    Ok(Body {
        block,
        usings,
        with_closures,
    })
}

/// Blanks out `#![allow(..)]` at the start of a body: a block expression cannot have it.
fn blank_inner_attrs(body: TokenStream, out: &mut [u8]) {
    let Some(TokenTree::Group(body)) = body.into_iter().next() else {
        return;
    };
    let tokens: Vec<TokenTree> = body.stream().into_iter().collect();
    for attr in tokens.chunks(3) {
        match attr {
            [
                TokenTree::Punct(hash),
                TokenTree::Punct(bang),
                TokenTree::Group(meta),
            ] if hash.as_char() == '#'
                && bang.as_char() == '!'
                && meta.delimiter() == Delimiter::Bracket =>
            {
                let whole = hash.span().byte_range().start..meta.span().byte_range().end;
                for byte in out[whole].iter_mut().filter(|byte| **byte != b'\n') {
                    *byte = b' ';
                }
            }
            _ => return,
        }
    }
}

fn mask(
    tokens: TokenStream,
    out: &mut [u8],
    usings: &mut BTreeMap<usize, Using>,
    with_closures: &mut BTreeMap<usize, usize>,
) {
    let tokens: Vec<TokenTree> = tokens.into_iter().collect();
    for (i, token) in tokens.iter().enumerate() {
        let ident = match token {
            TokenTree::Group(group) => {
                mask(group.stream(), out, usings, with_closures);
                continue;
            }
            TokenTree::Ident(ident) => ident,
            _ => continue,
        };
        let range = ident.span().byte_range();
        if ident == "with"
            && let Some(TokenTree::Punct(bar)) = tokens.get(i + 1)
            && bar.as_char() == '|'
        {
            out[range.clone()].copy_from_slice(b"    ");
            with_closures.insert(bar.span().byte_range().start, range.start);
        }
        let starts_statement = match i.checked_sub(1).map(|before| &tokens[before]) {
            None => true,
            Some(TokenTree::Punct(p)) => p.as_char() == ';',
            Some(TokenTree::Group(g)) => g.delimiter() == Delimiter::Brace,
            Some(_) => false,
        };
        if ident == "using" && starts_statement {
            let is_mut = matches!(tokens.get(i + 1), Some(TokenTree::Ident(id)) if id == "mut");
            let name_at = i + 1 + usize::from(is_mut);
            if let Some(TokenTree::Ident(name)) = tokens.get(name_at)
                && let Some(TokenTree::Punct(eq)) = tokens.get(name_at + 1)
                && eq.as_char() == '='
            {
                out[range.clone()].copy_from_slice(b"let  ");
                usings.insert(
                    range.start,
                    Using {
                        name: name.to_string(),
                        is_mut,
                        header: range.start..eq.span().byte_range().end,
                    },
                );
            }
        }
    }
}
