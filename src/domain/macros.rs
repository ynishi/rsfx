//! The items that the program's own `macro_rules!` make, written out: `id!(Key);` may stand for
//! a type and its `impl`s.

use std::collections::{BTreeMap, BTreeSet};

use proc_macro2::{Delimiter, Group, Ident, TokenStream, TokenTree};
use quote::ToTokens;
use syn::parse::{Parse, ParseStream, Parser};

use crate::domain::ast::{Item, Program};
use crate::domain::symbols::Symbols;

/// How deep a macro may make calls of macros.
const MOST_DEPTH: usize = 8;

/// The macros that give tokens back as they are: what stands in them is no code here.
pub fn is_quote(name: &str) -> bool {
    matches!(
        name,
        "quote" | "quote_spanned" | "parse_quote" | "parse_quote_spanned" | "stringify"
    )
}

/// The program with the items its macros make in place of the calls. A call that cannot be
/// followed stays. What is made counts as on the line of the call.
pub fn expanded(program: &Program, symbols: &Symbols) -> Program {
    let mut items = Vec::new();
    for item in &program.items {
        match item {
            Item::ModInline {
                docs,
                attrs,
                visibility,
                name,
                contract,
                program,
                span,
            } => {
                items.push(Item::ModInline {
                    docs: docs.clone(),
                    attrs: attrs.clone(),
                    visibility: visibility.clone(),
                    name: name.clone(),
                    contract: contract.clone(),
                    program: expanded(program, symbols),
                    span: *span,
                });
            }
            Item::RawRust {
                docs, text, span, ..
            } => match made_by(text, symbols) {
                Some(text) => items.push(Item::RawRust {
                    docs: docs.clone(),
                    text,
                    blanked: BTreeSet::new(),
                    span: *span,
                }),
                None => items.push(item.clone()),
            },
            _ => items.push(item.clone()),
        }
    }
    Program {
        file: program.file.clone(),
        items,
        mocks: program.mocks.clone(),
        taken: program.taken.clone(),
    }
}

/// What a text that is one call of a macro makes.
fn made_by(text: &str, symbols: &Symbols) -> Option<String> {
    let file = syn::parse_file(text).ok()?;
    let [syn::Item::Macro(call)] = file.items.as_slice() else {
        return None;
    };
    let mut made = TokenStream::new();
    write_out(call, symbols, 0, &mut made).then(|| made.to_string())
}

fn write_out(
    call: &syn::ItemMacro,
    symbols: &Symbols,
    depth: usize,
    made: &mut TokenStream,
) -> bool {
    let name = call
        .mac
        .path
        .segments
        .last()
        .filter(|_| call.ident.is_none());
    let rules = name.and_then(|name| symbols.macro_rules(&name.ident.to_string()));
    let Some((_, rules)) = rules.filter(|_| depth < MOST_DEPTH) else {
        return false;
    };
    let Some(items) = expand(rules.clone(), call.mac.tokens.clone()) else {
        return false;
    };
    let Ok(file) = syn::parse2::<syn::File>(items) else {
        return false;
    };
    for item in file.items {
        match &item {
            syn::Item::Macro(inner) if write_out(inner, symbols, depth + 1, made) => {}
            _ => item.to_tokens(made),
        }
    }
    true
}

/// What the rules of a `macro_rules!` make of these tokens: the first rule that takes them all.
fn expand(rules: TokenStream, given: TokenStream) -> Option<TokenStream> {
    let rules: Vec<TokenTree> = rules.into_iter().collect();
    let given: Vec<TokenTree> = given.into_iter().collect();
    for rule in rules.split(|token| is_punct(Some(token), ';')) {
        let [
            TokenTree::Group(pattern),
            arrow,
            end,
            TokenTree::Group(makes),
        ] = rule
        else {
            continue;
        };
        if !is_punct(Some(arrow), '=') || !is_punct(Some(end), '>') {
            continue;
        }
        let mut bound = Bound::new();
        if take(&parts(pattern.stream())?, &given, &mut bound) == Some(given.len()) {
            return fill(&parts(makes.stream())?, &bound);
        }
    }
    None
}

/// A piece of a rule, on either side of its `=>`.
enum Part {
    Token(TokenTree),
    Group(Delimiter, Vec<Part>),
    /// `$name:kind`, and `$name` where it is put (the kind is empty).
    Name(String, String),
    /// `$( .. ) , *`
    Repeat {
        inner: Vec<Part>,
        between: Option<TokenTree>,
        how: char,
    },
}

/// What stands for a name: once, or once for each round of the `$( .. )` it is in.
#[derive(Clone)]
enum Value {
    One(TokenStream),
    Each(Vec<Value>),
}

type Bound = BTreeMap<String, Value>;

fn is_punct(token: Option<&TokenTree>, ch: char) -> bool {
    matches!(token, Some(TokenTree::Punct(p)) if p.as_char() == ch)
}

fn parts(tokens: TokenStream) -> Option<Vec<Part>> {
    let tokens: Vec<TokenTree> = tokens.into_iter().collect();
    let mut all = Vec::new();
    let mut at = 0;
    while let Some(token) = tokens.get(at) {
        at += 1;
        match token {
            TokenTree::Group(group) => {
                all.push(Part::Group(group.delimiter(), parts(group.stream())?))
            }
            TokenTree::Punct(p) if p.as_char() == '$' => match tokens.get(at)? {
                TokenTree::Ident(name) => {
                    at += 1;
                    let kind = match (tokens.get(at), tokens.get(at + 1)) {
                        (Some(TokenTree::Punct(p)), Some(TokenTree::Ident(kind)))
                            if p.as_char() == ':' && is_kind(kind) =>
                        {
                            at += 2;
                            kind.to_string()
                        }
                        _ => String::new(),
                    };
                    if name == "crate" {
                        all.push(Part::Token(TokenTree::Ident(name.clone())));
                    } else {
                        all.push(Part::Name(name.to_string(), kind));
                    }
                }
                TokenTree::Group(group) => {
                    let inner = parts(group.stream())?;
                    at += 1;
                    let how = |token: Option<&TokenTree>| match token {
                        Some(TokenTree::Punct(p)) if matches!(p.as_char(), '*' | '+' | '?') => {
                            Some(p.as_char())
                        }
                        _ => None,
                    };
                    let (between, how) = match how(tokens.get(at + 1)) {
                        // `$( .. ),*`, and not `$( .. )* *`
                        Some(after)
                            if how(tokens.get(at + 2)).is_some()
                                || how(tokens.get(at)).is_none() =>
                        {
                            at += 2;
                            (tokens.get(at - 2).cloned(), after)
                        }
                        _ => {
                            at += 1;
                            (None, how(tokens.get(at - 1))?)
                        }
                    };
                    all.push(Part::Repeat {
                        inner,
                        between,
                        how,
                    });
                }
                // `${count(..)}` and the like
                _ => return None,
            },
            _ => all.push(Part::Token(token.clone())),
        }
    }
    Some(all)
}

/// `$name:kind`; what makes may have a `:` of its own behind a name (`$field: u64`).
fn is_kind(name: &Ident) -> bool {
    matches!(
        name.to_string().as_str(),
        "block"
            | "expr"
            | "ident"
            | "item"
            | "lifetime"
            | "literal"
            | "meta"
            | "pat"
            | "pat_param"
            | "path"
            | "stmt"
            | "tt"
            | "ty"
            | "vis"
    )
}

/// How many of the tokens the parts take, with what they give a name to.
fn take(parts: &[Part], tokens: &[TokenTree], bound: &mut Bound) -> Option<usize> {
    let mut at = 0;
    for part in parts {
        let rest = &tokens[at..];
        at += match part {
            Part::Token(token) => (rest.first()?.to_string() == token.to_string()).then_some(1)?,
            Part::Group(delimiter, inner) => {
                let TokenTree::Group(group) = rest.first()? else {
                    return None;
                };
                let within: Vec<TokenTree> = group.stream().into_iter().collect();
                let all =
                    group.delimiter() == *delimiter && take(inner, &within, bound)? == within.len();
                all.then_some(1)?
            }
            Part::Name(name, kind) => {
                let count = fragment(kind, rest)?;
                bound.insert(
                    name.clone(),
                    Value::One(rest[..count].iter().cloned().collect()),
                );
                count
            }
            Part::Repeat {
                inner,
                between,
                how,
            } => {
                let mut taken = 0;
                let mut rounds = Vec::new();
                loop {
                    let between = usize::from(between.is_some() && !rounds.is_empty());
                    let separated = between == 0 || separates(part, rest.get(taken));
                    let mut round = Bound::new();
                    let next = rest.get(taken + between..).filter(|_| separated);
                    match next.and_then(|next| take(inner, next, &mut round)) {
                        Some(count) if count > 0 => taken += between + count,
                        _ => break,
                    }
                    rounds.push(round);
                    if *how == '?' {
                        break;
                    }
                }
                if *how == '+' && rounds.is_empty() {
                    return None;
                }
                let mut names = Vec::new();
                names_in(inner, &mut names);
                for name in names {
                    let each = rounds
                        .iter()
                        .filter_map(|round| round.get(&name).cloned())
                        .collect();
                    bound.insert(name, Value::Each(each));
                }
                taken
            }
        };
    }
    Some(at)
}

fn separates(repeat: &Part, token: Option<&TokenTree>) -> bool {
    match (repeat, token) {
        (
            Part::Repeat {
                between: Some(between),
                ..
            },
            Some(token),
        ) => between.to_string() == token.to_string(),
        _ => false,
    }
}

fn names_in(parts: &[Part], names: &mut Vec<String>) {
    for part in parts {
        match part {
            Part::Token(_) => {}
            Part::Name(name, _) => names.push(name.clone()),
            Part::Group(_, inner) | Part::Repeat { inner, .. } => names_in(inner, names),
        }
    }
}

/// How many tokens a fragment of this kind takes.
fn fragment(kind: &str, tokens: &[TokenTree]) -> Option<usize> {
    fn one<T: Parse>(input: ParseStream<'_>) -> syn::Result<()> {
        input.parse::<T>().map(drop)
    }
    let parse: fn(ParseStream<'_>) -> syn::Result<()> = match kind {
        "tt" => return tokens.first().map(|_| 1),
        // Any word but `_`, one of the language too.
        "ident" => {
            return matches!(tokens.first(), Some(TokenTree::Ident(name)) if name != "_")
                .then_some(1);
        }
        "ty" => one::<syn::Type>,
        "expr" => one::<syn::Expr>,
        "literal" => one::<syn::Lit>,
        "lifetime" => one::<syn::Lifetime>,
        "vis" => one::<syn::Visibility>,
        "path" => one::<syn::TypePath>,
        "meta" => one::<syn::Meta>,
        "block" => one::<syn::Block>,
        "item" => one::<syn::Item>,
        "stmt" => one::<syn::Stmt>,
        "pat" => |input| syn::Pat::parse_multi_with_leading_vert(input).map(drop),
        "pat_param" => |input| syn::Pat::parse_single(input).map(drop),
        _ => return None,
    };
    let parser = |input: ParseStream<'_>| {
        parse(input)?;
        input.parse::<TokenStream>()
    };
    let left = parser.parse2(tokens.iter().cloned().collect()).ok()?;
    let count = tokens.len().checked_sub(left.into_iter().count())?;
    (count > 0 || kind == "vis").then_some(count)
}

/// The parts with each name replaced by what stands for it.
fn fill(parts: &[Part], bound: &Bound) -> Option<TokenStream> {
    let mut out = TokenStream::new();
    for part in parts {
        match part {
            Part::Token(token) => out.extend([token.clone()]),
            Part::Group(delimiter, inner) => {
                out.extend([TokenTree::Group(Group::new(
                    *delimiter,
                    fill(inner, bound)?,
                ))]);
            }
            Part::Name(name, _) => match bound.get(name)? {
                Value::One(tokens) => out.extend(tokens.clone()),
                Value::Each(_) => return None,
            },
            Part::Repeat { inner, between, .. } => {
                let mut names = Vec::new();
                names_in(inner, &mut names);
                let each: Vec<(&String, &Vec<Value>)> = names
                    .iter()
                    .filter_map(|name| match bound.get(name) {
                        Some(Value::Each(each)) => Some((name, each)),
                        _ => None,
                    })
                    .collect();
                let rounds = each.first()?.1.len();
                for round in 0..rounds {
                    let mut here = bound.clone();
                    for (name, each) in &each {
                        here.insert((*name).clone(), each.get(round)?.clone());
                    }
                    if round > 0 {
                        out.extend(between.clone());
                    }
                    out.extend(fill(inner, &here)?);
                }
            }
        }
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn made(rules: &str, given: &str) -> Option<String> {
        let made = expand(rules.parse().unwrap(), given.parse().unwrap())?;
        Some(made.to_string())
    }

    fn same(rules: &str, given: &str, want: &str) {
        let close = |text: String| text.replace(' ', "");
        assert_eq!(
            made(rules, given).map(close),
            Some(close(want.to_string())),
            "{rules}"
        );
    }

    #[test]
    fn a_rule_is_filled_with_what_it_took() {
        same(
            "($n:ident) => { struct $n(String); }",
            "Key",
            "struct Key(String);",
        );
        same(
            "($(#[$m:meta])* $v:vis $n:ident) => { $(#[$m])* $v struct $n { at: u64 } };",
            "#[doc = \"a\"] #[derive(Clone)] pub(crate) Key",
            "#[doc = \"a\"] #[derive(Clone)] pub(crate) struct Key { at: u64 }",
        );
        same("($n:ident) => { struct $n; }", "Key", "struct Key;");
        same(
            "($n:ident { $($f:ident: $t:ty),* $(,)? }) => { struct $n { $($f: Vec<$t>),* } }",
            "Row { a: u64, b: Option<(u8, u8)>, }",
            "struct Row { a: Vec<u64>, b: Vec<Option<(u8, u8)>> }",
        );
        same(
            "($($n:ident => [$($t:ty)|+]);* ) => { $(enum $n { $(A($t)),+ })* }",
            "A => [u8 | u16]; B => [String]",
            "enum A { A(u8), A(u16) } enum B { A(String) }",
        );
        same(
            "($($a:expr),+) => { [$($a),+] }",
            "1 + 2, f(3)",
            "[1 + 2, f(3)]",
        );
        same(
            "($t:ty) => { impl $crate::T for $t {} }",
            "a::B<C>",
            "impl crate::T for a::B<C> {}",
        );
    }

    #[test]
    fn the_first_rule_that_fits_is_taken() {
        let rules = "(one $n:ident) => { struct $n(u64); }; ($n:ident) => { struct $n(String); };";
        same(rules, "one Key", "struct Key(u64);");
        same(rules, "Key", "struct Key(String);");
        assert_eq!(made(rules, "Key + 1"), None);
        assert_eq!(made("($($n:ident)+) => { }", ""), None);
    }
}
