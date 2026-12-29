//! What a `#[cfg(..)]` asks for.
//!
//! One that cannot be read is taken to ask for nothing. rustc refuses it wherever it is compiled.

use proc_macro2::{TokenStream, TokenTree};
use quote::ToTokens;
use syn::parse::{Parse, ParseStream, Parser};
use syn::spanned::Spanned;

/// One thing a `#[cfg(..)]` may ask for: `unix`, `feature = "a"`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Atom {
    key: String,
    value: Option<String>,
}

impl Atom {
    pub fn new(key: &str, value: Option<&str>) -> Self {
        Self {
            key: key.to_string(),
            value: value.map(str::to_string),
        }
    }
}

/// What a `#[cfg(..)]` says.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Pred {
    /// Also `true`, of nothing.
    All(Vec<Pred>),
    /// Also `false`, of nothing.
    Any(Vec<Pred>),
    Not(Box<Pred>),
    Is(Atom),
}

impl Pred {
    /// What stands behind all the `#[cfg(..)]`s among some attributes.
    pub fn of(attrs: &[syn::Attribute]) -> Self {
        let cfgs = attrs.iter().filter(|attr| attr.path().is_ident("cfg"));
        Self::All(cfgs.filter_map(|attr| attr.parse_args().ok()).collect())
    }

    /// Whether it asks for nothing: it holds everywhere.
    pub fn is_none(&self) -> bool {
        matches!(self, Self::All(all) if all.is_empty())
    }

    /// Whether it may hold where `atom` does, and cannot where `atom` does not, whatever the others
    /// say.
    pub fn needs(&self, atom: &Atom) -> bool {
        let never = |known: &dyn Fn(&Atom) -> Option<bool>| self.settled(known) == Some(false);
        !never(&|_| None) && never(&|one| (one == atom).then_some(false))
    }

    /// Whether it holds, as far as that is known of the predicates in it.
    fn settled(&self, is: &dyn Fn(&Atom) -> Option<bool>) -> Option<bool> {
        let list = |all: &[Self], ends: bool| {
            let mut all = all.iter().map(|one| one.settled(is));
            // One that is `ends` settles it, whether the others are known or not.
            let known = all.try_fold(Some(!ends), |whole, one| match one {
                Some(one) if one == ends => Err(()),
                None => Ok(None),
                Some(_) => Ok(whole),
            });
            known.unwrap_or(Some(ends))
        };
        match self {
            Self::All(all) => list(all, false),
            Self::Any(all) => list(all, true),
            Self::Not(one) => one.settled(is).map(|one| !one),
            Self::Is(atom) => is(atom),
        }
    }
}

impl Parse for Pred {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        if let Some(is) = input.parse::<Option<syn::LitBool>>()? {
            return Ok(if is.value {
                Self::All(Vec::new())
            } else {
                Self::Any(Vec::new())
            });
        }
        let path = input.parse::<syn::Path>()?;
        let key = path.to_token_stream().to_string().replace(' ', "");
        if input.peek(syn::token::Paren) {
            let inner;
            syn::parenthesized!(inner in input);
            let all = inner.parse_terminated(Self::parse, syn::Token![,])?;
            let mut all: Vec<Self> = all.into_iter().collect();
            return match (key.as_str(), all.len()) {
                ("all", _) => Ok(Self::All(all)),
                ("any", _) => Ok(Self::Any(all)),
                ("not", 1) => Ok(Self::Not(Box::new(all.remove(0)))),
                _ => Err(syn::Error::new(path.span(), "this is no predicate")),
            };
        }
        let value = match input.parse::<Option<syn::Token![=]>>()? {
            Some(_) => Some(input.parse::<syn::LitStr>()?.value()),
            None => None,
        };
        Ok(Self::Is(Atom { key, value }))
    }
}

/// The attributes in a text of them.
pub fn outer(attrs: &str) -> Vec<syn::Attribute> {
    // What cannot be read is an error of rustc.
    syn::Attribute::parse_outer
        .parse_str(attrs)
        .unwrap_or_default()
}

/// The outer attributes of any piece of Rust.
pub fn attrs_of(node: &impl ToTokens) -> Vec<syn::Attribute> {
    let tokens = node.to_token_stream();
    let first = tokens.clone().into_iter().next();
    if !matches!(first, Some(TokenTree::Punct(mark)) if mark.as_char() == '#') {
        return Vec::new();
    }
    let read = |input: ParseStream<'_>| {
        let attrs = input.call(syn::Attribute::parse_outer)?;
        input.parse::<TokenStream>()?;
        Ok(attrs)
    };
    read.parse2(tokens).unwrap_or_default()
}

/// The `#[cfg(..)]`s among some attributes, as they stand before something on its line: what is
/// made for an item is there when the item is.
pub fn text_of(attrs: &[syn::Attribute]) -> String {
    let cfgs = attrs.iter().filter(|attr| attr.path().is_ident("cfg"));
    cfgs.map(|attr| format!("{} ", attr.to_token_stream()))
        .collect()
}

/// The same of the text of some attributes.
pub fn text_in(attrs: &str) -> String {
    text_of(&outer(attrs))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn pred(text: &str) -> Pred {
        syn::parse_str(text).unwrap()
    }

    #[test]
    fn a_predicate_is_read_as_rustc_reads_it() {
        assert_eq!(pred("true"), pred("all()"));
        assert_eq!(pred("false"), pred("any()"));
        assert_eq!(pred("all(a, b,)"), pred("all(a, b)"));
        assert_ne!(pred("feature = \"a\""), pred("feature = \"b\""));
        assert!(syn::parse_str::<Pred>("not(unix, windows)").is_err());
        assert!(syn::parse_str::<Pred>("some(unix)").is_err());
    }

    #[test]
    fn a_predicate_needs_what_it_cannot_hold_without() {
        let test = Atom::new("test", None);
        for (text, needs) in [
            ("test", true),
            ("all(test, unix)", true),
            ("all(unix, any(test))", true),
            ("not(not(test))", true),
            ("any(test, unix)", false),
            ("not(test)", false),
            // It never holds.
            ("all(test, any())", false),
            ("unix", false),
        ] {
            assert_eq!(pred(text).needs(&test), needs, "{text}");
        }
    }
}
