//! Reads the arguments of a macro call, and holds the table of the macros of the standard library
//! whose arguments are known. What the arguments mean for a check is decided by that check.
//!
//! ```text
//! arguments --> macro_args   --> the expressions among them
//!           --> matches_args --> the value, the pattern and the guard of `matches!`
//! name      --> std_macro    --> StdMacro: values or a pattern, where the format string is, and
//!                                which values are only compared
//! ```

use syn::parse::{ParseStream, Parser};
use syn::punctuated::Punctuated;
use syn::{Expr, Pat};

/// What a macro of the standard library takes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MacroArgs {
    /// Only expressions.
    Values,
    /// A value, and a pattern that it is matched against.
    Pattern,
}

/// A macro of the standard library whose arguments are known.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StdMacro {
    pub name: &'static str,
    pub args: MacroArgs,
    /// The index of the argument that is a format string (`None`: the macro takes none).
    pub format: Option<usize>,
    /// The number of arguments, from the first one on, that it only compares, as `==` does.
    pub compared: usize,
}

pub const STD_MACROS: &[StdMacro] = &[
    values("print", Some(0)),
    values("println", Some(0)),
    values("eprint", Some(0)),
    values("eprintln", Some(0)),
    values("format", Some(0)),
    values("format_args", Some(0)),
    values("panic", Some(0)),
    values("todo", Some(0)),
    values("unimplemented", Some(0)),
    values("unreachable", Some(0)),
    values("write", Some(1)),
    values("writeln", Some(1)),
    values("assert", Some(1)),
    values("debug_assert", Some(1)),
    comparison("assert_eq"),
    comparison("assert_ne"),
    comparison("debug_assert_eq"),
    comparison("debug_assert_ne"),
    values("dbg", None),
    values("vec", None),
    values("pin", None),
    values("addr_of", None),
    values("addr_of_mut", None),
    values("ready", None),
    StdMacro {
        name: "matches",
        args: MacroArgs::Pattern,
        format: None,
        compared: 0,
    },
];

const fn values(name: &'static str, format: Option<usize>) -> StdMacro {
    StdMacro {
        name,
        args: MacroArgs::Values,
        format,
        compared: 0,
    }
}

/// A macro that compares two values, and takes a message after them.
const fn comparison(name: &'static str) -> StdMacro {
    StdMacro {
        compared: 2,
        ..values(name, Some(2))
    }
}

/// The macro of the standard library with this name (`None`: the table has none).
pub fn std_macro(name: &str) -> Option<&'static StdMacro> {
    STD_MACROS.iter().find(|known| known.name == name)
}

/// Whether the macro of the standard library with this name takes a value and a pattern.
pub fn takes_pattern(name: &str) -> bool {
    std_macro(name).is_some_and(|known| known.args == MacroArgs::Pattern)
}

/// Whether the macro of the standard library with this name does not take its arguments as code.
pub fn takes_no_code(name: &str) -> bool {
    name == "stringify"
}

/// `matches!(value, pattern if guard)`
pub struct Matches {
    pub value: Expr,
    pub pat: Pat,
    pub guard: Option<Expr>,
}

pub fn matches_args(mac: &syn::Macro) -> Option<Matches> {
    let parser = |input: ParseStream<'_>| {
        let value = input.parse()?;
        input.parse::<syn::Token![,]>()?;
        let pat = Pat::parse_multi_with_leading_vert(input)?;
        let guard = match input.parse::<Option<syn::Token![if]>>()? {
            Some(_) => Some(input.parse()?),
            None => None,
        };
        input.parse::<Option<syn::Token![,]>>()?;
        Ok(Matches { value, pat, guard })
    };
    parser.parse2(mac.tokens.clone()).ok()
}

/// The expressions among a macro's arguments (`None`: they cannot be parsed as expressions).
pub fn macro_args(name: &str, mac: &syn::Macro) -> Option<Vec<Expr>> {
    if takes_pattern(name) {
        let Matches { value, guard, .. } = matches_args(mac)?;
        return Some(std::iter::once(value).chain(guard).collect());
    }
    if let Ok(args) = mac.parse_body_with(Punctuated::<Expr, syn::Token![,]>::parse_terminated) {
        return Some(args.into_iter().collect());
    }
    // `vec![value; count]`
    let parser = |input: ParseStream<'_>| {
        let value = input.parse::<Expr>()?;
        input.parse::<syn::Token![;]>()?;
        Ok(vec![value, input.parse()?])
    };
    parser.parse2(mac.tokens.clone()).ok()
}
