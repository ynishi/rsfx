//! How a macro call affects the control flow around it. A macro of the standard library or of another
//! crate is judged by its name alone, and one of the program whose code is not in the text of the
//! body ([`Staying`](crate::domain::expanded_body::Staying)) by the code that it may generate:
//!
//! ```text
//! its code is known      --> code_may_leave:  the syntax trees of the pieces, if it is not walked
//! it cannot be expanded  --> rules_may_leave: the tokens of all the rules
//! arguments that cannot be parsed --> args_may_leave: their tokens
//! ```

use std::cell::RefCell;
use std::collections::BTreeSet;
use std::rc::Rc;

use proc_macro2::{TokenStream, TokenTree};
use syn::Expr;
use syn::visit::{self, Visit};

use crate::domain::generated_items::bang_of;
use crate::domain::macro_args::{macro_args, std_macro, takes_no_code};
use crate::domain::macros::{Called, Definition, Expansion, Piece, call_before, is_certainly_of};
use crate::domain::symbols::names_of;
use crate::domain::word::Word;

/// How a macro affects the control flow around it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MacroExit {
    /// It panics (`panic!`, `unreachable!`, `todo!`, `unimplemented!`).
    Panics,
    /// It returns an error (`bail!`).
    ReturnsError,
    /// It returns an error, or continues (`ensure!`).
    MayReturnError,
    /// It continues, as far as is known.
    Continues,
}

/// Classifies `mac` by the last segment of its path.
pub fn macro_exit(mac: &syn::Macro) -> MacroExit {
    let name = mac.path.segments.last().map(|last| Word::of(&last.ident));
    name.map_or(MacroExit::Continues, |name| exit_of(name.key()))
}

fn exit_of(name: &str) -> MacroExit {
    match name {
        "panic" | "unreachable" | "todo" | "unimplemented" => MacroExit::Panics,
        "bail" => MacroExit::ReturnsError,
        "ensure" => MacroExit::MayReturnError,
        _ => MacroExit::Continues,
    }
}

/// Whether the macro of the standard library with the name of `mac` continues, if its arguments do.
/// `false`: it always panics, or the standard library has none of that name, or one that may do
/// anything (`include!`). Whether `mac` is that macro is for the caller to decide.
pub fn is_continuing_in_std(mac: &syn::Macro) -> bool {
    let name = mac.path.segments.last().map(|last| Word::of(&last.ident));
    name.is_some_and(|name| continues_in_std(name.key()))
}

fn continues_in_std(name: &str) -> bool {
    let is_known =
        std_macro(name).is_some() || takes_no_code(name) || OTHERS_IN_STD.contains(&name);
    exit_of(name) == MacroExit::Continues && is_known
}

/// Whether the name of `mac` is that of a macro that logs: one of `log` or `tracing`, by its name
/// alone or with the name of the crate. It continues.
pub fn is_logging(mac: &syn::Macro) -> bool {
    logs(&names_of(&mac.path))
}

fn logs(path: &[Word]) -> bool {
    let names: Vec<&str> = path.iter().map(Word::key).collect();
    matches!(
        names.as_slice(),
        ["trace" | "debug" | "info" | "warn" | "error"]
            | [
                "log" | "tracing",
                "trace" | "debug" | "info" | "warn" | "error"
            ]
    )
}

/// Whether code of these rules may leave the function or a loop around the call, with a `return`, a
/// `?`, a `break`, a `continue` or a macro of which it is not known that it continues. They are all
/// the rules that the code of a call may be from.
pub fn rules_may_leave(definitions: &[Rc<Definition>]) -> bool {
    let own: BTreeSet<&Word> = definitions.iter().map(|one| one.name()).collect();
    definitions.iter().any(|definition| {
        let tokens: Vec<TokenTree> = definition.plain.clone().into_iter().collect();
        // `(matcher) => { code }`
        let mut codes = tokens.windows(3).filter_map(|part| match part {
            [
                TokenTree::Punct(equals),
                TokenTree::Punct(arrow),
                TokenTree::Group(code),
            ] if equals.as_char() == '=' && arrow.as_char() == '>' => Some(code.stream()),
            _ => None,
        });
        codes.any(|code| {
            leaves(code, &|path, _| match path.last() {
                Some(name) if own.contains(name) => Call::Continues,
                _ => call_by_name(path),
            })
        })
    })
}

/// The same for the arguments of a call that cannot be read.
pub fn args_may_leave(call: &syn::Macro) -> bool {
    leaves(call.tokens.clone(), &|path, _| call_by_name(path))
}

/// The same for the code in the expansion of a call whose piece has this number. What leaves a
/// closure, an `async` block or a function in the code does not leave what is around the call.
pub fn code_may_leave(expansion: &Expansion, number: usize) -> bool {
    let mut followed = BTreeSet::from([number]);
    let mut left = vec![number];
    while let Some(piece) = left.pop().map(|number| expansion.piece(number)) {
        let mut exits = Exits {
            piece,
            may_leave: false,
            called: Vec::new(),
        };
        match piece.block() {
            Some(block) => exits.visit_block(block),
            None => exits.tokens(piece.code.clone()),
        }
        if exits.may_leave {
            return true;
        }
        let called = exits.called.into_iter();
        left.extend(called.filter(|number| followed.insert(*number)));
    }
    false
}

/// Searches a piece for what may leave it.
struct Exits<'p> {
    piece: &'p Piece,
    may_leave: bool,
    /// The pieces of the calls in it.
    called: Vec<usize>,
}

impl Exits<'_> {
    /// Reads code without a syntax tree.
    fn tokens(&mut self, tokens: TokenStream) {
        let called = RefCell::new(Vec::new());
        let may_leave = leaves(tokens, &|path, bang| {
            let (call, number) = self.call(path, bang);
            called.borrow_mut().extend(number);
            call
        });
        self.may_leave |= may_leave;
        self.called.extend(called.into_inner());
    }

    /// What the call whose `!` is at this position does, and the number of the piece to follow.
    fn call(&self, path: &[Word], bang: usize) -> (Call, Option<usize>) {
        match self.piece.called(bang) {
            Some(Called::Piece {
                number,
                is_known,
                is_certain,
                ..
            }) if is_certainly_of(*is_known, *is_certain) => (Call::Continues, Some(*number)),
            Some(Called::Piece { .. } | Called::Rules { .. }) => (Call::MayLeave, None),
            Some(Called::NotCode) => (Call::NotCode, None),
            None => (call_by_name(path), None),
        }
    }
}

impl<'ast> Visit<'ast> for Exits<'_> {
    fn visit_expr(&mut self, expr: &'ast Expr) {
        match expr {
            Expr::Return(_) | Expr::Try(_) | Expr::Break(_) | Expr::Continue(_) => {
                self.may_leave = true;
            }
            Expr::Closure(_) | Expr::Async(_) => {}
            _ => visit::visit_expr(self, expr),
        }
    }

    fn visit_macro(&mut self, mac: &'ast syn::Macro) {
        let path = names_of(&mac.path);
        let (call, number) = self.call(&path, bang_of(mac));
        match call {
            // The code of the call has the arguments.
            _ if number.is_some() => self.called.extend(number),
            Call::NotCode => {}
            Call::MayLeave => self.may_leave = true,
            Call::Continues => match macro_args(path.last().map_or("", Word::key), mac) {
                Some(args) => args.iter().for_each(|arg| self.visit_expr(arg)),
                None => self.tokens(mac.tokens.clone()),
            },
        }
    }

    fn visit_item(&mut self, _: &'ast syn::Item) {}
}

/// What a macro call in some code does.
enum Call {
    /// It continues, as far as its arguments do and the code that it generates, which is read on its
    /// own.
    Continues,
    /// Its arguments are not code.
    NotCode,
    MayLeave,
}

fn call_by_name(path: &[Word]) -> Call {
    match path.last().map(Word::key) {
        Some(name) if takes_no_code(name) => Call::NotCode,
        Some(name) if continues_in_std(name) || logs(path) => Call::Continues,
        _ => Call::MayLeave,
    }
}

/// Whether some code may leave what is around it. `call` tells what the macro call with this path and
/// the `!` at this position does.
fn leaves(code: TokenStream, call: &dyn Fn(&[Word], usize) -> Call) -> bool {
    let tokens: Vec<TokenTree> = code.into_iter().collect();
    let mut no_code = None;
    tokens.iter().enumerate().any(|(at, token)| {
        let start = token.span().byte_range().start;
        match token {
            TokenTree::Group(group) => no_code != Some(at) && leaves(group.stream(), call),
            TokenTree::Ident(word) => word == "return" || word == "break" || word == "continue",
            TokenTree::Punct(mark) if mark.as_char() == '?' => {
                // `$( .. )?`
                let is_optional = matches!(
                    &tokens[..at],
                    [.., TokenTree::Punct(dollar), TokenTree::Group(_)] if dollar.as_char() == '$'
                );
                !is_optional
            }
            TokenTree::Punct(mark) if mark.as_char() == '!' => match call_before(&tokens, at) {
                Some((path, _)) => match call(&path, start) {
                    Call::Continues => false,
                    Call::NotCode => {
                        no_code = Some(at + 1);
                        false
                    }
                    Call::MayLeave => true,
                },
                None => false,
            },
            _ => false,
        }
    })
}

/// The macros of the standard library that continue and are not in the table of
/// [`macro_args`](crate::domain::macro_args).
const OTHERS_IN_STD: [&str; 12] = [
    "cfg",
    "column",
    "concat",
    "env",
    "file",
    "include_bytes",
    "include_str",
    "is_x86_feature_detected",
    "line",
    "module_path",
    "option_env",
    "thread_local",
];

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_macro_is_classified_by_the_last_segment_of_its_path() {
        for (text, expected) in [
            ("panic!()", MacroExit::Panics),
            ("unreachable!()", MacroExit::Panics),
            ("todo!()", MacroExit::Panics),
            ("unimplemented!()", MacroExit::Panics),
            ("std::panic!()", MacroExit::Panics),
            ("bail!(\"no\")", MacroExit::ReturnsError),
            ("anyhow::bail!(\"no\")", MacroExit::ReturnsError),
            ("ensure!(k, \"no\")", MacroExit::MayReturnError),
            ("assert!(k)", MacroExit::Continues),
            ("println!(\"no\")", MacroExit::Continues),
            ("unknown!()", MacroExit::Continues),
        ] {
            let mac: syn::Macro = syn::parse_str(text).unwrap();
            assert_eq!(macro_exit(&mac), expected, "{text}");
        }
    }

    #[test]
    fn a_macro_continues_for_certain_only_if_the_standard_library_has_it() {
        for (text, expected) in [
            ("println!(\"no\")", true),
            ("std::println!(\"no\")", true),
            ("assert!(k)", true),
            ("stringify!(k)", true),
            ("line!()", true),
            ("panic!()", false),
            ("ensure!(k)", false),
            ("include!(\"code.rs\")", false),
            ("warn!(\"no\")", false),
        ] {
            let mac: syn::Macro = syn::parse_str(text).unwrap();
            assert_eq!(is_continuing_in_std(&mac), expected, "{text}");
        }
    }
}
