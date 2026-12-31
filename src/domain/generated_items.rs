//! The items that a macro call in a function body or in a contract declares around it. As in rustc,
//! they are in scope in the whole block, `mod`, `impl`, trait or `extern` block with the call, as if
//! they were written there: a `macro_rules!` has no hygiene for items.
//!
//! ```text
//! the tokens of a body --Macros::calls_of_body--> CodeText (the `!` of a call --> its expansion)
//!                                                   |
//!  block, mod, impl, trait, extern                  v
//!    +-- a macro call ----------------------> generated_at --> items ------> the scopes, Members
//!                                                    \-> cannot be expanded --> the names that its
//!                                                          |                    items may have
//!                                                          |                    --> the scopes
//!                                                          +--> W0408
//! ```
//!
//! ## Which items
//!
//! ```text
//! d!(..);   d! { .. }          a statement: the items among the outermost statements of its code
//!   low!(..);  low!(..)        a statement of that code: those of its code as well
//!   { fn a() {} }              a block of its own: none
//! let x = d!(..);   d!(..)     an expression, also at the end of a block: none
//! mod m { d!(..); }            in the place of an item or of a member: all the items of its code
//! ```
//!
//! ## Calls that cannot be expanded
//!
//! What such a call generates is not known. Of the names that its items may have, a scope knows only
//! that they refer to nothing outside of it, so that no correct program is rejected for an item that
//! they do not refer to. What uses such an item is not checked, which
//! [`W0408`](crate::domain::code::RsfxCode::W0408) reports ([`unexpanded_in`]).

use std::collections::BTreeSet;
use std::rc::Rc;

use proc_macro2::{TokenStream, TokenTree};
use syn::Stmt;
use syn::visit::{self, Visit};

use crate::domain::body::take_blocks;
use crate::domain::macros::{
    BodyCalls, CallInBody, Called, CodeOfCall, Definition, Expansion, Missing, NotExpanded, Piece,
    is_quote, parse_all,
};
use crate::domain::scopes::TextId;
use crate::domain::symbols::{Placed, Symbols, names_of};

/// The text that some code of a body is in. It determines what the macro calls in it generate.
#[derive(Clone)]
pub enum CodeText {
    /// A function body or a contract, as written or as an
    /// [`ExpandedBody`](crate::domain::expanded_body::ExpandedBody).
    Body(Rc<BodyCalls>),
    /// The piece `number` of the expansion of the call whose `!` is at `call` in the body.
    Piece {
        call: usize,
        expansion: Rc<Expansion>,
        number: usize,
    },
    /// All the rules of a macro: nothing in them is expanded.
    Rules(Rc<Definition>),
}

impl CodeText {
    /// The body of a function, the value of a `const` or a `static`, or a contract.
    pub fn of(placed: &Placed<'_>, symbols: &Symbols) -> Self {
        Self::Body(symbols.calls_of_code(placed))
    }

    /// Code of `module` that is no body, such as the length of an array in a signature.
    pub fn of_tokens(tokens: TokenStream, module: &str, symbols: &Symbols) -> Self {
        Self::Body(Rc::new(symbols.calls_of_body(tokens, module, None)))
    }

    /// Code of which no macro call is expanded.
    pub fn without_calls() -> Self {
        Self::Body(Rc::default())
    }

    /// Tells it from the other texts that are read with the same body.
    pub fn id(&self) -> TextId {
        match self {
            Self::Body(_) => TextId::Written,
            Self::Piece { call, number, .. } => TextId::Piece {
                call: *call,
                number: *number,
            },
            Self::Rules(definition) => TextId::Rules(definition.id().clone()),
        }
    }

    /// The call in the body that leads to the call whose `!` is at this position of the text.
    pub fn call_in_body(&self, bang: usize) -> Option<usize> {
        match self {
            Self::Body(_) => Some(bang),
            Self::Piece { call, .. } => Some(*call),
            Self::Rules(_) => None,
        }
    }
}

/// Where a macro call is, which determines how its expansion is parsed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CallPosition {
    /// Among the statements of a block.
    Statement,
    /// Among the items of a `mod`.
    Module,
    Impl,
    Trait,
    Extern,
}

#[derive(Clone)]
pub enum GeneratedItem {
    Item(syn::Item),
    Impl(syn::ImplItem),
    Trait(syn::TraitItem),
    Extern(syn::ForeignItem),
}

impl GeneratedItem {
    /// The macro call that it is.
    fn call(&self) -> Option<&syn::Macro> {
        match self {
            Self::Item(syn::Item::Macro(item)) if item.ident.is_none() => Some(&item.mac),
            Self::Impl(syn::ImplItem::Macro(item)) => Some(&item.mac),
            Self::Trait(syn::TraitItem::Macro(item)) => Some(&item.mac),
            Self::Extern(syn::ForeignItem::Macro(item)) => Some(&item.mac),
            _ => None,
        }
    }
}

/// What a macro call declares around it.
#[derive(Default)]
pub struct GeneratedItems {
    /// Each with the text that it is in. A macro call among them is one of a macro that neither the
    /// body nor the program defines, such as `thread_local!`.
    pub items: Vec<(GeneratedItem, CodeText)>,
    pub unexpanded: Vec<UnexpandedCall>,
}

/// A call that cannot be expanded, in the place of an item: the call itself, or one that its code
/// leads to.
#[derive(Debug, Clone)]
pub struct UnexpandedCall {
    pub name: String,
    /// The macro of the call in the body, if this call is in its expansion.
    pub expanded_from: Option<String>,
    pub why: NotExpanded,
    /// Whether the scope or the path determines the macro.
    pub is_certain: bool,
    /// The names that an item in its expansion may have.
    pub names: BTreeSet<String>,
}

/// The items that a call in `text` declares in the scope around it.
pub fn generated_at(call: &syn::Macro, position: CallPosition, text: &CodeText) -> GeneratedItems {
    let mut reader = Reader {
        position,
        is_certain: true,
        followed: BTreeSet::new(),
        found: GeneratedItems::default(),
    };
    reader.call(call, text);
    reader.found
}

/// The position of the `!` of a call.
pub fn bang_of(call: &syn::Macro) -> usize {
    call.bang_token.span.byte_range().start
}

struct Reader {
    position: CallPosition,
    /// Whether the macro of the call in the body is certain: if not, nothing in its code is.
    is_certain: bool,
    /// The pieces read so far: a macro that calls itself leads back to one of them.
    followed: BTreeSet<usize>,
    found: GeneratedItems,
}

impl Reader {
    /// Returns whether the body or the program defines the macro of the call.
    fn call(&mut self, call: &syn::Macro, text: &CodeText) -> bool {
        let bang = bang_of(call);
        match text {
            CodeText::Body(calls) => {
                let Some(called) = calls.at(bang) else {
                    return false;
                };
                self.is_certain = called.is_certain;
                match &called.code {
                    CodeOfCall::Expanded(expansion) => {
                        self.piece(bang, expansion, expansion.outermost().0);
                    }
                    CodeOfCall::Rules(missing) => {
                        self.unexpanded(&called.definition, None, missing.clone());
                    }
                    CodeOfCall::Left => {}
                }
            }
            CodeText::Piece {
                call,
                expansion,
                number,
            } => match expansion.piece(*number).called(bang) {
                Some(Called::Piece { number, .. }) => self.piece(*call, expansion, *number),
                Some(Called::Rules {
                    definition,
                    missing,
                    ..
                }) => self.unexpanded(definition, Some(expansion), missing.clone()),
                Some(Called::NotCode) | None => return false,
            },
            CodeText::Rules(_) => return false,
        }
        true
    }

    fn piece(&mut self, call: usize, expansion: &Rc<Expansion>, number: usize) {
        if !self.followed.insert(number) {
            return;
        }
        let piece = expansion.piece(number);
        let Some(items) = items_of(piece, self.position) else {
            let missing = Missing {
                why: NotExpanded::Syntax,
                is_certain: true,
                names: expansion.names_declared(number),
            };
            let from = (number != expansion.outermost().0).then_some(expansion);
            self.unexpanded(&piece.definition, from, missing);
            return;
        };
        let text = CodeText::Piece {
            call,
            expansion: Rc::clone(expansion),
            number,
        };
        for item in items {
            let is_followed = item.call().is_some_and(|call| self.call(call, &text));
            if !is_followed {
                self.found.items.push((item, text.clone()));
            }
        }
    }

    /// `from` is the expansion that has the call.
    fn unexpanded(
        &mut self,
        definition: &Definition,
        from: Option<&Rc<Expansion>>,
        missing: Missing,
    ) {
        let outermost = from.map(|from| from.piece(from.outermost().0));
        self.found.unexpanded.push(UnexpandedCall {
            name: definition.name().to_string(),
            expanded_from: outermost.map(|piece| piece.definition.name().to_string()),
            why: missing.why,
            is_certain: self.is_certain && missing.is_certain,
            names: missing.names,
        });
    }
}

/// The items, or the members, and the macro calls in their place that a piece consists of
/// (`None`: it cannot be parsed).
pub fn items_of(piece: &Piece, position: CallPosition) -> Option<Vec<GeneratedItem>> {
    let all = |to_item: fn(TokenStream) -> syn::Result<Vec<GeneratedItem>>| {
        // The code is in a `{ .. }`.
        match piece.code.clone().into_iter().next()? {
            TokenTree::Group(code) => to_item(code.stream()).ok(),
            _ => None,
        }
    };
    match position {
        CallPosition::Statement => {
            let stmts = piece.block()?.stmts.iter();
            Some(stmts.filter_map(item_of_statement).collect())
        }
        CallPosition::Module => all(|code| members(code, GeneratedItem::Item)),
        CallPosition::Impl => all(|code| members(code, GeneratedItem::Impl)),
        CallPosition::Trait => all(|code| members(code, GeneratedItem::Trait)),
        CallPosition::Extern => all(|code| members(code, GeneratedItem::Extern)),
    }
}

fn members<T: syn::parse::Parse>(
    code: TokenStream,
    to_item: fn(T) -> GeneratedItem,
) -> syn::Result<Vec<GeneratedItem>> {
    let all = syn::parse::Parser::parse2(parse_all::<T>, code)?;
    Ok(all.into_iter().map(to_item).collect())
}

fn item_of_statement(stmt: &Stmt) -> Option<GeneratedItem> {
    let of_call = |attrs: &[syn::Attribute], mac: &syn::Macro, semi_token| {
        Some(GeneratedItem::Item(syn::Item::Macro(syn::ItemMacro {
            attrs: attrs.to_vec(),
            ident: None,
            mac: mac.clone(),
            semi_token,
        })))
    };
    match stmt {
        Stmt::Item(item) => Some(GeneratedItem::Item(item.clone())),
        Stmt::Macro(call) => of_call(&call.attrs, &call.mac, call.semi_token),
        // The last one, without a `;`: as the whole code is in the place of a statement, so is it.
        Stmt::Expr(syn::Expr::Macro(call), None) => of_call(&call.attrs, &call.mac, None),
        Stmt::Expr(..) | Stmt::Local(_) => None,
    }
}

/// The calls in a body whose items are not known, each with its line in the text of the body: at
/// most one for each call written there.
///
/// Not among them are a call that generates no item as far as its macro shows it, one of a macro
/// that may be of another crate, and one that is expanded in every configuration.
pub fn unexpanded_in(body: &syn::Block, text: &CodeText) -> Vec<(UnexpandedCall, usize)> {
    if matches!(text, CodeText::Body(calls) if calls.is_empty()) {
        return Vec::new();
    }
    let mut calls = UnexpandedCalls {
        text: text.clone(),
        line: None,
        read: BTreeSet::new(),
        reported: BTreeSet::new(),
        found: Vec::new(),
    };
    calls.visit_block(body);
    calls.found
}

/// Reads a body, and the code that the calls in it generate: a call may also be in a block there.
struct UnexpandedCalls {
    text: CodeText,
    /// The line of the call in the body, in the code that it generates.
    line: Option<usize>,
    /// The pieces read so far, each with the call in the body.
    read: BTreeSet<(usize, usize)>,
    /// The calls in the body that are in `found`.
    reported: BTreeSet<usize>,
    found: Vec<(UnexpandedCall, usize)>,
}

impl UnexpandedCalls {
    fn add(&mut self, call: &syn::Macro, position: CallPosition) {
        let is_reported = |one: &UnexpandedCall| {
            one.is_certain && !one.names.is_empty() && one.why != NotExpanded::Configuration
        };
        let bang = bang_of(call);
        // It is read among the arguments as well.
        let is_of_args = match &self.text {
            CodeText::Piece {
                expansion, number, ..
            } => {
                let token = expansion.piece(*number).tokens.get(&bang);
                token.is_some_and(|token| token.written.origin.is_call_site())
            }
            CodeText::Body(_) | CodeText::Rules(_) => false,
        };
        let Some(outermost) = self.text.call_in_body(bang).filter(|_| !is_of_args) else {
            return;
        };
        let all = generated_at(call, position, &self.text).unexpanded;
        if let Some(first) = all.into_iter().find(is_reported)
            && self.reported.insert(outermost)
        {
            let line = self.line.unwrap_or(call.bang_token.span.start().line);
            self.found.push((first, line));
        }
    }

    /// Reads the code that a call generates, if a call in it cannot be expanded.
    fn generated(&mut self, call: &syn::Macro) {
        let bang = bang_of(call);
        let piece = match &self.text {
            CodeText::Body(calls) => match calls.at(bang) {
                Some(CallInBody {
                    code: CodeOfCall::Expanded(expansion),
                    is_certain: true,
                    ..
                }) if !expansion.is_complete() => {
                    Some((bang, Rc::clone(expansion), expansion.outermost().0))
                }
                _ => None,
            },
            CodeText::Piece {
                call,
                expansion,
                number,
            } => match expansion.piece(*number).called(bang) {
                Some(Called::Piece { number, .. }) => Some((*call, Rc::clone(expansion), *number)),
                Some(Called::Rules { .. } | Called::NotCode) | None => None,
            },
            CodeText::Rules(_) => None,
        };
        let Some((call_in_body, expansion, number)) = piece else {
            return;
        };
        if !self.read.insert((call_in_body, number)) {
            return;
        }
        let line = self.line;
        self.line = line.or(Some(call.bang_token.span.start().line));
        let text = CodeText::Piece {
            call: call_in_body,
            expansion: Rc::clone(&expansion),
            number,
        };
        let text = std::mem::replace(&mut self.text, text);
        for block in expansion.piece(number).blocks() {
            self.visit_block(block);
        }
        self.text = text;
        self.line = line;
    }
}

impl<'ast> Visit<'ast> for UnexpandedCalls {
    fn visit_stmt_macro(&mut self, call: &'ast syn::StmtMacro) {
        self.add(&call.mac, CallPosition::Statement);
        visit::visit_stmt_macro(self, call);
    }

    fn visit_item_macro(&mut self, item: &'ast syn::ItemMacro) {
        // The rules of a `macro_rules!` are code only where it is called.
        if item.ident.is_none() {
            self.add(&item.mac, CallPosition::Module);
            visit::visit_item_macro(self, item);
        }
    }

    fn visit_impl_item_macro(&mut self, item: &'ast syn::ImplItemMacro) {
        self.add(&item.mac, CallPosition::Impl);
        visit::visit_impl_item_macro(self, item);
    }

    fn visit_trait_item_macro(&mut self, item: &'ast syn::TraitItemMacro) {
        self.add(&item.mac, CallPosition::Trait);
        visit::visit_trait_item_macro(self, item);
    }

    fn visit_foreign_item_macro(&mut self, item: &'ast syn::ForeignItemMacro) {
        self.add(&item.mac, CallPosition::Extern);
        visit::visit_foreign_item_macro(self, item);
    }

    /// The blocks in the arguments, and the code that it generates.
    fn visit_macro(&mut self, call: &'ast syn::Macro) {
        if names_of(&call.path)
            .last()
            .is_some_and(|name| is_quote(name))
        {
            return;
        }
        let mut blocks = Vec::new();
        take_blocks(call.tokens.clone(), &mut blocks);
        for block in &blocks {
            self.visit_block(block);
        }
        self.generated(call);
    }
}

#[cfg(test)]
mod tests {
    use crate::domain::code::RsfxCode;
    use crate::domain::effect_check::check_effects;
    use crate::domain::parser::parse_program;

    /// It is expanded in the configurations.
    #[test]
    fn a_call_that_depends_on_the_configuration_is_no_warning() {
        let warnings = |rules: &str| {
            let program = parse_program(&format!(
                "macro_rules! d {{ {rules} }}\nfn f() {{ d!(); }}\n"
            ));
            let found = check_effects(&program.unwrap()).into_iter();
            found.filter(|one| one.code == RsfxCode::W0408).count()
        };
        assert_eq!(warnings("() => { #[cfg(a)] fn go() {} };"), 0);
        assert_eq!(warnings("(one) => { fn go() {} };"), 1);
    }
}
