//! In [`flow`](super): whether the value can be moved out where it is taken apart, and the edits
//! that hold its parts.

use super::patterns::member_name;
use super::variables::root_name;
use super::{Frame, Home, Moves, Part, Root, Site, TAKEN, Walk};
use crate::domain::symbols::{ARRAY, FieldsOf, Ty};
use crate::domain::types::{Copies, copies};
use crate::domain::word::Word;
use std::ops::Range;
use syn::Expr;
use syn::spanned::Spanned;

/// The code that runs where a pattern matched, by its position in the body as written: it gets the
/// statements that destructure a moved value.
pub(super) enum Matched {
    /// They are inserted here.
    At(usize),
    /// It is an expression, and gets a block around it.
    Expr(Range<usize>),
}

impl<'a> Walk<'a> {
    /// Whether Rust allows moving a value out of the place `expr`. It does not allow a move out of
    /// a `static`, from behind a pointer other than a `Box`, out of a type that has an `impl
    /// Drop`, or, in the guard of an arm, out of a binding of the arm. (A `const` is a new value
    /// each time.) Whether the value itself is a reference is told by its type.
    pub(super) fn can_move_from(&self, expr: &Expr) -> Moves {
        match expr {
            Expr::Path(path) => {
                let name = path.path.get_ident();
                match name.and_then(|name| self.root(name)) {
                    None => return Moves::Refused,
                    Some(Root::Var(var)) if self.is_guarded(var) => return Moves::Refused,
                    Some(_) => {}
                }
                match self.type_in_place(expr) {
                    Some(ty) if self.is_concrete_type(&ty) => Moves::Taken,
                    _ => Moves::Unknown,
                }
            }
            Expr::Paren(inner) => self.can_move_from(&inner.expr),
            Expr::Field(field) => {
                let of = self.type_in_place(&field.base);
                let member = member_name(&field.member);
                let step = of.map_or(Moves::Unknown, |of| self.can_move_field(&of, &member));
                step.min(self.can_move_from(&field.base))
            }
            Expr::Unary(inner) if matches!(inner.op, syn::UnOp::Deref(_)) => {
                let step = match self.type_in_place(&inner.expr) {
                    Some(ty) if ty.std_key() == "Box" && !ty.by_ref => Moves::Taken,
                    Some(ty) if self.is_concrete_type(&ty) || is_pointer(ty.std_key()) => {
                        Moves::Refused
                    }
                    _ => Moves::Unknown,
                };
                step.min(self.can_move_from(&inner.expr))
            }
            _ => Moves::Refused,
        }
    }

    /// The same for the field `field` of a value of `of`.
    pub(super) fn can_move_field(&self, of: &Ty, field: &Word) -> Moves {
        if of.by_ref {
            return Moves::Refused;
        }
        if of.is_tuple() {
            return Moves::Taken;
        }
        match of.std_key() {
            "Box" => match of.args.first() {
                Some(inner) => self.can_move_field(inner, field),
                None => Moves::Unknown,
            },
            _ if self.symbols.is_struct(&of.type_ref()) => {
                let name = FieldsOf::of_struct(&of.type_ref());
                // A struct without the field is a pointer to one that has it.
                let has_field = self.symbols.fields_of(&name).iter().any(|one| one == field);
                if has_field && !self.symbols.has_drop(&of.type_ref()) {
                    Moves::Taken
                } else {
                    Moves::Refused
                }
            }
            name if is_pointer(name) => Moves::Refused,
            _ => Moves::Unknown,
        }
    }

    /// Whether a type is certainly the type its name denotes. A type parameter, a trait or a type
    /// of another crate may denote another type.
    fn is_concrete_type(&self, ty: &Ty) -> bool {
        ty.by_ref
            || ty.is_tuple()
            || ty.is_wrapper()
            || matches!(ty.std_key(), "Box" | ARRAY)
            || self.symbols.is_program_type(ty)
    }

    /// The type of the value at a place, without walking the expression again.
    pub(super) fn type_in_place(&self, expr: &Expr) -> Option<Ty> {
        let told = match expr {
            Expr::Paren(inner) => return self.type_in_place(&inner.expr),
            Expr::Path(path) => path
                .path
                .get_ident()
                .and_then(|name| match self.root(name)? {
                    Root::Var(idx) => self.state.vars[idx].ty.clone(),
                    Root::Param(_, ty) => ty.cloned(),
                }),
            Expr::Field(field) => self.type_in_place(&field.base).and_then(|mut base| {
                while base.std_key() == "Box"
                    && let Some(inner) = base.args.first()
                {
                    let mut inner = inner.clone();
                    inner.by_ref |= base.by_ref;
                    base = inner;
                }
                self.field_of(&base, &member_name(&field.member))
            }),
            Expr::Unary(inner) if matches!(inner.op, syn::UnOp::Deref(_)) => self
                .type_in_place(&inner.expr)
                .filter(|ty| ty.std_key() == "Box")
                .and_then(|ty| ty.args.first().cloned()),
            _ => None,
        };
        let told = told
            .filter(Ty::is_known)
            .or_else(|| self.text.types.expr(expr).cloned());
        told.map(|ty| match &self.owner_type {
            Some(owner) => ty.replace_self(owner),
            None => ty,
        })
    }

    /// Where to hold the values that `sites` move out of `expr`: in a variable declared before a
    /// statement of the block that declares the source variable, so that they are dropped at the
    /// same time as before. If no variable can hold them that long, they are moved only if the
    /// difference cannot be observed.
    pub(super) fn home_of(&self, expr: &Expr, sites: &[Site<'_>]) -> Home {
        // Where that variable lives. A parameter of the function has no scope but its body.
        let scope = match root_name(expr).and_then(|name| self.root(name)) {
            Some(Root::Var(var)) => self
                .frames
                .iter()
                .rposition(|frame| frame.base().is_some_and(|base| base <= var)),
            Some(Root::Param(inner, _)) => Some(inner.frame),
            None => return Home::Stays,
        };
        let barrier = self
            .frames
            .iter()
            .rposition(|frame| matches!(frame, Frame::Again | Frame::Bare));
        // Declared outside code that may run more than once: held for one run of that code.
        let beyond = barrier.filter(|barrier| scope.is_none_or(|at| at < *barrier));
        let from = beyond.or(scope).unwrap_or(0);
        let mut inside = self.frames.iter().skip(from);
        // The names of a pattern belong to no block: the following block where they are in scope
        // is used.
        let block = inside.find_map(|frame| match frame {
            Frame::Block { statement, .. } => Some(*statement),
            _ => None,
        });
        let around = self.frames.get(from);
        let home = match block {
            Some(statement) if !matches!(around, Some(Frame::Bare)) => match statement {
                Some(statement) => Home::Before(statement),
                None => return Home::Stays,
            },
            _ => Home::InBody,
        };
        let is_as_long = beyond.is_none()
            && matches!(home, Home::Before(_))
            && !matches!(around, Some(Frame::Scope { in_body: false, .. }));
        if is_as_long || sites.iter().all(|site| self.drop_is_unobservable(site)) {
            home
        } else {
            Home::Stays
        }
    }

    /// Whether nobody can observe when the value that a struct pattern takes is dropped: no name
    /// refers to it, and dropping it drops nothing.
    fn drop_is_unobservable(&self, site: &Site<'_>) -> bool {
        let mut bound = Vec::new();
        self.bindings(site.pat, None, &mut bound);
        let of = FieldsOf::of_struct(&site.of);
        let is_copied = |field: &Word| {
            let ty = self.symbols.field_decl(&of, field);
            ty.is_some_and(|ty| copies(ty) == Copies::Yes)
        };
        bound.iter().all(|one| one.name.by_ref.is_none())
            && !self.symbols.has_drop(&site.of)
            && self.symbols.fields_of(&of).iter().all(is_copied)
    }

    /// Writes the edits that make each part bind its value by move.
    fn receive(&mut self, parts: &[Part]) {
        for part in parts {
            let number = part.number;
            for &at in &part.at {
                self.moves
                    .insert((at, at, number), format!("{TAKEN}{number} @ "));
            }
            for (range, text) in &part.blanks {
                self.moves
                    .insert((range.start, range.end, number), text.clone());
            }
        }
    }

    /// Declares the variable that holds a part, before the statement that starts at `at`.
    fn hold(&mut self, part: &Part, at: usize) {
        let number = part.number;
        let held = format!("{}let {HELD}{number}; ", self.cfg_at(at));
        self.moves.insert((at, at, number), held);
    }

    /// The `#[cfg(..)]`s of the statement that starts at `at`.
    pub(super) fn cfg_at(&self, at: usize) -> &str {
        self.cfgs.get(&at).map_or("", String::as_str)
    }

    /// Returns the statements that destructure a part again, after the binding that received it.
    fn destructuring(&mut self, part: &Part, home: Home) -> String {
        let number = part.number;
        match home {
            Home::Before(statement) => {
                self.hold(part, statement);
                let bound = bound_from(part, &format!("{HELD}{number}"));
                format!("{HELD}{number} = {TAKEN}{number}; {bound}")
            }
            Home::InBody | Home::Stays => bound_from(part, &format!("{TAKEN}{number}")),
        }
    }

    /// Those statements for all parts, to insert at the start of the code that runs where their
    /// pattern matched.
    fn at_start(&mut self, parts: &[Part]) -> String {
        let all = parts.iter().map(|part| self.destructuring(part, part.home));
        all.collect()
    }

    /// Where a statement can be inserted at the start of a block, in the body as written.
    pub(super) fn written_start_of(&self, block: &syn::Block) -> Option<usize> {
        let brace = block.brace_token.span.open().byte_range().start;
        let map = &self.text.code().map;
        map.written_block_start(brace, start_of(block))
    }

    /// The code that runs where the pattern of an arm with this body matched.
    pub(super) fn matched_in_arm(&self, body: &Expr) -> Option<Matched> {
        match body {
            Expr::Block(inner) => self.written_start_of(&inner.block).map(Matched::At),
            _ => {
                let written = self.text.code().map.written_code(&body.span().byte_range());
                written.map(Matched::Expr)
            }
        }
    }

    /// Edits for the parts of an arm's pattern, where `body` is the arm's body.
    pub(super) fn destructure_in_arm(&mut self, parts: &[Part], body: &Matched) {
        let Some(number) = parts.first().map(|part| part.number) else {
            return;
        };
        self.receive(parts);
        let text = self.at_start(parts);
        if text.is_empty() {
            return;
        }
        match body {
            Matched::At(at) => {
                self.moves.insert((*at, *at, number), text);
            }
            Matched::Expr(at) => {
                self.moves
                    .insert((at.start, at.start, number), format!("{{ {text}"));
                self.moves
                    .insert((at.end, at.end, number), " }".to_string());
            }
        }
    }

    /// Edits for the parts of the pattern of a condition (`let P = scrutinee`). More conditions may
    /// follow: then `then` is the end of this one, and else the start of the code that runs.
    pub(super) fn destructure_in_condition(&mut self, parts: &[Part], then: usize, has_more: bool) {
        let Some(number) = parts.first().map(|part| part.number) else {
            return;
        };
        self.receive(parts);
        if !has_more {
            let text = self.at_start(parts);
            if !text.is_empty() {
                self.moves.insert((then, then, number), text);
            }
            return;
        }
        // The following conditions may use the names, so bind them after this condition.
        let mut behind = String::new();
        for part in parts {
            let number = part.number;
            let from = match part.home {
                Home::Before(statement) => {
                    self.hold(part, statement);
                    behind.push_str(&format!(" && {{ {HELD}{number} = {TAKEN}{number}; true }}"));
                    format!("{HELD}{number}")
                }
                Home::InBody | Home::Stays => format!("{TAKEN}{number}"),
            };
            if let Some(pattern) = &part.pattern {
                behind.push_str(&format!(" && let {pattern} = {from}"));
            }
        }
        self.moves.insert((then, then, number), behind);
    }

    /// Edits for the parts of the pattern of a `let`, which ends at `at` in the body as written.
    pub(super) fn destructure_in_let(&mut self, parts: &[Part], local: &syn::Local, at: usize) {
        self.receive(parts);
        let own = self
            .text
            .code()
            .map
            .written_start(local.span().byte_range().start);
        for part in parts {
            let number = part.number;
            let home = match part.home {
                // The binding that receives it is already a variable of that block.
                Home::Before(statement) if Some(statement) == own => Home::InBody,
                home => home,
            };
            let text = self.destructuring(part, home);
            if !text.is_empty() {
                self.moves
                    .insert((at, at, number), format!(" {}", text.trim_end()));
            }
        }
    }
}

/// The variable of a block that holds what an inner pattern moved into an enclosing one.
const HELD: &str = "__rsfx_held";

/// The statement in which `P` binds its names from `from`, which holds the moved value.
fn bound_from(part: &Part, from: &str) -> String {
    match &part.pattern {
        None => String::new(),
        // It matched this value before the names were moved out of it.
        Some(pattern) if part.can_fail => {
            format!("let {pattern} = {from} else {{ ::core::unreachable!() }}; ")
        }
        Some(pattern) => format!("let {pattern} = {from}; "),
    }
}

/// Where a statement can be inserted at the start of a block.
fn start_of(block: &syn::Block) -> usize {
    match block.stmts.first() {
        Some(first) => first.span().byte_range().start,
        None => block.brace_token.span.close().byte_range().start,
    }
}

/// A pointer or a guard of the standard library that no value can be moved out of.
fn is_pointer(name: &str) -> bool {
    matches!(
        name,
        "Rc" | "Arc"
            | "Ref"
            | "RefMut"
            | "MutexGuard"
            | "RwLockReadGuard"
            | "RwLockWriteGuard"
            | "Cow"
            | "Pin"
            | "ManuallyDrop"
            | "LazyCell"
            | "LazyLock"
    )
}
