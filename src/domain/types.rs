//! What methods in a body are called on, as far as it can be told without the compiler: through
//! patterns, closures, iterators and the containers of the standard library.
//!
//! The checks of effects and linear values have a reading of their own (`flow`), which stops
//! where a container begins, and asks this one where linear values may be. This one only answers
//! what a type is, and `None` is an answer.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use proc_macro2::Span;
use syn::spanned::Spanned;
use syn::{Expr, Pat, Stmt};

use crate::domain::ast::FnDecl;
use crate::domain::body::parse_body;
use crate::domain::flow::{Matches, macro_args, matches_args};
use crate::domain::no_alloc::uses_and_names;
use crate::domain::pattern::is_plain;
use crate::domain::symbols::{
    ARRAY, Found, Home, Imports, Placed, Receiver, SLICE, Symbols, Ty, names_of, names_of_expr,
    params_of,
};

/// What the functions of the program give back.
pub trait Returns {
    fn of_path(
        &self,
        found: &[Found],
        owner: Option<&str>,
        bounds: &HashMap<String, Ty>,
    ) -> Option<Ty>;
    fn of_method(&self, on: &Ty, name: &str) -> Option<Ty>;
}

/// Where a body stands.
struct Place<'a> {
    func: &'a FnDecl,
    module: &'a str,
    owner: Option<&'a str>,
    owner_home: &'a Home,
    uses: &'a Imports,
    /// The trait each type parameter is bound by.
    bounds: &'a HashMap<String, Ty>,
}

/// The types in a body, as far as they can be told.
#[derive(Default)]
pub struct Reading {
    /// Of what each method is called on, by the place of the method's name.
    pub receivers: BTreeMap<usize, Ty>,
    exprs: HashMap<(usize, usize), Ty>,
    pats: HashMap<(usize, usize), Ty>,
}

impl Reading {
    pub fn expr(&self, span: Span) -> Option<&Ty> {
        self.exprs.get(&at(span))
    }

    /// Of the value a pattern is held against.
    pub fn pat(&self, span: Span) -> Option<&Ty> {
        self.pats.get(&at(span))
    }
}

fn at(span: Span) -> (usize, usize) {
    let range = span.byte_range();
    (range.start, range.end)
}

/// What the `use`s in a body bring in.
pub fn uses_in(func: &FnDecl) -> Imports {
    let mut uses = Imports::default();
    // A body that cannot be read is said elsewhere.
    if let Ok(tokens) = func.body.parse() {
        uses_and_names(tokens, &mut uses, &mut BTreeSet::new());
    }
    uses
}

/// The types in a piece of code of the program, which has these `use`s of its own.
pub fn read_placed(
    placed: &Placed<'_>,
    uses: &Imports,
    symbols: &Symbols,
    returns: &dyn Returns,
) -> Reading {
    let mut bounds = placed.bounds.clone();
    bounds.extend(params_of(&placed.func).bounds);
    let place = Place {
        func: &placed.func,
        module: &placed.module,
        owner: placed.owner.as_deref(),
        owner_home: &placed.owner_home,
        uses,
        bounds: &bounds,
    };
    read(place, symbols, returns)
}

fn read(place: Place<'_>, symbols: &Symbols, returns: &dyn Returns) -> Reading {
    // A body that cannot be read is said elsewhere.
    let Ok(body) = parse_body(&place.func.body, place.func.body_span.line) else {
        return Reading::default();
    };
    let params = params_of(place.func);
    let mut reader = Reader {
        place,
        symbols,
        returns,
        vars: Vec::new(),
        reading: Reading::default(),
    };
    if let (Some(owner), true) = (reader.place.owner, params.receiver != Receiver::None) {
        let ty = Ty::named(owner).at(reader.place.owner_home.clone());
        let ty = if params.receiver == Receiver::Ref {
            ty.referenced()
        } else {
            ty
        };
        reader.vars.push(("self".to_string(), Some(ty)));
    }
    for param in &params.typed {
        let ty = reader.written(&param.ty);
        reader.bind(&param.pat, ty);
    }
    reader.block(&body.block);
    reader.reading
}

/// An iterator over what stands in its one argument.
pub const ITERATOR: &str = "{iterator}";
/// `a..b`, which the program may have a type of the name of.
pub const RANGE: &str = "{range}";
/// What `collect` gives where nothing says what it is.
pub const COLLECTED: &str = "{collected}";

/// Whether the values of a type are `Copy`, as far as the type shows by itself.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Copies {
    Yes,
    No,
    Unknown,
}

/// The types that are surely `Copy`: the plain ones, `&T`, `PhantomData<..>` and tuples of these.
pub fn copies(ty: &syn::Type) -> Copies {
    match ty {
        syn::Type::Reference(inner) if inner.mutability.is_some() => Copies::No,
        syn::Type::Reference(_) => Copies::Yes,
        syn::Type::Paren(inner) => copies(&inner.elem),
        syn::Type::Group(inner) => copies(&inner.elem),
        syn::Type::Tuple(tuple) => {
            let parts = tuple.elems.iter().map(copies);
            parts.fold(Copies::Yes, |all, part| match (all, part) {
                (Copies::No, _) | (_, Copies::No) => Copies::No,
                (Copies::Yes, Copies::Yes) => Copies::Yes,
                _ => Copies::Unknown,
            })
        }
        syn::Type::Path(path) if path.qself.is_none() => {
            let is_plain = path.path.get_ident().is_some_and(|name| {
                matches!(
                    name.to_string().as_str(),
                    "bool"
                        | "char"
                        | "u8"
                        | "u16"
                        | "u32"
                        | "u64"
                        | "u128"
                        | "usize"
                        | "i8"
                        | "i16"
                        | "i32"
                        | "i64"
                        | "i128"
                        | "isize"
                        | "f32"
                        | "f64"
                )
            });
            let last = path.path.segments.last();
            if is_plain || last.is_some_and(|last| last.ident == "PhantomData") {
                Copies::Yes
            } else {
                Copies::Unknown
            }
        }
        _ => Copies::Unknown,
    }
}

struct Reader<'a> {
    place: Place<'a>,
    symbols: &'a Symbols,
    returns: &'a dyn Returns,
    vars: Vec<(String, Option<Ty>)>,
    reading: Reading,
}

fn known(ty: Option<Ty>) -> Option<Ty> {
    ty.filter(|ty| ty.is_known() && ty.name != COLLECTED)
}

fn some(ty: Option<Ty>) -> Option<Ty> {
    Some(Ty::with("Option", vec![ty.unwrap_or_else(Ty::unknown)]))
}

fn each(ty: Option<Ty>) -> Option<Ty> {
    Some(Ty::with(ITERATOR, vec![ty.unwrap_or_else(Ty::unknown)]))
}

fn arg(ty: &Ty, at: usize) -> Option<Ty> {
    known(ty.args.get(at).cloned())
}

/// Whether it holds any number of values of its arguments.
pub fn is_container(name: &str) -> bool {
    is_row(name) || is_set(name) || is_map(name) || is_iterator(name) || name == COLLECTED
}

pub fn is_iterator(name: &str) -> bool {
    matches!(name, ITERATOR | "Iterator" | "IntoIterator")
}

pub fn is_map(name: &str) -> bool {
    matches!(name, "HashMap" | "BTreeMap")
}

fn is_row(name: &str) -> bool {
    matches!(name, "Vec" | "VecDeque" | "BinaryHeap" | "LinkedList")
        || name == SLICE
        || name == ARRAY
}

fn is_set(name: &str) -> bool {
    matches!(name, "HashSet" | "BTreeSet")
}

/// What stands in a container, where it stands there: a map holds pairs.
fn held(ty: &Ty, by_ref: bool) -> Option<Ty> {
    let lend = |ty: Ty| if by_ref { ty.referenced() } else { ty };
    if is_map(&ty.name) {
        let parts = [0, 1].map(|at| arg(ty, at).map(lend));
        return Some(Ty::tuple(parts.into()));
    }
    let has = is_row(&ty.name)
        || ty.name == COLLECTED
        || is_set(&ty.name)
        || matches!(ty.name.as_str(), "Option" | "Result");
    if has { arg(ty, 0).map(lend) } else { None }
}

/// What `for` takes out of a value, and `into_iter`.
pub fn round(ty: &Ty) -> Option<Ty> {
    let ty = ty.pointee();
    match ty.name.as_str() {
        ITERATOR | RANGE | "Iterator" | "IntoIterator" => arg(ty, 0),
        _ => held(ty, ty.by_ref),
    }
}

/// With `*` before it.
fn behind(ty: Ty) -> Ty {
    if !ty.by_ref && matches!(ty.name.as_str(), "Box" | "Rc" | "Arc") {
        return arg(&ty, 0).unwrap_or_else(Ty::unknown);
    }
    ty.owned()
}

/// What `as_deref` reaches.
fn deref(ty: Ty) -> Ty {
    match ty.name.as_str() {
        "String" => Ty::named("str"),
        "Vec" => Ty::with(SLICE, ty.args),
        "Box" | "Rc" | "Arc" => arg(&ty, 0).unwrap_or_else(Ty::unknown),
        _ => ty,
    }
    .referenced()
}

/// What a clone, or `to_owned`, of it is.
fn made_own(ty: Ty) -> Ty {
    match ty.name.as_str() {
        "str" => Ty::named("String"),
        SLICE => Ty::with("Vec", ty.args),
        _ => ty.owned(),
    }
}

/// `said`, with what it leaves open (`Vec<_>`) taken from what is there.
fn filled(said: Ty, got: Option<Ty>) -> Ty {
    let Some(got) = got else { return said };
    if got.name == COLLECTED {
        let Some(item) = arg(&got, 0) else {
            return said;
        };
        // `collect::<Result<Vec<_>, _>>()`
        if said.is_wrapper() && item.name == said.name {
            let mut parts = item.args.into_iter();
            let all = Ty::with(COLLECTED, vec![parts.next().unwrap_or_else(Ty::unknown)]);
            let got = Ty::with(&said.name, std::iter::once(all).chain(parts).collect());
            return filled(said, Some(got));
        }
        let parts = if is_map(&said.name) && item.is_tuple() {
            item.args
        } else if is_row(&said.name) || is_set(&said.name) {
            vec![item]
        } else {
            return said;
        };
        let args = said.args.iter().enumerate();
        let args = args.map(|(at, arg)| match parts.get(at) {
            Some(part) if !arg.is_known() => part.clone(),
            _ => arg.clone(),
        });
        return Ty {
            args: args.collect(),
            ..said
        };
    }
    if !said.is_known() {
        return got;
    }
    if said.name == got.name && said.args.is_empty() {
        return Ty {
            by_ref: said.by_ref,
            home: match said.home {
                Home::Unknown => got.home,
                home => home,
            },
            ..got
        };
    }
    if said.name != got.name || said.args.len() != got.args.len() {
        return said;
    }
    let args = said.args.iter().cloned().zip(got.args);
    Ty {
        args: args.map(|(said, got)| filled(said, Some(got))).collect(),
        ..said
    }
}

/// What two ways that meet give.
fn either(one: Option<Ty>, other: Option<Ty>) -> Option<Ty> {
    match known(one) {
        Some(one) => Some(filled(one, other)),
        None => other,
    }
}

impl Reader<'_> {
    // ---- names ----

    fn expand(&self, names: &[String]) -> Vec<Found> {
        self.symbols
            .expand_with(names, self.place.module, self.place.uses)
    }

    /// A type as it is written here.
    fn written(&self, ty: &syn::Type) -> Option<Ty> {
        let mut ty = Ty::full(ty);
        self.find_homes(&mut ty);
        let ty = match self.place.owner {
            Some(owner) => ty.replace_self(owner),
            None => ty,
        };
        let ty = self.symbols.settle(ty, self.place.module);
        Some(self.bounded(ty))
    }

    /// The `use`s of the body, and `Self`, are known here alone.
    fn find_homes(&self, ty: &mut Ty) {
        let home = std::mem::take(&mut ty.home);
        ty.home = match &home {
            Home::Written(path) if path.as_slice() == ["Self"] => self.place.owner_home.clone(),
            _ => self
                .symbols
                .followed(home, self.place.module, self.place.uses),
        };
        ty.args.iter_mut().for_each(|arg| self.find_homes(arg));
    }

    /// Where the struct, or the enum of the variant, was declared that `names` led to (`shape`).
    fn home_of(&self, names: &[String], shape: &str, whole: Option<&Ty>) -> Home {
        let Place { module, uses, .. } = self.place;
        let own = |path: &[String], module: &str, uses: &Imports| {
            if path == ["Self"] {
                self.place.owner_home.clone()
            } else {
                self.symbols.home_of(path, module, uses)
            }
        };
        let Some((name, _)) = shape.split_once("::") else {
            return own(names, module, uses);
        };
        if let Some(whole) = whole.filter(|whole| whole.name == name) {
            return whole.home.clone();
        }
        let found = self.expand(names);
        let found = found.iter().find(|found| found.path.len() > 1);
        found.map_or(Home::Unknown, |found| {
            let of = &found.path[..found.path.len() - 1];
            own(of, &found.module, &Imports::default())
        })
    }

    /// A value of the struct, or of the enum of the variant, that a path names.
    fn made(&self, names: &[String]) -> Option<Ty> {
        let shape = self.shape(names, None)?;
        let name = shape.split("::").next()?;
        Some(Ty::named(name).at(self.home_of(names, &shape, None)))
    }

    /// What was looked up by the name of a type of this home.
    fn by_name_of(&self, home: &Home, ty: Option<Ty>) -> Option<Ty> {
        if self.symbols.is_only_one(home) {
            ty
        } else {
            ty.map(Ty::of_any_home)
        }
    }

    /// Of a type parameter, what is known is its bound.
    fn bounded(&self, mut ty: Ty) -> Ty {
        if let Some(bound) = self.place.bounds.get(&ty.name) {
            let bound = self.symbols.settle(bound.clone(), self.place.module);
            (ty.name, ty.also, ty.home) = (bound.name, bound.also, bound.home);
        }
        ty.args = ty.args.into_iter().map(|arg| self.bounded(arg)).collect();
        ty
    }

    /// The struct or the variant (`Enum::Variant`) a path names.
    fn shape(&self, names: &[String], whole: Option<&Ty>) -> Option<String> {
        let last = names.last()?;
        if let Some(whole) = whole.filter(|whole| self.symbols.has_variant(&whole.name, last)) {
            return Some(format!("{}::{last}", whole.name));
        }
        let own = |name: &str| match self.place.owner {
            Some(owner) if name == "Self" => owner.to_string(),
            _ => name.to_string(),
        };
        self.expand(names)
            .iter()
            .find_map(|found| match found.path.as_slice() {
                [.., name, variant] if self.symbols.has_variant(&own(name), variant) => {
                    Some(format!("{}::{variant}", own(name)))
                }
                // A variant this enum is not known to have (another has its name) is no type.
                [.., of, _] if self.symbols.types.contains(&own(of)) => None,
                [.., name] if self.symbols.types.contains(&own(name)) => Some(own(name)),
                _ => None,
            })
    }

    // ---- patterns ----

    fn bind(&mut self, pat: &Pat, ty: Option<Ty>) {
        if let Some(ty) = ty.as_ref().filter(|ty| ty.is_known()) {
            self.reading.pats.insert(at(pat.span()), ty.clone());
        }
        let ty = known(ty);
        match pat {
            Pat::Ident(name) => {
                let is_value = name.ident == "None"
                    || ty.as_ref().is_some_and(|ty| {
                        self.symbols.has_variant(&ty.name, &name.ident.to_string())
                    })
                    || (is_plain(name)
                        && self
                            .symbols
                            .is_unit_struct(&self.expand(&[name.ident.to_string()])));
                if is_value {
                    return;
                }
                if let Some((_, inner)) = &name.subpat {
                    self.bind(inner, ty.clone());
                }
                let ty = ty.map(|ty| {
                    if name.by_ref.is_some() {
                        ty.referenced()
                    } else {
                        ty
                    }
                });
                self.vars.push((name.ident.to_string(), ty));
            }
            Pat::Type(typed) => {
                let said = self.written(&typed.ty).map(|said| filled(said, ty));
                self.bind(&typed.pat, said);
            }
            Pat::Paren(inner) => self.bind(&inner.pat, ty),
            Pat::Reference(inner) => self.bind(&inner.pat, ty.map(Ty::owned)),
            Pat::Or(cases) => cases
                .cases
                .iter()
                .for_each(|case| self.bind(case, ty.clone())),
            Pat::Tuple(parts) => {
                let whole = ty.filter(|ty| ty.is_tuple());
                let of = |at: usize| {
                    let whole = whole.as_ref()?;
                    let part = whole.args.get(at)?.clone();
                    Some(if whole.by_ref {
                        part.referenced()
                    } else {
                        part
                    })
                };
                let count = whole.as_ref().map_or(0, |whole| whole.args.len());
                self.row(parts.elems.iter().collect(), count, of);
            }
            Pat::TupleStruct(parts) => {
                let names = names_of(&parts.path);
                let last = names.last().map(String::as_str);
                if matches!(last, Some("Ok" | "Some" | "Err")) {
                    let whole = ty.filter(Ty::is_wrapper);
                    let at = usize::from(last == Some("Err"));
                    let part = whole.and_then(|ty| {
                        let part = arg(&ty, at)?;
                        Some(if ty.by_ref { part.referenced() } else { part })
                    });
                    parts
                        .elems
                        .iter()
                        .for_each(|inner| self.bind(inner, part.clone()));
                    return;
                }
                let shape = self.shape(&names, ty.as_ref()).unwrap_or_default();
                let symbols = self.symbols;
                let count = symbols.fields_of(&shape).len();
                let is_sure = symbols.is_only_one(&self.home_of(&names, &shape, ty.as_ref()));
                let of = |at: usize| {
                    let part = symbols.full_field(&shape, &at.to_string(), ty.as_ref());
                    part.map(|part| if is_sure { part } else { part.of_any_home() })
                };
                self.row(parts.elems.iter().collect(), count, of);
            }
            Pat::Struct(parts) => {
                let shape = self
                    .shape(&names_of(&parts.path), ty.as_ref())
                    .unwrap_or_default();
                let home = self.home_of(&names_of(&parts.path), &shape, ty.as_ref());
                for part in &parts.fields {
                    let member = member(&part.member);
                    let field = self.symbols.full_field(&shape, &member, ty.as_ref());
                    let field = self.by_name_of(&home, field);
                    self.bind(&part.pat, field);
                }
            }
            Pat::Slice(parts) => {
                let whole = ty.filter(|ty| is_row(&ty.name));
                let part = whole.as_ref().and_then(|ty| held(ty, ty.by_ref));
                for inner in &parts.elems {
                    match inner {
                        // `rest @ ..`
                        Pat::Ident(name) if name.subpat.is_some() => {
                            let rest = whole.clone().map(|ty| Ty {
                                name: SLICE.to_string(),
                                ..ty
                            });
                            self.vars.push((name.ident.to_string(), rest));
                        }
                        _ => self.bind(inner, part.clone()),
                    }
                }
            }
            _ => {}
        }
    }

    /// Parts in a row; what stands behind `..` is counted from the end.
    fn row(&mut self, parts: Vec<&Pat>, count: usize, of: impl Fn(usize) -> Option<Ty>) {
        let rest = parts.iter().position(|part| matches!(part, Pat::Rest(_)));
        for (idx, part) in parts.iter().enumerate() {
            let at = match rest {
                Some(rest) if idx > rest => (count + idx).saturating_sub(parts.len()),
                _ => idx,
            };
            self.bind(part, of(at));
        }
    }

    // ---- statements ----

    fn block(&mut self, block: &syn::Block) -> Option<Ty> {
        let base = self.vars.len();
        let mut last = None;
        for stmt in &block.stmts {
            last = None;
            match stmt {
                Stmt::Local(local) => {
                    let mut ty = None;
                    if let Some(init) = &local.init {
                        ty = self.expr(&init.expr);
                        if let Some((_, otherwise)) = &init.diverge {
                            self.expr(otherwise);
                        }
                    }
                    // Not `known`: the pattern may say what is collected.
                    match &local.pat {
                        Pat::Type(typed) => {
                            let said = self.written(&typed.ty).map(|said| filled(said, ty));
                            self.bind(&typed.pat, said);
                        }
                        pat => self.bind(pat, ty),
                    }
                }
                Stmt::Expr(expr, semi) => {
                    let ty = self.expr(expr);
                    last = ty.filter(|_| semi.is_none());
                }
                Stmt::Macro(call) => {
                    let ty = self.macro_call(&call.mac);
                    last = ty.filter(|_| call.semi_token.is_none());
                }
                Stmt::Item(syn::Item::Fn(item)) => {
                    let around = std::mem::take(&mut self.vars);
                    for input in &item.sig.inputs {
                        if let syn::FnArg::Typed(param) = input {
                            let ty = self.written(&param.ty);
                            self.bind(&param.pat, ty);
                        }
                    }
                    self.block(&item.block);
                    self.vars = around;
                }
                Stmt::Item(_) => {}
            }
        }
        self.vars.truncate(base);
        last
    }

    fn all<'e>(&mut self, exprs: impl IntoIterator<Item = &'e Expr>) -> Vec<Option<Ty>> {
        exprs.into_iter().map(|expr| self.expr(expr)).collect()
    }

    // ---- expressions ----

    /// The type of an expression. The names a condition gives stay, for who asked.
    fn expr(&mut self, expr: &Expr) -> Option<Ty> {
        let ty = self.type_of(expr);
        if let Some(ty) = ty.as_ref().filter(|ty| ty.is_known()) {
            self.reading.exprs.insert(at(expr.span()), ty.clone());
        }
        ty
    }

    fn type_of(&mut self, expr: &Expr) -> Option<Ty> {
        match expr {
            Expr::Path(path) => {
                let names = names_of_expr(path);
                if let [name] = names.as_slice()
                    && let Some((_, ty)) = self.vars.iter().rev().find(|(var, _)| var == name)
                {
                    return ty.clone();
                }
                self.made(&names)
            }
            Expr::Lit(lit) => match &lit.lit {
                syn::Lit::Str(_) => Some(Ty::named("str").referenced()),
                syn::Lit::Bool(_) => Some(Ty::named("bool")),
                syn::Lit::Char(_) => Some(Ty::named("char")),
                syn::Lit::Int(int) if !int.suffix().is_empty() => Some(Ty::named(int.suffix())),
                _ => None,
            },
            Expr::Paren(inner) => self.expr(&inner.expr),
            Expr::Group(inner) => self.expr(&inner.expr),
            Expr::Reference(inner) => self.expr(&inner.expr).map(Ty::referenced),
            Expr::RawAddr(inner) => {
                self.expr(&inner.expr);
                None
            }
            Expr::Unary(unary) => {
                let ty = self.expr(&unary.expr);
                match unary.op {
                    syn::UnOp::Deref(_) => known(ty.map(behind)),
                    _ => ty.map(Ty::owned),
                }
            }
            Expr::Field(field) => {
                let base = self.expr(&field.base)?;
                let base = base.pointee();
                let name = member(&field.member);
                if base.is_tuple() {
                    let part = arg(base, name.parse().ok()?)?;
                    return Some(if base.by_ref { part.referenced() } else { part });
                }
                let ty = self.symbols.full_field(&base.name, &name, Some(base));
                let ty = self.by_name_of(&base.home, ty);
                let ty = ty.or_else(|| pipe_of(base, &name));
                known(ty.map(|ty| self.bounded(ty)))
            }
            Expr::Index(index) => {
                let base = self.expr(&index.expr);
                let at = self.expr(&index.index);
                let base = base?.pointee().clone();
                if at.is_some_and(|at| at.name == RANGE) {
                    let name = if is_row(&base.name) { SLICE } else { "str" };
                    return Some(
                        Ty {
                            name: name.to_string(),
                            ..base
                        }
                        .owned(),
                    );
                }
                let at = usize::from(is_map(&base.name));
                arg(&base, at).filter(|_| is_map(&base.name) || is_row(&base.name))
            }
            Expr::Range(range) => {
                let ends = self.all(range.start.iter().chain(&range.end).map(|end| &**end));
                let of = ends.into_iter().flatten().next();
                Some(Ty::with(RANGE, vec![of.unwrap_or_else(Ty::unknown)]))
            }
            Expr::Tuple(parts) => {
                let parts = self.all(&parts.elems);
                Some(Ty::tuple(parts))
            }
            Expr::Array(parts) => {
                let of = self.all(&parts.elems).into_iter().fold(None, either);
                Some(Ty::with(ARRAY, vec![of.unwrap_or_else(Ty::unknown)]))
            }
            Expr::Repeat(repeat) => {
                let of = self.expr(&repeat.expr);
                self.expr(&repeat.len);
                Some(Ty::with(ARRAY, vec![of.unwrap_or_else(Ty::unknown)]))
            }
            Expr::Cast(cast) => {
                self.expr(&cast.expr);
                self.written(&cast.ty)
            }
            Expr::Call(call) => self.call(call),
            Expr::MethodCall(call) => self.method_call(call),
            Expr::Macro(call) => self.macro_call(&call.mac),
            Expr::Try(inner) => self.expr(&inner.expr).and_then(|ty| ty.payload()),
            Expr::Block(inner) => self.block(&inner.block),
            Expr::Unsafe(inner) => self.block(&inner.block),
            Expr::Const(inner) => self.block(&inner.block),
            Expr::Async(inner) => {
                self.block(&inner.block);
                None
            }
            Expr::Loop(inner) => {
                self.block(&inner.body);
                None
            }
            Expr::If(branch) => {
                let base = self.vars.len();
                self.expr(&branch.cond);
                let ty = self.block(&branch.then_branch);
                self.vars.truncate(base);
                let other = branch
                    .else_branch
                    .as_ref()
                    .and_then(|(_, other)| self.expr(other));
                either(ty, other)
            }
            Expr::While(turn) => {
                let base = self.vars.len();
                self.expr(&turn.cond);
                self.block(&turn.body);
                self.vars.truncate(base);
                None
            }
            Expr::ForLoop(turn) => {
                let over = self.expr(&turn.expr);
                let base = self.vars.len();
                self.bind(&turn.pat, over.as_ref().and_then(round));
                self.block(&turn.body);
                self.vars.truncate(base);
                None
            }
            Expr::Let(held) => {
                let ty = self.expr(&held.expr);
                self.bind(&held.pat, ty);
                Some(Ty::named("bool"))
            }
            Expr::Match(choice) => {
                let on = self.expr(&choice.expr);
                let mut ty = None;
                for arm in &choice.arms {
                    let base = self.vars.len();
                    self.bind(&arm.pat, on.clone());
                    if let Some((_, guard)) = &arm.guard {
                        self.expr(guard);
                    }
                    let of_arm = self.expr(&arm.body);
                    ty = either(ty, of_arm);
                    self.vars.truncate(base);
                }
                ty
            }
            Expr::Closure(closure) => {
                self.closure(closure, &[]);
                None
            }
            Expr::Binary(both) => {
                use syn::BinOp;
                let left = self.expr(&both.left);
                let right = self.expr(&both.right);
                match both.op {
                    BinOp::Eq(_)
                    | BinOp::Ne(_)
                    | BinOp::Lt(_)
                    | BinOp::Le(_)
                    | BinOp::Gt(_)
                    | BinOp::Ge(_)
                    | BinOp::And(_)
                    | BinOp::Or(_) => Some(Ty::named("bool")),
                    // What an operator of the program gives is not looked up.
                    _ => {
                        let is_number = |ty: &Ty| is_number(&ty.name);
                        let ty = left.filter(|ty| is_number(ty) || ty.name == "String");
                        ty.or(right.filter(is_number)).map(Ty::owned)
                    }
                }
            }
            Expr::Assign(assign) => {
                self.expr(&assign.left);
                self.expr(&assign.right);
                None
            }
            Expr::Return(leave) => {
                self.all(leave.expr.as_deref());
                None
            }
            Expr::Break(leave) => {
                self.all(leave.expr.as_deref());
                None
            }
            Expr::Await(wait) => {
                self.expr(&wait.base);
                None
            }
            Expr::Struct(made) => {
                for field in &made.fields {
                    self.expr(&field.expr);
                }
                self.all(made.rest.as_deref());
                self.made(&names_of(&made.path))
            }
            _ => None,
        }
    }

    /// A closure that is called with values of these types, and what it gives.
    fn closure(&mut self, closure: &syn::ExprClosure, given: &[Option<Ty>]) -> Option<Ty> {
        let base = self.vars.len();
        for (at, param) in closure.inputs.iter().enumerate() {
            self.bind(param, given.get(at).cloned().flatten());
        }
        let ty = self.expr(&closure.body);
        self.vars.truncate(base);
        match &closure.output {
            syn::ReturnType::Type(_, said) => self.written(said).map(|said| filled(said, ty)),
            syn::ReturnType::Default => ty,
        }
    }

    /// What an argument gives when it is called with values of these types.
    fn called(&mut self, arg: Option<&Expr>, given: &[Option<Ty>]) -> Option<Ty> {
        match arg? {
            Expr::Closure(closure) => self.closure(closure, given),
            Expr::Path(path) => {
                let names = names_of_expr(path);
                let first = given.first().cloned().flatten();
                match names.last()?.as_str() {
                    "Some" => some(first),
                    "Ok" => Some(Ty::with(
                        "Result",
                        vec![first.unwrap_or_else(Ty::unknown), Ty::unknown()],
                    )),
                    "clone" => first.map(Ty::owned),
                    "to_owned" => first.map(made_own),
                    "to_string" => Some(Ty::named("String")),
                    _ => self.path_gives(&names),
                }
            }
            other => {
                self.expr(other);
                None
            }
        }
    }

    /// What a call of this path gives, by the path alone.
    fn path_gives(&self, names: &[String]) -> Option<Ty> {
        let found = self.expand(names);
        if let Some(ty) = self
            .returns
            .of_path(&found, self.place.owner, self.place.bounds)
        {
            // A function that stands in a module is found by its place, a method by a name.
            if found.first().is_some_and(|found| found.path.len() == 1) {
                return known(Some(ty));
            }
            let home = match names.split_last() {
                Some((_, [this])) if this == "Self" => self.place.owner_home.clone(),
                Some((_, of)) => self.symbols.home_of(of, self.place.module, self.place.uses),
                None => Home::Unknown,
            };
            return known(self.by_name_of(&home, Some(ty)));
        }
        // `Effect::op(..)`
        let op = found.iter().find_map(|found| match found.path.as_slice() {
            [.., effect, op] => self
                .symbols
                .op(self.symbols.effects.get(effect)?, op)?
                .ret
                .clone(),
            _ => None,
        });
        if op.is_some() {
            return op;
        }
        if let Some(made) = self.made(names) {
            return Some(made);
        }
        let [.., ty, name] = names else { return None };
        let ty = self.symbols.settle(Ty::named(ty), self.place.module);
        let makes = matches!(
            name.as_str(),
            "new" | "with_capacity" | "from" | "from_iter" | "default"
        );
        let is_std =
            is_row(&ty.name) || is_set(&ty.name) || is_map(&ty.name) || is_number(&ty.name);
        (makes && (is_std || ty.name == "String")).then_some(ty)
    }

    fn call(&mut self, call: &syn::ExprCall) -> Option<Ty> {
        let given = self.all(&call.args);
        let Expr::Path(path) = &*call.func else {
            self.expr(&call.func);
            return None;
        };
        let names = names_of_expr(path);
        if let [name] = names.as_slice()
            && self.vars.iter().any(|(var, _)| var == name)
        {
            return None;
        }
        let first = given.into_iter().next().flatten();
        let or_unknown = |ty: Option<Ty>| ty.unwrap_or_else(Ty::unknown);
        match names
            .iter()
            .map(String::as_str)
            .collect::<Vec<_>>()
            .as_slice()
        {
            ["Some"] => some(first),
            ["Ok"] => Some(Ty::with("Result", vec![or_unknown(first), Ty::unknown()])),
            ["Err"] => Some(Ty::with("Result", vec![Ty::unknown(), or_unknown(first)])),
            [.., of @ ("Box" | "Rc" | "Arc"), "new"] => Some(Ty::with(of, vec![or_unknown(first)])),
            [.., "Rc" | "Arc" | "Clone", "clone"] => first.map(Ty::owned),
            [.., "mem", "take" | "replace"] => first.map(Ty::owned),
            [.., "iter", "once"] => each(first),
            [.., "from" | "from_iter"] if names.len() > 1 => {
                let made = self.path_gives(&names)?;
                let item = first
                    .as_ref()
                    .filter(|_| made.args.is_empty())
                    .and_then(round);
                let is_std = is_container(&made.name) && !self.symbols.types.contains(&made.name);
                Some(match item.filter(|_| is_std) {
                    Some(item) if is_map(&made.name) => Ty {
                        args: item.args,
                        ..made
                    },
                    Some(item) => Ty {
                        args: vec![item],
                        ..made
                    },
                    None => made,
                })
            }
            _ => self.path_gives(&names),
        }
    }

    fn macro_call(&mut self, mac: &syn::Macro) -> Option<Ty> {
        let name = mac.path.segments.last()?.ident.to_string();
        if name == "matches" {
            let Matches { value, pat, guard } = matches_args(mac)?;
            let on = self.expr(&value);
            let base = self.vars.len();
            self.bind(&pat, on);
            self.all(&guard);
            self.vars.truncate(base);
            return None;
        }
        let args = macro_args(&name, mac)?;
        let given = args.iter().map(|arg| match arg {
            // `name = value` names an argument of a format.
            Expr::Assign(named) => self.expr(&named.right),
            _ => self.expr(arg),
        });
        let first = given.collect::<Vec<_>>().into_iter().fold(None, either);
        match name.as_str() {
            "vec" => Some(Ty::with("Vec", vec![first.unwrap_or_else(Ty::unknown)])),
            "format" => Some(Ty::named("String")),
            _ => None,
        }
    }

    // ---- methods ----

    fn method_call(&mut self, call: &syn::ExprMethodCall) -> Option<Ty> {
        let name = call.method.to_string();
        let ty = known(self.expr(&call.receiver));
        let Some(ty) = ty else {
            self.all(&call.args);
            return self.by_name(&name, None);
        };
        self.reading
            .receivers
            .insert(call.method.span().byte_range().start, ty.clone());
        // `Rc::clone` is of the `Rc`.
        let on = if name == "clone" { &ty } else { ty.pointee() };
        if self.symbols.types.contains(&on.name) || !is_std(&on.name) {
            let on = on.clone();
            self.all(&call.args);
            let ty = self.by_name_of(&on.home, self.returns.of_method(&on, &name));
            return known(ty.map(|ty| self.bounded(ty))).or_else(|| self.by_name(&name, Some(&on)));
        }
        let mut on = on.clone();
        on.by_ref |= ty.by_ref;
        let given = match on.name.as_str() {
            "Option" | "Result" => self.on_wrapper(call, &name, &on),
            ITERATOR | "Iterator" | RANGE => self.on_iterator(call, &name, &on),
            "str" | "String" => self.on_text(call, &name),
            _ => self.on_container(call, &name, &on),
        };
        given.unwrap_or_else(|| {
            self.all(&call.args);
            self.by_name(&name, Some(&on))
        })
    }

    /// A container that was made without a word on what it is of (`Vec::new()`) is of what is put
    /// into it.
    fn learn(&mut self, into: &Expr, args: Option<Vec<Ty>>) {
        if let (Expr::Path(path), Some(args)) = (into, args)
            && let Some(name) = path.path.get_ident()
            && let Some((_, Some(ty))) = self.vars.iter_mut().rev().find(|(var, _)| name == var)
        {
            let got = Ty { args, ..ty.clone() };
            *ty = filled(ty.clone(), Some(got));
        }
    }

    /// What some methods give on anything.
    fn by_name(&self, name: &str, on: Option<&Ty>) -> Option<Ty> {
        match name {
            "to_string" => Some(Ty::named("String")),
            "clone" => on.cloned().map(Ty::owned),
            "to_owned" => on.cloned().map(made_own),
            "borrow" | "borrow_mut" if on.is_some_and(|on| on.name == "RefCell") => {
                on.and_then(|on| arg(on, 0)).map(Ty::referenced)
            }
            "lock" | "read" | "write"
                if on.is_some_and(|on| matches!(on.name.as_str(), "Mutex" | "RwLock")) =>
            {
                let inside = on.and_then(|on| arg(on, 0)).map(Ty::referenced)?;
                Some(Ty::with("Result", vec![inside, Ty::unknown()]))
            }
            _ if on.is_some_and(|on| gives_itself(&on.name, name)) => {
                on.cloned().map(Ty::referenced)
            }
            "as_ref" | "as_mut" | "borrow" | "borrow_mut" => on.cloned().map(Ty::referenced),
            "as_str" => Some(Ty::named("str").referenced()),
            "min" | "max" | "abs" | "pow" | "clamp" | "saturating_sub" | "saturating_add"
            | "wrapping_add" => on.filter(|on| is_number(&on.name)).cloned().map(Ty::owned),
            _ => None,
        }
    }

    /// `Some(..)` where the method is known, with what it gives.
    fn on_wrapper(
        &mut self,
        call: &syn::ExprMethodCall,
        name: &str,
        on: &Ty,
    ) -> Option<Option<Ty>> {
        let is_option = on.name == "Option";
        let lend = |ty: Ty| if on.by_ref { ty.referenced() } else { ty };
        let inside = arg(on, 0).map(lend);
        let error = arg(on, 1).map(lend);
        let lent = |ty: &Option<Ty>| ty.clone().map(Ty::referenced);
        let (first, second) = (call.args.first(), call.args.get(1));
        let whole = |ty: Option<Ty>| {
            let args = std::iter::once(ty).chain((!is_option).then(|| error.clone()));
            Some(Ty::with(
                &on.name,
                args.map(|ty| ty.unwrap_or_else(Ty::unknown)).collect(),
            ))
        };
        let result = |ok: Option<Ty>, error: Option<Ty>| {
            let args = [ok, error].map(|ty| ty.unwrap_or_else(Ty::unknown));
            Some(Ty::with("Result", args.into()))
        };
        Some(match name {
            "unwrap" | "expect" | "unwrap_or_default" => {
                self.all(&call.args);
                inside
            }
            "unwrap_or" => {
                let other = first.and_then(|other| self.expr(other));
                inside.or(other)
            }
            "unwrap_or_else" => {
                let other = self.called(first, &[error]);
                inside.or(other)
            }
            "unwrap_err" | "expect_err" => {
                self.all(&call.args);
                error
            }
            "map" => {
                let made = self.called(first, &[inside]);
                whole(made)
            }
            "and_then" => self.called(first, &[inside]),
            "filter" | "inspect" | "is_some_and" | "is_ok_and" | "is_none_or" | "is_err_and" => {
                let given = match name {
                    "filter" | "inspect" => lent(&inside),
                    "is_err_and" => error.clone(),
                    _ => inside.clone(),
                };
                self.called(first, &[given]);
                if name.starts_with("is") {
                    Some(Ty::named("bool"))
                } else {
                    whole(inside)
                }
            }
            "map_or" => {
                let other = first.and_then(|other| self.expr(other));
                let made = self.called(second, &[inside]);
                known(other).or(made)
            }
            "map_or_else" => {
                let other = self.called(first, &[error]);
                let made = self.called(second, &[inside]);
                known(other).or(made)
            }
            "map_err" => {
                let made = self.called(first, &[error]);
                result(inside, made)
            }
            "ok_or" => {
                let error = first.and_then(|error| self.expr(error));
                result(inside, error)
            }
            "ok_or_else" => {
                let error = self.called(first, &[]);
                result(inside, error)
            }
            "context" | "with_context" => {
                self.all(&call.args);
                result(inside, None)
            }
            "ok" => some(inside),
            "err" => some(error),
            "or" | "xor" => {
                self.all(&call.args);
                whole(inside)
            }
            "or_else" => {
                self.called(first, std::slice::from_ref(&error));
                whole(inside)
            }
            "and" => first.and_then(|other| self.expr(other)),
            "as_ref" | "as_mut" => {
                let args = on.args.iter().cloned().map(Ty::referenced).collect();
                Some(Ty::with(&on.name, args))
            }
            "as_deref" | "as_deref_mut" => whole(inside.map(deref)),
            "clone" | "take" | "replace" => {
                self.all(&call.args);
                Some(on.clone().owned())
            }
            "cloned" | "copied" => whole(inside.map(Ty::owned)),
            "flatten" => inside,
            "zip" => {
                let other = first
                    .and_then(|other| self.expr(other))
                    .and_then(|other| other.payload());
                some(Some(Ty::tuple(vec![inside, other])))
            }
            "iter" | "iter_mut" => each(lent(&inside)),
            "into_iter" => each(inside),
            "is_some" | "is_none" | "is_ok" | "is_err" => Some(Ty::named("bool")),
            "insert" | "get_or_insert" | "get_or_insert_with" => {
                self.all(&call.args);
                lent(&inside)
            }
            _ => return None,
        })
    }

    fn on_iterator(
        &mut self,
        call: &syn::ExprMethodCall,
        name: &str,
        on: &Ty,
    ) -> Option<Option<Ty>> {
        let item = arg(on, 0);
        let lent = item.clone().map(Ty::referenced);
        let (first, second) = (call.args.first(), call.args.get(1));
        Some(match name {
            "map" => {
                let made = self.called(first, &[item]);
                each(known(made))
            }
            "filter_map" | "map_while" => {
                let made = self.called(first, &[item]);
                each(made.and_then(|made| made.payload()))
            }
            "flat_map" => {
                let made = self.called(first, &[item]);
                each(made.as_ref().and_then(round))
            }
            "flatten" => each(item.as_ref().and_then(round)),
            "find_map" => self.called(first, &[item]),
            "filter" | "skip_while" | "take_while" | "inspect" => {
                self.called(first, &[lent]);
                each(item)
            }
            "find" | "rfind" | "max_by_key" | "min_by_key" => {
                self.called(first, &[lent]);
                some(item)
            }
            "max_by" | "min_by" => {
                self.called(first, &[lent.clone(), lent]);
                some(item)
            }
            "reduce" => {
                self.called(first, &[item.clone(), item.clone()]);
                some(item)
            }
            "any" | "all" => {
                self.called(first, &[item]);
                Some(Ty::named("bool"))
            }
            "position" | "rposition" => {
                self.called(first, &[item]);
                some(Some(Ty::named("usize")))
            }
            "for_each" | "try_for_each" => {
                self.called(first, &[item]);
                None
            }
            "fold" | "try_fold" => {
                let start = first.and_then(|start| self.expr(start));
                self.called(second, &[start.clone(), item]);
                start.filter(|_| name == "fold")
            }
            "partition" => {
                self.called(first, &[lent]);
                let part = Some(Ty::with(COLLECTED, vec![item.unwrap_or_else(Ty::unknown)]));
                Some(Ty::tuple(vec![part.clone(), part]))
            }
            "enumerate" => each(Some(Ty::tuple(vec![Some(Ty::named("usize")), item]))),
            "zip" => {
                let other = first.and_then(|other| self.expr(other));
                each(Some(Ty::tuple(vec![item, other.as_ref().and_then(round)])))
            }
            "chain" => {
                let other = first.and_then(|other| self.expr(other));
                each(either(item, other.as_ref().and_then(round)))
            }
            "by_ref" => each(item).map(Ty::referenced),
            "unzip" => {
                let all = |part| Some(Ty::with(COLLECTED, vec![part]));
                let parts = item.filter(Ty::is_tuple)?.args;
                Some(Ty::tuple(parts.into_iter().map(all).collect()))
            }
            "rev" | "skip" | "take" | "step_by" | "fuse" | "cycle" | "peekable" | "iter"
            | "into_iter" | "clone" => {
                self.all(&call.args);
                each(item)
            }
            "cloned" | "copied" => each(item.map(Ty::owned)),
            "next" | "last" | "nth" | "next_back" | "max" | "min" => {
                self.all(&call.args);
                some(item)
            }
            "peek" => some(lent),
            "count" | "len" => Some(Ty::named("usize")),
            "sum" | "product" => item.map(Ty::owned),
            "collect" => {
                let got = Some(Ty::with(COLLECTED, vec![item.unwrap_or_else(Ty::unknown)]));
                let said = call.turbofish.as_ref().and_then(|fish| fish.args.first());
                match said {
                    Some(syn::GenericArgument::Type(said)) => {
                        self.written(said).map(|said| filled(said, got))
                    }
                    _ => got,
                }
            }
            _ => return None,
        })
    }

    fn on_text(&mut self, call: &syn::ExprMethodCall, name: &str) -> Option<Option<Ty>> {
        let text = || Some(Ty::named("str").referenced());
        let given = match name {
            "chars" => each(Some(Ty::named("char"))),
            "bytes" => each(Some(Ty::named("u8"))),
            "char_indices" => each(Some(Ty::tuple(vec![
                Some(Ty::named("usize")),
                Some(Ty::named("char")),
            ]))),
            "lines"
            | "split"
            | "splitn"
            | "rsplit"
            | "rsplitn"
            | "split_whitespace"
            | "split_terminator"
            | "split_inclusive"
            | "split_ascii_whitespace"
            | "matches" => each(text()),
            "trim" | "trim_start" | "trim_end" | "trim_matches" | "trim_start_matches"
            | "trim_end_matches" | "as_str" => text(),
            "strip_prefix" | "strip_suffix" | "get" => some(text()),
            "split_once" | "rsplit_once" => some(Some(Ty::tuple(vec![text(), text()]))),
            "split_at" => Some(Ty::tuple(vec![text(), text()])),
            "find" | "rfind" => some(Some(Ty::named("usize"))),
            "as_bytes" => Some(Ty::with(SLICE, vec![Ty::named("u8")]).referenced()),
            "into_bytes" => Some(Ty::with("Vec", vec![Ty::named("u8")])),
            "to_uppercase" | "to_lowercase" | "to_ascii_uppercase" | "to_ascii_lowercase"
            | "replace" | "replacen" | "repeat" | "to_string" | "to_owned" => {
                Some(Ty::named("String"))
            }
            "len" => Some(Ty::named("usize")),
            "is_empty" | "contains" | "starts_with" | "ends_with" => Some(Ty::named("bool")),
            "parse" => {
                let target = call
                    .turbofish
                    .as_ref()
                    .and_then(|fish| fish.args.first())
                    .and_then(|arg| match arg {
                        syn::GenericArgument::Type(ty) => self.written(ty),
                        _ => None,
                    })
                    .unwrap_or_else(Ty::unknown);
                Some(Ty::with("Result", vec![target, Ty::unknown()]))
            }
            _ => return None,
        };
        for arg in &call.args {
            // `text.split(|c| ..)`
            self.called(Some(arg), &[Some(Ty::named("char"))]);
        }
        Some(given)
    }

    fn on_container(
        &mut self,
        call: &syn::ExprMethodCall,
        name: &str,
        on: &Ty,
    ) -> Option<Option<Ty>> {
        let is_map = is_map(&on.name);
        let first = call.args.first();
        let lent = |at: usize| arg(on, at).map(Ty::referenced);
        let slice = || {
            Some(
                Ty {
                    name: SLICE.to_string(),
                    ..on.clone()
                }
                .referenced(),
            )
        };
        if is_filling(name) {
            let given = self.all(&call.args);
            self.learn(&call.receiver, added(name, on, &given));
            return Some(if name == "insert" && is_map {
                some(arg(on, 1))
            } else {
                None
            });
        }
        let given = match name {
            "iter" | "iter_mut" => each(held(on, true)),
            "into_iter" => each(held(on, on.by_ref)),
            "drain" => each(held(on, false)),
            "keys" => each(lent(0)),
            "values" | "values_mut" => each(lent(1)),
            "into_keys" => each(arg(on, 0)),
            "into_values" => each(arg(on, 1)),
            "range" => each(held(on, true)),
            "get" | "get_mut" if is_map => some(lent(1)),
            "get" | "get_mut" => {
                let at = first.and_then(|at| self.expr(at));
                let is_range = at.is_some_and(|at| at.name == RANGE);
                return Some(some(if is_range { slice() } else { lent(0) }));
            }
            "first" | "last" | "first_mut" | "last_mut" | "front" | "back" | "front_mut"
            | "back_mut" | "peek" => some(lent(0)),
            "get_key_value" | "first_key_value" | "last_key_value" => some(held(on, true)),
            "pop" | "pop_front" | "pop_back" => some(held(on, false)),
            "pop_first" | "pop_last" => some(held(on, false)),
            "remove" | "insert" if is_map => some(arg(on, 1)),
            "remove" if on.name == "Vec" => arg(on, 0),
            "remove" if on.name == "VecDeque" => some(arg(on, 0)),
            "swap_remove" => arg(on, 0),
            "take" => some(arg(on, 0)),
            "windows" | "chunks" | "chunks_exact" | "rchunks" => each(slice()),
            "as_slice" | "as_mut_slice" => slice(),
            "to_vec" | "into_vec" | "into_sorted_vec" | "split_off" => {
                Some(Ty::with("Vec", on.args.clone()))
            }
            "split_at" => Some(Ty::tuple(vec![slice(), slice()])),
            "split_first" => some(Some(Ty::tuple(vec![lent(0), slice()]))),
            "split_last" => some(Some(Ty::tuple(vec![lent(0), slice()]))),
            "union" | "intersection" | "difference" | "symmetric_difference" => each(lent(0)),
            "len" => Some(Ty::named("usize")),
            "is_empty" | "contains" | "contains_key" | "starts_with" | "ends_with" => {
                Some(Ty::named("bool"))
            }
            "retain" | "retain_mut" if is_map => {
                self.called(first, &[lent(0), lent(1)]);
                return Some(None);
            }
            "sort_by" | "sort_unstable_by" | "dedup_by" => {
                self.called(first, &[lent(0), lent(0)]);
                return Some(None);
            }
            "retain"
            | "retain_mut"
            | "sort_by_key"
            | "sort_unstable_by_key"
            | "sort_by_cached_key"
            | "partition_point"
            | "dedup_by_key"
            | "binary_search_by"
            | "split" => {
                self.called(first, &[lent(0)]);
                return Some(each(slice()).filter(|_| name == "split"));
            }
            "binary_search_by_key" => {
                self.all(first);
                self.called(call.args.get(1), &[lent(0)]);
                return Some(None);
            }
            _ => return None,
        };
        self.all(&call.args);
        Some(given)
    }
}

/// Methods that put values into a container.
pub fn is_filling(name: &str) -> bool {
    matches!(
        name,
        "push" | "push_back" | "push_front" | "insert" | "extend" | "append"
    )
}

/// The type arguments of a container by what one of these methods is given.
pub fn added(name: &str, on: &Ty, given: &[Option<Ty>]) -> Option<Vec<Ty>> {
    let first = given.first().cloned().flatten();
    let of_map = is_map(&on.name);
    match name {
        "extend" | "append" => {
            let item = first.as_ref().map(|from| Ty {
                by_ref: from.by_ref && name == "extend",
                ..from.clone()
            });
            let item = item.as_ref().and_then(round)?;
            Some(if of_map { item.args } else { vec![item] })
        }
        "insert" if of_map => Some(
            given
                .iter()
                .map(|ty| ty.clone().unwrap_or_else(Ty::unknown))
                .collect(),
        ),
        // `Vec::insert(at, value)`
        "insert" if is_row(&on.name) => given.get(1).cloned().flatten().map(|ty| vec![ty]),
        _ => first.map(|ty| vec![ty]),
    }
}

/// `child.stdin` and the like.
fn pipe_of(on: &Ty, field: &str) -> Option<Ty> {
    let pipe = match field {
        "stdin" => "ChildStdin",
        "stdout" => "ChildStdout",
        "stderr" => "ChildStderr",
        _ => return None,
    };
    (on.name == "Child").then(|| Ty::with("Option", vec![Ty::named(pipe)]))
}

/// The methods that give back what they are called on, to go on with it.
fn gives_itself(on: &str, name: &str) -> bool {
    match on {
        "Command" => matches!(
            name,
            "arg"
                | "args"
                | "env"
                | "envs"
                | "env_remove"
                | "env_clear"
                | "current_dir"
                | "stdin"
                | "stdout"
                | "stderr"
        ),
        "OpenOptions" => matches!(
            name,
            "read"
                | "write"
                | "append"
                | "truncate"
                | "create"
                | "create_new"
                | "mode"
                | "custom_flags"
        ),
        "DirBuilder" => matches!(name, "recursive" | "mode"),
        _ => name == "by_ref",
    }
}

fn is_number(name: &str) -> bool {
    matches!(
        name,
        "u8" | "u16"
            | "u32"
            | "u64"
            | "u128"
            | "usize"
            | "i8"
            | "i16"
            | "i32"
            | "i64"
            | "i128"
            | "isize"
            | "f32"
            | "f64"
    )
}

/// The types whose methods are listed here.
pub fn is_std(name: &str) -> bool {
    matches!(
        name,
        "Option" | "Result" | ITERATOR | "Iterator" | RANGE | "str" | "String"
    ) || is_row(name)
        || is_set(name)
        || is_map(name)
}

pub fn member(member: &syn::Member) -> String {
    match member {
        syn::Member::Named(name) => name.to_string(),
        syn::Member::Unnamed(at) => at.index.to_string(),
    }
}
