//! How `rsfx test` comes to values of the program's own types: through what others may make them
//! with, so that no value is tried that the program itself could not hold.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use quote::ToTokens;

use crate::domain::ast::{FnDecl, Item, Program};
use crate::domain::cfg::{self, Pred};
use crate::domain::fitted::{Fitted, bounds_on, type_for};
use crate::domain::macros::expanded;
use crate::domain::symbols::{Symbols, head_of, names_of, submodule};

/// A type by its module and name.
type Key = (String, String);

/// How often a `type Name = ..;` is followed.
const MOST_ALIASES: usize = 8;

/// The types of the standard library that need no `use`.
const PRELUDE: [&str; 21] = [
    "u8", "u16", "u32", "u64", "usize", "i8", "i16", "i32", "i64", "isize", "f32", "f64", "bool",
    "char", "String", "Option", "Vec", "Box", "Result", "u128", "i128",
];

/// How a value is handed to who takes it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Handed {
    Value,
    Lent,
    /// `&mut`
    LentMut,
}

/// How a generated function argument transforms the sampled value before returning it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FnReturn {
    Direct,
    /// Single-type-argument `Result<T>` alias (e.g. `anyhow::Result<T>`, `io::Result<T>`).
    OkWrap,
    /// Shared reference `&T` -> `&*Box::leak(Box::new(val))`.
    LeakRef,
    /// Shared string slice `&str` -> `&*Box::leak(val.into_boxed_str())`.
    LeakStr,
    /// Shared slice `&[T]` -> `&*Box::leak(val.into_boxed_slice())`.
    LeakSlice,
}

/// What is made for an argument: `Vec<T>` for `&[T]`, `T` for `impl Into<T>`.
#[derive(Clone)]
pub struct Given {
    pub made: syn::Type,
    pub handed: Handed,
    /// The type under which the argument is known, as far as one can be written.
    pub seen_as: String,
    /// How many arguments it takes, if it is a function.
    takes: Option<usize>,
    /// Return-value adaptation for generated function arguments.
    fn_return: FnReturn,
}

impl Given {
    pub fn of(ty: &syn::Type) -> Self {
        let value = |made: syn::Type| Self {
            seen_as: made.to_token_stream().to_string(),
            made,
            handed: Handed::Value,
            takes: None,
            fn_return: FnReturn::Direct,
        };
        let (behind, handed) = match ty {
            syn::Type::Reference(lent) if lent.mutability.is_some() => {
                (&*lent.elem, Handed::LentMut)
            }
            syn::Type::Reference(lent) => (&*lent.elem, Handed::Lent),
            _ => (ty, Handed::Value),
        };
        if let Some((made, takes, seen_as, fn_return)) = function(behind, handed) {
            return Self {
                made,
                handed,
                seen_as,
                takes: Some(takes),
                fn_return,
            };
        }
        match ty {
            syn::Type::Paren(inner) => Self::of(&inner.elem),
            syn::Type::Group(inner) => Self::of(&inner.elem),
            syn::Type::Reference(lent) if !is_static(lent) => {
                let mut seen_as = lent.clone();
                seen_as.lifetime = None;
                Self {
                    made: match &*lent.elem {
                        syn::Type::Slice(row) => {
                            let of = &row.elem;
                            syn::parse_quote!(::std::vec::Vec<#of>)
                        }
                        syn::Type::Path(path) if path.path.is_ident("str") => {
                            syn::parse_quote!(String)
                        }
                        // What stands for it is made in its place.
                        of @ syn::Type::ImplTrait(_) => {
                            let of = Self::of(of);
                            *seen_as.elem = of.made.clone();
                            of.made
                        }
                        of => of.clone(),
                    },
                    handed: if lent.mutability.is_some() {
                        Handed::LentMut
                    } else {
                        Handed::Lent
                    },
                    seen_as: seen_as.to_token_stream().to_string(),
                    takes: None,
                    fn_return: FnReturn::Direct,
                }
            }
            syn::Type::ImplTrait(ty) => {
                let bounds: Vec<syn::TypeParamBound> = ty.bounds.iter().cloned().collect();
                value(type_for(&bounds).unwrap_or_else(|_| syn::Type::ImplTrait(ty.clone())))
            }
            _ => value(ty.clone()),
        }
    }

    /// A made value as it is handed over.
    pub fn hand(&self, name: &str) -> String {
        let name = &match self.takes {
            None => name.to_string(),
            Some(takes) => {
                let args: Vec<String> = (0..takes).map(|at| format!("__rsfx_a{at}")).collect();
                let keys: String = args
                    .iter()
                    .map(|arg| format!("(&&crate::__RsfxKey(&{arg})).key(), "))
                    .collect();
                let call = format!("{name}.give(&[{keys}])");
                let body = match self.fn_return {
                    FnReturn::Direct => call,
                    FnReturn::OkWrap => format!("::std::result::Result::Ok({call})"),
                    FnReturn::LeakRef => {
                        format!("&*::std::boxed::Box::leak(::std::boxed::Box::new({call}))")
                    }
                    FnReturn::LeakStr => {
                        format!("&*::std::boxed::Box::leak(({call}).into_boxed_str())")
                    }
                    FnReturn::LeakSlice => {
                        format!("&*::std::boxed::Box::leak(({call}).into_boxed_slice())")
                    }
                };
                format!(
                    "(|{}| {{ use crate::{{__RsfxPlainKey, __RsfxDebugKey}}; {body} }})",
                    args.join(", ")
                )
            }
        };
        match self.handed {
            Handed::Value => name.to_string(),
            Handed::Lent => format!("&{name}"),
            Handed::LentMut => format!("&mut {name}"),
        }
    }

    /// The argument by its name, for who asks about it.
    pub fn bind(&self, pattern: &str, name: &str) -> String {
        let value = self.hand(name);
        let lend = if self.takes.is_some() && self.handed == Handed::Value {
            "&mut "
        } else {
            ""
        };
        format!("let {pattern}: {} = {lend}{value}; ", self.seen_as)
    }
}

/// Of `impl Fn(A) -> R` or `dyn Fn(A) -> R`: what is made for it, how many arguments it takes,
/// the type of a reference to it, and how its return value is adapted.
fn function(ty: &syn::Type, handed: Handed) -> Option<(syn::Type, usize, String, FnReturn)> {
    let bounds = match ty {
        syn::Type::Paren(inner) => return function(&inner.elem, handed),
        syn::Type::ImplTrait(ty) => &ty.bounds,
        syn::Type::TraitObject(ty) => &ty.bounds,
        _ => return None,
    };
    let mut of = None;
    for bound in bounds {
        let syn::TypeParamBound::Trait(bound) = bound else {
            return None;
        };
        let last = bound.path.segments.last()?;
        match (last.ident.to_string().as_str(), &last.arguments) {
            ("Fn" | "FnMut" | "FnOnce", syn::PathArguments::Parenthesized(args))
                if of.is_none() =>
            {
                of = Some(args)
            }
            ("Send" | "Sync" | "Copy" | "Clone", _) => {}
            _ => return None,
        }
    }
    let of = of?;
    let gives = match &of.output {
        syn::ReturnType::Default => syn::parse_quote!(()),
        syn::ReturnType::Type(_, ty) => (**ty).clone(),
    };
    let (made_inner, fn_return, seen_gives) = adapt_fn_return(&gives);
    let inputs = &of.inputs;
    let seen_as = match handed {
        Handed::Lent => quote::quote!(&dyn Fn(#inputs) -> #seen_gives),
        _ => quote::quote!(&mut dyn FnMut(#inputs) -> #seen_gives),
    }
    .to_string();
    Some((
        syn::parse_quote!(crate::__RsfxFn<#made_inner>),
        of.inputs.len(),
        seen_as,
        fn_return,
    ))
}

/// Adapt reference-returning and single-type-parameter `Result<T>` alias return types for `__RsfxFn`.
fn adapt_fn_return(ty: &syn::Type) -> (syn::Type, FnReturn, syn::Type) {
    match ty {
        syn::Type::Paren(inner) => adapt_fn_return(&inner.elem),
        syn::Type::Group(inner) => adapt_fn_return(&inner.elem),
        syn::Type::Reference(lent) if lent.mutability.is_none() => match &*lent.elem {
            syn::Type::Path(path) if path.path.is_ident("str") => (
                syn::parse_quote!(String),
                FnReturn::LeakStr,
                syn::parse_quote!(&'static str),
            ),
            syn::Type::Slice(row) => {
                let elem = &row.elem;
                (
                    syn::parse_quote!(::std::vec::Vec<#elem>),
                    FnReturn::LeakSlice,
                    syn::parse_quote!(&'static [#elem]),
                )
            }
            elem => (
                elem.clone(),
                FnReturn::LeakRef,
                syn::parse_quote!(&'static #elem),
            ),
        },
        syn::Type::Path(path) => {
            if let Some(last) = path.path.segments.last()
                && last.ident == "Result"
                && let syn::PathArguments::AngleBracketed(args) = &last.arguments
            {
                let type_args: Vec<&syn::Type> = args
                    .args
                    .iter()
                    .filter_map(|arg| match arg {
                        syn::GenericArgument::Type(t) => Some(t),
                        _ => None,
                    })
                    .collect();
                if type_args.len() == 1 {
                    return (type_args[0].clone(), FnReturn::OkWrap, ty.clone());
                }
            }
            (ty.clone(), FnReturn::Direct, ty.clone())
        }
        _ => (ty.clone(), FnReturn::Direct, ty.clone()),
    }
}

/// Whether it is lent for good: such a value is made and never given back.
fn is_static(lent: &syn::TypeReference) -> bool {
    lent.mutability.is_none()
        && lent
            .lifetime
            .as_ref()
            .is_some_and(|lifetime| lifetime.ident == "static")
}

/// One way to a value of a type.
struct Way {
    /// `Name::new`, `Name`, `Name::Variant`.
    path: String,
    /// The types it is given: `::<u64>`.
    given: String,
    /// The fields it names, if it names them.
    fields: Option<Vec<String>>,
    /// Whether it is written without arguments: `Name::Variant`.
    is_unit: bool,
    args: Vec<Given>,
    /// What stands behind the call, to come to the value.
    after: &'static str,
    /// Whether it may refuse what it is given.
    may_refuse: bool,
    /// Whether it goes on from a value of the type, its first argument: a method.
    is_step: bool,
}

struct Own {
    cfg: String,
    /// `<T: Clone, const N: usize>` and `<'static, T, N>`, with the names of the types in it.
    generics: String,
    args: String,
    /// ` where T: Ord`
    asked: String,
    params: Vec<String>,
    /// Which of those must be more than the type itself asks, for there to be a way.
    strict: BTreeSet<usize>,
    ways: Vec<Way>,
    /// Why there is none.
    why: Option<String>,
}

/// What must be made to make a value of some type.
#[derive(Default, Clone)]
struct Needs {
    own: BTreeSet<Key>,
    /// Those that may be left out: what stands in an `Option` or a `Vec`.
    may_lack: BTreeSet<Key>,
}

pub struct OwnTypes<'a> {
    symbols: &'a Symbols,
    types: BTreeMap<Key, Own>,
    aliases: HashMap<Key, syn::Type>,
    /// How far each type is from one that needs no other.
    ranks: BTreeMap<Key, usize>,
}

impl<'a> OwnTypes<'a> {
    pub fn of(program: &Program, symbols: &'a Symbols) -> Self {
        let mut own = Self {
            symbols,
            types: BTreeMap::new(),
            aliases: HashMap::new(),
            ranks: BTreeMap::new(),
        };
        let made = expanded(program);
        let mut found = Found::default();
        found.module(&made.program, program, "");
        found.settle();
        for (key, ty) in &found.types {
            own.types.insert(
                key.clone(),
                ty.read(&key.1, found.makers.get(key).map_or(&[], Vec::as_slice)),
            );
        }
        for key in found.twice {
            let why = "it is there in more than one form".to_string();
            own.types.insert(key, Own::none(String::new(), Some(why)));
        }
        own.aliases = found.aliases;
        own.settle();
        own
    }

    /// Leaves the ways that come to an end.
    fn settle(&mut self) {
        let keys: Vec<Key> = self.types.keys().cloned().collect();
        let mut needs: BTreeMap<Key, Vec<Result<Needs, String>>> = BTreeMap::new();
        for key in &keys {
            let of_way = |way: &Way| {
                let mut all = Needs::default();
                for (at, arg) in way.args.iter().enumerate() {
                    let of_arg = |ty: String| match &way.fields {
                        Some(fields) => format!("its `{}` is a `{ty}`", fields[at]),
                        None => format!("`{}` takes a `{ty}`", way.path),
                    };
                    self.needs(&arg.made, key, false, 0, &mut all)
                        .map_err(of_arg)?;
                }
                Ok(all)
            };
            needs.insert(
                key.clone(),
                self.types[key].ways.iter().map(of_way).collect(),
            );
        }
        let mut alive: BTreeSet<Key> = keys.iter().cloned().collect();
        let ranks = loop {
            let is_way = |way: &&Needs| {
                way.own
                    .iter()
                    .chain(&way.may_lack)
                    .all(|key| alive.contains(key))
            };
            let mut ranks: BTreeMap<Key, usize> = BTreeMap::new();
            loop {
                let mut more = Vec::new();
                for key in alive.iter().filter(|key| !ranks.contains_key(*key)) {
                    let ways = needs[key].iter().flatten().filter(is_way);
                    let rank = ways.filter_map(|way| rank_of(way, &ranks)).min();
                    more.extend(rank.map(|rank| (key.clone(), rank)));
                }
                if more.is_empty() {
                    break;
                }
                ranks.extend(more);
            }
            if ranks.len() == alive.len() {
                break ranks;
            }
            alive = ranks.into_keys().collect();
        };
        for key in &keys {
            let Some(own) = self.types.get_mut(key) else {
                continue;
            };
            let of_ways = needs.remove(key).unwrap_or_default();
            let first = of_ways.iter().find_map(|way| match way {
                Err(why) => Some(why.clone()),
                Ok(way) => {
                    let missing = way
                        .own
                        .iter()
                        .chain(&way.may_lack)
                        .find(|key| !ranks.contains_key(*key));
                    missing.map(|(_, name)| match *name == key.1 {
                        true => "to make one takes another".to_string(),
                        false => format!("it needs a `{name}`"),
                    })
                }
            });
            let mut fits = of_ways.iter().map(|way| {
                way.as_ref().is_ok_and(|way| {
                    way.own
                        .iter()
                        .chain(&way.may_lack)
                        .all(|key| ranks.contains_key(key))
                })
            });
            own.ways.retain(|_| fits.next().unwrap_or(false));
            if own.ways.is_empty() && own.why.is_none() {
                own.why = first;
            }
        }
        self.ranks = ranks;
    }

    /// What a value of a type needs; `Err` with the type there is no way to.
    fn needs(
        &self,
        ty: &syn::Type,
        at: &Key,
        may_lack: bool,
        depth: usize,
        all: &mut Needs,
    ) -> Result<(), String> {
        let none = || Err(written(ty));
        match ty {
            syn::Type::Paren(inner) => self.needs(&inner.elem, at, may_lack, depth, all),
            syn::Type::Group(inner) => self.needs(&inner.elem, at, may_lack, depth, all),
            syn::Type::Array(row) => self.needs(&row.elem, at, may_lack, depth, all),
            syn::Type::Reference(lent) if is_static(lent) => match &*lent.elem {
                syn::Type::Path(path) if path.path.is_ident("str") => Ok(()),
                syn::Type::Slice(row) => self.needs(&row.elem, at, true, depth, all),
                of => self.needs(of, at, may_lack, depth, all),
            },
            syn::Type::Tuple(parts) if parts.elems.len() <= 6 => parts
                .elems
                .iter()
                .try_for_each(|part| self.needs(part, at, may_lack, depth, all)),
            syn::Type::Path(path) if path.qself.is_none() => {
                let names = names_of(&path.path);
                let args = path.path.segments.last().map(|last| &last.arguments);
                let args: Vec<&syn::Type> = match args {
                    Some(syn::PathArguments::AngleBracketed(args)) => {
                        let types = args.args.iter().filter_map(|arg| match arg {
                            syn::GenericArgument::Type(ty) => Some(ty),
                            _ => None,
                        });
                        types.collect()
                    }
                    _ => Vec::new(),
                };
                if let ([name], Some(own)) = (names.as_slice(), self.types.get(at))
                    && own.params.contains(name)
                {
                    // Whoever names the type says what it is.
                    return Ok(());
                }
                let mut need = |key: Key| {
                    let strict = &self.types[&key].strict;
                    if args
                        .iter()
                        .enumerate()
                        .any(|(at, arg)| strict.contains(&at) && !is_plain(arg))
                    {
                        return none();
                    }
                    if may_lack {
                        all.may_lack.insert(key)
                    } else {
                        all.own.insert(key)
                    };
                    args.iter()
                        .try_for_each(|arg| self.needs(arg, at, may_lack, depth, all))
                };
                if names == ["crate", "__RsfxFn"] {
                    // It has one value at least.
                    return args
                        .iter()
                        .try_for_each(|arg| self.needs(arg, at, false, depth, all));
                }
                if names == ["Self"] && self.types.contains_key(at) {
                    return need(at.clone());
                }
                // An `impl` may stand in another module than its type.
                let names = if names == ["Self"] {
                    vec![at.1.clone()]
                } else {
                    names
                };
                let found = self.symbols.expand_to_alias(&names, &at.0);
                for found in &found {
                    let [name] = found.path.as_slice() else {
                        continue;
                    };
                    let key = (found.module.clone(), name.clone());
                    if self.types.contains_key(&key) {
                        return need(key);
                    }
                    if let Some(target) = self.aliases.get(&key).filter(|_| depth < MOST_ALIASES) {
                        return self
                            .needs(target, &key, may_lack, depth + 1, all)
                            .or_else(|_| none());
                    }
                }
                let in_std = found
                    .first()
                    .map_or(names.as_slice(), |found| found.path.as_slice());
                let in_std = match in_std {
                    [name] if PRELUDE.contains(&name.as_str()) => name,
                    [first, .., name] if ["std", "core", "alloc"].contains(&first.as_str()) => name,
                    _ => return none(),
                };
                let is_io_result = in_std == "Result"
                    && args.len() == 1
                    && found
                        .first()
                        .is_some_and(|f| f.path.iter().any(|s| s == "io"));
                let may_lack = match (in_std.as_str(), args.len()) {
                    ("Option" | "Vec" | "VecDeque" | "BTreeSet" | "HashSet", 1)
                    | ("BTreeMap" | "HashMap", 2) => true,
                    ("Box" | "Rc" | "Arc", 1) | ("Result", 2) => may_lack,
                    ("Result", 1) if is_io_result => may_lack,
                    ("Duration" | "PathBuf", 0) => return Ok(()),
                    ("u128" | "i128", _) => return none(),
                    (name, 0) if PRELUDE.contains(&name) => return Ok(()),
                    _ => return none(),
                };
                args.into_iter()
                    .try_for_each(|arg| self.needs(arg, at, may_lack, depth, all))
            }
            _ => none(),
        }
    }

    /// The types of the program a value of this one needs, in a module and, if it stands in an
    /// `impl`, of a type; `Err` with why there is no way to one.
    pub fn needed(
        &self,
        ty: &syn::Type,
        module: &str,
        owner: Option<&str>,
    ) -> Result<BTreeSet<Key>, String> {
        let at = (module.to_string(), owner.unwrap_or_default().to_string());
        let mut all = Needs::default();
        let no_way = |ty: &str, why: Option<&str>| {
            let why = why.map(|why| format!(": {why}")).unwrap_or_default();
            format!("there is no way to make a `{ty}`{why}")
        };
        self.needs(ty, &at, false, 0, &mut all)
            .map_err(|ty| no_way(&ty, None))?;
        let needed: BTreeSet<Key> = all.own.into_iter().chain(all.may_lack).collect();
        match needed.iter().find(|key| !self.ranks.contains_key(*key)) {
            Some(key) => Err(no_way(&key.1, self.why(key).as_deref())),
            None => Ok(needed),
        }
    }

    /// Why there is no way to a type, down to what is missing.
    fn why(&self, key: &Key) -> Option<String> {
        self.types.get(key).and_then(|own| own.why.clone())
    }

    /// What makes the values of these types and of all they need, by the module it stands in.
    pub fn makers(&self, of: BTreeSet<Key>) -> BTreeMap<String, String> {
        let mut out: BTreeMap<String, String> = BTreeMap::new();
        let mut done = BTreeSet::new();
        let mut left: Vec<Key> = of.into_iter().collect();
        while let Some(key) = left.pop() {
            if !done.insert(key.clone()) {
                continue;
            }
            let own = &self.types[&key];
            let mut ranks = Vec::new();
            for way in &own.ways {
                let mut all = Needs::default();
                for arg in &way.args {
                    // It was found to be there.
                    let _ = self.needs(&arg.made, &key, false, 0, &mut all);
                }
                ranks.push(rank_of(&all, &self.ranks).unwrap_or(usize::MAX));
                left.extend(all.own.into_iter().chain(all.may_lack));
            }
            out.entry(key.0.clone())
                .or_default()
                .push_str(&own.maker(&key.1, &ranks));
        }
        out
    }
}

fn rank_of(way: &Needs, ranks: &BTreeMap<Key, usize>) -> Option<usize> {
    let ranks: Option<Vec<usize>> = way.own.iter().map(|key| ranks.get(key).copied()).collect();
    ranks.map(|ranks| ranks.into_iter().max().map_or(0, |most| most + 1))
}

impl Own {
    fn none(cfg: String, why: Option<String>) -> Self {
        Self {
            cfg,
            generics: String::new(),
            args: String::new(),
            asked: String::new(),
            params: Vec::new(),
            strict: BTreeSet::new(),
            ways: Vec::new(),
            why,
        }
    }

    fn maker(&self, name: &str, ranks: &[usize]) -> String {
        const GEN: &str = "crate::__RsfxGen";
        let types = |way: &Way| -> Vec<String> {
            way.args
                .iter()
                .map(|arg| arg.made.to_token_stream().to_string())
                .collect()
        };
        let (mut samples, mut shrinks, mut builds, mut shows) =
            (String::new(), String::new(), String::new(), String::new());
        for (at, way) in self.ways.iter().enumerate() {
            let all = |method: &str, after: &str| -> String {
                types(way)
                    .iter()
                    .map(|ty| format!("<{ty} as {GEN}>::{method}{after}, "))
                    .collect()
            };
            samples.push_str(&format!(
                "{at} => vec![{}], ",
                all("sample", "(inputs, attempt)?")
            ));
            shrinks.push_str(&format!("&[{}], ", all("shrink", "")));
            let made: String = types(way)
                .iter()
                .enumerate()
                .map(|(at, ty)| {
                    format!("let mut __rsfx_{at} = <{ty} as {GEN}>::build(&parts[{at}])?; ")
                })
                .collect();
            let given = way
                .args
                .iter()
                .enumerate()
                .map(|(at, arg)| arg.hand(&format!("__rsfx_{at}")));
            let call = match &way.fields {
                _ if way.is_unit => way.path.clone(),
                Some(fields) => {
                    let set: Vec<String> = fields
                        .iter()
                        .zip(given)
                        .map(|(name, value)| format!("{name}: {value}"))
                        .collect();
                    format!("{} {{ {} }}", way.path, set.join(", "))
                }
                None => format!(
                    "{}{}({})",
                    way.path,
                    way.given,
                    given.collect::<Vec<_>>().join(", ")
                ),
            };
            let is_changed = way.is_step && way.args[0].handed == Handed::LentMut;
            builds.push_str(&match is_changed {
                true => format!("{at} => {{ {made}let _ = {call}; Some(__rsfx_0) }} "),
                false => format!(
                    "{at} => {{ {made}let made = {call}{}; Some(made) }} ",
                    way.after
                ),
            });
            let fields = way.fields.clone().unwrap_or_default();
            let form = match &way.fields {
                _ if way.is_unit => "crate::__RsfxForm::Unit".to_string(),
                Some(_) => format!("crate::__RsfxForm::Fields(&{fields:?})"),
                None => "crate::__RsfxForm::Call".to_string(),
            };
            shows.push_str(&format!(
                "({:?}, {form}, &[{}]), ",
                way.path,
                all("show", "")
            ));
        }
        let begin = self.ways.iter().filter(|way| !way.is_step).count();
        let may_refuse: Vec<bool> = self.ways.iter().map(|way| way.may_refuse).collect();
        format!(
            r#"
{cfg}impl{generics} {GEN} for {name}{args}{asked} {{
    fn sample(inputs: &mut crate::__RsfxInputs<'_>, attempt: usize) -> Option<crate::__RsfxTree> {{
        inputs.way::<Self>({name:?}, attempt, &{ranks:?}, {begin}, &{may_refuse:?}, &|way, inputs, attempt| Some(match way {{ {samples}_ => return None }}))
    }}
    fn shrink(tree: &crate::__RsfxTree) -> Vec<crate::__RsfxTree> {{ crate::__rsfx_shrink_way::<Self>(tree, {begin}, &[{shrinks}]) }}
    #[allow(clippy::all)]
    fn build(tree: &crate::__RsfxTree) -> Option<Self> {{
        let (way, parts) = tree.way();
        match way {{ {builds}_ => None }}
    }}
    fn show(tree: &crate::__RsfxTree) -> String {{ crate::__rsfx_show_way(tree, &[{shows}]) }}
}}
"#,
            cfg = self.cfg,
            generics = self.generics,
            args = self.args,
            asked = self.asked,
        )
    }
}

/// Whether a type is all that can be asked by the common traits: `Ord`, `Hash`, `Clone`, `Default`.
fn is_plain(ty: &syn::Type) -> bool {
    let syn::Type::Path(path) = ty else {
        return false;
    };
    path.path.get_ident().is_some_and(|name| {
        let name = name.to_string();
        PRELUDE.contains(&name.as_str()) && !["f32", "f64"].contains(&name.as_str())
    })
}

/// The declaration of a type.
struct Declared {
    attrs: Vec<syn::Attribute>,
    generics: syn::Generics,
    is_open: bool,
    /// The fields of the struct, or of each variant.
    shapes: Vec<(Option<String>, syn::Fields)>,
    is_public: bool,
    /// It holds capabilities.
    is_port: bool,
}

/// A function that gives a value of its type, or changes one.
struct Maker {
    way: Way,
    is_public: bool,
    /// It is `Default::default`.
    is_default: bool,
    /// What it asks of the types beyond the declaration, by their place.
    asks: Vec<(usize, String)>,
}

#[derive(Default)]
struct Found {
    types: BTreeMap<Key, Declared>,
    twice: BTreeSet<Key>,
    makers: BTreeMap<Key, Vec<Maker>>,
    /// The functions of `impl`s, until every type is known: by module, with the `impl`'s head.
    methods: Vec<(
        String,
        syn::ItemImpl,
        Vec<syn::Attribute>,
        bool,
        syn::Signature,
    )>,
    aliases: HashMap<Key, syn::Type>,
}

impl Declared {
    fn read(&self, name: &str, makers: &[Maker]) -> Own {
        let mut own = Own::none(cfg::text_of(&self.attrs), None);
        let refuse = |why: &str| Some(why.to_string());
        let held = Fitted::default();
        if self.is_port {
            own.why = refuse("it holds capabilities");
            return own;
        }
        self.read_generics(&mut own);
        // What others may put together from its fields may have any; else what is refused by who
        // makes it must not be tried.
        let has = |only_public: bool| {
            makers.iter().any(|maker| {
                !maker.is_default && !maker.way.is_step && (maker.is_public || !only_public)
            })
        };
        if !self.is_open && (has(false) || self.is_public) {
            let all = makers
                .iter()
                .filter(|maker| maker.is_default || maker.is_public || !has(true));
            let mut all: Vec<&Maker> = all.collect();
            // One that asks for more is there for fewer values: it is left where another begins.
            if all
                .iter()
                .any(|maker| !maker.way.is_step && maker.asks.is_empty())
            {
                all.retain(|maker| maker.asks.is_empty());
            }
            own.ways = all.iter().map(|maker| maker.way.again()).collect();
            self.ask_more(&mut own, all.iter().flat_map(|maker| &maker.asks));
            // First those that begin.
            own.ways.sort_by_key(|way| way.is_step);
            if own.ways.iter().all(|way| way.is_step) {
                own.ways.clear();
                own.why = refuse("its fields are private, and it has no constructor");
            }
            return own;
        }
        for (variant, fields) in &self.shapes {
            let path = match variant {
                Some(variant) => format!("{name}::{variant}"),
                None => name.to_string(),
            };
            let given = |field: &syn::Field| Given {
                made: held.held(&field.ty),
                handed: Handed::Value,
                seen_as: String::new(),
                takes: None,
                fn_return: FnReturn::Direct,
            };
            own.ways.push(Way {
                path,
                given: String::new(),
                fields: match fields {
                    syn::Fields::Named(fields) => Some(
                        fields
                            .named
                            .iter()
                            .flat_map(|field| &field.ident)
                            .map(ToString::to_string)
                            .collect(),
                    ),
                    _ => None,
                },
                is_unit: matches!(fields, syn::Fields::Unit),
                args: fields.iter().map(given).collect(),
                after: "",
                may_refuse: false,
                is_step: false,
            });
        }
        if own.ways.is_empty() {
            own.why = refuse("it has no value");
        }
        own
    }
}

impl Declared {
    fn read_generics(&self, own: &mut Own) {
        let (mut generics, mut args) = (Vec::new(), Vec::new());
        for param in &self.generics.params {
            match param {
                syn::GenericParam::Lifetime(_) => args.push("'static".to_string()),
                syn::GenericParam::Const(param) => {
                    let (name, ty) = (&param.ident, param.ty.to_token_stream());
                    generics.push(format!("const {name}: {ty}"));
                    args.push(name.to_string());
                }
                syn::GenericParam::Type(param) => {
                    let name = param.ident.to_string();
                    let bounds: String = self
                        .bounds(&name)
                        .iter()
                        .map(|bound| format!("{bound} + "))
                        .collect();
                    generics.push(format!("{name}: {bounds}crate::__RsfxGen + 'static"));
                    args.push(name.clone());
                    own.params.push(name);
                }
            }
        }
        let listed = |all: Vec<String>| {
            if all.is_empty() {
                all.concat()
            } else {
                format!("<{}>", all.join(", "))
            }
        };
        (own.generics, own.args) = (listed(generics), listed(args));
    }

    /// The types of the declaration have to be these, too.
    fn ask_more<'m>(&self, own: &mut Own, asks: impl Iterator<Item = &'m (usize, String)>) {
        let asks: BTreeSet<&(usize, String)> = asks.collect();
        let mut of_types: Vec<String> = Vec::new();
        for (at, bound) in asks {
            own.strict.insert(*at);
            of_types.push(format!("{}: {bound}", own.params[*at]));
        }
        if !of_types.is_empty() {
            own.asked = format!(" where {}", of_types.join(", "));
        }
    }

    /// The traits it asks of one of its types.
    fn bounds(&self, name: &str) -> Vec<String> {
        let param = self
            .generics
            .type_params()
            .find(|param| param.ident == name);
        param.map_or_else(Vec::new, |param| traits_of(&self.generics, param))
    }
}

/// The traits a parameter is bound by, as written; a value that is made always has a size.
fn traits_of(generics: &syn::Generics, param: &syn::TypeParam) -> Vec<String> {
    let bounds = bounds_on(generics, param);
    let traits = bounds.iter().filter(|bound| match bound {
        syn::TypeParamBound::Trait(bound) => {
            matches!(bound.modifier, syn::TraitBoundModifier::None)
        }
        _ => false,
    });
    traits
        .map(|bound| bound.to_token_stream().to_string())
        .collect()
}

impl Way {
    fn again(&self) -> Self {
        Self {
            path: self.path.clone(),
            given: self.given.clone(),
            fields: self.fields.clone(),
            args: self.args.clone(),
            ..*self
        }
    }
}

impl Found {
    /// `written` is the module as the program writes it. What makes a value is written behind the
    /// items of its module, so that there is no place for that of a type in a `mod` that a macro
    /// makes: it is not known here.
    fn module(&mut self, program: &Program, written: &Program, module: &str) {
        for item in &program.items {
            match item {
                Item::RawRust { text, .. } => self.raw(text, module, false),
                Item::LinearStruct(decl, _) => self.raw(&decl.raw_struct, module, false),
                Item::EffectStruct(decl) => self.raw(&decl.raw_struct, module, true),
                Item::ImplBlock(block) => {
                    let Ok(header) =
                        syn::parse_str::<syn::ItemImpl>(&format!("{} {{}}", block.header))
                    else {
                        continue;
                    };
                    for func in &block.methods {
                        if let Some(sig) = signature(func) {
                            let is_public = func.visibility.is_public();
                            let method = (
                                module.to_string(),
                                header.clone(),
                                cfg::outer(&func.attr_text()),
                                is_public,
                                sig,
                            );
                            self.methods.push(method);
                        }
                    }
                }
                Item::ModInline { name, program, .. } => {
                    let written = written.items.iter().find_map(|item| match item {
                        Item::ModInline {
                            name: of, program, ..
                        } if of == name => Some(program),
                        _ => None,
                    });
                    if let Some(written) = written {
                        self.module(program, written, &submodule(module, name));
                    }
                }
                _ => {}
            }
        }
    }

    fn raw(&mut self, text: &str, module: &str, is_port: bool) {
        // One that cannot be read is an error of rustc.
        for item in syn::parse_file(text)
            .map(|file| file.items)
            .unwrap_or_default()
        {
            let is_public =
                |visibility: &syn::Visibility| !matches!(visibility, syn::Visibility::Inherited);
            let (name, declared) = match item {
                syn::Item::Struct(decl) => {
                    let declared = Declared {
                        is_open: decl.fields.iter().all(|field| is_public(&field.vis)),
                        attrs: decl.attrs,
                        generics: decl.generics,
                        shapes: vec![(None, decl.fields)],
                        is_public: is_public(&decl.vis),
                        is_port,
                    };
                    (decl.ident, declared)
                }
                syn::Item::Enum(decl) => {
                    let kept = decl
                        .variants
                        .into_iter()
                        .filter(|variant| Pred::of(&variant.attrs).is_none());
                    let declared = Declared {
                        attrs: decl.attrs,
                        generics: decl.generics,
                        is_open: true,
                        shapes: kept
                            .map(|variant| (Some(variant.ident.to_string()), variant.fields))
                            .collect(),
                        is_public: is_public(&decl.vis),
                        is_port,
                    };
                    (decl.ident, declared)
                }
                syn::Item::Type(decl) => {
                    if decl.generics.params.is_empty() {
                        self.aliases
                            .insert((module.to_string(), decl.ident.to_string()), *decl.ty);
                    }
                    continue;
                }
                syn::Item::Impl(block) => {
                    let head = syn::ItemImpl {
                        items: Vec::new(),
                        ..block.clone()
                    };
                    for item in block.items {
                        if let syn::ImplItem::Fn(func) = item {
                            let is_public = is_public(&func.vis);
                            self.methods.push((
                                module.to_string(),
                                head.clone(),
                                func.attrs,
                                is_public,
                                func.sig,
                            ));
                        }
                    }
                    continue;
                }
                _ => continue,
            };
            let name = name.to_string();
            let key = (module.to_string(), name.clone());
            let derives_default = declared.attrs.iter().any(|attr| {
                attr.path().is_ident("derive")
                    && attr.meta.to_token_stream().to_string().contains("Default")
            });
            // One with types asks it of them, too.
            if derives_default && declared.generics.type_params().next().is_none() {
                self.makers
                    .entry(key.clone())
                    .or_default()
                    .push(default_of(&name));
            }
            if self.types.insert(key.clone(), declared).is_some() {
                self.twice.insert(key);
            }
        }
    }

    fn settle(&mut self) {
        for (module, block, attrs, is_public, sig) in std::mem::take(&mut self.methods) {
            self.maker(&block, &attrs, is_public, &sig, &module);
        }
    }

    /// The names the type itself gives its types, for those of an `impl` of it; `None` where the
    /// `impl` is of some of its values only.
    fn names_in(
        &self,
        block: &syn::ItemImpl,
        args: &syn::PathArguments,
        key: &Key,
    ) -> Option<(Fitted, Vec<(usize, String)>)> {
        let declared = self.types.get(key)?;
        let own: Vec<&syn::TypeParam> = declared.generics.type_params().collect();
        if declared.generics.const_params().next().is_some() {
            return None;
        }
        let given: Vec<&syn::Type> = match args {
            syn::PathArguments::AngleBracketed(args) => {
                let types = args.args.iter().filter_map(|arg| match arg {
                    syn::GenericArgument::Type(ty) => Some(ty),
                    _ => None,
                });
                types.collect()
            }
            _ => Vec::new(),
        };
        if own.len() != given.len() {
            return None;
        }
        let (mut names, mut asks) = (Vec::new(), Vec::new());
        for (at, (own, given)) in own.iter().zip(given).enumerate() {
            let syn::Type::Path(given) = given else {
                return None;
            };
            let given = given.path.get_ident()?;
            let param = block
                .generics
                .type_params()
                .find(|param| param.ident == *given)?;
            let asked = declared.bounds(&own.ident.to_string());
            let more = traits_of(&block.generics, param)
                .into_iter()
                .filter(|bound| !asked.contains(bound));
            for bound in more {
                const COMMON: [&str; 8] = [
                    "Clone",
                    "Debug",
                    "Default",
                    "PartialEq",
                    "Eq",
                    "PartialOrd",
                    "Ord",
                    "Hash",
                ];
                let name = bound
                    .rsplit("::")
                    .next()
                    .unwrap_or(&bound)
                    .trim()
                    .to_string();
                if !COMMON.contains(&name.as_str()) {
                    return None;
                }
                asks.push((at, bound));
            }
            names.push((given.to_string(), own.ident.clone()));
        }
        Some((Fitted::names(names), asks))
    }

    /// Keeps a function that makes a value of its type, if it can be called with values alone.
    fn maker(
        &mut self,
        block: &syn::ItemImpl,
        attrs: &[syn::Attribute],
        is_public: bool,
        sig: &syn::Signature,
        module: &str,
    ) {
        let syn::Type::Path(ty) = &*block.self_ty else {
            return;
        };
        let Some(last) = ty
            .path
            .segments
            .last()
            .filter(|_| ty.path.segments.len() == 1)
        else {
            return;
        };
        let name = last.ident.to_string();
        let key = (module.to_string(), name.clone());
        let Some((names, asks)) = self.names_in(block, &last.arguments, &key) else {
            return;
        };
        let kept = Pred::of(&block.attrs).is_none() && Pred::of(attrs).is_none();
        if let Some((_, of_trait, _)) = &block.trait_ {
            if kept && of_trait.is_ident("Default") && sig.ident == "default" {
                self.makers.entry(key).or_default().push(default_of(&name));
            }
            return;
        }
        let is_plain = sig.asyncness.is_none() && sig.unsafety.is_none();
        let Ok(fitted) = Fitted::of(&sig.generics) else {
            return;
        };
        let fitted = names.and(&fitted);
        // What a value may hold has to outlive the call that makes it.
        let holds = self.types[&key].generics.lifetimes().next().is_some();
        let taken = |ty: &syn::Type| {
            if holds {
                fitted.held(ty)
            } else {
                fitted.taken(ty)
            }
        };
        let receiver = sig.receiver();
        let changes =
            receiver.is_some_and(|this| this.reference.is_some() && this.mutability.is_some());
        let itself = |ty: &syn::Type| {
            let same =
                |path: &syn::Path| path.segments.len() == 1 && path.segments[0].ident == name;
            matches!(ty, syn::Type::Path(path) if path.path.is_ident("Self") || same(&path.path))
        };
        let after = match &sig.output {
            // What it gives is not asked for: it is what it does to the value.
            _ if changes => "",
            syn::ReturnType::Default => return,
            syn::ReturnType::Type(_, ty) if itself(ty) => "",
            syn::ReturnType::Type(_, ty) => {
                let syn::Type::Path(path) = &**ty else { return };
                let Some(last) = path.path.segments.last() else {
                    return;
                };
                let syn::PathArguments::AngleBracketed(args) = &last.arguments else {
                    return;
                };
                match (last.ident.to_string().as_str(), args.args.first()) {
                    ("Option", Some(syn::GenericArgument::Type(ty))) if itself(ty) => "?",
                    ("Result", Some(syn::GenericArgument::Type(ty))) if itself(ty) => ".ok()?",
                    _ => return,
                }
            }
        };
        let args: Option<Vec<Given>> = sig
            .inputs
            .iter()
            .map(|input| match input {
                syn::FnArg::Typed(input) => Some(Given::of(&taken(&input.ty))),
                syn::FnArg::Receiver(this) if this.colon_token.is_none() => {
                    Some(Given::of(&this.ty))
                }
                syn::FnArg::Receiver(_) => None,
            })
            .collect();
        let (true, true, Some(args)) = (kept, is_plain, args) else {
            return;
        };
        let way = Way {
            path: format!("{name}::{}", sig.ident),
            given: fitted.given.clone(),
            fields: None,
            is_unit: false,
            args,
            after,
            may_refuse: true,
            is_step: receiver.is_some(),
        };
        self.makers.entry(key).or_default().push(Maker {
            way,
            is_public,
            is_default: false,
            asks,
        });
    }
}

/// A type as one writes it.
fn written(ty: &syn::Type) -> String {
    let mut text = ty.to_token_stream().to_string();
    for (from, to) in [
        (" <", "<"),
        ("< ", "<"),
        (" >", ">"),
        (" :: ", "::"),
        ("& ", "&"),
        (" ,", ","),
        (" (", "("),
        ("( ", "("),
        (" )", ")"),
    ] {
        text = text.replace(from, to);
    }
    text
}

fn default_of(name: &str) -> Maker {
    let path = format!("{name}::default");
    let way = Way {
        path,
        given: String::new(),
        fields: None,
        is_unit: false,
        args: Vec::new(),
        after: "",
        may_refuse: true,
        is_step: false,
    };
    Maker {
        way,
        is_public: true,
        is_default: true,
        asks: Vec::new(),
    }
}

/// The head of a function that has no effect.
fn signature(func: &FnDecl) -> Option<syn::Signature> {
    if !func.effects.is_empty() || func.qualifiers.is_async || func.qualifiers.is_unsafe {
        return None;
    }
    let mut sig = syn::parse_str::<syn::ItemFn>(&head_of(func)).ok()?.sig;
    sig.ident = syn::parse_str(&func.name).ok()?;
    Some(sig)
}
