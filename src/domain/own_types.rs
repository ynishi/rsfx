//! How `rsfx test` constructs values of the program's own types: with the `#[generator]` of the type
//! ([`generators`](crate::domain::generators)) and nothing else, if it has one. Otherwise through
//! the constructors, fields, and methods that other code may use, so that it never tests a value
//! that the program itself could not construct.

use std::collections::{BTreeMap, BTreeSet};

use quote::ToTokens;

use crate::domain::ast::{FnDecl, Item, Program};
use crate::domain::cfg::{self, Pred};
use crate::domain::fitted::{Instantiation, bounds_on, type_for};
use crate::domain::generators::{Generator, Generators, Output, TypeName};
use crate::domain::macros::Configured;
use crate::domain::symbols::{Symbols, head_of, names_of, submodule};
use crate::domain::type_decls::{
    Head, Key, Scoped, TypeDecl, TypeDecls, TypeScope, arguments_of, written_module,
};
use crate::domain::word::{Word, is_name, path_key};

/// The maximum depth of `type Name = ..;` aliases that are resolved.
const MOST_ALIASES: usize = 8;

/// The types of the standard library that need no `use`.
const PRELUDE: [&str; 21] = [
    "u8", "u16", "u32", "u64", "usize", "i8", "i16", "i32", "i64", "isize", "f32", "f64", "bool",
    "char", "String", "Option", "Vec", "Box", "Result", "u128", "i128",
];

/// How an argument is passed: by value or by reference.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PassBy {
    Value,
    Ref,
    /// `&mut`
    RefMut,
}

/// How a generated function argument transforms the sampled value before returning it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FnReturn {
    Direct,
    /// An alias of a `Result` with one type argument, `T` (e.g. `anyhow::Result<T>`,
    /// `io::Result<T>`).
    OkWrap,
    /// Shared reference `&T` -> `&*Box::leak(Box::new(val))`.
    LeakRef,
    /// Shared string slice `&str` -> `&*Box::leak(val.into_boxed_str())`.
    LeakStr,
    /// Shared slice `&[T]` -> `&*Box::leak(val.into_boxed_slice())`.
    LeakSlice,
}

/// The value to generate for a parameter: a `Vec<T>` for `&[T]`, a `T` for `impl Into<T>`.
#[derive(Clone)]
pub struct ParamGen {
    pub generated: syn::Type,
    pub pass_by: PassBy,
    /// The type of the argument's `let` binding, as far as it can be written.
    pub binding_ty: String,
    /// The number of parameters, if the argument is a function.
    arity: Option<usize>,
    /// Return-value adaptation for generated function arguments.
    fn_return: FnReturn,
}

impl ParamGen {
    /// `scope` is the module of the signature.
    pub fn of(ty: &syn::Type, scope: &TypeScope<'_>) -> Self {
        let value = |generated: syn::Type| Self {
            binding_ty: generated.to_token_stream().to_string(),
            generated,
            pass_by: PassBy::Value,
            arity: None,
            fn_return: FnReturn::Direct,
        };
        let (referent, pass_by) = match ty {
            syn::Type::Reference(reference) if reference.mutability.is_some() => {
                (&*reference.elem, PassBy::RefMut)
            }
            syn::Type::Reference(reference) => (&*reference.elem, PassBy::Ref),
            _ => (ty, PassBy::Value),
        };
        if let Some((generated, arity, binding_ty, fn_return)) = function(referent, pass_by, scope)
        {
            return Self {
                generated,
                pass_by,
                binding_ty,
                arity: Some(arity),
                fn_return,
            };
        }
        match ty {
            syn::Type::Paren(inner) => Self::of(&inner.elem, scope),
            syn::Type::Group(inner) => Self::of(&inner.elem, scope),
            syn::Type::Reference(reference) if !is_static(reference) => {
                let mut binding_ty = reference.clone();
                binding_ty.lifetime = None;
                Self {
                    generated: match &*reference.elem {
                        syn::Type::Slice(slice) => {
                            let of = &slice.elem;
                            syn::parse_quote!(::std::vec::Vec<#of>)
                        }
                        syn::Type::Path(path) if is_name(&path.path, "str") => {
                            syn::parse_quote!(::std::string::String)
                        }
                        // Generate the concrete type that replaces the `impl Trait`.
                        of @ syn::Type::ImplTrait(_) => {
                            let of = Self::of(of, scope);
                            *binding_ty.elem = of.generated.clone();
                            of.generated
                        }
                        of => of.clone(),
                    },
                    pass_by: if reference.mutability.is_some() {
                        PassBy::RefMut
                    } else {
                        PassBy::Ref
                    },
                    binding_ty: binding_ty.to_token_stream().to_string(),
                    arity: None,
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

    /// The expression that passes the generated value `name` as the argument.
    pub fn pass(&self, name: &str) -> String {
        let name = &match self.arity {
            None => name.to_string(),
            Some(arity) => {
                let args: Vec<String> = (0..arity).map(|at| format!("__rsfx_a{at}")).collect();
                let keys: String = args
                    .iter()
                    .map(|arg| format!("(&&crate::__rsfx::__RsfxKey(&{arg})).key(), "))
                    .collect();
                let call = format!("{name}.call(&[{keys}])");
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
                    "(|{}| {{ use crate::__rsfx::{{__RsfxPlainKey, __RsfxDebugKey}}; {body} }})",
                    args.join(", ")
                )
            }
        };
        match self.pass_by {
            PassBy::Value => name.to_string(),
            PassBy::Ref => format!("&{name}"),
            PassBy::RefMut => format!("&mut {name}"),
        }
    }

    /// The `let` statement that binds the argument to its pattern, for a `requires` to use.
    pub fn bind(&self, pattern: &str, name: &str) -> String {
        let value = self.pass(name);
        let borrow = if self.arity.is_some() && self.pass_by == PassBy::Value {
            "&mut "
        } else {
            ""
        };
        format!("let {pattern}: {} = {borrow}{value}; ", self.binding_ty)
    }
}

/// For `impl Fn(A) -> R` or `dyn Fn(A) -> R`, returns the type to generate, the number of
/// parameters, the type of a reference to it, and how to adapt its return value.
fn function(
    ty: &syn::Type,
    pass_by: PassBy,
    scope: &TypeScope<'_>,
) -> Option<(syn::Type, usize, String, FnReturn)> {
    let bounds = match ty {
        syn::Type::Paren(inner) => return function(&inner.elem, pass_by, scope),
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
        match (Word::of(&last.ident).key(), &last.arguments) {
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
    let output = match &of.output {
        syn::ReturnType::Default => syn::parse_quote!(()),
        syn::ReturnType::Type(_, ty) => (**ty).clone(),
    };
    let (generated_output, fn_return, binding_output) = adapt_fn_return(&output, scope);
    let inputs = &of.inputs;
    let binding_ty = match pass_by {
        PassBy::Ref => quote::quote!(&dyn ::core::ops::Fn(#inputs) -> #binding_output),
        _ => quote::quote!(&mut dyn ::core::ops::FnMut(#inputs) -> #binding_output),
    }
    .to_string();
    Some((
        syn::parse_quote!(crate::__rsfx::__RsfxFn<#generated_output>),
        of.inputs.len(),
        binding_ty,
        fn_return,
    ))
}

/// Adapt the return types for `__RsfxFn` that are a reference, or an alias of a `Result` with one type
/// argument, the `T` of its `Ok`.
fn adapt_fn_return(ty: &syn::Type, scope: &TypeScope<'_>) -> (syn::Type, FnReturn, syn::Type) {
    match ty {
        syn::Type::Paren(inner) => adapt_fn_return(&inner.elem, scope),
        syn::Type::Group(inner) => adapt_fn_return(&inner.elem, scope),
        syn::Type::Reference(reference) if reference.mutability.is_none() => match &*reference.elem
        {
            syn::Type::Path(path) if is_name(&path.path, "str") => (
                syn::parse_quote!(::std::string::String),
                FnReturn::LeakStr,
                syn::parse_quote!(&'static str),
            ),
            syn::Type::Slice(slice) => {
                let elem = &slice.elem;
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
            let type_args = path.path.segments.last().map_or(0, |last| {
                arguments_of(last)
                    .filter(|arg| matches!(arg, syn::GenericArgument::Type(_)))
                    .count()
            });
            if type_args == 1
                && let Head::Result(Some(value)) = scope.head(ty)
                && value.in_signature
            {
                return (value.ty.clone(), FnReturn::OkWrap, ty.clone());
            }
            (ty.clone(), FnReturn::Direct, ty.clone())
        }
        _ => (ty.clone(), FnReturn::Direct, ty.clone()),
    }
}

/// Whether the reference is a shared `&'static` one: `rsfx test` leaks a generated value to make it.
fn is_static(reference: &syn::TypeReference) -> bool {
    reference.mutability.is_none()
        && reference
            .lifetime
            .as_ref()
            .is_some_and(|lifetime| lifetime.ident == "static")
}

/// A way to construct a value of a type: a constructor, a struct literal, an enum variant, or a
/// method that takes a value of the type.
#[derive(Clone)]
struct Constructor {
    /// `Name::new`, `Name`, `Name::Variant`, or the name of a generator.
    path: String,
    /// The generic arguments of the call: `::<u64>`.
    turbofish: String,
    /// The names of the fields, for a struct literal with named fields.
    fields: Option<Vec<String>>,
    /// Whether it is written without arguments: `Name::Variant`.
    is_unit: bool,
    args: Vec<ParamGen>,
    /// The suffix of the call that gets the value out of its return type: `?` or `.ok()?`.
    suffix: &'static str,
    /// Whether the call may fail on its arguments.
    is_fallible: bool,
    /// Whether it is a method: its first argument is a value of the type.
    is_method: bool,
}

struct OwnType {
    cfg: String,
    /// Where the names in the arguments of its constructors are resolved, and where its generator
    /// `impl` is placed: the type itself, or the module of its `#[generator]` with no name.
    scope: Key,
    /// Whether its only constructor is a `#[generator]`.
    has_generator: bool,
    /// `<T: Clone, const N: usize>`, and the type that the `impl` is for: `Name<'static, T, N>`.
    generics: String,
    header: String,
    /// ` where T: Ord`
    where_clause: String,
    params: Vec<Word>,
    /// The indices of the type parameters that a constructor bounds more than the type declaration
    /// does.
    extra_bounded: BTreeSet<usize>,
    constructors: Vec<Constructor>,
    /// Why no value of the type can be generated.
    reason: Option<String>,
}

/// The types of the program that are needed to construct a value of some type.
#[derive(Default, Clone)]
struct Needs {
    own: BTreeSet<Key>,
    /// Those that a value can do without: type arguments of an `Option` or a `Vec`.
    optional: BTreeSet<Key>,
}

pub struct OwnTypes<'a> {
    symbols: &'a Symbols,
    decls: TypeDecls,
    types: BTreeMap<Key, OwnType>,
    /// The depth of each type: 0 for a type that needs no other type of the program.
    ranks: BTreeMap<Key, usize>,
}

impl<'a> OwnTypes<'a> {
    pub fn of(configured: &Configured<'_>, symbols: &'a Symbols) -> Self {
        let decls = TypeDecls::of(configured);
        let mut types = BTreeMap::new();
        let mut found = Found {
            decls: &decls,
            symbols,
            constructors: BTreeMap::new(),
            methods: Vec::new(),
        };
        found.derived_defaults();
        found.module(&configured.expanded, configured.written, "");
        found.settle();
        let generators = Generators::of(configured, &decls, symbols);
        // A generator `impl` is appended to the items of its module in the source, so a type in a
        // `mod` that is expanded from a macro has no place for one, except next to a `#[generator]`.
        for (key, ty) in &decls.types {
            let generator = generators.for_type(key);
            if ty.has_place || generator.is_some() {
                let constructors = found.constructors.get(key);
                let constructors = constructors.map_or(&[][..], Vec::as_slice);
                let generator =
                    generator.map(|generator| (generator, decls.scope(symbols, &generator.module)));
                types.insert(key.clone(), ty.read(key, constructors, generator));
            }
        }
        for key in &decls.duplicates {
            if decls.types[key].has_place {
                let reason = "it has more than one definition".to_string();
                let none = OwnType::none(String::new(), key.clone(), Some(reason));
                types.insert(key.clone(), none);
            }
        }
        let mut own = Self {
            symbols,
            decls,
            types,
            ranks: BTreeMap::new(),
        };
        own.settle();
        own
    }

    /// The scope of a module.
    pub fn scope<'s>(&'s self, module: &'s str) -> TypeScope<'s> {
        self.decls.scope(self.symbols, module)
    }

    /// Keeps the constructors whose recursion terminates.
    fn settle(&mut self) {
        let keys: Vec<Key> = self.types.keys().cloned().collect();
        let mut needs: BTreeMap<Key, Vec<Result<Needs, String>>> = BTreeMap::new();
        for key in &keys {
            let own = &self.types[key];
            let needs_of = |ctor: &Constructor| {
                let mut all = Needs::default();
                for (at, arg) in ctor.args.iter().enumerate() {
                    let of_arg = |ty: String| match &ctor.fields {
                        Some(fields) => format!("field `{}` has type `{ty}`", fields[at]),
                        None if ctor.is_method => {
                            format!("method `{}` takes a `{ty}`", ctor.path)
                        }
                        None if own.has_generator => {
                            format!("generator `{}` takes a `{ty}`", ctor.path)
                        }
                        None => format!("constructor `{}` takes a `{ty}`", ctor.path),
                    };
                    self.needs(&arg.generated, &own.scope, false, 0, &mut all)
                        .map_err(of_arg)?;
                }
                Ok(all)
            };
            needs.insert(key.clone(), own.constructors.iter().map(needs_of).collect());
        }
        let mut alive: BTreeSet<Key> = keys.iter().cloned().collect();
        let ranks = loop {
            let is_usable = |needs: &&Needs| {
                needs
                    .own
                    .iter()
                    .chain(&needs.optional)
                    .all(|key| alive.contains(key))
            };
            let mut ranks: BTreeMap<Key, usize> = BTreeMap::new();
            loop {
                let mut more = Vec::new();
                for key in alive.iter().filter(|key| !ranks.contains_key(*key)) {
                    let usable = needs[key].iter().flatten().filter(is_usable);
                    let rank = usable.filter_map(|needs| rank_of(needs, &ranks)).min();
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
            let of_constructors = needs.remove(key).unwrap_or_default();
            let first = of_constructors.iter().find_map(|needs| match needs {
                Err(reason) => Some(reason.clone()),
                Ok(needs) => {
                    let missing = needs
                        .own
                        .iter()
                        .chain(&needs.optional)
                        .find(|key| !ranks.contains_key(*key));
                    missing.map(|(_, name)| match *name == key.1 {
                        true => "it is recursive and has no base case".to_string(),
                        false => format!("it requires a `{}`", name.written()),
                    })
                }
            });
            let mut fits = of_constructors.iter().map(|needs| {
                needs.as_ref().is_ok_and(|needs| {
                    needs
                        .own
                        .iter()
                        .chain(&needs.optional)
                        .all(|key| ranks.contains_key(key))
                })
            });
            own.constructors.retain(|_| fits.next().unwrap_or(false));
            if own.constructors.is_empty() && own.reason.is_none() {
                own.reason = first;
            }
        }
        self.ranks = ranks;
    }

    /// Adds the types that a value of `ty` needs to `all`; `Err` with the type that cannot be
    /// generated.
    fn needs(
        &self,
        ty: &syn::Type,
        at: &Key,
        optional: bool,
        depth: usize,
        all: &mut Needs,
    ) -> Result<(), String> {
        let none = || Err(display_type(ty));
        match ty {
            syn::Type::Paren(inner) => self.needs(&inner.elem, at, optional, depth, all),
            syn::Type::Group(inner) => self.needs(&inner.elem, at, optional, depth, all),
            syn::Type::Array(array) => self.needs(&array.elem, at, optional, depth, all),
            syn::Type::Reference(reference) if is_static(reference) => match &*reference.elem {
                syn::Type::Path(path) if is_name(&path.path, "str") => Ok(()),
                syn::Type::Slice(slice) => self.needs(&slice.elem, at, true, depth, all),
                of => self.needs(of, at, optional, depth, all),
            },
            syn::Type::Tuple(parts) if parts.elems.len() <= 6 => parts
                .elems
                .iter()
                .try_for_each(|part| self.needs(part, at, optional, depth, all)),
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
                    // The caller chooses the type argument for a parameter of the type itself.
                    return Ok(());
                }
                let mut need = |key: Key| {
                    let extra_bounded = &self.types[&key].extra_bounded;
                    if args
                        .iter()
                        .enumerate()
                        .any(|(at, arg)| extra_bounded.contains(&at) && !is_plain(arg))
                    {
                        return none();
                    }
                    if optional {
                        all.optional.insert(key)
                    } else {
                        all.own.insert(key)
                    };
                    args.iter()
                        .try_for_each(|arg| self.needs(arg, at, optional, depth, all))
                };
                if names == ["crate", "__rsfx", "__RsfxFn"] {
                    // A generated function always has at least one return value.
                    return args
                        .iter()
                        .try_for_each(|arg| self.needs(arg, at, false, depth, all));
                }
                if names == ["Self"] && self.types.contains_key(at) {
                    return need(at.clone());
                }
                // An `impl` may be in another module than its type.
                let names = if names == ["Self"] {
                    vec![at.1.clone()]
                } else {
                    names
                };
                // `::std::string::String` starts at a crate, also in a module with a `mod std`.
                let found = match path.path.leading_colon {
                    Some(_) => Vec::new(),
                    None => self.symbols.expand_to_alias(&names, &at.0),
                };
                for found in &found {
                    let [name] = found.path.as_slice() else {
                        continue;
                    };
                    let key = (found.module.clone(), name.clone());
                    if self.types.contains_key(&key) {
                        return need(key);
                    }
                    let alias = self.decls.aliases.get(&key);
                    let alias = alias.filter(|alias| alias.has_place && alias.params.is_empty());
                    if let Some(alias) = alias.filter(|_| depth < MOST_ALIASES) {
                        return self
                            .needs(&alias.ty, &key, optional, depth + 1, all)
                            .or_else(|_| none());
                    }
                }
                // A `type` with parameters is not followed here, so one that stands for a type of the
                // program must not be taken for the type of the standard library of its name.
                if matches!(self.scope(&at.0).head(ty), Head::Own(..)) {
                    return none();
                }
                let resolved = found
                    .first()
                    .map_or(names.as_slice(), |found| found.path.as_slice());
                let in_std = match resolved {
                    [name] if PRELUDE.contains(&name.key()) => name,
                    [first, .., name] if ["std", "core", "alloc"].contains(&first.key()) => name,
                    _ => return none(),
                };
                let is_io_result = in_std == "Result"
                    && args.len() == 1
                    && resolved.iter().any(|segment| segment == "io");
                let optional = match (in_std.key(), args.len()) {
                    ("Option" | "Vec" | "VecDeque" | "BTreeSet" | "HashSet", 1)
                    | ("BTreeMap" | "HashMap", 2) => true,
                    ("Box" | "Rc" | "Arc", 1) | ("Result", 2) => optional,
                    ("Result", 1) if is_io_result => optional,
                    ("Duration" | "PathBuf", 0) => return Ok(()),
                    (name, 0) if PRELUDE.contains(&name) => return Ok(()),
                    _ => return none(),
                };
                args.into_iter()
                    .try_for_each(|arg| self.needs(arg, at, optional, depth, all))
            }
            _ => none(),
        }
    }

    /// Returns the types of the program that a value of `ty` needs, as used in a module and, inside
    /// an `impl`, in the `impl` of `owner`; `Err` with why no value can be generated.
    pub fn needed(
        &self,
        ty: &syn::Type,
        module: &str,
        owner: Option<&Word>,
    ) -> Result<BTreeSet<Key>, String> {
        let at = (module.to_string(), owner.cloned().unwrap_or_default());
        let mut all = Needs::default();
        let cannot_generate = |ty: &str, reason: Option<&str>| {
            let reason = reason
                .map(|reason| format!(": {reason}"))
                .unwrap_or_default();
            format!("cannot generate a value of type `{ty}`{reason}")
        };
        self.needs(ty, &at, false, 0, &mut all)
            .map_err(|ty| cannot_generate(&ty, None))?;
        let needed: BTreeSet<Key> = all.own.into_iter().chain(all.optional).collect();
        match needed.iter().find(|key| !self.ranks.contains_key(*key)) {
            Some(key) => Err(cannot_generate(
                key.1.written(),
                self.reason(key).as_deref(),
            )),
            None => Ok(needed),
        }
    }

    /// Returns why no value of the type can be generated, including the missing type.
    fn reason(&self, key: &Key) -> Option<String> {
        self.types.get(key).and_then(|own| own.reason.clone())
    }

    /// Returns the generator `impl`s of these types and of all the types they need, by module.
    pub fn generator_impls(&self, of: BTreeSet<Key>) -> BTreeMap<String, String> {
        let mut out: BTreeMap<String, String> = BTreeMap::new();
        let mut done = BTreeSet::new();
        let mut left: Vec<Key> = of.into_iter().collect();
        while let Some(key) = left.pop() {
            if !done.insert(key.clone()) {
                continue;
            }
            let own = &self.types[&key];
            let mut ranks = Vec::new();
            for ctor in &own.constructors {
                let mut all = Needs::default();
                for arg in &ctor.args {
                    // `settle` kept only constructors whose arguments can be generated.
                    let _ = self.needs(&arg.generated, &own.scope, false, 0, &mut all);
                }
                ranks.push(rank_of(&all, &self.ranks).unwrap_or(usize::MAX));
                left.extend(all.own.into_iter().chain(all.optional));
            }
            out.entry(own.scope.0.clone())
                .or_default()
                .push_str(&own.generator_impl(key.1.written(), &ranks));
        }
        out
    }
}

fn rank_of(needs: &Needs, ranks: &BTreeMap<Key, usize>) -> Option<usize> {
    let ranks: Option<Vec<usize>> = needs
        .own
        .iter()
        .map(|key| ranks.get(key).copied())
        .collect();
    ranks.map(|ranks| ranks.into_iter().max().map_or(0, |most| most + 1))
}

impl OwnType {
    fn none(cfg: String, scope: Key, reason: Option<String>) -> Self {
        Self {
            cfg,
            scope,
            has_generator: false,
            generics: String::new(),
            header: String::new(),
            where_clause: String::new(),
            params: Vec::new(),
            extra_bounded: BTreeSet::new(),
            constructors: Vec::new(),
            reason,
        }
    }

    fn generator_impl(&self, name: &str, ranks: &[usize]) -> String {
        const GEN: &str = "crate::__rsfx::__RsfxGen";
        let types = |ctor: &Constructor| -> Vec<String> {
            ctor.args
                .iter()
                .map(|arg| arg.generated.to_token_stream().to_string())
                .collect()
        };
        let (mut samples, mut shrinks, mut builds, mut shows) =
            (String::new(), String::new(), String::new(), String::new());
        for (at, ctor) in self.constructors.iter().enumerate() {
            let all = |method: &str, suffix: &str| -> String {
                types(ctor)
                    .iter()
                    .map(|ty| format!("<{ty} as {GEN}>::{method}{suffix}, "))
                    .collect()
            };
            samples.push_str(&format!(
                "{at} => ::std::vec![{}], ",
                all("sample", "(__rsfx_inputs, __rsfx_attempt)?")
            ));
            shrinks.push_str(&format!("&[{}], ", all("shrink", "")));
            let part_builds: String = types(ctor)
                .iter()
                .enumerate()
                .map(|(at, ty)| {
                    format!("let mut __rsfx_{at} = <{ty} as {GEN}>::build(&__rsfx_parts[{at}])?; ")
                })
                .collect();
            let values = ctor
                .args
                .iter()
                .enumerate()
                .map(|(at, arg)| arg.pass(&format!("__rsfx_{at}")));
            let call = match &ctor.fields {
                _ if ctor.is_unit => ctor.path.clone(),
                Some(fields) => {
                    let set: Vec<String> = fields
                        .iter()
                        .zip(values)
                        .map(|(name, value)| format!("{name}: {value}"))
                        .collect();
                    format!("{} {{ {} }}", ctor.path, set.join(", "))
                }
                None => format!(
                    "{}{}{}({})",
                    // A variable of the generated code may have the name of the generator.
                    if self.has_generator { "self::" } else { "" },
                    ctor.path,
                    ctor.turbofish,
                    values.collect::<Vec<_>>().join(", ")
                ),
            };
            let is_mutator = ctor.is_method && ctor.args[0].pass_by == PassBy::RefMut;
            builds.push_str(&match is_mutator {
                true => format!(
                    "{at} => {{ {part_builds}let _ = {call}; ::core::option::Option::Some(__rsfx_0) }} "
                ),
                false => format!(
                    "{at} => {{ {part_builds}let __rsfx_value = {call}{}; ::core::option::Option::Some(__rsfx_value) }} ",
                    ctor.suffix
                ),
            });
            let fields = ctor.fields.clone().unwrap_or_default();
            let form = match &ctor.fields {
                _ if ctor.is_unit => "crate::__rsfx::__RsfxForm::Unit".to_string(),
                Some(_) => format!("crate::__rsfx::__RsfxForm::Fields(&{fields:?})"),
                None => "crate::__rsfx::__RsfxForm::Call".to_string(),
            };
            shows.push_str(&format!(
                "({:?}, {form}, &[{}]), ",
                ctor.path,
                all("show", "")
            ));
        }
        let first_method = self
            .constructors
            .iter()
            .filter(|ctor| !ctor.is_method)
            .count();
        let fallible: Vec<bool> = self
            .constructors
            .iter()
            .map(|ctor| ctor.is_fallible)
            .collect();
        let has_generator = self.has_generator;
        let call = match self.constructors.as_slice() {
            [generator] if has_generator => format!("call of generator `{}`", generator.path),
            _ => format!("constructor call of `{name}`"),
        };
        format!(
            r#"
{cfg}impl{generics} {GEN} for {header}{where_clause} {{
    fn sample(__rsfx_inputs: &mut crate::__rsfx::__RsfxInputs<'_>, __rsfx_attempt: ::core::primitive::usize) -> ::core::option::Option<crate::__rsfx::__RsfxTree> {{
        __rsfx_inputs.construct::<Self>({call:?}, {has_generator}, __rsfx_attempt, &{ranks:?}, {first_method}, &{fallible:?}, &|__rsfx_ctor, __rsfx_inputs, __rsfx_attempt| ::core::option::Option::Some(match __rsfx_ctor {{ {samples}_ => return ::core::option::Option::None }}))
    }}
    fn shrink(__rsfx_tree: &crate::__rsfx::__RsfxTree) -> ::std::vec::Vec<crate::__rsfx::__RsfxTree> {{ crate::__rsfx::__rsfx_shrink_constructed::<Self>(__rsfx_tree, {first_method}, &[{shrinks}]) }}
    #[allow(clippy::all)]
    fn build(__rsfx_tree: &crate::__rsfx::__RsfxTree) -> ::core::option::Option<Self> {{
        let (__rsfx_ctor, __rsfx_parts) = __rsfx_tree.ctor();
        match __rsfx_ctor {{ {builds}_ => ::core::option::Option::None }}
    }}
    fn show(__rsfx_tree: &crate::__rsfx::__RsfxTree) -> ::std::string::String {{ crate::__rsfx::__rsfx_show_constructed(__rsfx_tree, &[{shows}]) }}
}}
"#,
            cfg = self.cfg,
            generics = self.generics,
            header = self.header,
            where_clause = self.where_clause,
        )
    }
}

/// Whether a type implements all the common traits: `Ord`, `Hash`, `Clone`, `Default`.
fn is_plain(ty: &syn::Type) -> bool {
    let syn::Type::Path(path) = ty else {
        return false;
    };
    // The types that `type_for` chooses.
    let written = path_key(&names_of(&path.path));
    if path.path.leading_colon.is_some()
        && ["std::string::String", "core::primitive::u64"].contains(&written.as_str())
    {
        return true;
    }
    path.path.get_ident().is_some_and(|name| {
        let name = Word::of(name);
        PRELUDE.contains(&name.key()) && !["f32", "f64"].contains(&name.key())
    })
}

/// A function that returns a value of its type, or mutates one.
struct ConstructorFn {
    ctor: Constructor,
    is_public: bool,
    /// It is `Default::default`.
    is_default: bool,
    /// The bounds on the type parameters beyond the declaration's, by parameter index.
    extra_bounds: Vec<(usize, String)>,
}

struct Found<'d> {
    decls: &'d TypeDecls,
    symbols: &'d Symbols,
    constructors: BTreeMap<Key, Vec<ConstructorFn>>,
    /// The functions of `impl`s, kept until every type is known: the module, the `impl`'s header,
    /// the function's attributes, whether it is `pub`, and its signature.
    methods: Vec<(
        String,
        syn::ItemImpl,
        Vec<syn::Attribute>,
        bool,
        syn::Signature,
    )>,
}

/// Instantiates the type of an argument of a constructor. If the constructed type has a lifetime
/// parameter (`borrows`), the value may borrow from an argument, which then has to outlive the call.
fn argument_type(instantiation: &Instantiation, borrows: bool, ty: &syn::Type) -> syn::Type {
    if borrows {
        instantiation.instantiate(ty)
    } else {
        instantiation.instantiate_param(ty)
    }
}

impl TypeDecl {
    /// The generator comes with the scope of its module.
    fn read(
        &self,
        key: &Key,
        constructors: &[ConstructorFn],
        generator: Option<(&Generator, TypeScope<'_>)>,
    ) -> OwnType {
        let name = &key.1;
        let mut own = OwnType::none(cfg::text_of(&self.attrs), key.clone(), None);
        let because = |reason: &str| Some(reason.to_string());
        let instantiation = Instantiation::default();
        if self.is_port {
            own.reason = because("it holds capabilities");
            return own;
        }
        if let Some((generator, scope)) = generator {
            self.read_generator(&mut own, generator, &scope);
            return own;
        }
        self.read_generics(name.written(), &mut own);
        // If other code can construct it from its fields, any field values are valid. Otherwise only
        // the values that its constructors return are tested.
        let has = |only_public: bool| {
            constructors.iter().any(|one| {
                !one.is_default && !one.ctor.is_method && (one.is_public || !only_public)
            })
        };
        if !self.is_open && (has(false) || self.is_public) {
            let all = constructors
                .iter()
                .filter(|one| one.is_default || one.is_public || !has(true));
            let mut all: Vec<&ConstructorFn> = all.collect();
            // A constructor with extra bounds exists for fewer types: drop it if a constructor
            // without them exists.
            if all
                .iter()
                .any(|one| !one.ctor.is_method && one.extra_bounds.is_empty())
            {
                all.retain(|one| one.extra_bounds.is_empty());
            }
            own.constructors = all.iter().map(|one| one.ctor.clone()).collect();
            self.add_bounds(&mut own, all.iter().flat_map(|one| &one.extra_bounds));
            // Methods last.
            own.constructors.sort_by_key(|ctor| ctor.is_method);
            if own.constructors.iter().all(|ctor| ctor.is_method) {
                own.constructors.clear();
                own.reason = because("its fields are private, and it has no constructor");
            }
            return own;
        }
        for (variant, fields) in &self.shapes {
            let path = match variant {
                Some(variant) => format!("{}::{}", name.written(), variant.written()),
                None => name.written().to_string(),
            };
            let param_gen = |field: &syn::Field| ParamGen {
                generated: instantiation.instantiate(&field.ty),
                pass_by: PassBy::Value,
                binding_ty: String::new(),
                arity: None,
                fn_return: FnReturn::Direct,
            };
            own.constructors.push(Constructor {
                path,
                turbofish: String::new(),
                fields: match fields {
                    syn::Fields::Named(fields) => Some(
                        fields
                            .named
                            .iter()
                            .flat_map(|field| &field.ident)
                            .map(|name| Word::of(name).written().to_string())
                            .collect(),
                    ),
                    _ => None,
                },
                is_unit: matches!(fields, syn::Fields::Unit),
                args: fields.iter().map(param_gen).collect(),
                suffix: "",
                is_fallible: false,
                is_method: false,
            });
        }
        if own.constructors.is_empty() {
            own.reason = because("it has no variant that can be constructed");
        }
        own
    }
}

impl TypeDecl {
    /// Makes the generator the only constructor. The type has no parameters but lifetimes.
    fn read_generator(&self, own: &mut OwnType, generator: &Generator, scope: &TypeScope<'_>) {
        let instantiation = Instantiation::default();
        let borrows = self.generics.lifetimes().next().is_some();
        let args = generator.sig.inputs.iter().filter_map(|input| match input {
            syn::FnArg::Typed(input) => {
                let ty = argument_type(&instantiation, borrows, &input.ty);
                Some(ParamGen::of(&ty, scope))
            }
            syn::FnArg::Receiver(_) => None,
        });
        let text = |ty: &syn::Type| instantiation.instantiate(ty).to_token_stream();
        let header = match &generator.type_name {
            TypeName::Written(ty) => text(ty).to_string(),
            // A header may omit no lifetime of a path, and a return type may: here each one is
            // that of the argument.
            TypeName::Within(returns) => format!(
                "<fn(&'static ()) -> {} as crate::__rsfx::__RsfxMade>::Value",
                text(returns)
            ),
        };
        let suffix = match generator.output {
            Output::Value => "",
            Output::Option => "?",
            Output::Result => ".ok()?",
        };
        own.constructors = vec![Constructor {
            path: generator.name.clone(),
            turbofish: String::new(),
            fields: None,
            is_unit: false,
            args: args.collect(),
            suffix,
            is_fallible: true,
            is_method: false,
        }];
        own.cfg.push_str(&generator.cfg);
        own.scope = (generator.module.clone(), Word::default());
        own.has_generator = true;
        own.header = header;
    }

    fn read_generics(&self, name: &str, own: &mut OwnType) {
        let (mut generics, mut args) = (Vec::new(), Vec::new());
        for param in &self.generics.params {
            match param {
                syn::GenericParam::Lifetime(_) => args.push("'static".to_string()),
                syn::GenericParam::Const(param) => {
                    let (name, ty) = (&param.ident, param.ty.to_token_stream());
                    generics.push(format!("const {name}: {ty}"));
                    args.push(Word::of(name).written().to_string());
                }
                syn::GenericParam::Type(param) => {
                    let word = Word::of(&param.ident);
                    let name = word.written();
                    let bounds: String = self
                        .bounds(&word)
                        .iter()
                        .map(|bound| format!("{bound} + "))
                        .collect();
                    generics.push(format!(
                        "{name}: {bounds}crate::__rsfx::__RsfxGen + 'static"
                    ));
                    args.push(name.to_string());
                    own.params.push(word.clone());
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
        own.generics = listed(generics);
        own.header = format!("{name}{}", listed(args));
    }

    /// Adds the bounds to the `where` clause of the generator `impl`.
    fn add_bounds<'m>(&self, own: &mut OwnType, bounds: impl Iterator<Item = &'m (usize, String)>) {
        let bounds: BTreeSet<&(usize, String)> = bounds.collect();
        let mut of_types: Vec<String> = Vec::new();
        for (at, bound) in bounds {
            own.extra_bounded.insert(*at);
            of_types.push(format!("{}: {bound}", own.params[*at].written()));
        }
        if !of_types.is_empty() {
            own.where_clause = format!(" where {}", of_types.join(", "));
        }
    }

    /// Returns the trait bounds of one of its type parameters.
    fn bounds(&self, name: &Word) -> Vec<String> {
        let param = self
            .generics
            .type_params()
            .find(|param| Word::of(&param.ident) == *name);
        param.map_or_else(Vec::new, |param| traits_of(&self.generics, param))
    }
}

/// Returns the trait bounds of a parameter, as written. `?Sized` is dropped: a generated value is
/// always sized.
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

impl Found<'_> {
    /// Records the derived `Default` of the types.
    fn derived_defaults(&mut self) {
        for (key, declared) in &self.decls.types {
            let derives_default = declared.attrs.iter().any(|attr| {
                is_name(attr.path(), "derive")
                    && attr.meta.to_token_stream().to_string().contains("Default")
            });
            // A derived `Default` of a generic type has bounds on the type parameters, too.
            if derives_default && declared.generics.type_params().next().is_none() {
                self.constructors
                    .entry(key.clone())
                    .or_default()
                    .push(default_of(key.1.written()));
            }
        }
    }

    /// Collects the functions of the `impl`s of a module. `written` is the module as written in the
    /// source: a `mod` that is expanded from a macro has no place for a generator `impl`, so its
    /// `impl`s are not read.
    fn module(&mut self, program: &Program, written: &Program, module: &str) {
        for item in &program.items {
            match item {
                Item::RawRust { text, .. } => self.raw(text, module),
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
                    if let Some(written) = written_module(written, name) {
                        self.module(program, written, &submodule(module, name.key()));
                    }
                }
                _ => {}
            }
        }
    }

    fn raw(&mut self, text: &str, module: &str) {
        // rustc reports text that does not parse.
        for item in syn::parse_file(text)
            .map(|file| file.items)
            .unwrap_or_default()
        {
            let syn::Item::Impl(block) = item else {
                continue;
            };
            let head = syn::ItemImpl {
                items: Vec::new(),
                ..block.clone()
            };
            for item in block.items {
                if let syn::ImplItem::Fn(func) = item {
                    let is_public = !matches!(func.vis, syn::Visibility::Inherited);
                    self.methods.push((
                        module.to_string(),
                        head.clone(),
                        func.attrs,
                        is_public,
                        func.sig,
                    ));
                }
            }
        }
    }

    fn settle(&mut self) {
        for (module, block, attrs, is_public, sig) in std::mem::take(&mut self.methods) {
            self.add_constructor(&block, &attrs, is_public, &sig, &module);
        }
    }

    /// Maps the type parameters of an `impl` of the type to those of its declaration, and returns
    /// the extra bounds of the `impl`; `None` if the `impl` applies to only some instances of the
    /// type.
    fn names_in(
        &self,
        block: &syn::ItemImpl,
        args: &syn::PathArguments,
        key: &Key,
    ) -> Option<(Instantiation, Vec<(usize, String)>)> {
        let declared = self.decls.types.get(key)?;
        let own: Vec<&syn::TypeParam> = declared.generics.type_params().collect();
        if declared.generics.const_params().next().is_some() {
            return None;
        }
        let type_args: Vec<&syn::Type> = match args {
            syn::PathArguments::AngleBracketed(args) => {
                let types = args.args.iter().filter_map(|arg| match arg {
                    syn::GenericArgument::Type(ty) => Some(ty),
                    _ => None,
                });
                types.collect()
            }
            _ => Vec::new(),
        };
        if own.len() != type_args.len() {
            return None;
        }
        let (mut names, mut extra_bounds) = (Vec::new(), Vec::new());
        for (at, (own, arg)) in own.iter().zip(type_args).enumerate() {
            let syn::Type::Path(arg) = arg else {
                return None;
            };
            let arg = arg.path.get_ident()?;
            let param = block
                .generics
                .type_params()
                .find(|param| Word::of(&param.ident) == Word::of(arg))?;
            let declared_bounds = declared.bounds(&Word::of(&own.ident));
            let more = traits_of(&block.generics, param)
                .into_iter()
                .filter(|bound| !declared_bounds.contains(bound));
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
                let name = bound.rsplit("::").next().unwrap_or(&bound).trim();
                if !COMMON.contains(&Word::from_source(name).key()) {
                    return None;
                }
                extra_bounds.push((at, bound));
            }
            names.push((Word::of(arg), own.ident.clone()));
        }
        Some((Instantiation::renaming(names), extra_bounds))
    }

    /// Records a function that constructs a value of its type, if it can be called with generated
    /// values alone.
    fn add_constructor(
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
        let name = Word::of(&last.ident);
        let key = (module.to_string(), name.clone());
        let Some((names, extra_bounds)) = self.names_in(block, &last.arguments, &key) else {
            return;
        };
        let kept = Pred::of(&block.attrs).is_none() && Pred::of(attrs).is_none();
        if let Some((_, of_trait, _)) = &block.trait_ {
            if kept && is_name(of_trait, "Default") && Word::of(&sig.ident) == "default" {
                self.constructors
                    .entry(key)
                    .or_default()
                    .push(default_of(name.written()));
            }
            return;
        }
        let is_plain = sig.asyncness.is_none() && sig.unsafety.is_none();
        let Ok(instantiation) = Instantiation::of(&sig.generics) else {
            return;
        };
        let instantiation = names.and(&instantiation);
        let borrows = self.decls.types[&key].generics.lifetimes().next().is_some();
        let param_type = |ty: &syn::Type| argument_type(&instantiation, borrows, ty);
        let receiver = sig.receiver();
        let is_mutator =
            receiver.is_some_and(|this| this.reference.is_some() && this.mutability.is_some());
        let itself = |ty: &syn::Type| {
            let same = |path: &syn::Path| {
                path.segments.len() == 1 && Word::of(&path.segments[0].ident) == name
            };
            matches!(ty, syn::Type::Path(path) if is_name(&path.path, "Self") || same(&path.path))
        };
        let scope = self.decls.scope(self.symbols, module);
        // A `type` names one instance of a type with type parameters, and this `impl` is for all.
        let is_generic = self.decls.types[&key]
            .generics
            .type_params()
            .next()
            .is_some();
        let is_same =
            |head: Head<'_>| !is_generic && matches!(head, Head::Own(found, _) if found == key);
        let is_itself = |value: Scoped<'_>| {
            value.in_signature && itself(value.ty) || is_same(scope.resolve(value))
        };
        let suffix = match &sig.output {
            // A `&mut self` method: its return value is ignored, the mutated receiver is the value.
            _ if is_mutator => "",
            syn::ReturnType::Default => return,
            syn::ReturnType::Type(_, ty) if itself(ty) => "",
            syn::ReturnType::Type(_, ty) => match scope.head(ty) {
                Head::Option(value) if is_itself(value.clone()) => "?",
                Head::Result(Some(value)) if is_itself(value.clone()) => ".ok()?",
                head if is_same(head.clone()) => "",
                _ => return,
            },
        };
        let args: Option<Vec<ParamGen>> = sig
            .inputs
            .iter()
            .map(|input| match input {
                syn::FnArg::Typed(input) => Some(ParamGen::of(&param_type(&input.ty), &scope)),
                syn::FnArg::Receiver(this) if this.colon_token.is_none() => {
                    Some(ParamGen::of(&this.ty, &scope))
                }
                syn::FnArg::Receiver(_) => None,
            })
            .collect();
        let (true, true, Some(args)) = (kept, is_plain, args) else {
            return;
        };
        let ctor = Constructor {
            path: format!("{}::{}", name.written(), Word::of(&sig.ident).written()),
            turbofish: instantiation.turbofish.clone(),
            fields: None,
            is_unit: false,
            args,
            suffix,
            is_fallible: true,
            is_method: receiver.is_some(),
        };
        self.constructors
            .entry(key)
            .or_default()
            .push(ConstructorFn {
                ctor,
                is_public,
                is_default: false,
                extra_bounds,
            });
    }
}

/// Formats a type as source code is usually written.
pub fn display_type(ty: &syn::Type) -> String {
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

fn default_of(name: &str) -> ConstructorFn {
    let path = format!("{name}::default");
    let ctor = Constructor {
        path,
        turbofish: String::new(),
        fields: None,
        is_unit: false,
        args: Vec::new(),
        suffix: "",
        is_fallible: true,
        is_method: false,
    };
    ConstructorFn {
        ctor,
        is_public: true,
        is_default: true,
        extra_bounds: Vec::new(),
    }
}

/// The signature of a function that is not `async` or `unsafe` and has no effect.
fn signature(func: &FnDecl) -> Option<syn::Signature> {
    if !func.effects.is_empty() || func.qualifiers.is_async || func.qualifiers.is_unsafe {
        return None;
    }
    let mut sig = syn::parse_str::<syn::ItemFn>(&head_of(func)).ok()?.sig;
    sig.ident = syn::parse_str(func.name.written()).ok()?;
    Some(sig)
}
