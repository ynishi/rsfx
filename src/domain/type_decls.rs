//! The declarations of the program's structs, enums, and type aliases, by module and name.
//!
//! [`TypeDecls::of`] reads the program of one configuration with its macro calls expanded. A type
//! or an alias in a `mod` that a macro expands to is collected, and its `has_place` tells it apart.
//!
//! [`TypeScope`] resolves a type as written in a module to one of them, to an `Option` or a `Result`,
//! or to a primitive type. What rsfx generates for a type depends on that [`Head`], and not on the
//! name that the program writes: a program may have `type Result = u32;`, or another name for a
//! `Result`.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;

use quote::ToTokens;

use crate::domain::ast::{Item, Program};
use crate::domain::cfg::Pred;
use crate::domain::macros::Configured;
use crate::domain::symbols::{MAX_STEPS, Symbols, names_of, submodule};
use crate::domain::word::Word;

/// The primitive types that a path names.
const PRIMITIVES: [&str; 17] = [
    "bool", "char", "str", "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64",
    "i128", "isize", "f32", "f64",
];

/// A type by its module and name.
pub type Key = (String, Word);

/// The declaration of a type.
pub struct TypeDecl {
    pub attrs: Vec<syn::Attribute>,
    pub generics: syn::Generics,
    /// Its fields are all visible to other code.
    pub is_open: bool,
    /// The fields of the struct, or of each variant.
    pub shapes: Vec<(Option<Word>, syn::Fields)>,
    pub is_public: bool,
    /// It holds capabilities.
    pub is_port: bool,
    /// Its module is written in the source, so that code can be appended to it.
    pub has_place: bool,
}

/// The declaration of a type alias.
pub struct Alias {
    /// The names of its generic parameters, in order.
    pub params: Vec<Word>,
    /// The types that its parameters stand for where an argument is omitted, by parameter.
    pub defaults: HashMap<Word, syn::Type>,
    pub ty: syn::Type,
    /// As in [`TypeDecl`].
    pub has_place: bool,
}

#[derive(Default)]
pub struct TypeDecls {
    pub types: BTreeMap<Key, TypeDecl>,
    /// The types with more than one definition: `types` holds the last one.
    pub duplicates: BTreeSet<Key>,
    /// An alias without parameters takes the place of one with them of the same name.
    pub aliases: HashMap<Key, Alias>,
}

impl TypeDecls {
    pub fn of(configured: &Configured<'_>) -> Self {
        let mut decls = Self::default();
        decls.module(&configured.expanded, Some(configured.written), "");
        decls
    }

    /// `written` is the module as written in the source, if it is.
    fn module(&mut self, program: &Program, written: Option<&Program>, module: &str) {
        let has_place = written.is_some();
        for item in &program.items {
            match item {
                Item::RawRust { text, .. } => self.raw(text, module, false, has_place),
                Item::LinearStruct(decl, _) => self.raw(&decl.raw_struct, module, false, has_place),
                Item::EffectStruct(decl) => self.raw(&decl.raw_struct, module, true, has_place),
                Item::ModInline { name, program, .. } => {
                    let written = written.and_then(|written| written_module(written, name));
                    self.module(program, written, &submodule(module, name.key()));
                }
                _ => {}
            }
        }
    }

    fn raw(&mut self, text: &str, module: &str, is_port: bool, has_place: bool) {
        // rustc reports text that does not parse.
        for item in syn::parse_file(text)
            .map(|file| file.items)
            .unwrap_or_default()
        {
            let is_public =
                |visibility: &syn::Visibility| !matches!(visibility, syn::Visibility::Inherited);
            let (name, declared) = match item {
                syn::Item::Struct(decl) => {
                    let declared = TypeDecl {
                        is_open: decl.fields.iter().all(|field| is_public(&field.vis)),
                        attrs: decl.attrs,
                        generics: decl.generics,
                        shapes: vec![(None, decl.fields)],
                        is_public: is_public(&decl.vis),
                        is_port,
                        has_place,
                    };
                    (decl.ident, declared)
                }
                syn::Item::Enum(decl) => {
                    let kept = decl
                        .variants
                        .into_iter()
                        .filter(|variant| Pred::of(&variant.attrs).is_none());
                    let declared = TypeDecl {
                        attrs: decl.attrs,
                        generics: decl.generics,
                        is_open: true,
                        shapes: kept
                            .map(|variant| (Some(Word::of(&variant.ident)), variant.fields))
                            .collect(),
                        is_public: is_public(&decl.vis),
                        is_port,
                        has_place,
                    };
                    (decl.ident, declared)
                }
                syn::Item::Type(decl) => {
                    let key = (module.to_string(), Word::of(&decl.ident));
                    self.alias(key, decl, has_place);
                    continue;
                }
                _ => continue,
            };
            let key = (module.to_string(), Word::of(&name));
            if self.types.insert(key.clone(), declared).is_some() {
                self.duplicates.insert(key);
            }
        }
    }

    fn alias(&mut self, key: Key, decl: syn::ItemType, has_place: bool) {
        let defaults = decl.generics.type_params().filter_map(|param| {
            let default = param.default.clone()?;
            Some((Word::of(&param.ident), default))
        });
        let defaults = defaults.collect();
        let params = decl.generics.params.iter().map(|param| match param {
            syn::GenericParam::Lifetime(param) => {
                Word::from_source(&param.lifetime.to_token_stream().to_string())
            }
            syn::GenericParam::Type(param) => Word::of(&param.ident),
            syn::GenericParam::Const(param) => Word::of(&param.ident),
        });
        let alias = Alias {
            params: params.collect(),
            defaults,
            ty: *decl.ty,
            has_place,
        };
        if alias.params.is_empty() {
            self.aliases.insert(key, alias);
        } else {
            self.aliases.entry(key).or_insert(alias);
        }
    }

    /// The scope of a module.
    pub fn scope<'a>(&'a self, symbols: &'a Symbols, module: &'a str) -> TypeScope<'a> {
        TypeScope {
            decls: self,
            symbols,
            module,
        }
    }

    /// Resolves the type after `steps` other steps, up to [`MAX_STEPS`]. `written` is the same type
    /// as the signature writes it, if one of these steps found it there.
    fn head<'t>(
        &'t self,
        symbols: &Symbols,
        of: Scoped<'t>,
        written: Option<&'t syn::Type>,
        steps: usize,
    ) -> Head<'t> {
        let written = if of.in_signature {
            Some(of.ty)
        } else {
            written
        };
        let path = match of.ty {
            syn::Type::Paren(inner) => {
                let inner = Scoped {
                    ty: &inner.elem,
                    ..of
                };
                return self.head(symbols, inner, written, steps);
            }
            syn::Type::Group(inner) => {
                let inner = Scoped {
                    ty: &inner.elem,
                    ..of
                };
                return self.head(symbols, inner, written, steps);
            }
            syn::Type::Path(path) if path.qself.is_none() && steps <= MAX_STEPS => &path.path,
            _ => return Head::Other,
        };
        if let Some(name) = path.get_ident()
            && let Some(arg) = of.args.get(&Word::of(name))
        {
            return self.head(symbols, arg.clone(), written, steps + 1);
        }
        let given: Vec<&syn::GenericArgument> = path
            .segments
            .last()
            .map(|last| arguments_of(last).filter(|arg| !is_lifetime_arg(arg)))
            .into_iter()
            .flatten()
            .collect();
        let scoped = |arg: &'t syn::GenericArgument| match arg {
            syn::GenericArgument::Type(ty) => Some(Scoped { ty, ..of.clone() }.argument()),
            _ => None,
        };
        let names = names_of(path);
        // `::std::option::Option` starts at a crate, also in a module with a `mod std`.
        let found = match path.leading_colon {
            Some(_) => Vec::new(),
            None => symbols.expand_to_alias(&names, &of.module),
        };
        for one in &found {
            let [name] = one.path.as_slice() else {
                continue;
            };
            let key = (one.module.clone(), name.clone());
            if self.types.contains_key(&key) {
                return Head::Own(key, written);
            }
            let Some(alias) = self.aliases.get(&key) else {
                continue;
            };
            let mut args: HashMap<Word, Scoped<'t>> = HashMap::new();
            let params = alias
                .params
                .iter()
                .filter(|name| !name.key().starts_with('\''));
            for (at, param) in params.enumerate() {
                let arg = match given.get(at) {
                    Some(arg) => scoped(arg),
                    // A default may refer to the parameters before it.
                    None => alias.defaults.get(param).map(|ty| Scoped {
                        ty,
                        module: key.0.clone(),
                        args: Rc::new(args.clone()),
                        in_signature: false,
                    }),
                };
                args.extend(arg.map(|arg| (param.clone(), arg)));
            }
            let target = Scoped {
                ty: &alias.ty,
                module: key.0,
                args: Rc::new(args),
                in_signature: false,
            };
            return self.head(symbols, target, written, steps + 1);
        }
        let paths = || found.iter().map(|found| &found.path);
        if let Some(name) = paths()
            .chain(found.is_empty().then_some(&names))
            .find_map(|path| primitive(path))
        {
            return Head::Primitive(name);
        }
        // A type of another crate is known by its name only: `anyhow::Result<T>` is a `Result`.
        let last = paths().next().unwrap_or(&names).last();
        let value = given.first().and_then(|arg| scoped(arg));
        match (last.map(Word::key), value) {
            (Some("Option"), Some(value)) => Head::Option(value),
            (Some("Result"), value) => Head::Result(value),
            _ => Head::Other,
        }
    }
}

/// The primitive type that a path names: `bool`, or `core::primitive::bool`.
fn primitive(path: &[Word]) -> Option<&'static str> {
    let name = match path {
        [name] => name,
        [root, module, name] if ["std", "core"].contains(&root.key()) && module == "primitive" => {
            name
        }
        _ => return None,
    };
    PRIMITIVES.into_iter().find(|one| *one == name.key())
}

/// A module whose types are resolved.
#[derive(Clone, Copy)]
pub struct TypeScope<'a> {
    decls: &'a TypeDecls,
    symbols: &'a Symbols,
    module: &'a str,
}

impl<'a> TypeScope<'a> {
    /// Resolves a type that a signature in the module contains.
    pub fn head<'t>(&self, ty: &'t syn::Type) -> Head<'t>
    where
        'a: 't,
    {
        self.resolve(Scoped {
            ty,
            module: self.module.to_string(),
            args: Rc::default(),
            in_signature: true,
        })
    }

    /// Resolves the value of an `Option` or a `Result`.
    pub fn resolve<'t>(&self, of: Scoped<'t>) -> Head<'t>
    where
        'a: 't,
    {
        self.decls.head(self.symbols, of, None, 0)
    }
}

/// A type as written in a module.
#[derive(Clone)]
pub struct Scoped<'t> {
    pub ty: &'t syn::Type,
    pub module: String,
    /// The types that the parameters of the enclosing `type` stand for.
    pub args: Rc<HashMap<Word, Scoped<'t>>>,
    /// The signature of the function contains it, and not a `type`.
    pub in_signature: bool,
}

impl Scoped<'_> {
    /// The type that this one stands for, if it is a parameter of the enclosing `type`.
    fn argument(self) -> Self {
        let name = match self.ty {
            syn::Type::Path(path) if path.qself.is_none() => path.path.get_ident(),
            _ => None,
        };
        match name.and_then(|name| self.args.get(&Word::of(name))) {
            Some(arg) => arg.clone().argument(),
            None => self,
        }
    }
}

/// A type with every alias at its head resolved.
#[derive(Clone)]
pub enum Head<'t> {
    /// A type of the program, and the same type as the signature writes it, if it does.
    Own(Key, Option<&'t syn::Type>),
    /// An `Option` of this type.
    Option(Scoped<'t>),
    /// A `Result` of this type, which an alias of another crate may omit: `std::fmt::Result`.
    Result(Option<Scoped<'t>>),
    /// A primitive type, by its name.
    Primitive(&'static str),
    Other,
}

/// The generic arguments of a segment of a path.
pub fn arguments_of(segment: &syn::PathSegment) -> impl Iterator<Item = &syn::GenericArgument> {
    let args = match &segment.arguments {
        syn::PathArguments::AngleBracketed(args) => Some(&args.args),
        _ => None,
    };
    args.into_iter().flatten()
}

pub fn is_lifetime_arg(arg: &syn::GenericArgument) -> bool {
    matches!(arg, syn::GenericArgument::Lifetime(_))
}

/// The submodule `name` of a module written in the source, if it is written there, too.
pub fn written_module<'a>(written: &'a Program, name: &Word) -> Option<&'a Program> {
    written.items.iter().find_map(|item| match item {
        Item::ModInline {
            name: of, program, ..
        } if of == name => Some(program),
        _ => None,
    })
}
