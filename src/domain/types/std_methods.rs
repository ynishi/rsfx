//! In [`types`](super): the methods of the standard library that are known, and their
//! element types.

use syn::Expr;

use crate::domain::symbols::{SLICE, Ty};
use crate::domain::word::Word;

use super::merge::{fill_unknown, join, known};
use super::{
    COLLECTED, ITERATOR, Inferrer, RANGE, arg, is_map, is_number, is_sequence, is_set, iterator_of,
    option_of,
};

/// The element type of a container, borrowed if `by_ref`: the element of a map is a pair.
pub(super) fn element_type(ty: &Ty, by_ref: bool) -> Option<Ty> {
    let borrow_if = |ty: Ty| if by_ref { ty.referenced() } else { ty };
    if is_map(ty.std_key()) {
        let parts = [0, 1].map(|at| arg(ty, at).map(borrow_if));
        return Some(Ty::tuple(parts.into()));
    }
    let has = is_sequence(ty.std_key())
        || ty.name == COLLECTED
        || is_set(ty.std_key())
        || matches!(ty.std_key(), "Option" | "Result");
    if has { arg(ty, 0).map(borrow_if) } else { None }
}

/// The item type that `for` and `into_iter` yield from a value.
pub fn iteration_item(ty: &Ty) -> Option<Ty> {
    let ty = ty.pointee();
    match ty.std_key() {
        ITERATOR | RANGE | "Iterator" | "IntoIterator" => arg(ty, 0),
        _ => element_type(ty, ty.by_ref),
    }
}

/// The type of `*value`.
pub(super) fn deref_type(ty: Ty) -> Ty {
    if !ty.by_ref && matches!(ty.std_key(), "Box" | "Rc" | "Arc") {
        return arg(&ty, 0).unwrap_or_else(Ty::unknown);
    }
    ty.owned()
}

/// The type that `as_deref` returns.
fn as_deref_type(ty: Ty) -> Ty {
    match ty.std_key() {
        "String" => Ty::std("str", Vec::new()),
        "Vec" => Ty::built_in(SLICE, ty.args),
        "Box" | "Rc" | "Arc" => arg(&ty, 0).unwrap_or_else(Ty::unknown),
        _ => ty,
    }
    .referenced()
}

/// The type of its clone, or of `to_owned` on it.
pub(super) fn owned_clone(ty: Ty) -> Ty {
    match ty.std_key() {
        "str" => Ty::std("String", Vec::new()),
        SLICE => Ty::std("Vec", ty.args),
        _ => ty.owned(),
    }
}

impl Inferrer<'_> {
    /// `Some(..)` with the return type, where the method is known.
    pub(super) fn on_wrapper(
        &mut self,
        call: &syn::ExprMethodCall,
        name: &str,
        on: &Ty,
    ) -> Option<Option<Ty>> {
        let is_option = on.std_key() == "Option";
        let borrow_if = |ty: Ty| if on.by_ref { ty.referenced() } else { ty };
        let inside = arg(on, 0).map(borrow_if);
        let error = arg(on, 1).map(borrow_if);
        let borrowed = |ty: &Option<Ty>| ty.clone().map(Ty::referenced);
        let (first, second) = (call.args.first(), call.args.get(1));
        let whole = |ty: Option<Ty>| {
            let args = std::iter::once(ty).chain((!is_option).then(|| error.clone()));
            let args = args.map(|ty| ty.unwrap_or_else(Ty::unknown)).collect();
            Some(Ty::placed(on.name.written(), args, on.home.clone()))
        };
        let result = |ok: Option<Ty>, error: Option<Ty>| {
            let args = [ok, error].map(|ty| ty.unwrap_or_else(Ty::unknown));
            Some(Ty::std("Result", args.into()))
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
                let other = self.callable_return(first, &[error]);
                inside.or(other)
            }
            "unwrap_err" | "expect_err" => {
                self.all(&call.args);
                error
            }
            "map" => {
                let mapped = self.callable_return(first, &[inside]);
                whole(mapped)
            }
            "and_then" => self.callable_return(first, &[inside]),
            "filter" | "inspect" | "is_some_and" | "is_ok_and" | "is_none_or" | "is_err_and" => {
                let given = match name {
                    "filter" | "inspect" => borrowed(&inside),
                    "is_err_and" => error.clone(),
                    _ => inside.clone(),
                };
                self.callable_return(first, &[given]);
                if name.starts_with("is") {
                    Some(Ty::std("bool", Vec::new()))
                } else {
                    whole(inside)
                }
            }
            "map_or" => {
                let other = first.and_then(|other| self.expr(other));
                let mapped = self.callable_return(second, &[inside]);
                known(other).or(mapped)
            }
            "map_or_else" => {
                let other = self.callable_return(first, &[error]);
                let mapped = self.callable_return(second, &[inside]);
                known(other).or(mapped)
            }
            "map_err" => {
                let mapped = self.callable_return(first, &[error]);
                result(inside, mapped)
            }
            "ok_or" => {
                let error = first.and_then(|error| self.expr(error));
                result(inside, error)
            }
            "ok_or_else" => {
                let error = self.callable_return(first, &[]);
                result(inside, error)
            }
            "context" | "with_context" => {
                self.all(&call.args);
                result(inside, None)
            }
            "ok" => option_of(inside),
            "err" => option_of(error),
            "or" | "xor" => {
                self.all(&call.args);
                whole(inside)
            }
            "or_else" => {
                self.callable_return(first, std::slice::from_ref(&error));
                whole(inside)
            }
            "and" => first.and_then(|other| self.expr(other)),
            "as_ref" | "as_mut" => {
                let args = on.args.iter().cloned().map(Ty::referenced).collect();
                Some(Ty::placed(on.name.written(), args, on.home.clone()))
            }
            "as_deref" | "as_deref_mut" => whole(inside.map(as_deref_type)),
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
                option_of(Some(Ty::tuple(vec![inside, other])))
            }
            "iter" | "iter_mut" => iterator_of(borrowed(&inside)),
            "into_iter" => iterator_of(inside),
            "is_some" | "is_none" | "is_ok" | "is_err" => Some(Ty::std("bool", Vec::new())),
            "insert" | "get_or_insert" | "get_or_insert_with" => {
                self.all(&call.args);
                borrowed(&inside)
            }
            _ => return None,
        })
    }

    pub(super) fn on_iterator(
        &mut self,
        call: &syn::ExprMethodCall,
        name: &str,
        on: &Ty,
    ) -> Option<Option<Ty>> {
        let item = arg(on, 0);
        let borrowed = item.clone().map(Ty::referenced);
        let (first, second) = (call.args.first(), call.args.get(1));
        Some(match name {
            "map" => {
                let mapped = self.callable_return(first, &[item]);
                iterator_of(known(mapped))
            }
            "filter_map" | "map_while" => {
                let mapped = self.callable_return(first, &[item]);
                iterator_of(mapped.and_then(|ty| ty.payload()))
            }
            "flat_map" => {
                let mapped = self.callable_return(first, &[item]);
                iterator_of(mapped.as_ref().and_then(iteration_item))
            }
            "flatten" => iterator_of(item.as_ref().and_then(iteration_item)),
            "find_map" => self.callable_return(first, &[item]),
            "filter" | "skip_while" | "take_while" | "inspect" => {
                self.callable_return(first, &[borrowed]);
                iterator_of(item)
            }
            "find" | "rfind" | "max_by_key" | "min_by_key" => {
                self.callable_return(first, &[borrowed]);
                option_of(item)
            }
            "max_by" | "min_by" => {
                self.callable_return(first, &[borrowed.clone(), borrowed]);
                option_of(item)
            }
            "reduce" => {
                self.callable_return(first, &[item.clone(), item.clone()]);
                option_of(item)
            }
            "any" | "all" => {
                self.callable_return(first, &[item]);
                Some(Ty::std("bool", Vec::new()))
            }
            "position" | "rposition" => {
                self.callable_return(first, &[item]);
                option_of(Some(Ty::std("usize", Vec::new())))
            }
            "for_each" | "try_for_each" => {
                self.callable_return(first, &[item]);
                None
            }
            "fold" | "try_fold" => {
                let start = first.and_then(|start| self.expr(start));
                self.callable_return(second, &[start.clone(), item]);
                start.filter(|_| name == "fold")
            }
            "partition" => {
                self.callable_return(first, &[borrowed]);
                let part = Some(Ty::built_in(
                    COLLECTED,
                    vec![item.unwrap_or_else(Ty::unknown)],
                ));
                Some(Ty::tuple(vec![part.clone(), part]))
            }
            "enumerate" => iterator_of(Some(Ty::tuple(vec![
                Some(Ty::std("usize", Vec::new())),
                item,
            ]))),
            "zip" => {
                let other = first.and_then(|other| self.expr(other));
                iterator_of(Some(Ty::tuple(vec![
                    item,
                    other.as_ref().and_then(iteration_item),
                ])))
            }
            "chain" => {
                let other = first.and_then(|other| self.expr(other));
                iterator_of(join(item, other.as_ref().and_then(iteration_item)))
            }
            "by_ref" => iterator_of(item).map(Ty::referenced),
            "unzip" => {
                let all = |part| Some(Ty::built_in(COLLECTED, vec![part]));
                let parts = item.filter(Ty::is_tuple)?.args;
                Some(Ty::tuple(parts.into_iter().map(all).collect()))
            }
            "rev" | "skip" | "take" | "step_by" | "fuse" | "cycle" | "peekable" | "iter"
            | "into_iter" | "clone" => {
                self.all(&call.args);
                iterator_of(item)
            }
            "cloned" | "copied" => iterator_of(item.map(Ty::owned)),
            "next" | "last" | "nth" | "next_back" | "max" | "min" => {
                self.all(&call.args);
                option_of(item)
            }
            "peek" => option_of(borrowed),
            "count" | "len" => Some(Ty::std("usize", Vec::new())),
            "sum" | "product" => item.map(Ty::owned),
            "collect" => {
                let inferred = Some(Ty::built_in(
                    COLLECTED,
                    vec![item.unwrap_or_else(Ty::unknown)],
                ));
                let turbofish = call.turbofish.as_ref().and_then(|fish| fish.args.first());
                match turbofish {
                    Some(syn::GenericArgument::Type(named)) => self
                        .annotated(named)
                        .map(|named| fill_unknown(named, inferred)),
                    _ => inferred,
                }
            }
            _ => return None,
        })
    }

    pub(super) fn on_text(&mut self, call: &syn::ExprMethodCall, name: &str) -> Option<Option<Ty>> {
        let text = || Some(Ty::std("str", Vec::new()).referenced());
        let given = match name {
            "chars" => iterator_of(Some(Ty::std("char", Vec::new()))),
            "bytes" => iterator_of(Some(Ty::std("u8", Vec::new()))),
            "char_indices" => iterator_of(Some(Ty::tuple(vec![
                Some(Ty::std("usize", Vec::new())),
                Some(Ty::std("char", Vec::new())),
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
            | "matches" => iterator_of(text()),
            "trim" | "trim_start" | "trim_end" | "trim_matches" | "trim_start_matches"
            | "trim_end_matches" | "as_str" => text(),
            "strip_prefix" | "strip_suffix" | "get" => option_of(text()),
            "split_once" | "rsplit_once" => option_of(Some(Ty::tuple(vec![text(), text()]))),
            "split_at" => Some(Ty::tuple(vec![text(), text()])),
            "find" | "rfind" => option_of(Some(Ty::std("usize", Vec::new()))),
            "as_bytes" => Some(Ty::built_in(SLICE, vec![Ty::std("u8", Vec::new())]).referenced()),
            "into_bytes" => Some(Ty::std("Vec", vec![Ty::std("u8", Vec::new())])),
            "to_uppercase" | "to_lowercase" | "to_ascii_uppercase" | "to_ascii_lowercase"
            | "replace" | "replacen" | "repeat" | "to_string" | "to_owned" => {
                Some(Ty::std("String", Vec::new()))
            }
            "len" => Some(Ty::std("usize", Vec::new())),
            "is_empty" | "contains" | "starts_with" | "ends_with" => {
                Some(Ty::std("bool", Vec::new()))
            }
            "parse" => {
                let target = call
                    .turbofish
                    .as_ref()
                    .and_then(|fish| fish.args.first())
                    .and_then(|arg| match arg {
                        syn::GenericArgument::Type(ty) => self.annotated(ty),
                        _ => None,
                    })
                    .unwrap_or_else(Ty::unknown);
                Some(Ty::std("Result", vec![target, Ty::unknown()]))
            }
            _ => return None,
        };
        for arg in &call.args {
            // `text.split(|c| ..)`
            self.callable_return(Some(arg), &[Some(Ty::std("char", Vec::new()))]);
        }
        Some(given)
    }

    pub(super) fn on_container(
        &mut self,
        call: &syn::ExprMethodCall,
        name: &str,
        on: &Ty,
    ) -> Option<Option<Ty>> {
        let is_map = is_map(on.std_key());
        let first = call.args.first();
        let borrowed = |at: usize| arg(on, at).map(Ty::referenced);
        let slice = || {
            Some(
                Ty {
                    name: Word::from_source(SLICE),
                    ..on.clone()
                }
                .referenced(),
            )
        };
        if is_inserting(name) {
            let given = self.all(&call.args);
            self.infer_args(&call.receiver, inserted_type_args(name, on, &given));
            return Some(if name == "insert" && is_map {
                option_of(arg(on, 1))
            } else {
                None
            });
        }
        let given = match name {
            "iter" | "iter_mut" => iterator_of(element_type(on, true)),
            "into_iter" => iterator_of(element_type(on, on.by_ref)),
            "drain" => iterator_of(element_type(on, false)),
            "keys" => iterator_of(borrowed(0)),
            "values" | "values_mut" => iterator_of(borrowed(1)),
            "into_keys" => iterator_of(arg(on, 0)),
            "into_values" => iterator_of(arg(on, 1)),
            "range" => iterator_of(element_type(on, true)),
            "get" | "get_mut" if is_map => option_of(borrowed(1)),
            "get" | "get_mut" => {
                let at = first.and_then(|at| self.expr(at));
                let is_range = at.is_some_and(|at| at.name == RANGE);
                return Some(option_of(if is_range { slice() } else { borrowed(0) }));
            }
            "first" | "last" | "first_mut" | "last_mut" | "front" | "back" | "front_mut"
            | "back_mut" | "peek" => option_of(borrowed(0)),
            "get_key_value" | "first_key_value" | "last_key_value" => {
                option_of(element_type(on, true))
            }
            "pop" | "pop_front" | "pop_back" => option_of(element_type(on, false)),
            "pop_first" | "pop_last" => option_of(element_type(on, false)),
            "remove" | "insert" if is_map => option_of(arg(on, 1)),
            "remove" if on.std_key() == "Vec" => arg(on, 0),
            "remove" if on.std_key() == "VecDeque" => option_of(arg(on, 0)),
            "swap_remove" => arg(on, 0),
            "take" => option_of(arg(on, 0)),
            "windows" | "chunks" | "chunks_exact" | "rchunks" => iterator_of(slice()),
            "as_slice" | "as_mut_slice" => slice(),
            "to_vec" | "into_vec" | "into_sorted_vec" | "split_off" => {
                Some(Ty::std("Vec", on.args.clone()))
            }
            "split_at" => Some(Ty::tuple(vec![slice(), slice()])),
            "split_first" => option_of(Some(Ty::tuple(vec![borrowed(0), slice()]))),
            "split_last" => option_of(Some(Ty::tuple(vec![borrowed(0), slice()]))),
            "union" | "intersection" | "difference" | "symmetric_difference" => {
                iterator_of(borrowed(0))
            }
            "len" => Some(Ty::std("usize", Vec::new())),
            "is_empty" | "contains" | "contains_key" | "starts_with" | "ends_with" => {
                Some(Ty::std("bool", Vec::new()))
            }
            "retain" | "retain_mut" if is_map => {
                self.callable_return(first, &[borrowed(0), borrowed(1)]);
                return Some(None);
            }
            "sort_by" | "sort_unstable_by" | "dedup_by" => {
                self.callable_return(first, &[borrowed(0), borrowed(0)]);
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
                self.callable_return(first, &[borrowed(0)]);
                return Some(iterator_of(slice()).filter(|_| name == "split"));
            }
            "binary_search_by_key" => {
                self.all(first);
                self.callable_return(call.args.get(1), &[borrowed(0)]);
                return Some(None);
            }
            _ => return None,
        };
        self.all(&call.args);
        Some(given)
    }

    /// The return types of methods that are recognized by name.
    pub(super) fn by_method_name(&self, name: &Word, on: Option<&Ty>) -> Option<Ty> {
        match name.key() {
            "to_string" => Some(Ty::std("String", Vec::new())),
            "clone" => on.cloned().map(Ty::owned),
            "to_owned" => on.cloned().map(owned_clone),
            "borrow" | "borrow_mut" if on.is_some_and(|on| on.std_key() == "RefCell") => {
                on.and_then(|on| arg(on, 0)).map(Ty::referenced)
            }
            "lock" | "read" | "write"
                if on.is_some_and(|on| matches!(on.std_key(), "Mutex" | "RwLock")) =>
            {
                let inside = on.and_then(|on| arg(on, 0)).map(Ty::referenced)?;
                Some(Ty::std("Result", vec![inside, Ty::unknown()]))
            }
            _ if on.is_some_and(|on| returns_receiver(on.std_key(), name.key())) => {
                on.cloned().map(Ty::referenced)
            }
            "as_ref" | "as_mut" | "borrow" | "borrow_mut" => on.cloned().map(Ty::referenced),
            "as_str" => Some(Ty::std("str", Vec::new()).referenced()),
            "min" | "max" | "abs" | "pow" | "clamp" | "saturating_sub" | "saturating_add"
            | "wrapping_add" => on
                .filter(|on| is_number(on.std_key()))
                .cloned()
                .map(Ty::owned),
            _ => None,
        }
    }

    /// Infers the type arguments of a container constructed without them (`Vec::new()`) from the
    /// values inserted into it.
    fn infer_args(&mut self, into: &Expr, args: Option<Vec<Ty>>) {
        if let (Expr::Path(path), Some(args)) = (into, args)
            && let Some(name) = path.path.get_ident()
            && let Some(var) = self.last_var(&Word::of(name), &self.origin_of(name))
            && let Some(ty) = &mut self.vars[var].ty
        {
            let inferred = Ty { args, ..ty.clone() };
            *ty = fill_unknown(ty.clone(), Some(inferred));
        }
    }
}

/// Methods that insert values into a container.
pub fn is_inserting(name: &str) -> bool {
    matches!(
        name,
        "push" | "push_back" | "push_front" | "insert" | "extend" | "append"
    )
}

/// The type arguments of a container, inferred from the arguments of one of these methods.
pub fn inserted_type_args(name: &str, on: &Ty, given: &[Option<Ty>]) -> Option<Vec<Ty>> {
    let first = given.first().cloned().flatten();
    let of_map = is_map(on.std_key());
    match name {
        "extend" | "append" => {
            let item = first.as_ref().map(|from| Ty {
                by_ref: from.by_ref && name == "extend",
                ..from.clone()
            });
            let item = item.as_ref().and_then(iteration_item)?;
            Some(if of_map { item.args } else { vec![item] })
        }
        "insert" if of_map => Some(
            given
                .iter()
                .map(|ty| ty.clone().unwrap_or_else(Ty::unknown))
                .collect(),
        ),
        // `Vec::insert(at, value)`
        "insert" if is_sequence(on.std_key()) => given.get(1).cloned().flatten().map(|ty| vec![ty]),
        _ => first.map(|ty| vec![ty]),
    }
}

/// The methods that return their receiver, for method chaining.
fn returns_receiver(on: &str, name: &str) -> bool {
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

/// The types whose methods are listed here.
pub fn is_std(name: &str) -> bool {
    matches!(
        name,
        "Option" | "Result" | ITERATOR | "Iterator" | RANGE | "str" | "String"
    ) || is_sequence(name)
        || is_set(name)
        || is_map(name)
}
