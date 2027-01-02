//! In [`std_effects`](super): the functions that a type of the standard library has of its own, in
//! an `impl` without a trait, and how each takes its receiver ([`Takes`]).
//!
//! The lists have every stable one of the types that are here, for the `rustc` of
//! `rust-toolchain.toml`: a test compares them with it. Left out are those of an `Option` that take
//! a `Pin`.

use crate::domain::symbols::{ARRAY, SLICE, Ty};

/// How a method takes its receiver.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Takes {
    /// `self`
    Value,
    /// `&self`
    Ref,
    /// `&mut self`
    Mut,
    /// `self: Box<Self>`
    Boxed,
    /// `self: &mut &Self`
    MutOfRef,
}

/// A method that a type of the standard library has of its own.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OwnMethod {
    pub takes: Takes,
    /// How many times the type is dereferenced for it: once for a method of slices on a `Vec` or an
    /// array, and for one of `str` on a `String`.
    pub derefs: usize,
}

/// The functions of a type.
struct Own {
    by_value: &'static [&'static str],
    by_ref: &'static [&'static str],
    by_mut: &'static [&'static str],
    boxed: &'static [&'static str],
    by_mut_of_ref: &'static [&'static str],
    /// Those without a receiver.
    associated: &'static [&'static str],
}

const NONE: Own = Own {
    by_value: &[],
    by_ref: &[],
    by_mut: &[],
    boxed: &[],
    by_mut_of_ref: &[],
    associated: &[],
};

impl Own {
    fn takes(&self, name: &str) -> Option<Takes> {
        let all = [
            (self.by_value, Takes::Value),
            (self.by_ref, Takes::Ref),
            (self.by_mut, Takes::Mut),
            (self.boxed, Takes::Boxed),
            (self.by_mut_of_ref, Takes::MutOfRef),
        ];
        let mut all = all.into_iter();
        all.find_map(|(names, takes)| names.contains(&name).then_some(takes))
    }
}

static OPTION: Own = Own {
    by_value: &[
        "is_some_and",
        "is_none_or",
        "expect",
        "unwrap",
        "unwrap_or",
        "unwrap_or_else",
        "unwrap_or_default",
        "unwrap_unchecked",
        "map",
        "inspect",
        "map_or",
        "map_or_else",
        "ok_or",
        "ok_or_else",
        "and",
        "and_then",
        "filter",
        "or",
        "or_else",
        "xor",
        "zip",
        "unzip",
        "copied",
        "cloned",
        "transpose",
        "flatten",
    ],
    by_ref: &[
        "is_some", "is_none", "as_ref", "as_slice", "as_deref", "iter",
    ],
    by_mut: &[
        "as_mut",
        "as_mut_slice",
        "as_deref_mut",
        "iter_mut",
        "insert",
        "get_or_insert",
        "get_or_insert_default",
        "get_or_insert_with",
        "take",
        "take_if",
        "replace",
    ],
    ..NONE
};

static RESULT: Own = Own {
    by_value: &[
        "is_ok_and",
        "is_err_and",
        "ok",
        "err",
        "map",
        "map_or",
        "map_or_else",
        "map_err",
        "inspect",
        "inspect_err",
        "expect",
        "unwrap",
        "unwrap_or_default",
        "expect_err",
        "unwrap_err",
        "and",
        "and_then",
        "or",
        "or_else",
        "unwrap_or",
        "unwrap_or_else",
        "unwrap_unchecked",
        "unwrap_err_unchecked",
        "copied",
        "cloned",
        "transpose",
        "flatten",
    ],
    by_ref: &["is_ok", "is_err", "as_ref", "as_deref", "iter"],
    by_mut: &["as_mut", "as_deref_mut", "iter_mut"],
    ..NONE
};

static STR: Own = Own {
    by_ref: &[
        "replace",
        "replacen",
        "to_lowercase",
        "to_uppercase",
        "repeat",
        "to_ascii_uppercase",
        "to_ascii_lowercase",
        "len",
        "is_empty",
        "is_char_boundary",
        "floor_char_boundary",
        "ceil_char_boundary",
        "as_bytes",
        "as_ptr",
        "get",
        "get_unchecked",
        "slice_unchecked",
        "split_at",
        "split_at_checked",
        "chars",
        "char_indices",
        "bytes",
        "split_whitespace",
        "split_ascii_whitespace",
        "lines",
        "lines_any",
        "encode_utf16",
        "contains",
        "starts_with",
        "ends_with",
        "find",
        "rfind",
        "split",
        "split_inclusive",
        "rsplit",
        "split_terminator",
        "rsplit_terminator",
        "splitn",
        "rsplitn",
        "split_once",
        "rsplit_once",
        "matches",
        "rmatches",
        "match_indices",
        "rmatch_indices",
        "trim",
        "trim_start",
        "trim_end",
        "trim_left",
        "trim_right",
        "trim_matches",
        "trim_start_matches",
        "strip_prefix",
        "strip_suffix",
        "trim_end_matches",
        "trim_left_matches",
        "trim_right_matches",
        "parse",
        "is_ascii",
        "eq_ignore_ascii_case",
        "trim_ascii_start",
        "trim_ascii_end",
        "trim_ascii",
        "escape_debug",
        "escape_default",
        "escape_unicode",
    ],
    by_mut: &[
        "as_bytes_mut",
        "as_mut_ptr",
        "get_mut",
        "get_unchecked_mut",
        "slice_mut_unchecked",
        "split_at_mut",
        "split_at_mut_checked",
        "make_ascii_uppercase",
        "make_ascii_lowercase",
    ],
    boxed: &["into_boxed_bytes", "into_string"],
    associated: &[
        "from_utf8",
        "from_utf8_mut",
        "from_utf8_unchecked",
        "from_utf8_unchecked_mut",
    ],
    ..NONE
};

static STRING: Own = Own {
    by_value: &["into_raw_parts", "into_bytes", "into_boxed_str", "leak"],
    by_ref: &["as_str", "capacity", "as_bytes", "len", "is_empty"],
    by_mut: &[
        "as_mut_str",
        "push_str",
        "extend_from_within",
        "reserve",
        "reserve_exact",
        "try_reserve",
        "try_reserve_exact",
        "shrink_to_fit",
        "shrink_to",
        "push",
        "truncate",
        "pop",
        "remove",
        "retain",
        "insert",
        "insert_str",
        "as_mut_vec",
        "split_off",
        "clear",
        "drain",
        "replace_range",
    ],
    associated: &[
        "new",
        "with_capacity",
        "from_utf8",
        "from_utf8_lossy",
        "from_utf16",
        "from_utf16_lossy",
        "from_raw_parts",
        "from_utf8_unchecked",
    ],
    ..NONE
};

static VEC: Own = Own {
    by_value: &[
        "into_raw_parts",
        "into_boxed_slice",
        "leak",
        "into_flattened",
    ],
    by_ref: &["capacity", "as_slice", "as_ptr", "len", "is_empty"],
    by_mut: &[
        "reserve",
        "reserve_exact",
        "try_reserve",
        "try_reserve_exact",
        "shrink_to_fit",
        "shrink_to",
        "truncate",
        "as_mut_slice",
        "as_mut_ptr",
        "set_len",
        "swap_remove",
        "insert",
        "insert_mut",
        "remove",
        "retain",
        "retain_mut",
        "dedup_by_key",
        "dedup_by",
        "push",
        "push_mut",
        "pop",
        "pop_if",
        "append",
        "drain",
        "clear",
        "split_off",
        "resize_with",
        "spare_capacity_mut",
        "resize",
        "extend_from_slice",
        "extend_from_within",
        "dedup",
        "splice",
        "extract_if",
    ],
    associated: &["new", "with_capacity", "from_raw_parts"],
    ..NONE
};

static SLICE_OWN: Own = Own {
    by_ref: &[
        "to_vec",
        "repeat",
        "concat",
        "join",
        "connect",
        "to_ascii_uppercase",
        "to_ascii_lowercase",
        "len",
        "is_empty",
        "first",
        "split_first",
        "split_last",
        "last",
        "first_chunk",
        "split_first_chunk",
        "split_last_chunk",
        "last_chunk",
        "get",
        "get_unchecked",
        "as_ptr",
        "as_ptr_range",
        "as_array",
        "iter",
        "windows",
        "chunks",
        "chunks_exact",
        "as_chunks_unchecked",
        "as_chunks",
        "as_rchunks",
        "array_windows",
        "rchunks",
        "rchunks_exact",
        "chunk_by",
        "split_at",
        "split_at_unchecked",
        "split_at_checked",
        "split",
        "split_inclusive",
        "rsplit",
        "splitn",
        "rsplitn",
        "contains",
        "starts_with",
        "ends_with",
        "strip_prefix",
        "strip_suffix",
        "binary_search",
        "binary_search_by",
        "binary_search_by_key",
        "align_to",
        "is_sorted",
        "is_sorted_by",
        "is_sorted_by_key",
        "partition_point",
        "element_offset",
        "as_flattened",
        "is_ascii",
        "eq_ignore_ascii_case",
        "escape_ascii",
        "trim_ascii_start",
        "trim_ascii_end",
        "trim_ascii",
        "utf8_chunks",
    ],
    by_mut: &[
        "sort",
        "sort_by",
        "sort_by_key",
        "sort_by_cached_key",
        "first_mut",
        "split_first_mut",
        "split_last_mut",
        "last_mut",
        "first_chunk_mut",
        "split_first_chunk_mut",
        "split_last_chunk_mut",
        "last_chunk_mut",
        "get_mut",
        "get_unchecked_mut",
        "as_mut_ptr",
        "as_mut_ptr_range",
        "as_mut_array",
        "swap",
        "reverse",
        "iter_mut",
        "chunks_mut",
        "chunks_exact_mut",
        "as_chunks_unchecked_mut",
        "as_chunks_mut",
        "as_rchunks_mut",
        "rchunks_mut",
        "rchunks_exact_mut",
        "chunk_by_mut",
        "split_at_mut",
        "split_at_mut_unchecked",
        "split_at_mut_checked",
        "split_mut",
        "split_inclusive_mut",
        "rsplit_mut",
        "splitn_mut",
        "rsplitn_mut",
        "sort_unstable",
        "sort_unstable_by",
        "sort_unstable_by_key",
        "select_nth_unstable",
        "select_nth_unstable_by",
        "select_nth_unstable_by_key",
        "rotate_left",
        "rotate_right",
        "fill",
        "fill_with",
        "clone_from_slice",
        "copy_from_slice",
        "copy_within",
        "swap_with_slice",
        "align_to_mut",
        "get_disjoint_unchecked_mut",
        "get_disjoint_mut",
        "as_flattened_mut",
        "make_ascii_uppercase",
        "make_ascii_lowercase",
    ],
    boxed: &["into_vec"],
    by_mut_of_ref: &[
        "split_off",
        "split_off_mut",
        "split_off_first",
        "split_off_first_mut",
        "split_off_last",
        "split_off_last_mut",
    ],
    ..NONE
};

static ARRAY_OWN: Own = Own {
    by_value: &["map"],
    by_ref: &["as_slice", "each_ref"],
    by_mut: &["as_mut_slice", "each_mut"],
    ..NONE
};

static VEC_DEQUE: Own = Own {
    by_ref: &[
        "get",
        "capacity",
        "iter",
        "as_slices",
        "len",
        "is_empty",
        "range",
        "contains",
        "front",
        "back",
        "binary_search",
        "binary_search_by",
        "binary_search_by_key",
        "partition_point",
    ],
    by_mut: &[
        "get_mut",
        "swap",
        "reserve_exact",
        "reserve",
        "try_reserve_exact",
        "try_reserve",
        "shrink_to_fit",
        "shrink_to",
        "truncate",
        "iter_mut",
        "as_mut_slices",
        "range_mut",
        "drain",
        "clear",
        "front_mut",
        "back_mut",
        "pop_front",
        "pop_back",
        "pop_front_if",
        "pop_back_if",
        "push_front",
        "push_front_mut",
        "push_back",
        "push_back_mut",
        "swap_remove_front",
        "swap_remove_back",
        "insert",
        "insert_mut",
        "remove",
        "split_off",
        "append",
        "retain",
        "retain_mut",
        "resize_with",
        "make_contiguous",
        "rotate_left",
        "rotate_right",
        "resize",
    ],
    associated: &["new", "with_capacity"],
    ..NONE
};

static LINKED_LIST: Own = Own {
    by_ref: &["iter", "is_empty", "len", "contains", "front", "back"],
    by_mut: &[
        "append",
        "iter_mut",
        "clear",
        "front_mut",
        "back_mut",
        "push_front",
        "push_front_mut",
        "pop_front",
        "push_back",
        "push_back_mut",
        "pop_back",
        "split_off",
        "extract_if",
    ],
    associated: &["new"],
    ..NONE
};

static BINARY_HEAP: Own = Own {
    by_value: &["into_sorted_vec", "into_vec"],
    by_ref: &["iter", "peek", "capacity", "as_slice", "len", "is_empty"],
    by_mut: &[
        "peek_mut",
        "pop",
        "push",
        "append",
        "retain",
        "reserve_exact",
        "reserve",
        "try_reserve_exact",
        "try_reserve",
        "shrink_to_fit",
        "shrink_to",
        "drain",
        "clear",
    ],
    associated: &["new", "with_capacity"],
    ..NONE
};

static HASH_MAP: Own = Own {
    by_value: &["into_keys", "into_values"],
    by_ref: &[
        "capacity",
        "keys",
        "values",
        "iter",
        "len",
        "is_empty",
        "hasher",
        "get",
        "get_key_value",
        "contains_key",
    ],
    by_mut: &[
        "values_mut",
        "iter_mut",
        "drain",
        "extract_if",
        "retain",
        "clear",
        "reserve",
        "try_reserve",
        "shrink_to_fit",
        "shrink_to",
        "entry",
        "get_disjoint_mut",
        "get_disjoint_unchecked_mut",
        "get_mut",
        "insert",
        "remove",
        "remove_entry",
    ],
    associated: &[
        "new",
        "with_capacity",
        "with_hasher",
        "with_capacity_and_hasher",
    ],
    ..NONE
};

static HASH_SET: Own = Own {
    by_ref: &[
        "capacity",
        "iter",
        "len",
        "is_empty",
        "hasher",
        "difference",
        "symmetric_difference",
        "intersection",
        "union",
        "contains",
        "get",
        "is_disjoint",
        "is_subset",
        "is_superset",
    ],
    by_mut: &[
        "drain",
        "extract_if",
        "retain",
        "clear",
        "reserve",
        "try_reserve",
        "shrink_to_fit",
        "shrink_to",
        "insert",
        "replace",
        "remove",
        "take",
    ],
    associated: &[
        "new",
        "with_capacity",
        "with_hasher",
        "with_capacity_and_hasher",
    ],
    ..NONE
};

static BTREE_MAP: Own = Own {
    by_value: &["into_keys", "into_values"],
    by_ref: &[
        "get",
        "get_key_value",
        "first_key_value",
        "last_key_value",
        "contains_key",
        "range",
        "iter",
        "keys",
        "values",
        "len",
        "is_empty",
    ],
    by_mut: &[
        "clear",
        "first_entry",
        "pop_first",
        "last_entry",
        "pop_last",
        "get_mut",
        "insert",
        "remove",
        "remove_entry",
        "retain",
        "append",
        "range_mut",
        "entry",
        "split_off",
        "extract_if",
        "iter_mut",
        "values_mut",
    ],
    associated: &["new"],
    ..NONE
};

static BTREE_SET: Own = Own {
    by_ref: &[
        "range",
        "difference",
        "symmetric_difference",
        "intersection",
        "union",
        "contains",
        "get",
        "is_disjoint",
        "is_subset",
        "is_superset",
        "first",
        "last",
        "iter",
        "len",
        "is_empty",
    ],
    by_mut: &[
        "clear",
        "pop_first",
        "pop_last",
        "insert",
        "replace",
        "remove",
        "take",
        "retain",
        "append",
        "split_off",
        "extract_if",
    ],
    associated: &["new"],
    ..NONE
};

/// The functions of the type of this name ([`Ty::std_key`]), without those of what it dereferences
/// to.
fn own_of(name: &str) -> Option<&'static Own> {
    Some(match name {
        "Option" => &OPTION,
        "Result" => &RESULT,
        "str" => &STR,
        "String" => &STRING,
        "Vec" => &VEC,
        SLICE => &SLICE_OWN,
        ARRAY => &ARRAY_OWN,
        "VecDeque" => &VEC_DEQUE,
        "LinkedList" => &LINKED_LIST,
        "BinaryHeap" => &BINARY_HEAP,
        "HashMap" => &HASH_MAP,
        "HashSet" => &HASH_SET,
        "BTreeMap" => &BTREE_MAP,
        "BTreeSet" => &BTREE_SET,
        _ => return None,
    })
}

/// Whether the `impl` with the function `name` of the type `of` is for this first type argument: not
/// if that is known to be another one, as for `cloned` of an `Option` of no reference.
fn fits_arg(of: &str, name: &str, arg: Option<&Ty>) -> bool {
    let Some(arg) = arg.filter(|arg| arg.is_known()) else {
        return true;
    };
    match (of, name) {
        ("Option" | "Result", "copied" | "cloned") => arg.by_ref,
        ("Option", "unzip") => arg.is_tuple(),
        ("Option", "flatten") | ("Result", "transpose") => arg.std_key() == "Option",
        ("Result", "flatten") | ("Option", "transpose") => arg.std_key() == "Result",
        ("Vec", "into_flattened") | (SLICE, "as_flattened" | "as_flattened_mut") => {
            arg.std_key() == ARRAY
        }
        (
            SLICE,
            "make_ascii_uppercase"
            | "make_ascii_lowercase"
            | "to_ascii_uppercase"
            | "to_ascii_lowercase"
            | "is_ascii"
            | "eq_ignore_ascii_case"
            | "escape_ascii"
            | "trim_ascii_start"
            | "trim_ascii_end"
            | "trim_ascii"
            | "utf8_chunks",
        ) => arg.std_key() == "u8",
        _ => true,
    }
}

/// Whether the `impl` with the function `name` of this type of the standard library is for some type
/// arguments only, as that of `Option::flatten` is.
pub fn is_for_some_args(of: &Ty, name: &str) -> bool {
    // None of these `impl`s is for it.
    let other = Ty::std("bool", Vec::new());
    !fits_arg(of.std_key(), name, Some(&other))
}

/// The method `name` that a value of this type of the standard library has without a trait. A bound
/// on a type argument, such as the `T: Clone` of `Vec::resize`, is taken to be met.
pub fn own_method(of: &Ty, name: &str) -> Option<OwnMethod> {
    let key = of.std_key();
    let of_type = |key: &str, derefs: usize| {
        let takes = own_of(key)?.takes(name)?;
        let is_reached = match takes {
            Takes::Value | Takes::Ref | Takes::Mut => true,
            // What a `Box` holds is asked about without the `Box`.
            Takes::Boxed => derefs == 0 && !of.by_ref,
            Takes::MutOfRef => derefs == 0 && of.by_ref,
        };
        let is_there = is_reached && fits_arg(key, name, of.args.first());
        is_there.then_some(OwnMethod { takes, derefs })
    };
    of_type(key, 0).or_else(|| match key {
        "Vec" | ARRAY => of_type(SLICE, 1),
        "String" => of_type("str", 1),
        _ => None,
    })
}

/// Whether the path `Type::name`, with this type of the standard library, names a function that the
/// type has without a trait: also one without a receiver, and none of what it dereferences to.
pub fn is_own_function(of: &Ty, name: &str) -> bool {
    let key = of.std_key();
    let own = own_of(key).filter(|_| fits_arg(key, name, of.args.first()));
    own.is_some_and(|own| own.takes(name).is_some() || own.associated.contains(&name))
}

/// The names of the types that have a list, with the names in each.
#[cfg(test)]
pub(crate) fn all_own() -> Vec<(&'static str, Vec<&'static str>)> {
    let types = [
        "Option",
        "Result",
        "str",
        "String",
        "Vec",
        SLICE,
        ARRAY,
        "VecDeque",
        "LinkedList",
        "BinaryHeap",
        "HashMap",
        "HashSet",
        "BTreeMap",
        "BTreeSet",
    ];
    let names = |of: &'static str| {
        let own = own_of(of)?;
        let all = [
            own.by_value,
            own.by_ref,
            own.by_mut,
            own.boxed,
            own.by_mut_of_ref,
            own.associated,
        ];
        Some((of, all.concat()))
    };
    types.into_iter().filter_map(names).collect()
}
