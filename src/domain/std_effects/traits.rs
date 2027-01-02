//! In [`std_effects`](super): the methods that the traits of the standard library have, and which
//! types have a trait without an `impl` of their own.

/// The stable methods, those with a `self`, of the trait of the standard library of this name
/// (`None`: it is not in the table). The `clone` of `Clone` is left out: what a call of it leads to
/// depends on whether the value is a reference.
pub fn std_trait_methods(name: &str) -> Option<&'static [&'static str]> {
    Some(match name {
        "Iterator" => ITERATOR,
        "DoubleEndedIterator" => &["next_back", "nth_back", "try_rfold", "rfold", "rfind"],
        "ExactSizeIterator" => &["len"],
        "IntoIterator" => &["into_iter"],
        "Extend" => &["extend"],
        "Clone" => &["clone_from"],
        "PartialEq" => &["eq", "ne"],
        "PartialOrd" => &["partial_cmp", "lt", "le", "gt", "ge"],
        "Ord" => &["cmp", "max", "min", "clamp"],
        "Hash" => &["hash"],
        "Hasher" => HASHER,
        "BuildHasher" => &["build_hasher", "hash_one"],
        "Debug" | "Display" => &["fmt"],
        "Error" => &["source", "description", "cause"],
        "Into" => &["into"],
        "TryInto" => &["try_into"],
        "AsRef" => &["as_ref"],
        "AsMut" => &["as_mut"],
        "Borrow" => &["borrow"],
        "BorrowMut" => &["borrow_mut"],
        "ToOwned" => &["to_owned", "clone_into"],
        "ToString" => &["to_string"],
        "Any" => &["type_id"],
        "Deref" => &["deref"],
        "DerefMut" => &["deref_mut"],
        "Index" => &["index"],
        "IndexMut" => &["index_mut"],
        "Add" => &["add"],
        "Sub" => &["sub"],
        "Mul" => &["mul"],
        "Div" => &["div"],
        "Rem" => &["rem"],
        "Neg" => &["neg"],
        "Not" => &["not"],
        "BitAnd" => &["bitand"],
        "BitOr" => &["bitor"],
        "BitXor" => &["bitxor"],
        "Shl" => &["shl"],
        "Shr" => &["shr"],
        "AddAssign" => &["add_assign"],
        "SubAssign" => &["sub_assign"],
        "MulAssign" => &["mul_assign"],
        "DivAssign" => &["div_assign"],
        "RemAssign" => &["rem_assign"],
        "BitAndAssign" => &["bitand_assign"],
        "BitOrAssign" => &["bitor_assign"],
        "BitXorAssign" => &["bitxor_assign"],
        "ShlAssign" => &["shl_assign"],
        "ShrAssign" => &["shr_assign"],
        "RangeBounds" => &["start_bound", "end_bound", "contains"],
        "Read" => READ,
        "BufRead" => BUF_READ,
        // `std::fmt::Write` and `std::io::Write`.
        "Write" => WRITE,
        "Seek" => SEEK,
        "Future" => &["poll"],
        "IntoFuture" => &["into_future"],
        // Without a method that a value is called with.
        "Copy" | "Eq" | "Default" | "From" | "TryFrom" | "FromStr" | "FromIterator" | "Sum"
        | "Product" | "Drop" | "Send" | "Sync" | "Sized" | "Unpin" | "UnwindSafe"
        | "RefUnwindSafe" | "FusedIterator" => &[],
        _ => return None,
    })
}

/// The same for more traits of the standard library, whose names say less: other crates have a
/// `Binary` or a `Pointer` as well. So it is only for a trait that is known, by its path, to be of
/// the standard library.
pub fn known_std_trait_methods(name: &str) -> Option<&'static [&'static str]> {
    Some(match name {
        "Binary" | "Octal" | "LowerHex" | "UpperHex" | "LowerExp" | "UpperExp" | "Pointer" => {
            &["fmt"]
        }
        "Termination" => &["report"],
        "ToSocketAddrs" => &["to_socket_addrs"],
        "Wake" => &["wake", "wake_by_ref"],
        "GlobalAlloc" => &["alloc", "dealloc", "alloc_zeroed", "realloc"],
        "AsFd" => &["as_fd"],
        "AsRawFd" => &["as_raw_fd"],
        "IntoRawFd" => &["into_raw_fd"],
        "AsHandle" => &["as_handle"],
        "AsRawHandle" => &["as_raw_handle"],
        "IntoRawHandle" => &["into_raw_handle"],
        "AsSocket" => &["as_socket"],
        "AsRawSocket" => &["as_raw_socket"],
        "IntoRawSocket" => &["into_raw_socket"],
        // Without a method that a value is called with.
        "FromRawFd" | "FromRawHandle" | "FromRawSocket" => &[],
        _ => return None,
    })
}

static ITERATOR: &[&str] = &[
    "next",
    "size_hint",
    "count",
    "last",
    "nth",
    "step_by",
    "chain",
    "zip",
    "map",
    "for_each",
    "filter",
    "filter_map",
    "enumerate",
    "peekable",
    "skip_while",
    "take_while",
    "map_while",
    "skip",
    "take",
    "scan",
    "flat_map",
    "flatten",
    "fuse",
    "inspect",
    "by_ref",
    "collect",
    "partition",
    "try_fold",
    "try_for_each",
    "fold",
    "reduce",
    "all",
    "any",
    "find",
    "find_map",
    "position",
    "rposition",
    "max",
    "min",
    "max_by_key",
    "max_by",
    "min_by_key",
    "min_by",
    "rev",
    "unzip",
    "copied",
    "cloned",
    "cycle",
    "sum",
    "product",
    "cmp",
    "partial_cmp",
    "eq",
    "ne",
    "lt",
    "le",
    "gt",
    "ge",
    "is_sorted",
    "is_sorted_by",
    "is_sorted_by_key",
    // Of `IntoIterator`, which each iterator has.
    "into_iter",
];

static HASHER: &[&str] = &[
    "finish",
    "write",
    "write_u8",
    "write_u16",
    "write_u32",
    "write_u64",
    "write_u128",
    "write_usize",
    "write_i8",
    "write_i16",
    "write_i32",
    "write_i64",
    "write_i128",
    "write_isize",
];

static READ: &[&str] = &[
    "read",
    "read_vectored",
    "read_to_end",
    "read_to_string",
    "read_exact",
    "by_ref",
    "bytes",
    "chain",
    "take",
];

static BUF_READ: &[&str] = &[
    "fill_buf",
    "consume",
    "read_until",
    "skip_until",
    "read_line",
    "split",
    "lines",
];

static WRITE: &[&str] = &[
    "write",
    "write_vectored",
    "flush",
    "write_all",
    "write_fmt",
    "by_ref",
    "write_str",
    "write_char",
];

static SEEK: &[&str] = &["seek", "rewind", "stream_position", "seek_relative"];

/// The traits with a method that the standard library gives to every type.
pub const OF_EVERY_TYPE: [&str; 5] = ["Into", "TryInto", "Borrow", "BorrowMut", "Any"];

/// Whether a type has the trait of the standard library of this name only by an `impl` for it or by
/// a derive: not one that the compiler, or an `impl<T> .. for T`, may give it.
pub fn is_by_impl_only(name: &str) -> bool {
    let is_given = OF_EVERY_TYPE.contains(&name)
        || matches!(
            name,
            "From"
                | "TryFrom"
                | "IntoIterator"
                | "IntoFuture"
                | "ToOwned"
                | "ToString"
                | "Send"
                | "Sync"
                | "Sized"
                | "Unpin"
                | "UnwindSafe"
                | "RefUnwindSafe"
        );
    !is_given && std_trait_methods(name).is_some()
}

/// Whether a reference, a `Box`, an `Rc` or an `Arc` may have the trait of the standard library of
/// this name although what it points to does not.
pub fn is_of_pointers(name: &str) -> bool {
    matches!(
        name,
        "Clone" | "Copy" | "Deref" | "DerefMut" | "AsRef" | "AsMut"
    )
}

/// Whether the `impl` of the standard library of this trait for a pointer of this name calls the
/// method `method` of the value that it points to, and returns what that returns.
pub fn is_passed_on(pointer: &str, of_trait: &str, method: &str) -> bool {
    let by_each = matches!(
        (of_trait, method),
        ("PartialEq", "eq" | "ne")
            | ("PartialOrd", "partial_cmp" | "lt" | "le" | "gt" | "ge")
            | ("Ord", "cmp")
            | ("Hash", "hash")
            | ("Debug" | "Display", "fmt")
    );
    let by_box = matches!(
        (of_trait, method),
        ("Iterator", "next" | "size_hint" | "nth" | "last")
            | ("DoubleEndedIterator", "next_back" | "nth_back")
            | ("ExactSizeIterator", "len")
            | ("Read" | "BufRead" | "Write" | "Seek", _)
    );
    match pointer {
        "Box" => by_each || by_box,
        "Rc" | "Arc" => by_each,
        _ => false,
    }
}

/// Whether a method call of `name` on a pointer of this name ends at the pointer whatever it points
/// to: the trait of the method is in scope everywhere, or has to be, and the pointer has it.
pub fn is_always_of_pointer(pointer: &str, name: &str) -> bool {
    matches!(
        (pointer, name),
        (
            _,
            "clone" | "as_ref" | "into" | "try_into" | "deref" | "deref_mut"
        ) | ("Rc" | "Arc", "to_owned")
            | ("Box", "as_mut")
    )
}
