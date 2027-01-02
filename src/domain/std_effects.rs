//! The effects of the standard library: which of its items interact with the outside of the
//! program, and with which effect. An item that is not listed here is assumed to be pure.

mod own;
mod traits;

use crate::domain::ast::{Effect, ImplicitEffect};
use crate::domain::scopes::Namespace;
use crate::domain::symbols::{Ty, is_std};
use crate::domain::types::is_primitive;
use crate::domain::word::Word;

#[cfg(test)]
pub(crate) use own::all_own;
pub use own::{OwnMethod, Takes, is_for_some_args, is_own_function, own_method};
pub use traits::{
    OF_EVERY_TYPE as TRAITS_OF_EVERY_TYPE, is_always_of_pointer, is_by_impl_only, is_of_pointers,
    is_passed_on, known_std_trait_methods, std_trait_methods,
};

/// The effect of a path to a function (or an associated function) of the standard library, with
/// its `use`s resolved: `std::fs::write`, `std::time::Instant::now`.
pub fn std_effect(path: &[Word]) -> Option<Effect> {
    let path: Vec<&str> = path.iter().map(Word::key).collect();
    let (root, path) = path.split_first()?;
    if !is_std(root) {
        return None;
    }
    match path {
        ["fs" | "os", _, ..] => Some(Effect::Fs),
        ["path", "Path" | "PathBuf", method] => {
            std_method_effect(Some(&Ty::std("Path", Vec::new())), method)
        }
        // They read the current directory, and `RUST_BACKTRACE`.
        ["path", "absolute"] | ["backtrace", "Backtrace", "capture" | "force_capture"] => {
            Some(ImplicitEffect::Env.into())
        }
        ["panic", "set_hook" | "take_hook" | "update_hook"] => Some(ImplicitEffect::Process.into()),
        ["hash", "RandomState", "new" | "default"]
        | ["collections", "hash_map", "RandomState", "new" | "default"] => {
            Some(ImplicitEffect::Random.into())
        }
        [
            "net",
            "TcpStream" | "TcpListener" | "UdpSocket" | "ToSocketAddrs",
            ..,
        ] => Some(Effect::Net),
        ["io", "stdin" | "stdout" | "stderr", ..] => Some(Effect::Console),
        ["time", "Instant" | "SystemTime", "now" | "elapsed"] => Some(Effect::Clock),
        ["env", name, ..] if *name != "consts" => Some(ImplicitEffect::Env.into()),
        ["process", "Command" | "exit" | "abort" | "id", ..] => {
            Some(ImplicitEffect::Process.into())
        }
        ["thread", "sleep"] => Some(Effect::Blocking),
        ["thread", _, ..] => Some(ImplicitEffect::Thread.into()),
        _ => None,
    }
}

/// The namespace of an item of the standard library, for its modules and for the functions and types
/// that [`std_effect`] covers (`None`: not listed here). [`std_effect`] does not tell whether such
/// an item exists: for it, `std::fs::anything` has an effect.
pub fn std_namespace(path: &[Word]) -> Option<Namespace> {
    let path: Vec<&str> = path.iter().map(Word::key).collect();
    let (root, path) = path.split_first()?;
    if !is_std(root) {
        return None;
    }
    let is_function = match path {
        ["fs", name] => matches!(
            *name,
            "canonicalize"
                | "copy"
                | "create_dir"
                | "create_dir_all"
                | "exists"
                | "hard_link"
                | "metadata"
                | "read"
                | "read_dir"
                | "read_link"
                | "read_to_string"
                | "remove_dir"
                | "remove_dir_all"
                | "remove_file"
                | "rename"
                | "set_permissions"
                | "soft_link"
                | "symlink_metadata"
                | "write"
        ),
        ["env", name] => matches!(
            *name,
            "args"
                | "args_os"
                | "current_dir"
                | "current_exe"
                | "home_dir"
                | "join_paths"
                | "remove_var"
                | "set_current_dir"
                | "set_var"
                | "split_paths"
                | "temp_dir"
                | "var"
                | "var_os"
                | "vars"
                | "vars_os"
        ),
        ["thread", name] => matches!(
            *name,
            "available_parallelism"
                | "current"
                | "panicking"
                | "park"
                | "park_timeout"
                | "scope"
                | "sleep"
                | "spawn"
                | "yield_now"
        ),
        ["process", name] => matches!(*name, "abort" | "exit" | "id"),
        ["io", name] => matches!(*name, "stdin" | "stdout" | "stderr"),
        ["panic", name] => matches!(*name, "set_hook" | "take_hook" | "update_hook"),
        ["path", name] => *name == "absolute",
        ["os", "unix", "fs", name] => matches!(
            *name,
            "chown" | "chroot" | "fchown" | "lchown" | "mkfifo" | "symlink"
        ),
        ["os", "windows", "fs", name] => matches!(*name, "symlink_dir" | "symlink_file"),
        _ => false,
    };
    if is_function {
        return Some(Namespace::Value);
    }
    let is_type = matches!(
        path,
        [
            "fs",
            "DirBuilder"
                | "DirEntry"
                | "File"
                | "FileTimes"
                | "FileType"
                | "Metadata"
                | "OpenOptions"
                | "Permissions"
                | "ReadDir"
        ] | [
            "process",
            "Child"
                | "ChildStderr"
                | "ChildStdin"
                | "ChildStdout"
                | "Command"
                | "ExitStatus"
                | "Output"
                | "Stdio"
        ] | ["time", "Instant" | "SystemTime"]
            | [
                "net",
                "TcpListener" | "TcpStream" | "ToSocketAddrs" | "UdpSocket"
            ]
            | ["path", "Path" | "PathBuf"]
            | ["thread", "Builder" | "JoinHandle" | "Thread"]
            | ["backtrace", "Backtrace"]
            | ["hash", "RandomState"]
            | ["collections", "hash_map", "RandomState"]
            | [
                "os",
                "unix",
                "net",
                "UnixDatagram" | "UnixListener" | "UnixStream"
            ]
    );
    (is_type || is_std_module(path)).then_some(Namespace::Type)
}

/// Whether a path in the standard library, without its root, names a module.
fn is_std_module(path: &[&str]) -> bool {
    match path {
        [name] => matches!(
            *name,
            "alloc"
                | "any"
                | "arch"
                | "array"
                | "ascii"
                | "backtrace"
                | "borrow"
                | "boxed"
                | "cell"
                | "char"
                | "clone"
                | "cmp"
                | "collections"
                | "convert"
                | "default"
                | "env"
                | "error"
                | "f32"
                | "f64"
                | "ffi"
                | "fmt"
                | "fs"
                | "future"
                | "hash"
                | "hint"
                | "io"
                | "iter"
                | "marker"
                | "mem"
                | "net"
                | "num"
                | "ops"
                | "option"
                | "os"
                | "panic"
                | "path"
                | "pin"
                | "prelude"
                | "primitive"
                | "process"
                | "ptr"
                | "rc"
                | "result"
                | "slice"
                | "str"
                | "string"
                | "sync"
                | "task"
                | "thread"
                | "time"
                | "vec"
        ),
        ["sync", name] => matches!(*name, "atomic" | "mpsc" | "poison"),
        ["collections", name] => matches!(
            *name,
            "binary_heap"
                | "btree_map"
                | "btree_set"
                | "hash_map"
                | "hash_set"
                | "linked_list"
                | "vec_deque"
        ),
        ["env" | "f32" | "f64", "consts"] | ["io", "prelude"] | ["os", _] => true,
        ["os", _, name] => matches!(
            *name,
            "ffi" | "fs" | "io" | "net" | "prelude" | "process" | "raw" | "thread"
        ),
        _ => false,
    }
}

/// The effect of a method of the standard library that performs I/O although its receiver is a
/// plain value. `owner`: the receiver type, where it is known.
pub fn std_method_effect(owner: Option<&Ty>, name: &str) -> Option<Effect> {
    let on = |types: &[&str]| owner.is_none_or(|owner| types.contains(&owner.std_key()));
    match name {
        "exists" | "try_exists" | "metadata" | "symlink_metadata" | "read_dir" | "read_link"
        | "canonicalize" | "is_file" | "is_dir" | "is_symlink"
            if on(&["Path", "PathBuf"]) =>
        {
            Some(Effect::Fs)
        }
        "elapsed" if on(&["Instant", "SystemTime"]) => Some(Effect::Clock),
        "to_socket_addrs" => Some(Effect::Net),
        _ => None,
    }
}

/// The methods that each type of the standard library has through a trait.
const OF_EVERY_TYPE: &[&str] = &[
    "clone",
    "clone_from",
    "to_owned",
    "to_string",
    "into",
    "try_into",
    "borrow",
    "borrow_mut",
    "as_ref",
    "as_mut",
    "deref",
    "deref_mut",
    "type_id",
    "eq",
    "ne",
    "cmp",
    "partial_cmp",
    "lt",
    "le",
    "gt",
    "ge",
    "max",
    "min",
    "clamp",
    "hash",
    "fmt",
];

/// For a type of the standard library that dereferences to its type argument: the methods that
/// are its own, besides [`OF_EVERY_TYPE`] (`None`: it is no type of this table, and a method of
/// what it dereferences to is not looked for).
fn own_methods_of_pointer(name: &str) -> Option<&'static [&'static str]> {
    Some(match name {
        "Box" | "Rc" | "Arc" => &["downcast", "next"],
        "Pin" => &["set", "get_mut", "get_ref", "into_ref", "poll"],
        "LazyLock" | "LazyCell" => &["force", "get"],
        "ManuallyDrop" => &["into_inner", "take", "drop"],
        "AssertUnwindSafe" | "Ref" | "RefMut" | "MutexGuard" | "RwLockReadGuard"
        | "RwLockWriteGuard" => &[],
        _ => return None,
    })
}

/// Whether a method call of `name` on a pointer type of this name ends at a method of the
/// standard library (`None`: it is no pointer type of the table).
pub fn is_method_of_pointer(pointer: &str, name: &str) -> Option<bool> {
    let own = own_methods_of_pointer(pointer)?;
    Some(OF_EVERY_TYPE.contains(&name) || own.contains(&name))
}

/// Where `Self` is in the signature of a method of a trait of the standard library.
pub struct StdSelf {
    /// The position among the arguments of a call by a path (the receiver is the first) of a
    /// parameter that is `Self`, with the number of references around it.
    pub param: Option<(usize, usize)>,
    /// Whether the return type is exactly `Self`.
    pub returns: bool,
}

/// [`StdSelf`] of `of::name` (`None`: it is not in the table, and `Self` is not known).
pub fn std_trait_self(of: &str, name: &str) -> Option<StdSelf> {
    let at = |param: Option<(usize, usize)>, returns: bool| Some(StdSelf { param, returns });
    let receiver = |references: usize| at(Some((0, references)), false);
    match (of, name) {
        ("Default", "default") | ("From", "from") | ("FromIterator", "from_iter") => at(None, true),
        ("TryFrom", "try_from") | ("FromStr", "from_str") => at(None, false),
        ("Clone", "clone") => at(Some((0, 1)), true),
        ("Clone", "clone_from") => receiver(1),
        ("Into", "into") | ("TryInto", "try_into") | ("IntoIterator", "into_iter") => receiver(0),
        ("ToString", "to_string")
        | ("ToOwned", "to_owned")
        | ("AsRef", "as_ref")
        | ("AsMut", "as_mut")
        | ("Borrow", "borrow")
        | ("BorrowMut", "borrow_mut")
        | ("Deref", "deref")
        | ("DerefMut", "deref_mut")
        | ("Iterator", "next")
        | ("Extend", "extend")
        | ("PartialEq", "eq" | "ne")
        | ("PartialOrd", "partial_cmp" | "lt" | "le" | "gt" | "ge")
        | ("Ord", "cmp" | "max" | "min" | "clamp")
        | ("Hash", "hash")
        | ("Display" | "Debug", "fmt")
        | ("Drop", "drop")
        | ("Read", _)
        | ("Write", _)
        | ("Seek", _)
        | ("BufRead", _)
        | ("IndexMut", "index_mut")
        | ("Index", "index") => receiver(1),
        (
            "Add" | "Sub" | "Mul" | "Div" | "Rem" | "Neg" | "Not" | "BitAnd" | "BitOr" | "BitXor"
            | "Shl" | "Shr",
            _,
        ) => receiver(0),
        _ => None,
    }
}

/// The effect of the external resource that a type of the standard library represents: an open
/// file, a socket, a child process, the other end of a channel. `dyn Write` and `impl Read` have
/// none here, because they may be in memory.
pub fn outside(ty: &Ty) -> Option<Effect> {
    let ty = ty.pointee();
    Some(match ty.std_key() {
        "BufReader" | "BufWriter" | "LineWriter" | "Take" | "Chain" | "Lines" | "Split"
        | "Bytes" => {
            return ty.args.first().and_then(outside);
        }
        "File" | "DirEntry" | "OpenOptions" | "DirBuilder" | "ReadDir" => Effect::Fs,
        // `Fs`, the effect of their paths (`std::os::..`).
        "UnixStream" | "UnixListener" | "UnixDatagram" => Effect::Fs,
        "TcpStream" | "TcpListener" | "UdpSocket" | "Incoming" => Effect::Net,
        "Stdin" | "StdinLock" | "Stdout" | "StdoutLock" | "Stderr" | "StderrLock" => {
            Effect::Console
        }
        "Command" | "Child" | "ChildStdin" | "ChildStdout" | "ChildStderr" => {
            ImplicitEffect::Process.into()
        }
        "Receiver" | "Sender" | "SyncSender" | "JoinHandle" | "ScopedJoinHandle" | "Condvar"
        | "Barrier" => ImplicitEffect::Thread.into(),
        _ => return None,
    })
}

/// The effect of a method called on such a value; not every method accesses the resource.
pub fn outside_effect(ty: &Ty, name: &str) -> Option<Effect> {
    let ty = ty.pointee();
    let reaches = match ty.std_key() {
        "File" => {
            is_io(name)
                || matches!(
                    name,
                    "sync_all"
                        | "sync_data"
                        | "set_len"
                        | "metadata"
                        | "set_permissions"
                        | "set_times"
                        | "set_modified"
                        | "try_clone"
                        | "lock"
                        | "lock_shared"
                        | "try_lock"
                        | "try_lock_shared"
                        | "unlock"
                )
        }
        "DirEntry" => matches!(name, "metadata" | "file_type"),
        "OpenOptions" => name == "open",
        "DirBuilder" => name == "create",
        "ReadDir" | "Incoming" | "Lines" | "Split" | "Bytes" => {
            !matches!(name, "by_ref" | "size_hint")
        }
        "TcpStream" | "TcpListener" | "UdpSocket" | "UnixStream" | "UnixListener"
        | "UnixDatagram" => is_io(name) || is_of_socket(name),
        "Command" => matches!(name, "status" | "output" | "spawn" | "exec"),
        "Child" => matches!(name, "wait" | "try_wait" | "wait_with_output" | "kill"),
        "Receiver" => matches!(
            name,
            "recv"
                | "try_recv"
                | "recv_timeout"
                | "recv_deadline"
                | "iter"
                | "try_iter"
                | "into_iter"
        ),
        "Sender" | "SyncSender" => matches!(name, "send" | "try_send"),
        "JoinHandle" | "ScopedJoinHandle" => matches!(name, "join" | "is_finished"),
        "Condvar" | "Barrier" => name.starts_with("wait") || name.starts_with("notify"),
        "Stdin" | "Stdout" | "Stderr" if name == "lock" => true,
        _ => is_io(name),
    };
    outside(ty).filter(|_| reaches)
}

/// The methods of `Read`, `BufRead`, `Write` and `Seek`, and the like.
fn is_io(name: &str) -> bool {
    matches!(
        name,
        "read"
            | "read_to_end"
            | "read_to_string"
            | "read_exact"
            | "read_vectored"
            | "read_at"
            | "read_exact_at"
            | "read_line"
            | "read_until"
            | "skip_until"
            | "fill_buf"
            | "lines"
            | "split"
            | "bytes"
            | "write"
            | "write_all"
            | "write_fmt"
            | "write_vectored"
            | "write_at"
            | "write_all_at"
            | "flush"
            | "seek"
            | "seek_relative"
            | "rewind"
            | "stream_position"
            | "stream_len"
            | "is_terminal"
    )
}

fn is_of_socket(name: &str) -> bool {
    name.starts_with("set_")
        || matches!(
            name,
            "accept"
                | "incoming"
                | "into_incoming"
                | "connect"
                | "shutdown"
                | "peek"
                | "peek_from"
                | "send"
                | "send_to"
                | "recv"
                | "recv_from"
                | "take_error"
                | "try_clone"
        )
}

/// Whether a function of the standard library reads from or writes to its arguments:
/// `std::io::copy`, `std::io::Write::write_all`. Returns the equivalent method name.
pub fn io_function(path: &[Word]) -> Option<&str> {
    let path: Vec<&str> = path.iter().map(Word::key).collect();
    match path.as_slice() {
        [root, "io", "copy" | "read_to_string"] if is_std(root) => Some("read"),
        [root, "io", "Read" | "BufRead" | "Write" | "Seek", method] if is_std(root) => Some(method),
        _ => None,
    }
}

/// The types of the standard library with interior mutability: a `static` of one is mutable state
/// that all functions share.
pub fn is_cell(name: &str) -> bool {
    name.starts_with("Atomic")
        || matches!(
            name,
            "Mutex"
                | "RwLock"
                | "ReentrantLock"
                | "Cell"
                | "RefCell"
                | "UnsafeCell"
                | "SyncUnsafeCell"
                | "OnceCell"
                | "OnceLock"
                | "Once"
                | "Condvar"
                | "Barrier"
                | "Sender"
                | "SyncSender"
                | "Receiver"
        )
}

/// The effect of using such a `static`.
pub fn static_effect() -> Effect {
    ImplicitEffect::Static.into()
}

/// Types that need no import: those of the prelude, and the primitive types.
pub fn is_unimported_type(name: &str) -> bool {
    matches!(name, "Option" | "Result" | "Vec" | "String" | "Box") || is_primitive(name)
}

/// The types of the standard library that rsfx knows by their name.
pub fn is_std_type(name: &str) -> bool {
    is_unimported_type(name)
        || name.starts_with("Atomic")
        || matches!(
            name,
            "VecDeque"
                | "BinaryHeap"
                | "LinkedList"
                | "HashMap"
                | "HashSet"
                | "BTreeMap"
                | "BTreeSet"
                | "Rc"
                | "Arc"
                | "Cell"
                | "RefCell"
                | "Mutex"
                | "RwLock"
                | "OnceCell"
                | "OnceLock"
                | "LazyCell"
                | "LazyLock"
                | "Once"
                | "PhantomData"
                | "Path"
                | "PathBuf"
                | "OsString"
                | "CString"
                | "File"
                | "DirEntry"
                | "OpenOptions"
                | "DirBuilder"
                | "ReadDir"
                | "Command"
                | "Child"
                | "ChildStdin"
                | "ChildStdout"
                | "ChildStderr"
                | "Stdin"
                | "StdinLock"
                | "Stdout"
                | "StdoutLock"
                | "Stderr"
                | "StderrLock"
                | "TcpStream"
                | "TcpListener"
                | "UdpSocket"
                | "UnixStream"
                | "UnixListener"
                | "UnixDatagram"
                | "Incoming"
                | "Sender"
                | "SyncSender"
                | "Receiver"
                | "JoinHandle"
                | "ScopedJoinHandle"
                | "Condvar"
                | "Barrier"
                | "BufReader"
                | "BufWriter"
                | "LineWriter"
                | "Take"
                | "Chain"
                | "Lines"
                | "Split"
                | "Bytes"
                | "Instant"
                | "SystemTime"
        )
}

/// Whether the name is in scope in every module: a type, trait or variant of the prelude, or
/// `Self`.
pub fn is_prelude(name: &str) -> bool {
    matches!(
        name,
        "Option"
            | "Some"
            | "None"
            | "Result"
            | "Ok"
            | "Err"
            | "Vec"
            | "String"
            | "Box"
            | "ToString"
            | "ToOwned"
            | "Clone"
            | "Copy"
            | "Default"
            | "PartialEq"
            | "Eq"
            | "PartialOrd"
            | "Ord"
            | "From"
            | "Into"
            | "TryFrom"
            | "TryInto"
            | "AsRef"
            | "AsMut"
            | "Iterator"
            | "IntoIterator"
            | "DoubleEndedIterator"
            | "ExactSizeIterator"
            | "Extend"
            | "FromIterator"
            | "Fn"
            | "FnMut"
            | "FnOnce"
            | "Send"
            | "Sync"
            | "Sized"
            | "Drop"
            | "Self"
    )
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    /// The method names that the code of the return types spells out, from `start` to `end`.
    fn listed(start: &str, end: &str) -> Vec<&'static str> {
        let source: &'static str = include_str!("types/std_methods.rs");
        let section = source.split_once(start).and_then(|(_, rest)| {
            let (section, _) = rest.split_once(end)?;
            Some(section)
        });
        let section = section.unwrap_or_else(|| panic!("no code from `{start}` to `{end}`"));
        let quoted = section.split('"').skip(1).step_by(2);
        quoted
            .filter(|name| name.starts_with(|first: char| first.is_ascii_lowercase()))
            .collect()
    }

    /// Those that are no method of a type of its own: names of types, a prefix, and the methods of
    /// traits and of other crates.
    const OTHER: [&str; 13] = [
        "bool",
        "char",
        "u8",
        "usize",
        "str",
        "is",
        "clone",
        "into_iter",
        "extend",
        "to_string",
        "to_owned",
        "context",
        "with_context",
    ];

    /// The methods of a wrapper, of a text and of a container that have a return type.
    fn with_return_type() -> [Vec<&'static str>; 3] {
        let mut all = [
            listed("fn on_wrapper(", "fn on_iterator("),
            listed("fn on_text(", "fn on_container("),
            listed("fn on_container(", "/// The return types of methods"),
        ];
        all[2].extend(listed("pub fn is_inserting(", "pub fn inserted_type_args("));
        all.map(|names| {
            let names = names.into_iter().filter(|name| !OTHER.contains(name));
            names.collect()
        })
    }

    /// All of them.
    pub(crate) fn names_with_return_type() -> Vec<&'static str> {
        with_return_type().concat()
    }

    fn is_own(of: &str, name: &str) -> bool {
        let of = Ty::std(of, Vec::new());
        own_method(&of, name).is_some() || own_method(&of.referenced(), name).is_some()
    }

    /// A method that is added to the return types alone would be taken for one that a trait of the
    /// program may provide. The return types have one list for several types, so the names of it that
    /// a type does not have are stated.
    #[test]
    fn each_method_with_a_return_type_is_one_of_its_type() {
        let [of_wrapper, of_text, of_container] = with_return_type();
        let not_of_option = [
            "unwrap_err",
            "expect_err",
            "is_ok_and",
            "is_err_and",
            "map_err",
            "ok",
            "err",
            "is_ok",
            "is_err",
        ];
        let not_of_result = [
            "filter",
            "is_some_and",
            "is_none_or",
            "ok_or",
            "ok_or_else",
            "xor",
            "take",
            "replace",
            "zip",
            "is_some",
            "is_none",
            "insert",
            "get_or_insert",
            "get_or_insert_with",
        ];
        let types = [
            ("Option", &of_wrapper, &not_of_option[..]),
            ("Result", &of_wrapper, &not_of_result[..]),
            ("str", &of_text, &["as_str", "into_bytes"][..]),
            ("String", &of_text, &[][..]),
        ];
        for (of, names, not_of_it) in types {
            assert!(!names.is_empty(), "{of}");
            for name in names {
                let expected = !not_of_it.contains(name);
                assert_eq!(is_own(of, name), expected, "`{name}` of `{of}`");
            }
        }
        // Which of the containers have each of them, the comparison with `rustc` tells.
        let containers = all_own().into_iter().map(|(of, _)| of);
        let containers = containers.filter(|of| !types.iter().any(|(one, ..)| one == of));
        let containers: Vec<&str> = containers.collect();
        assert!(!of_container.is_empty());
        for name in of_container {
            let has = containers.iter().any(|of| is_own(of, name));
            assert!(has, "`{name}` of a container");
        }
    }

    #[test]
    fn a_method_of_an_impl_for_another_argument_is_not_there() {
        let option = |arg: Ty| Ty::std("Option", vec![arg]);
        let number = || Ty::std("u8", Vec::new());
        assert_eq!(own_method(&option(number()), "cloned"), None);
        let of_reference = own_method(&option(number().referenced()), "cloned");
        assert_eq!(
            of_reference,
            Some(OwnMethod {
                takes: Takes::Value,
                derefs: 0
            })
        );
        let of_slice = own_method(&Ty::std("Vec", vec![number()]), "is_ascii");
        assert_eq!(
            of_slice,
            Some(OwnMethod {
                takes: Takes::Ref,
                derefs: 1
            })
        );
        let texts = Ty::std("Vec", vec![Ty::std("String", Vec::new())]);
        assert_eq!(own_method(&texts, "is_ascii"), None);
        // A path does not dereference.
        assert!(!is_own_function(&texts, "first"));
        assert!(is_own_function(&texts, "with_capacity"));
    }
}
