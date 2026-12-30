//! The effects of the standard library: which of its items interact with the outside of the
//! program, and with which effect. An item that is not listed here is assumed to be pure.

use crate::domain::ast::{Effect, ImplicitEffect};
use crate::domain::symbols::{Ty, is_std};

/// The effect of a path to a function (or an associated function) of the standard library, with
/// its `use`s resolved: `std::fs::write`, `std::time::Instant::now`.
pub fn std_effect(path: &[String]) -> Option<Effect> {
    let path: Vec<&str> = path.iter().map(String::as_str).collect();
    let (root, path) = path.split_first()?;
    if !is_std(root) {
        return None;
    }
    match path {
        ["fs" | "os", _, ..] => Some(Effect::Fs),
        ["path", "Path" | "PathBuf", method] => std_method_effect(Some(&Ty::named("Path")), method),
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

/// The effect of a method of the standard library that performs I/O although its receiver is a
/// plain value. `owner`: the receiver type, where it is known.
pub fn std_method_effect(owner: Option<&Ty>, name: &str) -> Option<Effect> {
    let on = |types: &[&str]| owner.is_none_or(|owner| types.contains(&owner.name.as_str()));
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

/// The effect of the external resource that a type of the standard library represents: an open
/// file, a socket, a child process, the other end of a channel. `dyn Write` and `impl Read` have
/// none here, because they may be in memory.
pub fn outside(ty: &Ty) -> Option<Effect> {
    let ty = ty.pointee();
    Some(match ty.name.as_str() {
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
    let reaches = match ty.name.as_str() {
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
pub fn io_function(path: &[String]) -> Option<&str> {
    let path: Vec<&str> = path.iter().map(String::as_str).collect();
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
