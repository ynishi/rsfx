
/// The functions that were called, by their numbers.
static __RSFX_ENTERED_FUNCTIONS: std::sync::Mutex<std::collections::BTreeSet<&'static str>> = std::sync::Mutex::new(std::collections::BTreeSet::new());

::std::thread_local! {
    /// Those that this thread has recorded: most calls then need no lock.
    static __RSFX_ENTERED_HERE: std::cell::RefCell<std::collections::BTreeSet<&'static str>> = const { std::cell::RefCell::new(std::collections::BTreeSet::new()) };
}

/// Records a call of the function with this number.
pub(crate) fn __rsfx_enter(function: &'static str) {
    // A destructor that runs at the end of the thread has no such set.
    let is_new = __RSFX_ENTERED_HERE.try_with(|here| here.borrow_mut().insert(function)).unwrap_or(true);
    if is_new {
        __RSFX_ENTERED_FUNCTIONS.lock().unwrap_or_else(|e| e.into_inner()).insert(function);
    }
}

/// Records the calls of the functions that panic with their number.
pub(crate) fn __rsfx_watch_panics() {
    let record = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        let message = info.payload().downcast_ref::<&'static str>().copied();
        if let Some(function) = message.and_then(|message| message.strip_prefix(__RSFX_PANICKED_IN)) {
            __rsfx_enter(function);
        }
        record(info);
    }));
}

/// Prints the functions that were called, on one line. Returns its argument.
pub(crate) fn __rsfx_report_entered(passed: bool) -> bool {
    let entered = __RSFX_ENTERED_FUNCTIONS.lock().unwrap_or_else(|e| e.into_inner());
    let entered: Vec<&str> = entered.iter().copied().collect();
    ::std::println!("\n{__RSFX_ENTERED}{}", entered.join(" "));
    passed
}

/// Calls `end`, which ends the process, after this time. The process ends itself, so that it is not
/// left running if the one that started it is stopped.
pub(crate) fn __rsfx_limit_time(millis: u64, end: fn()) {
    std::thread::spawn(move || {
        std::thread::sleep(std::time::Duration::from_millis(millis));
        // Not on this thread: the program may never release the lock of its output.
        std::thread::spawn(|| ::std::eprintln!("\n{__RSFX_TIMED_OUT}"));
        std::thread::sleep(std::time::Duration::from_millis(200));
        end();
    });
}
