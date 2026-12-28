#[derive(Clone, Debug)]
struct __RsfxRng(u64);

impl __RsfxRng {
    fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
}

struct __RsfxSimClock(u64);
struct __RsfxSimDraw(__RsfxRng);

thread_local! {
    /// The form of text each way to a value took last, in this property.
    static __RSFX_FORMS: std::cell::RefCell<std::collections::BTreeMap<(&'static str, usize), u64>> = const { std::cell::RefCell::new(std::collections::BTreeMap::new()) };
    static __RSFX_PLAINEST: std::cell::RefCell<std::collections::BTreeMap<&'static str, Vec<__RsfxTree>>> = const { std::cell::RefCell::new(std::collections::BTreeMap::new()) };
    /// What is to be said of the property, and whether it is an error: in the order of the program.
    static __RSFX_LINES: std::cell::RefCell<Vec<(bool, String)>> = const { std::cell::RefCell::new(Vec::new()) };
    /// The places this case came to, and how many of all came to each.
    static __RSFX_HIT: std::cell::RefCell<std::collections::BTreeSet<&'static str>> = const { std::cell::RefCell::new(std::collections::BTreeSet::new()) };
    /// The `covers` this case met, by name; `false`: the expression panicked.
    static __RSFX_COVERED: std::cell::RefCell<std::collections::BTreeMap<&'static str, bool>> = const { std::cell::RefCell::new(std::collections::BTreeMap::new()) };
    static __RSFX_OUTCOME: std::cell::Cell<Option<&'static str>> = const { std::cell::Cell::new(None) };
    static __RSFX_SAID: std::cell::RefCell<String> = const { std::cell::RefCell::new(String::new()) };
}

/// Keeps what a panic says, to be said with the counterexample alone.
fn __rsfx_keep(info: &std::panic::PanicHookInfo<'_>) {
    let said = info.payload();
    let said = said.downcast_ref::<&str>().map(|s| s.to_string())
        .or_else(|| said.downcast_ref::<String>().cloned())
        .unwrap_or_else(|| "it panicked".to_string());
    __RSFX_SAID.with(|last| *last.borrow_mut() = said);
}

fn __rsfx_say(is_error: bool, line: String) {
    __RSFX_LINES.with(|lines| lines.borrow_mut().push((is_error, line)));
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum __RsfxKind {
    Verified,
    Smoke,
}

type __RsfxDone = (Result<bool, String>, Vec<(bool, String)>);

/// Tries them all, on every core there is; each is alone on its thread while it runs.
fn __rsfx_run_all(run: &[(&'static str, __RsfxKind, fn() -> Result<bool, String>)]) -> Vec<__RsfxDone> {
    let next = std::sync::atomic::AtomicUsize::new(0);
    let done: std::sync::Mutex<Vec<Option<__RsfxDone>>> = std::sync::Mutex::new(run.iter().map(|_| None).collect());
    let work = || loop {
        let at = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let Some((name, _, property)) = run.get(at) else { return };
        // What the functions do is caught where they are called.
        let said = __rsfx_caught(property).unwrap_or_else(|| {
            __rsfx_say(true, format!("FAILED {name}: `rsfx test` itself broke: {}", __rsfx_said()));
            Ok(false)
        });
        let lines = __RSFX_LINES.with(|lines| lines.take());
        done.lock().unwrap_or_else(|e| e.into_inner())[at] = Some((said, lines));
    };
    let threads = std::thread::available_parallelism().map_or(1, |cores| cores.get()).min(run.len());
    std::thread::scope(|scope| {
        for _ in 0..threads {
            // As much as the main thread has.
            if std::thread::Builder::new().stack_size(8 << 20).spawn_scoped(scope, work).is_err() {
                work();
            }
        }
    });
    done.into_inner().unwrap_or_else(|e| e.into_inner()).into_iter().flatten().collect()
}

fn __rsfx_said() -> String {
    __RSFX_SAID.with(|last| last.borrow().clone())
}

/// What the inputs of one case are made from.
struct __RsfxInputs<'n> {
    rng: __RsfxRng,
    /// The numbers that stand in the property.
    ints: &'n [i128],
    floats: &'n [f64],
    /// The inputs of this case so far: another may be the same, or next to it.
    made: Vec<i128>,
    made_floats: Vec<f64>,
    made_texts: Vec<String>,
    /// The same for the values of the program's own types, by the type.
    made_own: Vec<(&'static str, __RsfxTree)>,
    /// How many values stand around the one that is made.
    depth: usize,
    /// Whether texts are to be like those programs often ask for: digests, dates, paths.
    shaped: bool,
    /// The form to use, where one was taken before, and the one used last.
    form: Option<u64>,
    last_form: Option<u64>,
    /// How often something may still be made in this case.
    left: usize,
    /// The type its constructors gave no value of.
    refused: &'static str,
}

impl<'n> __RsfxInputs<'n> {
    fn new(seed: u64, ints: &'n [i128], floats: &'n [f64]) -> Self {
        Self { rng: __RsfxRng::new(seed), ints, floats, made: Vec::new(), made_floats: Vec::new(), made_texts: Vec::new(), made_own: Vec::new(), depth: 0, shaped: false, form: None, last_form: None, left: 2000, refused: "" }
    }

    fn below(&mut self, n: u64) -> u64 {
        self.rng.next_u64() % n
    }

    /// Between two numbers, both included.
    fn between(&mut self, a: i128, b: i128) -> i128 {
        let (low, high) = (a.min(b), a.max(b));
        low + (self.rng.next_u64() as u128 % (high - low + 1) as u128) as i128
    }

    /// A number of any length, up to 64 bits.
    fn any_length(&mut self) -> i128 {
        let bits = self.below(65);
        if bits == 0 { 0 } else { (self.rng.next_u64() >> (64 - bits)) as i128 }
    }

    fn int(&mut self, attempt: usize, least: i128, most: i128) -> i128 {
        let fits = |n: &i128| (least..=most).contains(n);
        let first = [0, 1, most, least];
        let made = match first.get(attempt) {
            Some(edge) => *edge,
            None => {
                let mut made = 0;
                // One that does not fit the type is made again.
                for _ in 0..8 {
                    made = self.any_int(least, most);
                    if fits(&made) { break; }
                }
                made.clamp(least, most)
            }
        };
        self.made.push(made);
        made
    }

    fn any_int(&mut self, least: i128, most: i128) -> i128 {
        let sign = if least < 0 && self.below(2) == 0 { -1 } else { 1 };
        match self.below(20) {
            0..=3 => sign * self.below(11) as i128,
            4..=9 => sign * self.below(1000) as i128,
            10..=12 => sign * self.any_length(),
            13 => [most, most - 1, most / 2, most / 2 + 1, least, least + 1][self.below(6) as usize],
            14..=15 if !self.made.is_empty() => {
                let at = self.below(self.made.len() as u64) as usize;
                self.made[at] + self.between(-1, 1)
            }
            _ if self.ints.is_empty() => sign * self.any_length(),
            16..=17 => {
                let (a, b) = (self.below(self.ints.len() as u64), self.below(self.ints.len() as u64));
                sign * self.between(self.ints[a as usize], self.ints[b as usize])
            }
            _ => {
                let at = self.below(self.ints.len() as u64) as usize;
                sign * self.ints[at].saturating_add(self.between(-1, 1))
            }
        }
    }

    /// Up to a thousand, or as far as the numbers of the property go: past that a float is not
    /// exact, and a tolerance such as `< 1e-9` says nothing about the code.
    fn float(&mut self, attempt: usize) -> f64 {
        let made = match [0.0, 1.0, -1.0].get(attempt) {
            Some(edge) => *edge,
            None => self.any_float(),
        };
        self.made_floats.push(made);
        made
    }

    fn any_float(&mut self) -> f64 {
        let sign = if self.below(4) == 0 { -1.0 } else { 1.0 };
        match self.below(20) {
            0..=2 => sign * self.below(11) as f64,
            3..=5 => sign * self.below(1_000_000) as f64 / 1_000_000.0,
            13..=14 if !self.made_floats.is_empty() => {
                let at = self.below(self.made_floats.len() as u64) as usize;
                self.made_floats[at] + self.between(-1, 1) as f64
            }
            15..=16 if !self.floats.is_empty() => {
                let (a, b) = (self.below(self.floats.len() as u64), self.below(self.floats.len() as u64));
                let part = self.below(1001) as f64 / 1000.0;
                sign * (self.floats[a as usize] * (1.0 - part) + self.floats[b as usize] * part)
            }
            17..=19 if !self.floats.is_empty() => {
                let at = self.below(self.floats.len() as u64) as usize;
                let near = [0.0, 0.0, 1.0, -1.0, 0.01, -0.01][self.below(6) as usize];
                sign * self.floats[at] + near
            }
            _ => sign * self.below(100_000) as f64 / 100.0,
        }
    }
}

/// Smaller ones, the smallest first: a failing one is come to by halves.
fn __rsfx_smaller(n: i128) -> Vec<i128> {
    let mut all = Vec::new();
    if n < 0 {
        all.extend(n.checked_neg());
    }
    let mut less = n;
    while less != 0 {
        all.push(n - less);
        less /= 2;
    }
    all
}


/// How a value is made: it is this that is kept, made smaller and shown, for the value itself
/// may have no `Clone` and no `Debug`.
#[derive(Clone, Debug, PartialEq)]
enum __RsfxTree {
    Int(i128),
    Float(f64),
    Text(String),
    /// What stands in a tuple, a list or an `Option`.
    Row(Vec<__RsfxTree>),
    /// The way to a value of the program's own type, and what it is given.
    Way(usize, Vec<__RsfxTree>),
}

impl __RsfxTree {
    fn row(&self) -> &[__RsfxTree] {
        match self { __RsfxTree::Row(row) => row, _ => &[] }
    }
    fn size(&self) -> usize {
        match self {
            __RsfxTree::Row(parts) | __RsfxTree::Way(_, parts) => 1 + parts.iter().map(__RsfxTree::size).sum::<usize>(),
            __RsfxTree::Text(text) => 1 + text.len() / 16,
            _ => 1,
        }
    }
    fn texts<'t>(&'t self, all: &mut Vec<&'t String>) {
        match self {
            __RsfxTree::Text(text) => all.push(text),
            __RsfxTree::Row(parts) | __RsfxTree::Way(_, parts) => parts.iter().for_each(|part| part.texts(all)),
            _ => {}
        }
    }
    fn with_text(&self, was: &str, is: &str) -> Self {
        let all = |parts: &[Self]| parts.iter().map(|part| part.with_text(was, is)).collect();
        match self {
            __RsfxTree::Text(text) if text == was => __RsfxTree::Text(is.to_string()),
            __RsfxTree::Row(parts) => __RsfxTree::Row(all(parts)),
            __RsfxTree::Way(way, parts) => __RsfxTree::Way(*way, all(parts)),
            other => other.clone(),
        }
    }
    fn way(&self) -> (usize, &[__RsfxTree]) {
        match self { __RsfxTree::Way(way, parts) => (*way, parts), _ => (usize::MAX, &[]) }
    }
}

type __RsfxShrink = fn(&__RsfxTree) -> Vec<__RsfxTree>;

/// Each part made smaller in turn.
fn __rsfx_shrink_parts(parts: &[__RsfxTree], shrink: impl Fn(usize, &__RsfxTree) -> Vec<__RsfxTree>) -> Vec<Vec<__RsfxTree>> {
    let mut all = Vec::new();
    for (at, part) in parts.iter().enumerate() {
        for smaller in shrink(at, part) {
            let mut with = parts.to_vec();
            with[at] = smaller;
            all.push(with);
        }
    }
    all
}

/// The ways from `begin` on go on from a value of the same type.
fn __rsfx_shrink_way<T: __RsfxGen>(tree: &__RsfxTree, begin: usize, ways: &[&[__RsfxShrink]]) -> Vec<__RsfxTree> {
    let (way, parts) = tree.way();
    let Some(shrinks) = ways.get(way) else { return Vec::new() };
    // One that needs nothing is the smallest there is.
    let plain = ways[..way].iter().enumerate().filter(|(_, needs)| needs.is_empty());
    let mut all: Vec<__RsfxTree> = plain.map(|(at, _)| __RsfxTree::Way(at, Vec::new())).collect();
    // The plainest value of the type, if this is a larger one.
    let size = tree.size();
    all.extend(__rsfx_plainest::<T>(begin).into_iter().filter(|plain| plain.size() < size));
    all.extend(parts.first().filter(|_| way >= begin).cloned());
    let smaller = __rsfx_shrink_parts(parts, |at, part| shrinks[at](part));
    all.extend(smaller.into_iter().map(|parts| __RsfxTree::Way(way, parts)));
    all
}

/// The plainest value each way that begins gives, the smallest first.
fn __rsfx_plainest<T: __RsfxGen>(begin: usize) -> Vec<__RsfxTree> {
    let of = std::any::type_name::<T>();
    if let Some(known) = __RSFX_PLAINEST.with(|all| all.borrow().get(of).cloned()) {
        return known;
    }
    // For who asks while it is made.
    __RSFX_PLAINEST.with(|all| all.borrow_mut().insert(of, Vec::new()));
    let made = (0..begin.min(8)).filter_map(|way| T::sample(&mut __RsfxInputs::new(1, &[], &[]), way));
    let mut made: Vec<__RsfxTree> = made.collect();
    made.sort_by_key(__RsfxTree::size);
    __RSFX_PLAINEST.with(|all| all.borrow_mut().insert(of, made.clone()));
    made
}

/// How a way to a value is written.
enum __RsfxForm {
    Unit,
    Call,
    Fields(&'static [&'static str]),
}

fn __rsfx_show_way(tree: &__RsfxTree, ways: &[(&str, __RsfxForm, &[fn(&__RsfxTree) -> String])]) -> String {
    let (way, parts) = tree.way();
    let Some((path, form, shows)) = ways.get(way) else { return String::new() };
    let shown: Vec<String> = parts.iter().zip(*shows).map(|(part, show)| show(part)).collect();
    match form {
        __RsfxForm::Unit => path.to_string(),
        __RsfxForm::Call => format!("{path}({})", shown.join(", ")),
        __RsfxForm::Fields(names) => {
            let set: Vec<String> = names.iter().zip(shown).map(|(name, value)| format!("{name}: {value}")).collect();
            format!("{path} {{ {} }}", set.join(", "))
        }
    }
}

/// What it gives, or nothing where it panics.
fn __rsfx_caught<T>(made: impl FnOnce() -> T) -> Option<T> {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(made)).ok()
}

impl __RsfxInputs<'_> {
    /// A value of the program's own type: a way to it is tried until one is not refused.
    fn way<T: __RsfxGen>(
        &mut self,
        name: &'static str,
        attempt: usize,
        ranks: &[usize],
        // How many of them begin; the others go on from a value of the type.
        begin: usize,
        may_refuse: &[bool],
        parts: &dyn Fn(usize, &mut Self, usize) -> Option<Vec<__RsfxTree>>,
    ) -> Option<__RsfxTree> {
        let of = std::any::type_name::<T>();
        if attempt > 1 && self.below(5) == 0 {
            let same: Vec<usize> = (0..self.made_own.len()).filter(|at| self.made_own[*at].0 == of).collect();
            if !same.is_empty() {
                let at = same[self.below(same.len() as u64) as usize];
                return Some(self.made_own[at].1.clone());
            }
        }
        let (was_shaped, was_form) = (self.shaped, self.form);
        self.depth += 1;
        let mut made = None;
        for again in 0..32 {
            if self.left == 0 { break; }
            self.left -= 1;
            let nearest = (0..ranks.len()).min_by_key(|way| ranks[*way]).unwrap_or(0);
            let way = match attempt {
                _ if self.depth > 5 && again < 16 => nearest,
                _ if again == 0 && attempt < begin => attempt,
                _ if begin > 0 && self.below(2) == 0 => self.below(begin as u64) as usize,
                _ => self.below(ranks.len() as u64) as usize,
            };
            // The first ones are zeros and empty; those were refused.
            let attempt = if again == 0 { attempt } else { attempt.max(9) };
            self.shaped = was_shaped || (may_refuse[way] && again >= 4 && again % 4 != 0);
            let taken = __RSFX_FORMS.with(|forms| forms.borrow().get(&(of, way)).copied());
            self.form = taken.filter(|_| again < 4 && attempt > 1);
            self.shaped |= self.form.is_some();
            self.last_form = None;
            let Some(parts) = parts(way, self, attempt) else {
                if ranks.len() == 1 { break; }
                continue;
            };
            let tree = __RsfxTree::Way(way, parts);
            if !may_refuse[way] || __rsfx_caught(|| T::build(&tree).is_some()) == Some(true) {
                if let Some(form) = self.last_form.filter(|_| may_refuse[way] && self.form.is_none()) {
                    __RSFX_FORMS.with(|forms| forms.borrow_mut().insert((of, way), form));
                }
                made = Some(tree);
                break;
            }
            self.refused = name;
        }
        self.depth -= 1;
        (self.shaped, self.form, self.last_form) = (was_shaped, was_form, None);
        let made = made?;
        self.made_own.push((of, made.clone()));
        Some(made)
    }

    /// How many stand in a list: fewer where it stands deep in others.
    fn len(&mut self, attempt: usize) -> usize {
        match attempt {
            0 => 0,
            1 => 1,
            _ if self.depth > 4 => 0,
            // Some constructors ask for a length.
            _ if self.shaped && self.depth < 4 && self.below(4) == 0 => 8 + self.below(33) as usize,
            // There is much already.
            _ if self.made_own.len() > 40 => self.below(2) as usize,
            // Now and then many, where they stand in nothing else: it may take some steps to get
            // somewhere.
            _ if self.depth == 0 && self.below(4) == 0 => self.below(33) as usize,
            _ => self.below((9 >> self.depth).max(2)) as usize,
        }
    }

    fn text(&mut self, attempt: usize) -> String {
        const ALPHABET: &[u8] = b"abcdefghijklmnopqrstuvwxyz0123456789_-";
        if attempt > 1 && !self.made_texts.is_empty() && self.below(8) == 0 {
            let at = self.below(self.made_texts.len() as u64) as usize;
            return self.made_texts[at].clone();
        }
        let made = if self.shaped {
            self.shaped_text()
        } else {
            let len = match attempt {
                0 => 0,
                1 => 1,
                _ => self.below(13) as usize,
            };
            match self.below(12) {
                // Several lines of words, and what is no plain letter.
                0 if attempt > 1 => (0..len).map(|_| ["\n", " ", "a", "b", "+", "-", "A", "é"][self.below(8) as usize]).collect(),
                _ => self.letters(ALPHABET, len),
            }
        };
        self.made_texts.push(made.clone());
        made
    }

    fn letters(&mut self, of: &[u8], len: usize) -> String {
        (0..len).map(|_| of[self.below(of.len() as u64) as usize] as char).collect()
    }

    /// A text of a form that is often asked for.
    fn shaped_text(&mut self) -> String {
        const HEX: &[u8] = b"0123456789abcdef";
        const SMALL: &[u8] = b"abcdefghijklmnopqrstuvwxyz";
        let word = |inputs: &mut Self| {
            let len = 1 + inputs.below(8) as usize;
            inputs.letters(SMALL, len)
        };
        // Now and then another one, for a constructor may take several.
        let other = self.below(12);
        let form = self.form.filter(|_| other != 0).unwrap_or(other);
        self.last_form = Some(form);
        match form {
            0 | 1 => word(self),
            2 => self.letters(HEX, 64),
            3 => self.letters(HEX, 40),
            4 => self.letters(HEX, 32),
            5 | 6 => {
                let version = if self.below(2) == 0 { '4' } else { '7' };
                let (a, b, c) = (self.letters(HEX, 8), self.letters(HEX, 4), self.letters(HEX, 3));
                let (d, e, f) = (self.letters(b"89ab", 1), self.letters(HEX, 3), self.letters(HEX, 12));
                format!("{a}-{b}-{version}{c}-{d}{e}-{f}")
            }
            7 => self.any_length().to_string(),
            8 => format!("{}/{}.{}", word(self), word(self), word(self)),
            9 => {
                let (month, day) = (1 + self.below(12), 1 + self.below(28));
                let date = format!("{:04}-{month:02}-{day:02}", 1970 + self.below(130));
                let (hour, minute, second) = (self.below(24), self.below(60), self.below(60));
                if self.below(2) == 0 { date } else { format!("{date}T{hour:02}:{minute:02}:{second:02}Z") }
            }
            10 => format!("{}@{}.{}", word(self), word(self), word(self)),
            _ => format!("{}.{}.{}", self.below(10), self.below(20), self.below(30)),
        }
    }
}

#[diagnostic::on_unimplemented(message = "`rsfx test` cannot make a `{Self}` to try the property with")]
trait __RsfxGen: Sized {
    /// `None`: a constructor refused all it was given.
    fn sample(inputs: &mut __RsfxInputs<'_>, attempt: usize) -> Option<__RsfxTree>;
    fn shrink(tree: &__RsfxTree) -> Vec<__RsfxTree>;
    /// `None` where a constructor refuses.
    fn build(tree: &__RsfxTree) -> Option<Self>;
    fn show(tree: &__RsfxTree) -> String;
}

macro_rules! __rsfx_ints {
    ($($ty:ty)*) => { $(
        impl __RsfxGen for $ty {
            fn sample(inputs: &mut __RsfxInputs<'_>, attempt: usize) -> Option<__RsfxTree> {
                Some(__RsfxTree::Int(inputs.int(attempt, <$ty>::MIN as i128, <$ty>::MAX as i128)))
            }
            fn shrink(tree: &__RsfxTree) -> Vec<__RsfxTree> {
                let __RsfxTree::Int(n) = tree else { return Vec::new() };
                let fits = |n: &i128| <$ty>::try_from(*n).is_ok();
                __rsfx_smaller(*n).into_iter().filter(fits).map(__RsfxTree::Int).collect()
            }
            fn build(tree: &__RsfxTree) -> Option<Self> {
                match tree { __RsfxTree::Int(n) => <$ty>::try_from(*n).ok(), _ => None }
            }
            fn show(tree: &__RsfxTree) -> String { __rsfx_debug::<Self>(tree) }
        }
    )* };
}
__rsfx_ints!(u8 u16 u32 u64 usize i8 i16 i32 i64 isize);

fn __rsfx_debug<T: __RsfxGen + std::fmt::Debug>(tree: &__RsfxTree) -> String {
    T::build(tree).map(|made| format!("{made:?}")).unwrap_or_default()
}

macro_rules! __rsfx_floats {
    ($($ty:ty)*) => { $(
        impl __RsfxGen for $ty {
            fn sample(inputs: &mut __RsfxInputs<'_>, attempt: usize) -> Option<__RsfxTree> {
                Some(__RsfxTree::Float(inputs.float(attempt)))
            }
            fn shrink(tree: &__RsfxTree) -> Vec<__RsfxTree> {
                let &__RsfxTree::Float(n) = tree else { return Vec::new() };
                let mut all = vec![0.0, -n];
                all.extend([1.0, 10.0, 100.0].map(|part| (n * part).trunc() / part));
                let mut less = n.trunc();
                while less.abs() >= 1.0 {
                    all.push(n - less);
                    less = (less / 2.0).trunc();
                }
                // Nearer to zero, or the same without its sign: it comes to an end.
                all.retain(|to| to.abs() < n.abs() || (n < 0.0 && *to == -n));
                all.into_iter().map(__RsfxTree::Float).collect()
            }
            fn build(tree: &__RsfxTree) -> Option<Self> {
                match tree { __RsfxTree::Float(n) => Some(*n as $ty), _ => None }
            }
            fn show(tree: &__RsfxTree) -> String { __rsfx_debug::<Self>(tree) }
        }
    )* };
}
__rsfx_floats!(f32 f64);

impl __RsfxGen for bool {
    fn sample(inputs: &mut __RsfxInputs<'_>, attempt: usize) -> Option<__RsfxTree> {
        Some(__RsfxTree::Int(match attempt {
            0 => 0,
            1 => 1,
            _ => inputs.below(2) as i128,
        }))
    }
    fn shrink(tree: &__RsfxTree) -> Vec<__RsfxTree> {
        if *tree == __RsfxTree::Int(1) { vec![__RsfxTree::Int(0)] } else { Vec::new() }
    }
    fn build(tree: &__RsfxTree) -> Option<Self> { Some(*tree == __RsfxTree::Int(1)) }
    fn show(tree: &__RsfxTree) -> String { __rsfx_debug::<Self>(tree) }
}

impl __RsfxGen for char {
    fn sample(inputs: &mut __RsfxInputs<'_>, attempt: usize) -> Option<__RsfxTree> {
        const OTHERS: &[char] = &['a', ' ', '0', 'Z', '/', '.', '"', '\n', '\0', 'é', 'あ', '🙂', char::MAX];
        let any = |inputs: &mut __RsfxInputs<'_>| OTHERS[inputs.below(OTHERS.len() as u64) as usize];
        let made = match attempt {
            0 => 'a',
            _ if inputs.below(3) == 0 => any(inputs),
            _ => (b' ' + inputs.below(95) as u8) as char,
        };
        Some(__RsfxTree::Int(made as i128))
    }
    fn shrink(tree: &__RsfxTree) -> Vec<__RsfxTree> {
        let a = __RsfxTree::Int('a' as i128);
        if *tree == a { Vec::new() } else { vec![a] }
    }
    fn build(tree: &__RsfxTree) -> Option<Self> {
        match tree { __RsfxTree::Int(n) => char::from_u32(*n as u32), _ => None }
    }
    fn show(tree: &__RsfxTree) -> String { __rsfx_debug::<Self>(tree) }
}

impl __RsfxGen for String {
    fn sample(inputs: &mut __RsfxInputs<'_>, attempt: usize) -> Option<__RsfxTree> {
        Some(__RsfxTree::Text(inputs.text(attempt)))
    }
    fn shrink(tree: &__RsfxTree) -> Vec<__RsfxTree> {
        let __RsfxTree::Text(text) = tree else { return Vec::new() };
        if text.is_empty() {
            return Vec::new();
        }
        let mut out = vec![String::new()];
        let chars: Vec<char> = text.chars().collect();
        // Some take one length alone.
        out.extend(Some("a".repeat(chars.len())).filter(|plain| plain != text));
        if chars.len() > 1 {
            let mid = chars.len() / 2;
            out.push(chars[..mid].iter().collect());
            out.push(chars[mid..].iter().collect());
            for i in 0..chars.len() {
                let mut without = chars.clone();
                without.remove(i);
                out.push(without.into_iter().collect());
            }
        }
        for i in 0..chars.len() {
            if chars[i] != 'a' {
                let mut simpler = chars.clone();
                simpler[i] = 'a';
                out.push(simpler.into_iter().collect());
            }
        }
        out.into_iter().map(__RsfxTree::Text).collect()
    }
    fn build(tree: &__RsfxTree) -> Option<Self> {
        match tree { __RsfxTree::Text(text) => Some(text.clone()), _ => None }
    }
    fn show(tree: &__RsfxTree) -> String { __rsfx_debug::<Self>(tree) }
}

/// What is made as another is.
macro_rules! __rsfx_like {
    ($([$($of:tt)*] $ty:ty, $like:ty, $to:expr;)*) => { $(
        impl<$($of)*> __RsfxGen for $ty {
            fn sample(inputs: &mut __RsfxInputs<'_>, attempt: usize) -> Option<__RsfxTree> { <$like>::sample(inputs, attempt) }
            fn shrink(tree: &__RsfxTree) -> Vec<__RsfxTree> { <$like>::shrink(tree) }
            fn build(tree: &__RsfxTree) -> Option<Self> { <$like>::build(tree).map($to) }
            fn show(tree: &__RsfxTree) -> String { <$like>::show(tree) }
        }
    )* };
}
__rsfx_like! {
    [T: __RsfxGen + 'static] &'static T, T, |made| &*Box::leak(Box::new(made));
    [T: __RsfxGen + 'static] &'static [T], Vec<T>, |made| &*made.leak();
    [] &'static str, String, |text| &*text.leak();
    [] std::path::PathBuf, String, std::path::PathBuf::from;
    [] std::time::Duration, u32, |millis| std::time::Duration::from_millis(millis.into());
    [T: __RsfxGen] Box<T>, T, Box::new;
    [T: __RsfxGen] std::rc::Rc<T>, T, std::rc::Rc::new;
    [T: __RsfxGen] std::sync::Arc<T>, T, std::sync::Arc::new;
    [T: __RsfxGen] std::collections::VecDeque<T>, Vec<T>, std::collections::VecDeque::from;
    [T: __RsfxGen + Ord] std::collections::BTreeSet<T>, Vec<T>, |all| all.into_iter().collect();
    [T: __RsfxGen + Eq + std::hash::Hash] std::collections::HashSet<T>, Vec<T>, |all| all.into_iter().collect();
    [K: __RsfxGen + Ord, V: __RsfxGen] std::collections::BTreeMap<K, V>, Vec<(K, V)>, |all| all.into_iter().collect();
    [K: __RsfxGen + Eq + std::hash::Hash, V: __RsfxGen] std::collections::HashMap<K, V>, Vec<(K, V)>, |all| all.into_iter().collect();
}

impl<T: __RsfxGen> __RsfxGen for Option<T> {
    fn sample(inputs: &mut __RsfxInputs<'_>, attempt: usize) -> Option<__RsfxTree> {
        if inputs.depth > 4 { return Some(__RsfxTree::Row(Vec::new())); }
        let made = T::sample(inputs, attempt);
        let none = inputs.below(4) == 0;
        Some(__RsfxTree::Row(made.into_iter().filter(|_| !none).collect()))
    }
    fn shrink(tree: &__RsfxTree) -> Vec<__RsfxTree> {
        let Some(made) = tree.row().first() else { return Vec::new() };
        let smaller = T::shrink(made).into_iter().map(|made| __RsfxTree::Row(vec![made]));
        std::iter::once(__RsfxTree::Row(Vec::new())).chain(smaller).collect()
    }
    fn build(tree: &__RsfxTree) -> Option<Self> {
        match tree.row().first() {
            Some(made) => T::build(made).map(Some),
            None => Some(None),
        }
    }
    fn show(tree: &__RsfxTree) -> String {
        tree.row().first().map_or("None".to_string(), |made| format!("Some({})", T::show(made)))
    }
}

impl<T: __RsfxGen, E: __RsfxGen> __RsfxGen for Result<T, E> {
    fn sample(inputs: &mut __RsfxInputs<'_>, attempt: usize) -> Option<__RsfxTree> {
        let is_err = attempt == 1 || (attempt > 1 && inputs.below(3) == 0);
        let made = if is_err { E::sample(inputs, attempt)? } else { T::sample(inputs, attempt)? };
        Some(__RsfxTree::Way(is_err as usize, vec![made]))
    }
    fn shrink(tree: &__RsfxTree) -> Vec<__RsfxTree> { __rsfx_shrink_way::<Self>(tree, 2, &[&[T::shrink], &[E::shrink]]) }
    fn build(tree: &__RsfxTree) -> Option<Self> {
        match tree.way() {
            (0, [made]) => T::build(made).map(Ok),
            (_, [made]) => E::build(made).map(Err),
            _ => None,
        }
    }
    fn show(tree: &__RsfxTree) -> String {
        __rsfx_show_way(tree, &[("Ok", __RsfxForm::Call, &[T::show]), ("Err", __RsfxForm::Call, &[E::show])])
    }
}

impl __RsfxGen for std::io::Error {
    fn sample(inputs: &mut __RsfxInputs<'_>, attempt: usize) -> Option<__RsfxTree> {
        String::sample(inputs, attempt)
    }
    fn shrink(tree: &__RsfxTree) -> Vec<__RsfxTree> { String::shrink(tree) }
    fn build(tree: &__RsfxTree) -> Option<Self> {
        String::build(tree).map(std::io::Error::other)
    }
    fn show(tree: &__RsfxTree) -> String {
        format!("std::io::Error::other({})", String::show(tree))
    }
}

impl<T: __RsfxGen> __RsfxGen for Vec<T> {
    fn sample(inputs: &mut __RsfxInputs<'_>, attempt: usize) -> Option<__RsfxTree> {
        let len = inputs.len(attempt);
        let made = (0..len).map_while(|i| T::sample(inputs, attempt.saturating_add(i)));
        Some(__RsfxTree::Row(made.collect()))
    }
    fn shrink(tree: &__RsfxTree) -> Vec<__RsfxTree> {
        let row = tree.row();
        if row.is_empty() {
            return Vec::new();
        }
        let mut out = vec![Vec::new()];
        if row.len() > 1 {
            let mid = row.len() / 2;
            out.push(row[..mid].to_vec());
            out.push(row[mid..].to_vec());
            for i in 0..row.len() {
                let mut without = row.to_vec();
                without.remove(i);
                out.push(without);
            }
        }
        out.extend(__rsfx_shrink_parts(row, |_, part| T::shrink(part)));
        out.into_iter().map(__RsfxTree::Row).collect()
    }
    fn build(tree: &__RsfxTree) -> Option<Self> { tree.row().iter().map(T::build).collect() }
    fn show(tree: &__RsfxTree) -> String {
        format!("[{}]", tree.row().iter().map(T::show).collect::<Vec<_>>().join(", "))
    }
}

impl<T: __RsfxGen, const N: usize> __RsfxGen for [T; N] {
    fn sample(inputs: &mut __RsfxInputs<'_>, attempt: usize) -> Option<__RsfxTree> {
        let made: Option<Vec<__RsfxTree>> = (0..N).map(|_| T::sample(inputs, attempt)).collect();
        made.map(__RsfxTree::Row)
    }
    fn shrink(tree: &__RsfxTree) -> Vec<__RsfxTree> {
        __rsfx_shrink_parts(tree.row(), |_, part| T::shrink(part)).into_iter().map(__RsfxTree::Row).collect()
    }
    fn build(tree: &__RsfxTree) -> Option<Self> { Vec::<T>::build(tree)?.try_into().ok() }
    fn show(tree: &__RsfxTree) -> String { Vec::<T>::show(tree) }
}

macro_rules! __rsfx_tuples {
    ($(($($of:ident $at:tt),*))*) => { $(
        impl<$($of: __RsfxGen),*> __RsfxGen for ($($of,)*) {
            fn sample(_inputs: &mut __RsfxInputs<'_>, _attempt: usize) -> Option<__RsfxTree> {
                Some(__RsfxTree::Row(vec![$($of::sample(_inputs, _attempt)?),*]))
            }
            fn shrink(tree: &__RsfxTree) -> Vec<__RsfxTree> {
                let shrinks: &[__RsfxShrink] = &[$($of::shrink),*];
                __rsfx_shrink_parts(tree.row(), |at, part| shrinks[at](part)).into_iter().map(__RsfxTree::Row).collect()
            }
            fn build(_tree: &__RsfxTree) -> Option<Self> { Some(($($of::build(_tree.row().get($at)?)?,)*)) }
            fn show(_tree: &__RsfxTree) -> String {
                let shown: Vec<String> = vec![$($of::show(&_tree.row()[$at])),*];
                if shown.len() == 1 { format!("({},)", shown[0]) } else { format!("({})", shown.join(", ")) }
            }
        }
    )* };
}
__rsfx_tuples!(() (A 0) (A 0, B 1) (A 0, B 1, C 2) (A 0, B 1, C 2, D 3) (A 0, B 1, C 2, D 3, E 4) (A 0, B 1, C 2, D 3, E 4, F 5));

/// A function that is given: it gives the same for the same arguments, as far as they can be told
/// apart.
struct __RsfxFn<R> {
    /// `None`: it always gives the same.
    seed: Option<u64>,
    /// What it gives where nothing else comes of the arguments.
    gives: __RsfxTree,
    of: std::marker::PhantomData<fn() -> R>,
}

impl<R: __RsfxGen> __RsfxFn<R> {
    fn give(&self, keys: &[String]) -> R {
        let other = self.seed.and_then(|seed| {
            let mut hash = seed;
            for byte in keys.iter().flat_map(|key| key.bytes().chain([0xff])) {
                hash = (hash ^ u64::from(byte)).wrapping_mul(0x0000_0100_0000_01B3);
            }
            let mut inputs = __RsfxInputs::new(hash, &[], &[]);
            // Deep in others: what it gives is small.
            inputs.depth = 2;
            R::build(&R::sample(&mut inputs, 9)?)
        });
        other.or_else(|| R::build(&self.gives)).unwrap_or_else(|| unreachable!("what was made before"))
    }
}

impl<R: __RsfxGen> __RsfxGen for __RsfxFn<R> {
    fn sample(inputs: &mut __RsfxInputs<'_>, attempt: usize) -> Option<__RsfxTree> {
        let gives = R::sample(inputs, attempt)?;
        let is_same = attempt < 2 || inputs.below(4) == 0;
        let seed = (!is_same).then(|| __RsfxTree::Int(inputs.rng.next_u64().into()));
        Some(__RsfxTree::Row(std::iter::once(gives).chain(seed).collect()))
    }
    fn shrink(tree: &__RsfxTree) -> Vec<__RsfxTree> {
        match tree.row() {
            [gives] => R::shrink(gives).into_iter().map(|gives| __RsfxTree::Row(vec![gives])).collect(),
            [gives, _] => vec![__RsfxTree::Row(vec![gives.clone()])],
            _ => Vec::new(),
        }
    }
    fn build(tree: &__RsfxTree) -> Option<Self> {
        let (gives, seed) = match tree.row() {
            [gives] => (gives, None),
            [gives, __RsfxTree::Int(seed)] => (gives, Some(*seed as u64)),
            _ => return None,
        };
        R::build(gives)?;
        Some(Self { seed, gives: gives.clone(), of: std::marker::PhantomData })
    }
    fn show(tree: &__RsfxTree) -> String {
        match tree.row() {
            [gives] => format!("|..| {}", R::show(gives)),
            _ => "|..| /* another for other arguments */".to_string(),
        }
    }
}

/// What tells an argument from others: how it is shown, if it can be.
struct __RsfxKey<'a, T: ?Sized>(&'a T);
trait __RsfxDebugKey { fn key(&self) -> String; }
impl<T: ?Sized + std::fmt::Debug> __RsfxDebugKey for &__RsfxKey<'_, T> {
    fn key(&self) -> String { format!("{:?}", self.0) }
}
trait __RsfxPlainKey { fn key(&self) -> String; }
impl<T: ?Sized> __RsfxPlainKey for __RsfxKey<'_, T> {
    fn key(&self) -> String { String::new() }
}

/// A type of the program that stands for the handler of an effect: `T` is the effect.
struct __RsfxMock {
    id: usize,
    arg: __RsfxArg,
    /// `fn(&__RsfxTree) -> Option<Box<T>>`
    build: Box<dyn std::any::Any + Send + Sync>,
}

static __RSFX_MOCKS: std::sync::OnceLock<Vec<__RsfxMock>> = std::sync::OnceLock::new();

fn __rsfx_mocked<T: ?Sized + 'static>(id: usize, arg: __RsfxArg, build: fn(&__RsfxTree) -> Option<Box<T>>) -> __RsfxMock {
    __RsfxMock { id, arg, build: Box::new(build) }
}

/// `None` where its `cfg` leaves it out.
fn __rsfx_mock(id: usize) -> Option<&'static __RsfxMock> {
    __RSFX_MOCKS.get()?.iter().find(|mock| mock.id == id)
}

fn __rsfx_mock_value<T: ?Sized + 'static>(id: usize, tree: &__RsfxTree) -> Option<Box<T>> {
    let build = __rsfx_mock(id)?.build.downcast_ref::<fn(&__RsfxTree) -> Option<Box<T>>>()?;
    build(tree)
}

/// An argument of what is tried.
#[derive(Clone, Copy)]
struct __RsfxArg {
    name: &'static str,
    ty: &'static str,
    sample: fn(&mut __RsfxInputs<'_>, usize) -> Option<__RsfxTree>,
    shrink: __RsfxShrink,
    show: fn(&__RsfxTree) -> String,
}

fn __rsfx_arg<T: __RsfxGen>(name: &'static str, ty: &'static str) -> __RsfxArg {
    __RsfxArg { name, ty, sample: T::sample, shrink: T::shrink, show: T::show }
}

/// What is tried, and how.
struct __RsfxAsk<'a> {
    name: &'a str,
    cases: usize,
    seed: u64,
    ints: &'a [i128],
    floats: &'a [f64],
    /// What it `requires`, as it is written.
    requires: &'a str,
    /// Whether it is a `#[property]`.
    is_asked: bool,
    kind: __RsfxKind,
    args: &'a [__RsfxArg],
    meets: &'a dyn Fn(&[__RsfxTree]) -> bool,
    /// The places in it, each with its line and the place before it.
    sites: &'a [(&'static str, usize, Option<&'static str>)],
    covers: &'a [__RsfxCover],
    /// `None`: it says nothing of these.
    holds: &'a dyn Fn(u64, &[__RsfxTree]) -> Option<bool>,
}

/// What at least one case has to meet.
struct __RsfxCover {
    id: &'static str,
    /// As it is written, with its word and without.
    clause: &'static str,
    expr: &'static str,
    line: usize,
}

/// Looks at what a function `covers` when it gives back.
fn __rsfx_cover(id: &'static str, seen: impl FnOnce() -> bool) {
    // It may call what has a `covers` of its own: nothing is held while it runs.
    let seen = __rsfx_caught(seen);
    __RSFX_COVERED.with(|covered| {
        let mut covered = covered.borrow_mut();
        match seen {
            Some(true) => { covered.entry(id).or_insert(true); }
            Some(false) => {}
            // In a case it panicked in it is not met, whatever another call says.
            None => { covered.insert(id, false); }
        }
    });
}

/// How many cases met each `covers`, and in how many it panicked.
type __RsfxCovered = std::collections::BTreeMap<&'static str, (usize, usize)>;

/// What is said behind a `covers` that panicked.
fn __rsfx_broke(cases: usize) -> String {
    if cases == 0 { String::new() } else { format!(" (it panicked in {cases})") }
}

/// The `covers` that no case met; empty where each was met.
fn __rsfx_uncovered(ask: &__RsfxAsk<'_>, covered: &__RsfxCovered) -> String {
    let of = |cover: &__RsfxCover| covered.get(cover.id).copied().unwrap_or((0, 0));
    let never = ask.covers.iter().filter(|cover| of(cover).0 == 0);
    let never = never.map(|cover| format!("`{}` (line {}){}", cover.clause, cover.line, __rsfx_broke(of(cover).1)));
    never.collect::<Vec<_>>().join(", ")
}

/// How many cases met each `covers`, for the end of a line; empty where there is none.
fn __rsfx_covered(ask: &__RsfxAsk<'_>, covered: &__RsfxCovered) -> String {
    if ask.covers.is_empty() { return String::new(); }
    let said = ask.covers.iter().enumerate().map(|(at, cover)| {
        let (met, broke) = covered.get(cover.id).copied().unwrap_or((0, 0));
        let unit = if at == 0 { " cases" } else { "" };
        format!("`{}` in {met}{unit}{}", cover.expr, __rsfx_broke(broke))
    });
    format!("; covered {}", said.collect::<Vec<_>>().join(", "))
}

fn __rsfx_hit(place: &'static str) {
    __RSFX_HIT.with(|hit| hit.borrow_mut().insert(place));
}

/// What a function gave that may refuse: `refused` is the name of its refusal.
fn __rsfx_outcome(is_done: bool, refused: &'static str) {
    __RSFX_OUTCOME.with(|outcome| outcome.set((!is_done).then_some(refused)));
}

/// What no case came to, or hardly one: of places that follow each other, the first.
fn __rsfx_missed(ask: &__RsfxAsk<'_>, hits: &std::collections::BTreeMap<&str, usize>, all: usize) -> String {
    let of = |place: &str| hits.get(place).copied().unwrap_or(0);
    let (mut never, mut hardly) = (Vec::new(), Vec::new());
    for (place, line, after) in ask.sites {
        let before = after.map_or(all, of);
        match of(place) {
            0 if before > 0 => never.push(line.to_string()),
            some if some > 0 && some * 100 < all && before * 100 >= all => hardly.push(format!("{line} ({some})")),
            _ => {}
        }
    }
    let lines = |which: &[String]| if which.len() == 1 { "line" } else { "lines" };
    let mut said = String::new();
    if !never.is_empty() {
        said.push_str(&format!("; no case came to {} {}", lines(&never), never.join(", ")));
    }
    if !hardly.is_empty() {
        said.push_str(&format!("; few came to {} {}", lines(&hardly), hardly.join(", ")));
    }
    said
}

/// Whether what it says holds for all it was tried with; `Err` with why it was not tried.
fn __rsfx_try(ask: &__RsfxAsk<'_>) -> Result<bool, String> {
    let &__RsfxAsk { name, cases, seed, .. } = ask;
    // What another property left on this thread has no part in this one.
    __RSFX_FORMS.with(|forms| forms.borrow_mut().clear());
    __RSFX_PLAINEST.with(|all| all.borrow_mut().clear());
    let mut rng = __RsfxRng::new(seed);
    let mut passed = 0usize;
    // Those for which there were inputs, and the type there was no value of.
    let mut had = 0usize;
    // Those of which it said nothing.
    let mut unsaid = 0usize;
    let mut refused = "";
    let mut hits = std::collections::BTreeMap::new();
    // The cases in which it refused, and with what.
    let mut declined = (0usize, "");
    let mut covered = __RsfxCovered::new();
    for attempt in 0..cases.saturating_mul(50) {
        if passed >= cases || (had == 0 && attempt >= 100) { break; }
        let case = rng.next_u64();
        let mut inputs = __RsfxInputs::new(case, ask.ints, ask.floats);
        let made: Option<Vec<__RsfxTree>> = ask.args.iter().map(|arg| (arg.sample)(&mut inputs, attempt)).collect();
        let Some(mut made) = made else {
            refused = inputs.refused;
            continue;
        };
        had += 1;
        if !(ask.meets)(&made) { continue; }
        __RSFX_HIT.with(|hit| hit.borrow_mut().clear());
        __RSFX_COVERED.with(|met| met.borrow_mut().clear());
        __RSFX_OUTCOME.with(|outcome| outcome.set(None));
        let held = (ask.holds)(case, &made);
        __RSFX_HIT.with(|hit| hit.borrow().iter().for_each(|place| *hits.entry(*place).or_insert(0) += 1));
        match held {
            Some(true) => {
                passed += 1;
                if let Some(refusal) = __RSFX_OUTCOME.with(|outcome| outcome.get()) { declined = (declined.0 + 1, refusal); }
                __RSFX_COVERED.with(|met| {
                    for (id, is_met) in met.borrow().iter() {
                        let (met, broke) = covered.entry(*id).or_insert((0, 0));
                        if *is_met { *met += 1 } else { *broke += 1 }
                    }
                });
                continue;
            }
            None => { unsaid += 1; continue; }
            Some(false) => {}
        }
        __rsfx_shrink(ask, case, &mut made);
        // Once more, for what it says.
        (ask.holds)(case, &made);
        let shown = ask.args.iter().zip(&made).map(|(arg, made)| format!("{}={}", arg.name, (arg.show)(made)));
        let shown = shown.collect::<Vec<_>>().join(", ");
        __rsfx_say(true, format!("FAILED {name} (seed={case}, minimal counterexample: {shown}): {}", __rsfx_said()));
        return Ok(false);
    }
    // What was never tried did not pass.
    if passed == 0 {
        let why = if cases == 0 {
            "0 cases were asked for".to_string()
        } else if had == 0 && !refused.is_empty() {
            format!("the constructors of `{refused}` refused all they were given")
        } else if unsaid > 0 {
            format!("it says nothing (`None`) of any of the {unsaid} inputs it was given")
        } else {
            format!("none of the inputs generated meets its `requires` ({})", ask.requires)
        };
        // What it `covers` was to be met.
        if !ask.is_asked && ask.covers.is_empty() { return Err(why); }
        __rsfx_say(true, format!("NOT TESTED {name}: {why}"));
        return Ok(false);
    }
    let mut missed = __rsfx_missed(ask, &hits, passed + unsaid);
    if declined.0 == passed {
        missed.push_str(&format!("; it gave `{}` each time", declined.1));
    }
    let (label, smoke_note) = match ask.kind {
        __RsfxKind::Verified => ("PASS", ""),
        __RsfxKind::Smoke => ("SMOKE", "; no contract asserted"),
    };
    let ran = if passed < cases {
        let what = if unsaid > 0 { "were such that it says something" } else { "met its `requires`" };
        format!("only {passed} of {cases} cases {what}, base_seed={seed}")
    } else {
        format!("{passed} cases, base_seed={seed}")
    };
    let uncovered = __rsfx_uncovered(ask, &covered);
    if !uncovered.is_empty() {
        __rsfx_say(true, format!("UNCOVERED {name} ({ran}): no case met {uncovered}{missed}"));
        return Ok(false);
    }
    let covered = __rsfx_covered(ask, &covered);
    __rsfx_say(false, format!("{label} {name} ({ran}{smoke_note}){missed}{covered}"));
    Ok(true)
}

/// Makes the inputs smaller as long as they fail: one at a time, then two that are the same
/// together.
fn __rsfx_shrink(ask: &__RsfxAsk<'_>, case: u64, made: &mut Vec<__RsfxTree>) {
    let args = ask.args;
    let mut sets: Vec<Vec<usize>> = (0..args.len()).map(|at| vec![at]).collect();
    for one in 0..args.len() {
        sets.extend((one + 1..args.len()).filter(|other| args[*other].ty == args[one].ty).map(|other| vec![one, other]));
    }
    // How much may be made for it, by the size of the values.
    let mut left = 1_000_000usize;
    for _ in 0..1000 {
        let mut shrunk = false;
        // A name that stands in several places is one name: it is made smaller in all of them.
        let mut texts = Vec::new();
        made.iter().for_each(|one| one.texts(&mut texts));
        let mut texts: Vec<String> = texts.into_iter().cloned().collect();
        texts.sort();
        let shared: Vec<String> = texts.chunk_by(|a, b| a == b).filter(|same| same.len() > 1).map(|same| same[0].clone()).collect();
        for text in shared {
            for smaller in String::shrink(&__RsfxTree::Text(text.clone())) {
                let __RsfxTree::Text(smaller) = smaller else { continue };
                let with: Vec<__RsfxTree> = made.iter().map(|one| one.with_text(&text, &smaller)).collect();
                let size = 1 + with.iter().map(__RsfxTree::size).sum::<usize>();
                if left < size { return; }
                left -= size;
                if (ask.meets)(&with) && (ask.holds)(case, &with) == Some(false) {
                    *made = with;
                    shrunk = true;
                    break;
                }
            }
        }
        for set in &sets {
            if set.iter().any(|at| made[*at] != made[set[0]]) { continue; }
            for smaller in (args[set[0]].shrink)(&made[set[0]]) {
                let mut with = made.clone();
                for at in set { with[*at] = smaller.clone(); }
                let size = 1 + with.iter().map(__RsfxTree::size).sum::<usize>();
                if left < size { return; }
                left -= size;
                if (ask.meets)(&with) && (ask.holds)(case, &with) == Some(false) {
                    *made = with;
                    shrunk = true;
                    break;
                }
            }
        }
        if !shrunk { break; }
    }
}
