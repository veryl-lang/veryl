//! Generated code on disk, for the next run that compiles the same thing.
//!
//! A file holds the functions one compile made, under a hash of everything
//! that compile reads. What changes from run to run is not in it: the code
//! names such addresses as symbols, filled in when it is put in its place.

use crate::backend::cache_dir::{
    binary_identity, cache_dir, mark_used, sweep_unused, veryl_environment,
};
use crate::backend::native::{ADDRESS_BYTES, Code, machine, wir::Symbol};
use crate::fingerprint::Fp128;
use crate::ir::sir;
use std::hash::{Hash, Hasher};
use std::path::PathBuf;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct Key(u128);

impl Key {
    /// The same compile, laid out by what a run counted.
    pub fn laid_out(self) -> Key {
        let mut h = Fp128::new();
        self.0.hash(&mut h);
        "laid out".hash(&mut h);
        Key(h.finish_128())
    }

    /// Names `what` within one design's builds.
    pub fn of(what: impl Hash) -> Key {
        let mut h = Fp128::new();
        what.hash(&mut h);
        Key(h.finish_128())
    }

    pub fn part(self, name: impl Hash) -> Key {
        let mut h = Fp128::new();
        self.0.hash(&mut h);
        name.hash(&mut h);
        Key(h.finish_128())
    }

    pub fn words(self) -> [u32; 4] {
        std::array::from_fn(|k| (self.0 >> (32 * k)) as u32)
    }

    pub fn from_words(w: [u32; 4]) -> Key {
        Key(w.iter().rev().fold(0, |x, &w| x << 32 | w as u128))
    }

    fn path(self) -> Option<PathBuf> {
        Some(dir()?.join(format!("veryl_native_{:032x}.bin", self.0)))
    }
}

#[cfg(test)]
thread_local! {
    /// Where a test keeps its files; it keeps none unless it says so.
    pub static TEST_DIR: std::cell::RefCell<Option<PathBuf>> =
        const { std::cell::RefCell::new(None) };
    /// How many files this thread has read and written.
    pub static USES: std::cell::Cell<(usize, usize)> = const { std::cell::Cell::new((0, 0)) };
}

fn dir() -> Option<PathBuf> {
    let set = std::env::var("VERYL_NATIVE_CACHE").ok();
    // The unit tests keep nothing unless told to.
    #[cfg(test)]
    let shared = {
        let own = TEST_DIR.with(|d| d.borrow().clone());
        if own.is_some() {
            return own;
        }
        set.as_deref() == Some("1")
    };
    #[cfg(not(test))]
    let shared = set.as_deref() != Some("0");
    shared.then(shared_dir).flatten()
}

fn shared_dir() -> Option<PathBuf> {
    static DIR: std::sync::OnceLock<Option<PathBuf>> = std::sync::OnceLock::new();
    DIR.get_or_init(|| {
        let dir = cache_dir()?;
        std::fs::create_dir_all(&dir).ok()?;
        sweep_unused(&dir);
        Some(dir)
    })
    .clone()
}

/// The key of the compile `what` of `stmts`, which also reads `rest`. `None`
/// where nothing is kept, or the statements do not say all there is.
pub fn key(what: &str, stmts: &[sir::Statement], rest: impl Hash) -> Option<Key> {
    dir()?;
    if !crate::backend::lir::enabled()
        || crate::ir::opt::regroup::made_up().is_some()
        || crate::ir::sir::contains_template_call(stmts)
    {
        return None;
    }
    let mut h = Fp128::new();
    what.hash(&mut h);
    veryl_metadata::VERYL_VERSION.hash(&mut h);
    binary_identity()?.hash(&mut h);
    veryl_environment().hash(&mut h);
    machine().hash(&mut h);
    stmts.hash(&mut h);
    rest.hash(&mut h);
    Some(Key(h.finish_128()))
}

/// What an earlier run made, else what `make` does now.
pub fn through(key: Option<Key>, make: impl FnOnce() -> Option<Code>) -> Option<Code> {
    if let Some(code) = key.and_then(load_one) {
        return Some(code);
    }
    let code = make()?;
    if let Some(key) = key {
        save(key, &[Some(&code)]);
    }
    Some(code)
}

/// The function kept alone under `key`.
pub fn load_one(key: Key) -> Option<Code> {
    match <[_; 1]>::try_from(load(key)?) {
        Ok([code]) => code,
        Err(_) => None,
    }
}

/// The functions kept under `key`, `None` for each that did not compile.
pub fn load(key: Key) -> Option<Vec<Option<Code>>> {
    let path = key.path()?;
    let codes = decode(key, &std::fs::read(&path).ok()?)?;
    mark_used(&path);
    #[cfg(test)]
    USES.with(|u| u.set((u.get().0 + 1, u.get().1)));
    Some(codes)
}

pub fn save(key: Key, codes: &[Option<&Code>]) {
    debug_assert!(codes.iter().flatten().all(|c| c.counters.is_none()));
    if let Some(path) = key.path() {
        #[cfg(test)]
        USES.with(|u| u.set((u.get().0, u.get().1 + 1)));
        // Without the file the next run compiles again.
        let _ = veryl_path::atomic_write(path, &encode(key, codes));
    }
}

/// Bytes kept under `key` in place of code.
pub fn save_bytes(key: Key, bytes: &[u8]) {
    if let Some(path) = key.path() {
        let mut out = checksum(key, bytes).to_vec();
        out.extend(bytes);
        let _ = veryl_path::atomic_write(path, &out);
    }
}

pub fn load_bytes(key: Key) -> Option<Vec<u8>> {
    let path = key.path()?;
    let mut file = std::fs::read(&path).ok()?;
    let (sum, rest) = file.split_at_checked(16)?;
    if checksum(key, rest) != sum {
        return None;
    }
    mark_used(&path);
    file.drain(..16);
    Some(file)
}

/// When `key` was last written or read, `None` when it is gone.
pub fn last_use(key: Key) -> Option<std::time::SystemTime> {
    std::fs::metadata(key.path()?).ok()?.modified().ok()
}

/// Drops what is under `key`; whoever still wants it makes it again.
pub fn remove(key: Key) {
    if let Some(path) = key.path() {
        let _ = std::fs::remove_file(path);
    }
}

/// What tells apart the contents a file under `key` can have.
pub fn stamp(key: Key) -> Option<[u8; 16]> {
    use std::io::Read;
    let mut sum = [0; 16];
    let mut file = std::fs::File::open(key.path()?).ok()?;
    file.read_exact(&mut sum).ok()?;
    Some(sum)
}

/// Numbers kept under `key` in place of code.
pub fn save_words(key: Key, words: &[u32]) {
    let bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    save_bytes(key, &bytes);
}

pub fn load_words(key: Key) -> Option<Vec<u32>> {
    let bytes = load_bytes(key)?;
    let (words, []) = bytes.as_chunks::<4>() else {
        return None;
    };
    Some(words.iter().map(|w| u32::from_le_bytes(*w)).collect())
}

/// The symbols that stand for one address each.
const PLAIN: [Symbol; 9] = [
    Symbol::Sdiv,
    Symbol::Srem,
    Symbol::Pow,
    Symbol::WideMul,
    Symbol::Print,
    Symbol::DirtySink,
    Symbol::HierRun,
    Symbol::HierRunBatch,
    Symbol::Caller,
];
const GIVEN: u32 = 100;
const DATA: u32 = 101;
/// The length of a function that did not compile.
const NONE: u32 = u32::MAX;

/// Of the key too, so that a file under another's name is not taken for it.
fn checksum(key: Key, bytes: &[u8]) -> [u8; 16] {
    let mut h = Fp128::new();
    h.write_u128(key.0);
    h.write(bytes);
    h.finish_128().to_le_bytes()
}

fn encode(key: Key, codes: &[Option<&Code>]) -> Vec<u8> {
    let mut out = vec![0; 16];
    let mut put = |x: u32| out.extend(x.to_le_bytes());
    put(codes.len() as u32);
    for c in codes {
        let Some(c) = c else {
            put(NONE);
            continue;
        };
        for x in [c.bytes.len(), c.data as usize, c.symbols.len()] {
            put(x as u32);
        }
        for &(at, s) in &c.symbols {
            let (kind, n) = match s {
                Symbol::Given(n) => (GIVEN, n),
                Symbol::Data(n) => (DATA, n),
                _ => (
                    PLAIN.iter().position(|&p| p == s).expect("listed") as u32,
                    0,
                ),
            };
            for x in [at, kind, n] {
                put(x);
            }
        }
    }
    for c in codes.iter().flatten() {
        out.extend(&c.bytes);
    }
    let sum = checksum(key, &out[16..]);
    out[..16].copy_from_slice(&sum);
    out
}

fn decode(key: Key, file: &[u8]) -> Option<Vec<Option<Code>>> {
    let (sum, mut rest) = file.split_at_checked(16)?;
    if checksum(key, rest) != sum {
        return None;
    }
    let mut get = || {
        let (x, more) = rest.split_first_chunk::<4>()?;
        rest = more;
        Some(u32::from_le_bytes(*x))
    };
    let mut codes = Vec::new();
    for _ in 0..get()? {
        let len = get()?;
        if len == NONE {
            codes.push(None);
            continue;
        }
        let (data, n) = (get()?, get()?);
        let mut symbols = Vec::new();
        for _ in 0..n {
            let (at, kind, n) = (get()?, get()?, get()?);
            let s = match kind {
                GIVEN => Symbol::Given(n),
                DATA => Symbol::Data(n),
                _ => *PLAIN.get(kind as usize)?,
            };
            if at as usize + ADDRESS_BYTES > len as usize {
                return None;
            }
            symbols.push((at, s));
        }
        codes.push(Some((len as usize, symbols, data)));
    }
    let placed = codes.into_iter().map(|c| {
        let Some((len, symbols, data)) = c else {
            return Some(None);
        };
        let (bytes, more) = rest.split_at_checked(len)?;
        rest = more;
        Some(Some(Code {
            bytes: bytes.to_vec(),
            symbols,
            data,
            counters: None,
            text: None,
        }))
    });
    placed.collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_file_comes_back_whole_or_not_at_all() {
        let mut symbols: Vec<_> = PLAIN.iter().map(|&s| (3, s)).collect();
        symbols.extend([(0, Symbol::Given(7)), (16, Symbol::Data(9))]);
        let a = Code {
            bytes: (0..40).collect(),
            symbols,
            data: 32,
            counters: None,
            text: None,
        };
        let b = Code {
            bytes: vec![0xc3],
            ..Default::default()
        };
        let file = encode(Key(1), &[Some(&a), None, Some(&b)]);
        assert_eq!(decode(Key(1), &file), Some(vec![Some(a), None, Some(b)]));
        assert_eq!(decode(Key(2), &file), None);
        for k in 0..file.len() {
            assert_eq!(decode(Key(1), &file[..k]), None);
            let mut bad = file.clone();
            bad[k] ^= 1;
            assert_eq!(decode(Key(1), &bad), None, "byte {k}");
        }
    }
}
