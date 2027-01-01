//! What a build leaves for the next one of the design, edited since.
//!
//! Code names storage by its place and cells by their number. A build that
//! gives both as the one before did makes the same code wherever the design
//! is the same. Any other choice computes the same values.

use crate::HashMap;
#[cfg(not(target_family = "wasm"))]
use crate::backend::code_cache::{self, Key};
#[cfg(not(target_family = "wasm"))]
use crate::backend::native::Code;
use crate::ir::opt::dataflow::splitmix;

/// Where a build leaves its choices, if it does.
#[derive(Clone, Copy, Debug, Default, serde::Serialize, serde::Deserialize)]
pub struct LastBuild {
    #[cfg(not(target_family = "wasm"))]
    key: Option<Key>,
}

#[cfg(not(target_family = "wasm"))]
impl LastBuild {
    /// The builds of what `design` names, however its sources change.
    pub fn of(design: impl std::hash::Hash) -> Self {
        let key = code_cache::key("last build", &[], design);
        Self { key }
    }

    /// Whether a later build follows this one.
    pub fn is_kept(self) -> bool {
        self.key.is_some()
    }

    pub fn part(self, name: impl std::hash::Hash) -> Self {
        let key = self.key.map(|k| k.part(name));
        Self { key }
    }

    pub fn load(self) -> Option<Vec<u32>> {
        code_cache::load_words(self.key?)
    }

    /// `words`, unless nothing is left anyway.
    pub fn save(self, words: impl FnOnce() -> Vec<u32>) {
        if let Some(key) = self.key {
            code_cache::save_words(key, &words());
        }
    }

    pub fn load_bytes(self) -> Option<Vec<u8>> {
        code_cache::load_bytes(self.key?)
    }

    pub fn save_bytes(self, bytes: &[u8]) {
        if let Some(key) = self.key {
            code_cache::save_bytes(key, bytes);
        }
    }

    /// Notes that a build left the file `key`, and drops all but the `keep`
    /// used last of those noted here.
    pub fn keep_recent(self, key: Key, keep: usize) {
        if !self.is_kept() {
            return;
        }
        let words = self.load().unwrap_or_default();
        let before = words.as_chunks::<4>().0.iter().map(|&w| Key::from_words(w));
        let mut files: Vec<_> = std::iter::once(key)
            .chain(before.filter(|&k| k != key))
            .filter_map(|k| Some((code_cache::last_use(k)?, k)))
            .collect();
        files.sort_by_key(|&(at, _)| std::cmp::Reverse(at));
        for (_, old) in files.drain(keep.min(files.len())..) {
            code_cache::remove(old);
        }
        self.save(|| files.iter().flat_map(|(_, k)| k.words()).collect());
    }

    /// The functions the last build left here.
    pub fn load_code(self) -> LastCode {
        self.try_load_code().unwrap_or_default()
    }

    fn try_load_code(self) -> Option<LastCode> {
        let words = self.load()?;
        let (file, rest) = words.split_first_chunk::<4>()?;
        let file = Key::from_words(*file);
        let better = code_cache::load(file.laid_out());
        let all_laid = better.is_some();
        let codes = better.or_else(|| code_cache::load(file))?;
        let (made_from, []) = rest.as_chunks::<5>() else {
            return None;
        };
        if made_from.len() != codes.len() {
            return None;
        }
        let of = made_from.iter().zip(codes);
        let of = of.map(|(&[a, b, c, d, laid], code)| {
            let from = Key::from_words([a, b, c, d]);
            (from, (code, all_laid || laid != 0))
        });
        Some(LastCode {
            of: of.collect(),
            used: Default::default(),
        })
    }

    /// Which functions of the file `key` are laid out by what a run counted.
    pub fn laid_out(self, key: Key) -> Option<Vec<bool>> {
        let words = self.load()?;
        let (file, rest) = words.split_first_chunk::<4>()?;
        let same = Key::from_words(*file) == key;
        same.then(|| rest.as_chunks::<5>().0.iter().map(|w| w[4] != 0).collect())
    }

    /// Leaves the functions in the file `key`: what each was made from, and
    /// whether it is laid out by what a run counted.
    pub fn save_code(self, key: Key, made_from: &[(Key, bool)]) {
        self.save(|| {
            let of = made_from.iter().flat_map(|&(from, laid)| {
                let [a, b, c, d] = from.words();
                [a, b, c, d, laid as u32]
            });
            key.words().into_iter().chain(of).collect()
        });
    }
}

/// Functions of the last build, by what they were made from.
#[cfg(not(target_family = "wasm"))]
#[derive(Default)]
pub struct LastCode {
    of: HashMap<Key, (Option<Code>, bool)>,
    used: std::sync::atomic::AtomicUsize,
}

#[cfg(not(target_family = "wasm"))]
impl LastCode {
    /// The function, `None` for one that did not compile, and whether it is
    /// laid out by what a run counted.
    pub fn get(&self, from: Key) -> Option<(Option<Code>, bool)> {
        let found = self.of.get(&from)?.clone();
        self.used.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        Some(found)
    }

    pub fn used(&self) -> usize {
        self.used.load(std::sync::atomic::Ordering::Relaxed)
    }
}

#[cfg(test)]
impl Drop for LastCode {
    fn drop(&mut self) {
        REUSED.with(|r| r.set(r.get() + self.used()));
    }
}

#[cfg(test)]
thread_local! {
    /// Functions the builds of this thread took from the last one.
    pub static REUSED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(target_family = "wasm")]
impl LastBuild {
    pub fn is_kept(self) -> bool {
        false
    }

    pub fn part(self, _: impl std::hash::Hash) -> Self {
        self
    }

    pub fn load(self) -> Option<Vec<u32>> {
        None
    }

    pub fn save(self, _: impl FnOnce() -> Vec<u32>) {}
}

#[cfg(test)]
thread_local! {
    /// Storage and cells this thread has left where the last build had them.
    pub static FOLLOWED: std::cell::Cell<(usize, usize)> = const { std::cell::Cell::new((0, 0)) };
}

pub fn split(x: u64) -> [u32; 2] {
    [x as u32, (x >> 32) as u32]
}

pub fn join(x: [u32; 2]) -> u64 {
    x[0] as u64 | (x[1] as u64) << 32
}

/// Names of comb storage that an edit elsewhere leaves alone. The variables
/// are where they were, thanks to the room between instances. What the
/// passes take comes after all of them in the order they do, so it is named
/// by the variable it stands in for.
pub struct Names(HashMap<isize, u64>);

impl Names {
    /// `taken` holds `(from, to, bytes)`, in the order taken.
    pub fn new<'a>(taken: impl Iterator<Item = &'a (isize, isize, usize)>) -> Self {
        let mut names: HashMap<isize, u64> = HashMap::default();
        let mut count: HashMap<u64, u64> = HashMap::default();
        for &(from, to, _) in taken {
            let from = names.get(&from).copied().unwrap_or(from as u64);
            let k = count.entry(from).or_default();
            *k += 1;
            names.insert(to, splitmix(from ^ (*k << 40)) | 1 << 63);
        }
        Self(names)
    }

    pub fn of(&self, at: isize) -> u64 {
        self.0.get(&at).copied().unwrap_or(at as u64)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_do_not_follow_the_order_of_allocation() {
        let before = [(8, 100, 4), (16, 104, 4), (100, 108, 4), (8, 112, 4)];
        let after = [
            (40, 100, 4),
            (8, 104, 4),
            (16, 108, 4),
            (104, 112, 4),
            (8, 116, 4),
        ];
        let (a, b) = (Names::new(before.iter()), Names::new(after.iter()));
        assert_eq!(a.of(8), b.of(8));
        for (at, now) in [(100, 104), (104, 108), (108, 112), (112, 116)] {
            assert_eq!(a.of(at), b.of(now));
        }
        let all: crate::HashSet<u64> = (100..120).step_by(4).map(|x| b.of(x)).collect();
        assert_eq!(all.len(), 5);
    }
}
