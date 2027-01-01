//! Tables keyed by the numbers of a function's values, instructions and
//! blocks, which are dense.  Making one costs as much as the largest key put
//! in, so one that holds the part of a single block belongs in a hash map.

use super::wir::{Block, Inst, Value};
use std::marker::PhantomData;

pub trait Id: Copy {
    fn at(self) -> usize;
    fn new(at: usize) -> Self;
}

macro_rules! ids {
    ($($t:ident)*) => {$(
        impl Id for $t {
            fn at(self) -> usize {
                self.0 as usize
            }
            fn new(at: usize) -> Self {
                $t(at as u32)
            }
        }
    )*};
}
ids!(Value Inst Block);

/// A map that is a table, grown to the largest key put in.
#[derive(Clone)]
pub struct IdMap<K, V> {
    table: Vec<Option<V>>,
    key: PhantomData<K>,
}

impl<K, V> Default for IdMap<K, V> {
    fn default() -> Self {
        Self {
            table: Vec::new(),
            key: PhantomData,
        }
    }
}

impl<K: Id, V> IdMap<K, V> {
    fn slot(&mut self, k: K) -> &mut Option<V> {
        if k.at() >= self.table.len() {
            self.table.resize_with(k.at() + 1, || None);
        }
        &mut self.table[k.at()]
    }

    pub fn get(&self, k: &K) -> Option<&V> {
        self.table.get(k.at())?.as_ref()
    }

    pub fn get_mut(&mut self, k: &K) -> Option<&mut V> {
        self.table.get_mut(k.at())?.as_mut()
    }

    pub fn contains_key(&self, k: &K) -> bool {
        self.get(k).is_some()
    }

    pub fn insert(&mut self, k: K, v: V) {
        *self.slot(k) = Some(v);
    }

    pub fn or_insert_with(&mut self, k: K, make: impl FnOnce() -> V) -> &mut V {
        self.slot(k).get_or_insert_with(make)
    }

    /// The entry of `k`, made if there is none.
    pub fn at(&mut self, k: K) -> &mut V
    where
        V: Default,
    {
        self.or_insert_with(k, V::default)
    }

    /// In the order of the keys.
    pub fn iter(&self) -> impl Iterator<Item = (K, &V)> {
        let entries = self.table.iter().enumerate();
        entries.filter_map(|(at, v)| Some((K::new(at), v.as_ref()?)))
    }

    pub fn values(&self) -> impl Iterator<Item = &V> {
        self.table.iter().flatten()
    }

    pub fn into_values(self) -> impl Iterator<Item = V> {
        self.table.into_iter().flatten()
    }

    pub fn values_mut(&mut self) -> impl Iterator<Item = &mut V> {
        self.table.iter_mut().flatten()
    }

    pub fn is_empty(&self) -> bool {
        self.values().next().is_none()
    }
}

impl<K: Id, V> std::ops::Index<&K> for IdMap<K, V> {
    type Output = V;

    fn index(&self, k: &K) -> &V {
        self.get(k).expect("no entry")
    }
}

impl<K: Id, V> FromIterator<(K, V)> for IdMap<K, V> {
    fn from_iter<I: IntoIterator<Item = (K, V)>>(it: I) -> Self {
        let mut m = Self::default();
        for (k, v) in it {
            m.insert(k, v);
        }
        m
    }
}

/// A set that is a bit per key.
#[derive(Clone)]
pub struct IdSet<K> {
    bits: Vec<u64>,
    key: PhantomData<K>,
}

impl<K> Default for IdSet<K> {
    fn default() -> Self {
        Self {
            bits: Vec::new(),
            key: PhantomData,
        }
    }
}

impl<K: Id> IdSet<K> {
    pub fn contains(&self, k: &K) -> bool {
        let at = k.at();
        self.bits
            .get(at / 64)
            .is_some_and(|w| w >> (at % 64) & 1 != 0)
    }

    /// Whether `k` was not in it.
    pub fn insert(&mut self, k: K) -> bool {
        let at = k.at();
        if at / 64 >= self.bits.len() {
            self.bits.resize(at / 64 + 1, 0);
        }
        let (w, bit) = (&mut self.bits[at / 64], 1 << (at % 64));
        let new = *w & bit == 0;
        *w |= bit;
        new
    }

    /// Whether `k` was in it.
    pub fn remove(&mut self, k: &K) -> bool {
        let was = self.contains(k);
        if was {
            self.bits[k.at() / 64] &= !(1 << (k.at() % 64));
        }
        was
    }

    pub fn iter(&self) -> impl Iterator<Item = K> {
        self.bits.iter().enumerate().flat_map(|(n, &w)| {
            (0..64)
                .filter(move |b| w >> b & 1 != 0)
                .map(move |b| K::new(64 * n + b))
        })
    }
}

impl<K: Id> Extend<K> for IdSet<K> {
    fn extend<I: IntoIterator<Item = K>>(&mut self, it: I) {
        for k in it {
            self.insert(k);
        }
    }
}
