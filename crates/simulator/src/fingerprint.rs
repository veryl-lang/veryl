//! 128-bit fingerprints of whatever implements `Hash`.

use std::hash::Hasher;

/// Lets the IR's `Hash` impls feed XXH3-128 directly, replacing the old sink
/// that fed `Debug`-formatted strings (its dominant per-test cost). Keying uses
/// `finish_128`; the trait's 64-bit `finish` is unused.
pub(crate) struct Fp128(twox_hash::xxhash3_128::Hasher);

impl Fp128 {
    pub(crate) fn new() -> Self {
        Fp128(twox_hash::xxhash3_128::Hasher::new())
    }

    pub(crate) fn finish_128(&self) -> u128 {
        self.0.finish_128()
    }
}

impl Hasher for Fp128 {
    fn write(&mut self, bytes: &[u8]) {
        self.0.write(bytes);
    }

    fn finish(&self) -> u64 {
        self.0.finish_128() as u64
    }
}
