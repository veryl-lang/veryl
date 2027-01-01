//! The comb statements of a module and its instances.

use crate::ir::sir::{self};
use std::sync::Arc;

/// A comb statement list whose reused parts stay shared with the cache they
/// came from: a test hitting the comb pipeline cache only fingerprints them.
#[derive(Default)]
pub struct CombList(Vec<CombPart>);

enum CombPart {
    Owned(Vec<sir::Statement>),
    Shared(Arc<Vec<sir::Statement>>),
}

impl CombPart {
    fn as_slice(&self) -> &[sir::Statement] {
        match self {
            CombPart::Owned(v) => v,
            CombPart::Shared(v) => v,
        }
    }
}

impl From<Vec<sir::Statement>> for CombList {
    fn from(stmts: Vec<sir::Statement>) -> Self {
        Self(vec![CombPart::Owned(stmts)])
    }
}

impl CombList {
    pub fn shared(stmts: Arc<Vec<sir::Statement>>) -> Self {
        Self(vec![CombPart::Shared(stmts)])
    }

    pub fn append(&mut self, other: &mut CombList) {
        self.0.append(&mut other.0);
    }

    pub fn extend(&mut self, stmts: impl IntoIterator<Item = sir::Statement>) {
        if !matches!(self.0.last(), Some(CombPart::Owned(_))) {
            self.0.push(CombPart::Owned(Vec::new()));
        }
        if let Some(CombPart::Owned(v)) = self.0.last_mut() {
            v.extend(stmts);
        }
    }

    pub fn iter(&self) -> impl Iterator<Item = &sir::Statement> {
        self.0.iter().flat_map(|p| p.as_slice().iter())
    }

    pub fn len(&self) -> usize {
        self.0.iter().map(|p| p.as_slice().len()).sum()
    }

    pub fn into_vec(self) -> Vec<sir::Statement> {
        let mut out = Vec::with_capacity(self.len());
        for part in self.0 {
            match part {
                CombPart::Owned(mut v) => out.append(&mut v),
                CombPart::Shared(v) => match Arc::try_unwrap(v) {
                    Ok(mut v) => out.append(&mut v),
                    Err(v) => out.extend(v.iter().cloned()),
                },
            }
        }
        out
    }
}

impl std::hash::Hash for CombList {
    /// Hashes as the concatenated slice would.
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        state.write_usize(self.len());
        for s in self.iter() {
            s.hash(state);
        }
    }
}
