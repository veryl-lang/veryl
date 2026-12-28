use crate::HashMap;
use std::cell::RefCell;
use veryl_parser::resource_table::TokenId;

/// How a `msb` is emitted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MsbDimension {
    /// `$bits` of the identifier after this many selects, each emitted as `[0]`.
    Bits(usize),
    /// `$size` of the identifier at this dimension number, counted from 1.
    Size(usize),
}

#[derive(Clone, Default, Debug)]
pub struct MsbTable {
    table: HashMap<TokenId, MsbDimension>,
}

impl MsbTable {
    pub fn insert(&mut self, id: TokenId, dimension: MsbDimension) {
        self.table.insert(id, dimension);
    }

    pub fn get(&self, id: TokenId) -> Option<&MsbDimension> {
        self.table.get(&id)
    }

    pub fn clear(&mut self) {
        self.table.clear()
    }
}

thread_local!(static MSB_TABLE: RefCell<MsbTable> = RefCell::new(MsbTable::default()));

pub fn insert(id: TokenId, dimension: MsbDimension) {
    MSB_TABLE.with(|f| f.borrow_mut().insert(id, dimension))
}

pub fn get(id: TokenId) -> Option<MsbDimension> {
    MSB_TABLE.with(|f| f.borrow().get(id).cloned())
}

pub fn clear() {
    MSB_TABLE.with(|f| f.borrow_mut().clear())
}
