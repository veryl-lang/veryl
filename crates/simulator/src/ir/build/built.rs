//! The statements of a built module: those of its events with the code made of
//! them, and those of its settle, bound when something first runs them. A
//! module settling through its cells needs the latter only for the settle
//! checks, which most runs never reach.

use crate::backend::CompiledEvent;
#[cfg(not(target_family = "wasm"))]
use crate::backend::events::EventBlock;
use crate::ir::variable::VarOffset;
use crate::ir::{interp, sir};
use std::cell::OnceCell;
use std::sync::Arc;

#[derive(Clone)]
pub enum BuiltBlock {
    Interpreted(Vec<sir::Statement>),
    /// A run of an event's statements, or all of them.
    Event(Arc<dyn CompiledEvent>),
    TbRun(TbRun),
    /// A control statement of a testbench without its bodies, and those in
    /// the order `bodies_mut` has them.
    TbControl(Box<sir::Statement>, Vec<Vec<BuiltBlock>>),
}

/// A stretch of a testbench body as native code.
#[derive(Clone)]
pub struct TbRun {
    pub code: Arc<dyn CompiledEvent>,
    pub reads: Arc<Vec<VarOffset>>,
    pub writes: Arc<Vec<VarOffset>>,
}

#[cfg(not(target_family = "wasm"))]
impl From<EventBlock> for BuiltBlock {
    fn from(x: EventBlock) -> Self {
        match x {
            EventBlock::Interpreted(stmts) => BuiltBlock::Interpreted(stmts),
            EventBlock::Code(code) => BuiltBlock::Event(code),
        }
    }
}

impl BuiltBlock {
    fn bind(&self, to: &interp::Storage, out: &mut Vec<interp::Statement>) {
        let event = |code: &Arc<dyn CompiledEvent>, writes| {
            interp::Statement::Event(interp::EventStmt {
                code: Arc::clone(code),
                ff: to.ff,
                comb: to.comb,
                log_buf: std::ptr::null_mut(),
                writes,
            })
        };
        match self {
            BuiltBlock::Interpreted(stmts) => out.extend(bind_all(stmts, to)),
            BuiltBlock::Event(code) => out.push(event(code, None)),
            BuiltBlock::TbRun(x) => out.push(event(&x.code, Some(Arc::clone(&x.writes)))),
            BuiltBlock::TbControl(head, bodies) => {
                // SAFETY: as `bind_all`'s.
                let mut head = unsafe { head.bind(to) };
                for (to_fill, body) in head.bodies_mut().into_iter().zip(bodies) {
                    for block in body {
                        block.bind(to, to_fill);
                    }
                }
                out.push(head);
            }
        }
    }

    /// Every offset the block reads or writes.
    #[cfg(debug_assertions)]
    pub(crate) fn offsets(&self, out: &mut Vec<VarOffset>) {
        let mut of = |stmts: &[sir::Statement]| {
            let (mut ins, mut outs) = (vec![], vec![]);
            for s in stmts {
                s.gather_variable_offsets(&mut ins, &mut outs);
            }
            out.extend(ins.into_iter().chain(outs));
        };
        match self {
            BuiltBlock::Interpreted(stmts) => of(stmts),
            BuiltBlock::Event(_) => {}
            BuiltBlock::TbRun(x) => out.extend(x.reads.iter().chain(x.writes.iter())),
            BuiltBlock::TbControl(head, bodies) => {
                of(std::slice::from_ref(&**head));
                bodies.iter().flatten().for_each(|b| b.offsets(out));
            }
        }
    }
}

/// `stmts` bound to the storage of an instance of their module.
pub(crate) fn bind_all(stmts: &[sir::Statement], to: &interp::Storage) -> Vec<interp::Statement> {
    // SAFETY: `to` is the storage of an instance of the module.
    stmts.iter().map(|s| unsafe { s.bind(to) }).collect()
}

#[derive(Clone)]
pub struct BuiltStatements(pub Vec<BuiltBlock>);

impl BuiltStatements {
    pub(crate) fn bind(&self, to: &interp::Storage) -> Vec<interp::Statement> {
        let mut result = Vec::new();
        for block in &self.0 {
            block.bind(to, &mut result);
        }
        result
    }
}

/// How a built module holds the statements of its settle.
#[derive(Clone)]
pub enum BuiltComb {
    /// With its template cells numbered.
    Ready(Vec<sir::Statement>),
    Lazy(Arc<Vec<sir::Statement>>),
}

impl BuiltComb {
    /// The statements, where something reads them in every run.
    pub(crate) fn built(&self) -> Option<&[sir::Statement]> {
        match self {
            BuiltComb::Ready(b) => Some(b),
            BuiltComb::Lazy(_) => None,
        }
    }

    pub(crate) fn bind(&self, to: &interp::Storage) -> CombStatements {
        match self {
            BuiltComb::Ready(b) => CombStatements {
                list: OnceCell::from(bind_all(b, to)),
                source: None,
            },
            BuiltComb::Lazy(stmts) => CombStatements {
                list: OnceCell::new(),
                source: Some((Arc::clone(stmts), *to)),
            },
        }
    }
}

/// The comb statements bound to one `Ir`'s storage.  Reading them as a slice
/// lowers them if nothing has.
pub struct CombStatements {
    list: OnceCell<Vec<interp::Statement>>,
    source: Option<(Arc<Vec<sir::Statement>>, interp::Storage)>,
}

impl CombStatements {
    /// The statements, unless nothing has lowered them yet.
    pub fn built(&self) -> Option<&[interp::Statement]> {
        self.list.get().map(Vec::as_slice)
    }

    pub(crate) fn built_mut(&mut self) -> &mut [interp::Statement] {
        self.list.get_mut().map_or(&mut [], Vec::as_mut_slice)
    }
}

impl std::ops::Deref for CombStatements {
    type Target = [interp::Statement];

    fn deref(&self) -> &[interp::Statement] {
        self.list.get_or_init(|| {
            let (stmts, to) = self.source.as_ref().expect("an unbuilt list has a source");
            bind_all(stmts, to)
        })
    }
}

impl<'a> IntoIterator for &'a CombStatements {
    type Item = &'a interp::Statement;
    type IntoIter = std::slice::Iter<'a, interp::Statement>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}
