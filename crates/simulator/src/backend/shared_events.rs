//! The statements each template gives an event, compiled once and called for
//! every instance.

use crate::backend::lir::{Instance, Shared, input_at, may_convert};
use crate::backend::runtime;
use crate::backend::{code_cache, lir};
use crate::ir::VarOffset;
use crate::ir::sir;
use crate::marks::StoreMarks;
use crate::{FuncPtr, HashMap};
use std::sync::{Arc, OnceLock};

/// A function, and its memory where that is its own.
type Placed = Option<(FuncPtr, Option<memmap2::Mmap>)>;

/// What tells the bodies apart: the template's statements, and the inputs in
/// its own storage that come from the parent, with the buffer they come from.
type Shape = (usize, Vec<(VarOffset, bool)>);

struct Body {
    stmts: Arc<Vec<sir::Statement>>,
    shared: Shared,
    code: OnceLock<Placed>,
}

/// The bodies of a module's events.
pub struct SharedEvents {
    bodies: Vec<Body>,
    index: HashMap<Shape, usize>,
    four: bool,
    marks: Option<(StoreMarks, u128)>,
}

// SAFETY: the code is immutable once built.
unsafe impl Send for SharedEvents {}
unsafe impl Sync for SharedEvents {}

fn instance(h: &sir::HierEvents) -> Instance {
    Instance {
        ff: h.ff_delta,
        comb: h.comb_delta,
        inputs: h.inputs.iter().map(|x| x.1.raw()).collect(),
        first_gate: h.first_gate,
    }
}

impl SharedEvents {
    pub fn new<'a>(
        stmts: impl Iterator<Item = &'a sir::Statement>,
        four: bool,
        marks: Option<&(StoreMarks, u128)>,
    ) -> Arc<SharedEvents> {
        let mut all = SharedEvents {
            bodies: Vec::new(),
            index: HashMap::default(),
            four,
            marks: marks.cloned(),
        };
        if lir::enabled() {
            for s in stmts {
                if let sir::Statement::HierEvents(h) = s {
                    all.add(h);
                }
            }
        }
        // The order events were gathered in differs from run to run.
        for b in &mut all.bodies {
            b.shared.instances.sort_unstable();
            b.shared.instances.dedup();
        }
        Arc::new(all)
    }

    fn add(&mut self, h: &sir::HierEvents) {
        let shape = h.shape();
        let k = *self.index.entry(shape).or_insert_with_key(|(_, inputs)| {
            self.bodies.push(Body {
                stmts: Arc::clone(&h.stmts),
                shared: Shared {
                    inputs: inputs.clone(),
                    instances: Vec::new(),
                },
                code: Default::default(),
            });
            self.bodies.len() - 1
        });
        self.bodies[k].shared.instances.push(instance(h));
    }

    /// The body to call for `h` and the number of its instance; `None` where
    /// no other instance shares it.
    pub fn find(&self, h: &sir::HierEvents) -> Option<(usize, u32)> {
        let k = *self.index.get(&h.shape())?;
        let of = &self.bodies[k].shared.instances;
        let i = of.binary_search(&instance(h)).ok()?;
        (of.len() > 1).then_some((k, i as u32))
    }

    /// The code of a body, compiled when it is first asked for.
    pub fn func(&self, body: usize) -> Option<FuncPtr> {
        let b = &self.bodies[body];
        let code = b.code.get_or_init(|| self.build(b));
        code.as_ref().map(|c| c.0)
    }

    fn build(&self, b: &Body) -> Placed {
        if !b.stmts.iter().all(|s| may_convert(s, true)) {
            return None;
        }
        let (of, marks) = (&b.shared, self.marks.as_ref());
        let reads = (self.four, &of.inputs, &of.instances, marks.map(|m| m.1));
        let code = code_cache::through(code_cache::key("shared event", &b.stmts, reads), || {
            let inputs = of.inputs.iter().enumerate();
            let map = inputs.map(|(k, x)| (x.0, input_at(k))).collect();
            let mut stmts = b.stmts.as_ref().clone();
            for s in &mut stmts {
                s.remap_offsets(&map);
            }
            runtime::word_shared_event(&stmts, of, marks.map(|m| m.0.clone()), self.four)
        });
        if crate::ir::hier::diag() {
            eprintln!(
                "[hier] event body of {} statements for {} instances: {}",
                b.stmts.len(),
                of.instances.len(),
                match &code {
                    Some(c) => format!("{} bytes, {} of them tables", c.bytes.len(), {
                        c.bytes.len() - c.data as usize
                    }),
                    None => "laid out".into(),
                }
            );
        }
        #[cfg(test)]
        BUILT.set(BUILT.get() + code.is_some() as usize);
        static SERIAL: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let n = SERIAL.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let tag = Some(format!("evb{n}"));
        let outer = runtime::PERFMAP_TAG.with(|t| t.replace(tag));
        let placed = code.and_then(|c| runtime::place_words(&c, &[], &b.stmts));
        runtime::PERFMAP_TAG.with(|t| t.replace(outer));
        placed
    }
}

#[cfg(test)]
thread_local! {
    /// The bodies this thread compiled.
    pub static BUILT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}
