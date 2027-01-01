//! Code for the plain statements of a testbench body.

use crate::HashSet;
use crate::backend::events::EventBlock;
use crate::ir::analysis::big_array::BigArrayFold;
use crate::ir::build::built::{BuiltBlock, TbRun};
use crate::ir::convert::context::Context;
use crate::ir::sir;
use crate::ir::variable::VarOffset;
use std::sync::Arc;

/// A testbench statement that may be compiled: writes comb storage only (an
/// FF write would push the write log, whose pointer testbench statements do not
/// carry), and free of control the testbench runner must interpret (`$tb`
/// method calls advance simulation, system calls buffer output, `break` exits
/// the testbench loop).
///
/// It must also write nothing the design's comb reads.  The runner settles
/// comb before EVERY testbench statement and compiling a run collapses those
/// into one settle ahead of it, so a write the design can see would leave a later
/// statement in the same run reading a stale comb value.
#[cfg(not(target_family = "wasm"))]
fn tb_chunkable(s: &sir::Statement, private: &HashSet<VarOffset>) -> bool {
    fn pure(s: &sir::Statement) -> bool {
        match s {
            sir::Statement::Assign(a) => !a.dst.is_ff(),
            sir::Statement::AssignDynamic(a) => !a.dst_base.is_ff(),
            sir::Statement::If(x) => x.true_side.iter().all(pure) && x.false_side.iter().all(pure),
            sir::Statement::Case(c) => {
                c.arms.iter().all(|a| a.body.iter().all(pure)) && c.default.iter().all(pure)
            }
            sir::Statement::For(f) => !f.var_offset.is_ff() && f.body.iter().all(pure),
            sir::Statement::SequentialBlock(b) | sir::Statement::Gated(_, b) => b.iter().all(pure),
            _ => false,
        }
    }
    if !pure(s) {
        return false;
    }
    let (mut ins, mut outs) = (Vec::new(), Vec::new());
    // `private` is keyed on unfolded offsets, so this side must expand too.
    s.gather_variable_offsets_expanded(&BigArrayFold::default(), &mut ins, &mut outs);
    outs.iter().all(|o| private.contains(o))
}

/// Compiles testbench bodies (`Event::Initial` only).  A `#[test]` module's
/// initial block is a control skeleton — a cycle loop around `$tb` clock
/// calls — whose bodies the testbench runner walks statement-by-statement
/// through the interpreter EVERY cycle.  The skeleton cannot compile, but
/// maximal runs of plain statements inside its `for`/`if` bodies can: each
/// run becomes one `TbRun` (executed as a single native dispatch),
/// with its write set recorded so `tb_dirty` can still classify it
/// comb-clean.  The other control statements keep their shape and are
/// descended into.
#[cfg(not(target_family = "wasm"))]
pub(crate) fn precompile_tb_bodies(
    context: &mut Context,
    stmts: Vec<sir::Statement>,
    private: &HashSet<VarOffset>,
) -> Vec<BuiltBlock> {
    fn descend(
        context: &mut Context,
        mut s: sir::Statement,
        private: &HashSet<VarOffset>,
    ) -> BuiltBlock {
        let bodies: Vec<_> = s.bodies_mut().into_iter().map(std::mem::take).collect();
        if bodies.is_empty() {
            return BuiltBlock::Interpreted(vec![s]);
        }
        let bodies = bodies.into_iter().map(|b| walk(context, b, private));
        BuiltBlock::TbControl(Box::new(s), bodies.collect())
    }
    fn flush(context: &mut Context, run: &mut Vec<sir::Statement>, out: &mut Vec<BuiltBlock>) {
        if run.is_empty() {
            return;
        }
        // A lone plain assign interprets about as fast as it dispatches.
        if run.len() == 1 && matches!(run[0], sir::Statement::Assign(_)) {
            out.push(BuiltBlock::Interpreted(std::mem::take(run)));
            return;
        }
        let originals = std::mem::take(run);
        let (mut inputs, mut outputs) = (Vec::new(), Vec::new());
        // The output count below is the expansion itself, so nothing folds.
        let unfolded = BigArrayFold::default();
        for s in &originals {
            s.gather_variable_offsets_expanded(&unfolded, &mut inputs, &mut outputs);
        }
        for v in [&mut inputs, &mut outputs] {
            v.sort_unstable_by_key(|o: &VarOffset| (o.is_ff(), o.raw()));
            v.dedup();
        }
        // A dynamic write into a large array expands to one output per
        // element; such runs are not worth the bookkeeping.
        if outputs.len() > 4096 {
            out.push(BuiltBlock::Interpreted(originals));
            return;
        }
        let four = context.config.use_4state;
        let mut pieces = crate::backend::events::prepare_event(originals, None, None, four);
        for piece in &mut pieces {
            if let crate::backend::events::Piece::Waiting(w) = piece
                && !w.is_made()
            {
                w.make(None);
            }
        }
        let (reads, writes) = (Arc::new(inputs), Arc::new(outputs));
        for block in crate::backend::events::place_event(pieces, None) {
            out.push(match block {
                EventBlock::Code(code) => BuiltBlock::TbRun(TbRun {
                    code,
                    reads: Arc::clone(&reads),
                    writes: Arc::clone(&writes),
                }),
                EventBlock::Interpreted(stmts) => BuiltBlock::Interpreted(stmts),
            });
        }
    }
    fn walk(
        context: &mut Context,
        body: Vec<sir::Statement>,
        private: &HashSet<VarOffset>,
    ) -> Vec<BuiltBlock> {
        let mut out = Vec::new();
        let mut run: Vec<sir::Statement> = Vec::new();
        for s in body {
            if tb_chunkable(&s, private) {
                run.push(s);
            } else {
                flush(context, &mut run, &mut out);
                out.push(descend(context, s, private));
            }
        }
        flush(context, &mut run, &mut out);
        out
    }
    if !context.compiler.compiles() {
        return vec![BuiltBlock::Interpreted(stmts)];
    }
    // The top level runs once; only the bodies of the control skeleton are
    // worth compiling.
    stmts
        .into_iter()
        .map(|s| descend(context, s, private))
        .collect()
}
