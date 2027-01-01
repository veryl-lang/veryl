//! What statements and expressions read and write.

use super::{Expression, Statement, SystemFunctionCall};
use crate::HashSet;
use crate::ir::Op;
use crate::ir::analysis::access::BitRange;
use crate::ir::analysis::big_array::BigArrayFold;
use crate::ir::sir::gather_assign_rhs_reads;
use crate::ir::variable::VarOffset;

impl Statement {
    /// Byte offsets this statement WRITES, recursing into `If`/`For`/block
    /// bodies. Read-only references are intentionally excluded — see the
    /// per-call-site relocation in expression.rs for why.
    pub fn collect_written_offsets(&self, out: &mut Vec<VarOffset>) {
        match self {
            Statement::Assign(x) => out.push(x.dst),
            Statement::AssignDynamic(x) => out.push(x.dst_base),
            Statement::If(x) => {
                for s in &x.true_side {
                    s.collect_written_offsets(out);
                }
                for s in &x.false_side {
                    s.collect_written_offsets(out);
                }
            }
            Statement::Case(x) => {
                for arm in &x.arms {
                    for s in &arm.body {
                        s.collect_written_offsets(out);
                    }
                }
                for s in &x.default {
                    s.collect_written_offsets(out);
                }
            }
            Statement::SystemFunctionCall(x) => {
                if let SystemFunctionCall::Readmemh { elements, .. } = x {
                    for elem in elements {
                        out.push(elem.current);
                    }
                }
            }
            Statement::TemplateCall(_) => {}
            Statement::For(x) => {
                // The loop counter is written by the loop driver each iteration.
                out.push(x.var_offset);
                for s in &x.body {
                    s.collect_written_offsets(out);
                }
            }
            Statement::SequentialBlock(body) | Statement::Gated(_, body) => {
                for s in body {
                    s.collect_written_offsets(out);
                }
            }
            Statement::TbMethodCall { .. } => {}
            Statement::Break => {}
            &Statement::HierAssign(_) => {
                unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
            }
            &Statement::HierEvents(_) => {
                unreachable!("template events are expanded by expand_hier_events")
            }
        }
    }

    pub fn gather_variable_offsets(
        &self,
        inputs: &mut Vec<VarOffset>,
        outputs: &mut Vec<VarOffset>,
    ) {
        match self {
            Statement::Assign(x) => {
                x.expr.gather_variable_offsets(inputs);
                if let Some(dyn_sel) = &x.dynamic_select {
                    dyn_sel.index_expr.gather_variable_offsets(inputs);
                }
                outputs.push(x.dst);
            }
            Statement::AssignDynamic(x) => {
                x.dst_index_expr.gather_variable_offsets(inputs);
                x.expr.gather_variable_offsets(inputs);
                if let Some(dyn_sel) = &x.dynamic_select {
                    dyn_sel.index_expr.gather_variable_offsets(inputs);
                }
                // Emit only base + last offset to represent the entire array as
                // a single dependency unit.  Per-element expansion caused O(N²)
                // blowup in analyze_dependency for large arrays.
                outputs.push(x.dst_base);
                if x.dst_num_elements > 1 {
                    let last_offset = VarOffset::new(
                        x.dst_base.is_ff(),
                        x.dst_base.raw() + x.dst_stride * (x.dst_num_elements as isize - 1),
                    );
                    outputs.push(last_offset);
                }
            }
            Statement::If(x) => {
                if let Some(cond) = &x.cond {
                    cond.gather_variable_offsets(inputs);
                }
                for s in &x.true_side {
                    s.gather_variable_offsets(inputs, outputs);
                }
                for s in &x.false_side {
                    s.gather_variable_offsets(inputs, outputs);
                }
            }
            Statement::Case(x) => {
                for arm in &x.arms {
                    arm.cond.gather_variable_offsets(inputs);
                    for s in &arm.body {
                        s.gather_variable_offsets(inputs, outputs);
                    }
                }
                for s in &x.default {
                    s.gather_variable_offsets(inputs, outputs);
                }
            }
            Statement::SystemFunctionCall(x) => match x {
                SystemFunctionCall::Display { args, .. }
                | SystemFunctionCall::Write { args, .. } => {
                    for arg in args {
                        arg.gather_variable_offsets(inputs);
                    }
                }
                SystemFunctionCall::Readmemh { filename, .. } => {
                    filename.0.gather_variable_offsets(inputs);
                }
                SystemFunctionCall::Assert {
                    condition, args, ..
                } => {
                    condition.gather_variable_offsets(inputs);
                    for arg in args {
                        arg.gather_variable_offsets(inputs);
                    }
                }
                SystemFunctionCall::Finish => {}
            },
            Statement::TemplateCall(x) => {
                // Only include comb (non-FF) offsets for dependency analysis.
                // FF reads/writes go through the current/next buffer swap and
                // don't participate in combinational dependency chains.
                // Including FF offsets creates false CombinationalLoop errors
                // in analyze_dependency (e.g., hazard_unit stall → pipeline FF
                // → hazard_unit input appears as a comb cycle).
                for &off in &x.input_offsets {
                    if !off.is_ff() {
                        inputs.push(VarOffset::Comb(off.raw()));
                    }
                }
                for &off in &x.output_offsets {
                    if !off.is_ff() {
                        outputs.push(VarOffset::Comb(off.raw()));
                    }
                }
            }
            Statement::For(x) => {
                // Dynamic loop bounds are reads of the enclosing statement.
                for e in x.range.dynamic_bounds() {
                    e.gather_variable_offsets(inputs);
                }
                outputs.push(x.var_offset);
                for s in &x.body {
                    s.gather_variable_offsets(inputs, outputs);
                }
            }
            Statement::SequentialBlock(body) | Statement::Gated(_, body) => {
                let mut all_ins = vec![];
                let mut all_outs = vec![];
                for s in body {
                    s.gather_variable_offsets(&mut all_ins, &mut all_outs);
                }
                let output_set: HashSet<VarOffset> = all_outs.iter().cloned().collect();
                let shared: HashSet<VarOffset> = all_ins
                    .iter()
                    .filter(|off| output_set.contains(off))
                    .copied()
                    .collect();
                let mut external: HashSet<VarOffset> = HashSet::default();
                if !shared.is_empty() {
                    let writes = BlockWrites::of(body);
                    let mut reads = vec![];
                    for s in body {
                        s.gather_reads_with_ranges(&mut reads);
                    }
                    external.extend(
                        reads
                            .iter()
                            .filter(|(off, range)| {
                                shared.contains(off) && !writes.covers(*off, *range)
                            })
                            .map(|(off, _)| *off),
                    );
                }
                for off in all_ins {
                    if !output_set.contains(&off) || external.contains(&off) {
                        inputs.push(off);
                    }
                }
                outputs.extend(all_outs);
            }
            Statement::TbMethodCall { method, .. } => {
                for e in method.exprs() {
                    e.gather_variable_offsets(inputs);
                }
            }
            Statement::Break => {}
            &Statement::HierAssign(_) => {
                unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
            }
            &Statement::HierEvents(_) => {
                unreachable!("template events are expanded by expand_hier_events")
            }
        }
    }

    /// Read-side counterpart of `gather_bit_aware_outputs`: every read
    /// carries its static bit range when known (`None` = full width /
    /// runtime-determined).  Mirrors `gather_variable_offsets`' walk,
    /// including the SequentialBlock internal-read filtering and the
    /// TemplateCall comb-only encoding.
    pub fn gather_reads_with_ranges(&self, out: &mut Vec<(VarOffset, Option<(usize, usize)>)>) {
        match self {
            Statement::Assign(x) => {
                gather_assign_rhs_reads(&x.expr, x.rhs_select, out);
                if let Some(dyn_sel) = &x.dynamic_select {
                    dyn_sel.index_expr.gather_reads_with_ranges(out);
                }
            }
            Statement::AssignDynamic(x) => {
                x.dst_index_expr.gather_reads_with_ranges(out);
                gather_assign_rhs_reads(&x.expr, x.rhs_select, out);
                if let Some(dyn_sel) = &x.dynamic_select {
                    dyn_sel.index_expr.gather_reads_with_ranges(out);
                }
            }
            Statement::If(x) => {
                if let Some(cond) = &x.cond {
                    cond.gather_reads_with_ranges(out);
                }
                for s in &x.true_side {
                    s.gather_reads_with_ranges(out);
                }
                for s in &x.false_side {
                    s.gather_reads_with_ranges(out);
                }
            }
            Statement::Case(x) => {
                for arm in &x.arms {
                    arm.cond.gather_reads_with_ranges(out);
                    for s in &arm.body {
                        s.gather_reads_with_ranges(out);
                    }
                }
                for s in &x.default {
                    s.gather_reads_with_ranges(out);
                }
            }
            Statement::SystemFunctionCall(x) => match x {
                SystemFunctionCall::Display { args, .. }
                | SystemFunctionCall::Write { args, .. } => {
                    for arg in args {
                        arg.gather_reads_with_ranges(out);
                    }
                }
                SystemFunctionCall::Readmemh { filename, .. } => {
                    filename.0.gather_reads_with_ranges(out);
                }
                SystemFunctionCall::Assert {
                    condition, args, ..
                } => {
                    condition.gather_reads_with_ranges(out);
                    for arg in args {
                        arg.gather_reads_with_ranges(out);
                    }
                }
                SystemFunctionCall::Finish => {}
            },
            Statement::TemplateCall(x) => {
                for &off in &x.input_offsets {
                    if !off.is_ff() {
                        out.push((VarOffset::Comb(off.raw()), None));
                    }
                }
            }
            Statement::For(x) => {
                for e in x.range.dynamic_bounds() {
                    e.gather_reads_with_ranges(out);
                }
                for s in &x.body {
                    s.gather_reads_with_ranges(out);
                }
            }
            Statement::SequentialBlock(body) | Statement::Gated(_, body) => {
                let mut all_reads = vec![];
                for s in body {
                    s.gather_reads_with_ranges(&mut all_reads);
                }
                let writes = BlockWrites::of(body);
                for (off, range) in all_reads {
                    if !writes.covers(off, range) {
                        out.push((off, range));
                    }
                }
            }
            Statement::TbMethodCall { method, .. } => {
                for e in method.exprs() {
                    e.gather_reads_with_ranges(out);
                }
            }
            Statement::Break => {}
            &Statement::HierAssign(_) => {
                unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
            }
            &Statement::HierEvents(_) => {
                unreachable!("template events are expanded by expand_hier_events")
            }
        }
    }

    /// The element spans this statement writes through a runtime index, as
    /// `(base, stride, num_elements)`.
    ///
    /// `gather_variable_offsets` reports such a write as its FIRST and LAST
    /// element only, to keep `analyze_dependency` off an O(N²) expansion. The
    /// elements between them are written just as surely, so an ordering pass
    /// that binds readers to writers by exact offset needs the span as well:
    /// without it a read of a middle element sees no writer and is free to
    /// run before the loop that fills it.
    pub fn gather_dynamic_write_spans(&self, out: &mut Vec<(VarOffset, isize, usize)>) {
        match self {
            Statement::AssignDynamic(x) if x.dst_num_elements > 2 => {
                out.push((x.dst_base, x.dst_stride, x.dst_num_elements));
            }
            Statement::HierAssign(_) => {
                unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
            }
            Statement::HierEvents(_) => {
                unreachable!("template events are expanded by expand_hier_events")
            }
            Statement::AssignDynamic(_)
            | Statement::Assign(_)
            | Statement::SystemFunctionCall(_)
            | Statement::TbMethodCall { .. }
            | Statement::Break => {}
            Statement::If(x) => {
                for s in x.true_side.iter().chain(&x.false_side) {
                    s.gather_dynamic_write_spans(out);
                }
            }
            Statement::Case(x) => {
                for s in x.arms.iter().flat_map(|a| &a.body).chain(&x.default) {
                    s.gather_dynamic_write_spans(out);
                }
            }
            Statement::For(x) => {
                for s in &x.body {
                    s.gather_dynamic_write_spans(out);
                }
            }
            Statement::SequentialBlock(body) | Statement::Gated(_, body) => {
                for s in body {
                    s.gather_dynamic_write_spans(out);
                }
            }
            Statement::TemplateCall(x) => x.hier.summary.dynamic_writes(x, out),
        }
    }

    /// Same as `gather_variable_offsets` but fully expands dynamic reads
    /// and writes to every element offset. Used by dead-store elimination
    /// (`dup_assign_dce`) so a runtime-indexed read keeps every element it
    /// could touch alive. `analyze_dependency` keeps using the base+last
    /// encoding.
    pub fn gather_variable_offsets_expanded(
        &self,
        fold: &BigArrayFold,
        inputs: &mut Vec<VarOffset>,
        outputs: &mut Vec<VarOffset>,
    ) {
        match self {
            Statement::Assign(x) => {
                x.expr.gather_variable_offsets_expanded(fold, inputs);
                if let Some(dyn_sel) = &x.dynamic_select {
                    dyn_sel
                        .index_expr
                        .gather_variable_offsets_expanded(fold, inputs);
                }
                outputs.push(fold.canon(x.dst));
            }
            Statement::AssignDynamic(x) => {
                x.dst_index_expr
                    .gather_variable_offsets_expanded(fold, inputs);
                x.expr.gather_variable_offsets_expanded(fold, inputs);
                if let Some(dyn_sel) = &x.dynamic_select {
                    dyn_sel
                        .index_expr
                        .gather_variable_offsets_expanded(fold, inputs);
                }
                if fold.covers(x.dst_base) {
                    outputs.push(x.dst_base);
                    return;
                }
                for i in 0..x.dst_num_elements {
                    let off = VarOffset::new(
                        x.dst_base.is_ff(),
                        x.dst_base.raw() + x.dst_stride * (i as isize),
                    );
                    outputs.push(off);
                }
            }
            Statement::If(x) => {
                if let Some(cond) = &x.cond {
                    cond.gather_variable_offsets_expanded(fold, inputs);
                }
                for s in &x.true_side {
                    s.gather_variable_offsets_expanded(fold, inputs, outputs);
                }
                for s in &x.false_side {
                    s.gather_variable_offsets_expanded(fold, inputs, outputs);
                }
            }
            Statement::Case(x) => {
                for arm in &x.arms {
                    arm.cond.gather_variable_offsets_expanded(fold, inputs);
                    for s in &arm.body {
                        s.gather_variable_offsets_expanded(fold, inputs, outputs);
                    }
                }
                for s in &x.default {
                    s.gather_variable_offsets_expanded(fold, inputs, outputs);
                }
            }
            Statement::SystemFunctionCall(x) => match x {
                SystemFunctionCall::Display { args, .. }
                | SystemFunctionCall::Write { args, .. } => {
                    for arg in args {
                        arg.gather_variable_offsets_expanded(fold, inputs);
                    }
                }
                SystemFunctionCall::Readmemh { filename, .. } => {
                    filename.0.gather_variable_offsets_expanded(fold, inputs);
                }
                SystemFunctionCall::Assert {
                    condition, args, ..
                } => {
                    condition.gather_variable_offsets_expanded(fold, inputs);
                    // Assert message args are also reads (mirror the
                    // non-expanded variant).
                    for arg in args {
                        arg.gather_variable_offsets_expanded(fold, inputs);
                    }
                }
                SystemFunctionCall::Finish => {}
            },
            Statement::TemplateCall(x) => {
                x.hier.summary.gather_expanded(x, fold, inputs, outputs);
            }
            Statement::For(x) => {
                for e in x.range.dynamic_bounds() {
                    e.gather_variable_offsets_expanded(fold, inputs);
                }
                outputs.push(fold.canon(x.var_offset));
                for s in &x.body {
                    s.gather_variable_offsets_expanded(fold, inputs, outputs);
                }
            }
            Statement::SequentialBlock(body) | Statement::Gated(_, body) => {
                // No "internal" filter here: a `SequentialBlock` that writes
                // to an array it also reads would silently drop its outside
                // read dependency under the intersection filter, hiding a
                // genuine read.  Extra local-temp entries are harmless (they
                // just have no external readers), so we keep the full
                // input/output sets.
                for s in body {
                    s.gather_variable_offsets_expanded(fold, inputs, outputs);
                }
            }
            Statement::TbMethodCall { method, .. } => {
                for e in method.exprs() {
                    e.gather_variable_offsets_expanded(fold, inputs);
                }
            }
            Statement::Break => {}
            &Statement::HierAssign(_) => {
                unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
            }
            &Statement::HierEvents(_) => {
                unreachable!("template events are expanded by expand_hier_events")
            }
        }
    }

    /// Record every dynamically-indexed array this statement reaches, so
    /// [`BigArrayFold`] can decide which are large enough to fold.
    pub fn collect_big_arrays(&self, fold: &mut BigArrayFold) {
        match self {
            Statement::Assign(x) => {
                x.expr.collect_big_arrays(fold);
                if let Some(dyn_sel) = &x.dynamic_select {
                    dyn_sel.index_expr.collect_big_arrays(fold);
                }
            }
            Statement::AssignDynamic(x) => {
                x.dst_index_expr.collect_big_arrays(fold);
                x.expr.collect_big_arrays(fold);
                if let Some(dyn_sel) = &x.dynamic_select {
                    dyn_sel.index_expr.collect_big_arrays(fold);
                }
                fold.record(x.dst_base, x.dst_stride, x.dst_num_elements);
            }
            Statement::If(x) => {
                if let Some(cond) = &x.cond {
                    cond.collect_big_arrays(fold);
                }
                for s in x.true_side.iter().chain(&x.false_side) {
                    s.collect_big_arrays(fold);
                }
            }
            Statement::Case(x) => {
                for arm in &x.arms {
                    arm.cond.collect_big_arrays(fold);
                    for s in &arm.body {
                        s.collect_big_arrays(fold);
                    }
                }
                for s in &x.default {
                    s.collect_big_arrays(fold);
                }
            }
            Statement::SystemFunctionCall(x) => match x {
                SystemFunctionCall::Display { args, .. }
                | SystemFunctionCall::Write { args, .. } => {
                    for arg in args {
                        arg.collect_big_arrays(fold);
                    }
                }
                SystemFunctionCall::Assert {
                    condition, args, ..
                } => {
                    condition.collect_big_arrays(fold);
                    for arg in args {
                        arg.collect_big_arrays(fold);
                    }
                }
                SystemFunctionCall::Readmemh { filename, .. } => {
                    filename.0.collect_big_arrays(fold);
                }
                SystemFunctionCall::Finish => {}
            },
            Statement::TemplateCall(x) => x.hier.summary.collect_big_arrays(x, fold),
            Statement::For(x) => {
                for e in x.range.dynamic_bounds() {
                    e.collect_big_arrays(fold);
                }
                for s in &x.body {
                    s.collect_big_arrays(fold);
                }
            }
            Statement::SequentialBlock(body) | Statement::Gated(_, body) => {
                for s in body {
                    s.collect_big_arrays(fold);
                }
            }
            Statement::TbMethodCall { method, .. } => {
                for e in method.exprs() {
                    e.collect_big_arrays(fold);
                }
            }
            Statement::Break => {}
            Statement::HierAssign(_) => {
                unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
            }
            Statement::HierEvents(_) => {
                unreachable!("template events are expanded by expand_hier_events")
            }
        }
    }

    /// Read-side `DynamicVariable` accesses recorded as ranges (see the
    /// `Expression` method).  Used by DCE to commit pending writes a
    /// dynamic read may touch without expanding to every element.  Walks only
    /// the read positions; write dsts are handled by the base+last `outs` set.
    pub fn gather_dynamic_read_ranges(&self, ranges: &mut Vec<(bool, isize, isize, usize)>) {
        match self {
            Statement::Assign(x) => {
                x.expr.gather_dynamic_read_ranges(ranges);
                if let Some(dyn_sel) = &x.dynamic_select {
                    dyn_sel.index_expr.gather_dynamic_read_ranges(ranges);
                }
            }
            Statement::AssignDynamic(x) => {
                x.dst_index_expr.gather_dynamic_read_ranges(ranges);
                x.expr.gather_dynamic_read_ranges(ranges);
                if let Some(dyn_sel) = &x.dynamic_select {
                    dyn_sel.index_expr.gather_dynamic_read_ranges(ranges);
                }
            }
            Statement::If(x) => {
                if let Some(cond) = &x.cond {
                    cond.gather_dynamic_read_ranges(ranges);
                }
                for s in &x.true_side {
                    s.gather_dynamic_read_ranges(ranges);
                }
                for s in &x.false_side {
                    s.gather_dynamic_read_ranges(ranges);
                }
            }
            Statement::Case(x) => {
                for arm in &x.arms {
                    arm.cond.gather_dynamic_read_ranges(ranges);
                    for s in &arm.body {
                        s.gather_dynamic_read_ranges(ranges);
                    }
                }
                for s in &x.default {
                    s.gather_dynamic_read_ranges(ranges);
                }
            }
            Statement::SystemFunctionCall(x) => match x {
                SystemFunctionCall::Display { args, .. }
                | SystemFunctionCall::Write { args, .. } => {
                    for arg in args {
                        arg.gather_dynamic_read_ranges(ranges);
                    }
                }
                SystemFunctionCall::Readmemh { filename, .. } => {
                    filename.0.gather_dynamic_read_ranges(ranges);
                }
                SystemFunctionCall::Assert {
                    condition, args, ..
                } => {
                    condition.gather_dynamic_read_ranges(ranges);
                    for arg in args {
                        arg.gather_dynamic_read_ranges(ranges);
                    }
                }
                SystemFunctionCall::Finish => {}
            },
            Statement::TemplateCall(x) => x.hier.summary.dynamic_reads(x, ranges),
            Statement::For(x) => {
                for e in x.range.dynamic_bounds() {
                    e.gather_dynamic_read_ranges(ranges);
                }
                for s in &x.body {
                    s.gather_dynamic_read_ranges(ranges);
                }
            }
            Statement::SequentialBlock(body) | Statement::Gated(_, body) => {
                for s in body {
                    s.gather_dynamic_read_ranges(ranges);
                }
            }
            Statement::TbMethodCall { method, .. } => {
                for e in method.exprs() {
                    e.gather_dynamic_read_ranges(ranges);
                }
            }
            Statement::Break => {}
            &Statement::HierAssign(_) => {
                unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
            }
            &Statement::HierEvents(_) => {
                unreachable!("template events are expanded by expand_hier_events")
            }
        }
    }
}

impl Expression {
    pub fn gather_variable_offsets(&self, inputs: &mut Vec<VarOffset>) {
        match self {
            Expression::HierVariable(_) => {
                unreachable!("hierarchical reference must be resolved by resolve_hier_refs first")
            }
            Expression::Variable {
                var_offset,
                dynamic_select,
                ..
            } => {
                inputs.push(*var_offset);
                if let Some(dyn_sel) = dynamic_select {
                    dyn_sel.index_expr.gather_variable_offsets(inputs);
                }
            }
            Expression::Value { .. } => (),
            Expression::Unary { x, .. } | Expression::Resize { x, .. } => {
                x.gather_variable_offsets(inputs)
            }
            Expression::StringBytes {
                x, dynamic_select, ..
            } => {
                x.gather_variable_offsets(inputs);
                if let Some(d) = dynamic_select {
                    d.index_expr.gather_variable_offsets(inputs);
                }
            }
            Expression::String { op, .. } => {
                for x in op.children() {
                    x.gather_variable_offsets(inputs);
                }
            }
            Expression::Binary { x, y, .. } => {
                x.gather_variable_offsets(inputs);
                y.gather_variable_offsets(inputs);
            }
            Expression::Concatenation { elements, .. } => {
                for (expr, _, _) in elements {
                    expr.gather_variable_offsets(inputs);
                }
            }
            Expression::Ternary {
                cond,
                true_expr,
                false_expr,
                ..
            } => {
                cond.gather_variable_offsets(inputs);
                true_expr.gather_variable_offsets(inputs);
                false_expr.gather_variable_offsets(inputs);
            }
            Expression::DynamicVariable {
                base_offset,
                stride,
                index_expr,
                num_elements,
                dynamic_select,
                ..
            } => {
                index_expr.gather_variable_offsets(inputs);
                if let Some(dyn_sel) = dynamic_select {
                    dyn_sel.index_expr.gather_variable_offsets(inputs);
                }
                // Emit only the base offset to represent the entire array as a
                // single dependency unit.  Per-element expansion caused O(N²)
                // blowup in analyze_dependency for large arrays.
                inputs.push(*base_offset);
                // Also emit the last element offset so that static accesses to
                // any element of the same array create a dependency edge.
                if *num_elements > 1 {
                    let last_offset = VarOffset::new(
                        base_offset.is_ff(),
                        base_offset.raw() + *stride * (*num_elements as isize - 1),
                    );
                    inputs.push(last_offset);
                }
            }
        }
    }

    /// Like `gather_variable_offsets_expanded` but each read carries its
    /// static bit range when known (`Some((msb, lsb))` from a constant bit
    /// select — see [`RangedRead`]), `None` for full-width or
    /// runtime-determined reads, plus the
    /// read's native byte span (the FULL underlying variable / array
    /// element, not the post-select width).  The span travels with the read
    /// because meta-less storage (inlined-function and version-split
    /// temps) cannot be sized by a variable-meta lookup later — an 8-byte
    /// fallback there silently under-covers a wide temp.  Dynamic array
    /// reads expand to every element (full coverage), range-unknown.
    pub fn gather_reads_expanded_ranged(&self, out: &mut Vec<RangedRead>) {
        self.gather_reads_ranged(READ_EXPAND_CAP_BYTES, out);
    }

    /// The same with arrays of more than `cap` bytes taken whole.
    pub fn gather_reads_ranged(&self, cap: usize, out: &mut Vec<RangedRead>) {
        match self {
            Expression::HierVariable(_) => {
                unreachable!("hierarchical reference must be resolved by resolve_hier_refs first")
            }
            Expression::Variable {
                var_offset,
                select,
                dynamic_select,
                var_full_width,
                ..
            } => {
                let nb = crate::ir::variable::native_bytes(*var_full_width);
                if let Some(dyn_sel) = dynamic_select {
                    out.push((*var_offset, None, nb));
                    dyn_sel.index_expr.gather_reads_ranged(cap, out);
                } else {
                    out.push((*var_offset, *select, nb));
                }
            }
            Expression::Value { .. } => (),
            Expression::Unary { x, .. } | Expression::Resize { x, .. } => {
                x.gather_reads_ranged(cap, out)
            }
            Expression::StringBytes {
                x, dynamic_select, ..
            } => {
                x.gather_reads_ranged(cap, out);
                if let Some(d) = dynamic_select {
                    d.index_expr.gather_reads_ranged(cap, out);
                }
            }
            Expression::String { op, .. } => {
                for x in op.children() {
                    x.gather_reads_ranged(cap, out);
                }
            }
            Expression::Binary { x, y, .. } => {
                x.gather_reads_ranged(cap, out);
                y.gather_reads_ranged(cap, out);
            }
            Expression::Concatenation { elements, .. } => {
                for (expr, _, _) in elements {
                    expr.gather_reads_ranged(cap, out);
                }
            }
            Expression::Ternary {
                cond,
                true_expr,
                false_expr,
                ..
            } => {
                cond.gather_reads_ranged(cap, out);
                true_expr.gather_reads_ranged(cap, out);
                false_expr.gather_reads_ranged(cap, out);
            }
            Expression::DynamicVariable {
                base_offset,
                stride,
                element_native_bytes,
                index_expr,
                num_elements,
                dynamic_select,
                ..
            } => {
                index_expr.gather_reads_ranged(cap, out);
                if let Some(dyn_sel) = dynamic_select {
                    dyn_sel.index_expr.gather_reads_ranged(cap, out);
                }
                // Past the cap, per-element precision buys nothing while
                // the expansion costs GBs of resident entries on an SoC (a
                // multi-M-element DRAM read).  The whole-span union only
                // widens (stride padding gaps), so coverage stays safe.
                let span = (*stride as usize).saturating_mul(*num_elements);
                if *stride > 0 && span > cap {
                    out.push((*base_offset, None, span));
                } else {
                    for i in 0..*num_elements {
                        let off = VarOffset::new(
                            base_offset.is_ff(),
                            base_offset.raw() + *stride * (i as isize),
                        );
                        out.push((off, None, *element_native_bytes));
                    }
                }
            }
        }
    }

    /// Reads of bits `[hi:lo]`, when bit-parallel.  `false` -- with `out`
    /// untouched -- means fall back to the whole-expression gather.
    pub(crate) fn gather_reads_in_window(
        &self,
        hi: usize,
        lo: usize,
        out: &mut Vec<(VarOffset, Option<(usize, usize)>)>,
    ) -> bool {
        let mark = out.len();
        if self.gather_reads_in_window_inner(hi, lo, out) {
            true
        } else {
            out.truncate(mark);
            false
        }
    }

    fn gather_reads_in_window_inner(
        &self,
        hi: usize,
        lo: usize,
        out: &mut Vec<(VarOffset, Option<(usize, usize)>)>,
    ) -> bool {
        let width = self.width();
        if width == 0 || lo > hi || hi >= width {
            return false;
        }
        match self {
            Expression::Variable {
                var_offset,
                select,
                dynamic_select: None,
                width: w,
                var_full_width,
                ..
            } => {
                let base = match select {
                    None if *w == *var_full_width => 0,
                    Some((shi, slo)) if shi >= slo && *w == shi - slo + 1 => *slo,
                    _ => return false,
                };
                out.push((*var_offset, Some((base + hi, base + lo))));
                true
            }
            Expression::Value { .. } => true,
            Expression::Unary {
                op: Op::BitNot, x, ..
            } if x.width() == width => x.gather_reads_in_window_inner(hi, lo, out),
            Expression::Binary {
                x,
                op: Op::BitAnd | Op::BitOr | Op::BitXor | Op::BitXnor,
                y,
                ..
            } if x.width() == width && y.width() == width => {
                x.gather_reads_in_window_inner(hi, lo, out)
                    && y.gather_reads_in_window_inner(hi, lo, out)
            }
            // The zero extension of a cast reads nothing, and a sign extension
            // reads the top bit of the operand.
            Expression::Resize { x, sign_extend, .. } => {
                let xw = x.width();
                if lo >= xw && !*sign_extend {
                    true
                } else if xw == 0 {
                    false
                } else {
                    x.gather_reads_in_window_inner(hi.min(xw - 1), lo.min(xw - 1), out)
                }
            }
            Expression::Ternary {
                cond,
                true_expr,
                false_expr,
                ..
            } if true_expr.width() == width && false_expr.width() == width => {
                cond.gather_reads_with_ranges(out);
                true_expr.gather_reads_in_window_inner(hi, lo, out)
                    && false_expr.gather_reads_in_window_inner(hi, lo, out)
            }
            Expression::Concatenation { elements, .. } => {
                let total: usize = elements.iter().map(|(_, r, w)| r * w).sum();
                if total != width {
                    return false;
                }
                // Elements are most-significant first.
                let mut top = width;
                for (expr, repeat, w) in elements {
                    for _ in 0..*repeat {
                        let bottom = top - w;
                        if expr.width() != *w {
                            return false;
                        }
                        if bottom < top
                            && bottom <= hi
                            && lo < top
                            && !expr.gather_reads_in_window_inner(
                                hi.min(top - 1) - bottom,
                                lo.max(bottom) - bottom,
                                out,
                            )
                        {
                            return false;
                        }
                        top = bottom;
                    }
                }
                true
            }
            _ => false,
        }
    }

    /// Like `gather_variable_offsets` but each read carries its static bit
    /// range when known (`Some((msb, lsb))` from a constant bit select),
    /// `None` for full-width or runtime-determined reads.
    pub fn gather_reads_with_ranges(&self, out: &mut Vec<(VarOffset, Option<(usize, usize)>)>) {
        match self {
            Expression::HierVariable(_) => {
                unreachable!("hierarchical reference must be resolved by resolve_hier_refs first")
            }
            Expression::Variable {
                var_offset,
                select,
                dynamic_select,
                ..
            } => {
                if let Some(dyn_sel) = dynamic_select {
                    out.push((*var_offset, None));
                    dyn_sel.index_expr.gather_reads_with_ranges(out);
                } else {
                    out.push((*var_offset, *select));
                }
            }
            Expression::Value { .. } => (),
            // A truncation reads only the bits it keeps.
            Expression::Resize { x, width, .. }
                if *width > 0
                    && *width < x.width()
                    && x.gather_reads_in_window(width - 1, 0, out) => {}
            Expression::Unary { x, .. } | Expression::Resize { x, .. } => {
                x.gather_reads_with_ranges(out)
            }
            Expression::StringBytes {
                x, dynamic_select, ..
            } => {
                x.gather_reads_with_ranges(out);
                if let Some(d) = dynamic_select {
                    d.index_expr.gather_reads_with_ranges(out);
                }
            }
            Expression::String { op, .. } => {
                for x in op.children() {
                    x.gather_reads_with_ranges(out);
                }
            }
            Expression::Binary { x, y, .. } => {
                x.gather_reads_with_ranges(out);
                y.gather_reads_with_ranges(out);
            }
            Expression::Concatenation { elements, .. } => {
                for (expr, _, _) in elements {
                    expr.gather_reads_with_ranges(out);
                }
            }
            Expression::Ternary {
                cond,
                true_expr,
                false_expr,
                ..
            } => {
                cond.gather_reads_with_ranges(out);
                true_expr.gather_reads_with_ranges(out);
                false_expr.gather_reads_with_ranges(out);
            }
            Expression::DynamicVariable {
                base_offset,
                stride,
                index_expr,
                num_elements,
                dynamic_select,
                ..
            } => {
                index_expr.gather_reads_with_ranges(out);
                if let Some(dyn_sel) = dynamic_select {
                    dyn_sel.index_expr.gather_reads_with_ranges(out);
                }
                // Base + last encoding, as in `gather_variable_offsets`.
                out.push((*base_offset, None));
                if *num_elements > 1 {
                    let last_offset = VarOffset::new(
                        base_offset.is_ff(),
                        base_offset.raw() + *stride * (*num_elements as isize - 1),
                    );
                    out.push((last_offset, None));
                }
            }
        }
    }

    /// Same as `gather_variable_offsets` but fully expands DynamicVariable
    /// reads to every element offset. Used by dead-store elimination
    /// (`dup_assign_dce`) so a runtime-indexed read keeps every element it
    /// could touch alive. Not used by `analyze_dependency` (which keeps the
    /// O(N²)-avoiding base+last encoding).
    ///
    /// `fold` names the arrays too large to expand element by element; both
    /// their dynamic accesses and static element reads come out as the array
    /// base instead, so the caller's offset map still sees them alias.  See
    /// [`BigArrayFold`].
    pub fn gather_variable_offsets_expanded(
        &self,
        fold: &BigArrayFold,
        inputs: &mut Vec<VarOffset>,
    ) {
        match self {
            Expression::HierVariable(_) => {
                unreachable!("hierarchical reference must be resolved by resolve_hier_refs first")
            }
            Expression::Variable {
                var_offset,
                dynamic_select,
                ..
            } => {
                inputs.push(fold.canon(*var_offset));
                if let Some(dyn_sel) = dynamic_select {
                    dyn_sel
                        .index_expr
                        .gather_variable_offsets_expanded(fold, inputs);
                }
            }
            Expression::Value { .. } => (),
            Expression::Unary { x, .. } | Expression::Resize { x, .. } => {
                x.gather_variable_offsets_expanded(fold, inputs)
            }
            Expression::StringBytes {
                x, dynamic_select, ..
            } => {
                x.gather_variable_offsets_expanded(fold, inputs);
                if let Some(d) = dynamic_select {
                    d.index_expr.gather_variable_offsets_expanded(fold, inputs);
                }
            }
            Expression::String { op, .. } => {
                for x in op.children() {
                    x.gather_variable_offsets_expanded(fold, inputs);
                }
            }
            Expression::Binary { x, y, .. } => {
                x.gather_variable_offsets_expanded(fold, inputs);
                y.gather_variable_offsets_expanded(fold, inputs);
            }
            Expression::Concatenation { elements, .. } => {
                for (expr, _, _) in elements {
                    expr.gather_variable_offsets_expanded(fold, inputs);
                }
            }
            Expression::Ternary {
                cond,
                true_expr,
                false_expr,
                ..
            } => {
                cond.gather_variable_offsets_expanded(fold, inputs);
                true_expr.gather_variable_offsets_expanded(fold, inputs);
                false_expr.gather_variable_offsets_expanded(fold, inputs);
            }
            Expression::DynamicVariable {
                base_offset,
                stride,
                index_expr,
                num_elements,
                dynamic_select,
                ..
            } => {
                index_expr.gather_variable_offsets_expanded(fold, inputs);
                if let Some(dyn_sel) = dynamic_select {
                    dyn_sel
                        .index_expr
                        .gather_variable_offsets_expanded(fold, inputs);
                }
                // A folded array names its base once; every static element
                // access canonicalises to that same offset above, so the
                // aliasing the expansion existed to expose survives.
                if fold.covers(*base_offset) {
                    inputs.push(*base_offset);
                    return;
                }
                for i in 0..*num_elements {
                    let off = VarOffset::new(
                        base_offset.is_ff(),
                        base_offset.raw() + *stride * (i as isize),
                    );
                    inputs.push(off);
                }
            }
        }
    }

    /// True when this expression reads `off`, a dynamic array access whose
    /// span reaches it included.
    ///
    /// Same answer as scanning `gather_variable_offsets_expanded`, but it asks
    /// each dynamic read whether its span contains `off` rather than listing
    /// every element the read can reach, so the work is proportional to the
    /// expression instead of to the array.
    pub fn reads_offset(&self, off: VarOffset) -> bool {
        let mut ranges: Vec<(bool, isize, isize, usize)> = Vec::new();
        self.gather_dynamic_read_ranges(&mut ranges);
        if dynamic_ranges_contain(&ranges, off) {
            return true;
        }
        // Everything else — plain reads, index sub-expressions, and the
        // base/last summary of an array the ranges above already cover.
        let mut offs: Vec<VarOffset> = Vec::new();
        self.gather_variable_offsets(&mut offs);
        offs.contains(&off)
    }

    /// Record every dynamically-indexed array this expression reaches, so
    /// [`BigArrayFold`] can decide which are large enough to fold.
    pub fn collect_big_arrays(&self, fold: &mut BigArrayFold) {
        match self {
            Expression::HierVariable(_) | Expression::Value { .. } => (),
            Expression::Variable { dynamic_select, .. } => {
                if let Some(dyn_sel) = dynamic_select {
                    dyn_sel.index_expr.collect_big_arrays(fold);
                }
            }
            Expression::Unary { x, .. } | Expression::Resize { x, .. } => {
                x.collect_big_arrays(fold)
            }
            Expression::StringBytes {
                x, dynamic_select, ..
            } => {
                x.collect_big_arrays(fold);
                if let Some(d) = dynamic_select {
                    d.index_expr.collect_big_arrays(fold);
                }
            }
            Expression::String { op, .. } => {
                for x in op.children() {
                    x.collect_big_arrays(fold);
                }
            }
            Expression::Binary { x, y, .. } => {
                x.collect_big_arrays(fold);
                y.collect_big_arrays(fold);
            }
            Expression::Concatenation { elements, .. } => {
                for (expr, _, _) in elements {
                    expr.collect_big_arrays(fold);
                }
            }
            Expression::Ternary {
                cond,
                true_expr,
                false_expr,
                ..
            } => {
                cond.collect_big_arrays(fold);
                true_expr.collect_big_arrays(fold);
                false_expr.collect_big_arrays(fold);
            }
            Expression::DynamicVariable {
                base_offset,
                stride,
                index_expr,
                num_elements,
                dynamic_select,
                ..
            } => {
                index_expr.collect_big_arrays(fold);
                if let Some(dyn_sel) = dynamic_select {
                    dyn_sel.index_expr.collect_big_arrays(fold);
                }
                fold.record(*base_offset, *stride, *num_elements);
            }
        }
    }

    /// Read-side `DynamicVariable` accesses recorded as
    /// `(is_ff, base_raw, stride, num_elements)` ranges instead of expanding to
    /// every element.  Lets DCE commit a pending write covered by a dynamic
    /// read in O(pending) per range, avoiding the O(num_elements) blow-up of
    /// `gather_variable_offsets_expanded` for large arrays.  Only the index
    /// sub-expressions (themselves reads) recurse; the array access is the
    /// range.
    pub fn gather_dynamic_read_ranges(&self, ranges: &mut Vec<(bool, isize, isize, usize)>) {
        match self {
            Expression::HierVariable(_) => {
                unreachable!("hierarchical reference must be resolved by resolve_hier_refs first")
            }
            Expression::Variable { dynamic_select, .. } => {
                if let Some(dyn_sel) = dynamic_select {
                    dyn_sel.index_expr.gather_dynamic_read_ranges(ranges);
                }
            }
            Expression::Value { .. } => (),
            Expression::Unary { x, .. } | Expression::Resize { x, .. } => {
                x.gather_dynamic_read_ranges(ranges)
            }
            Expression::StringBytes {
                x, dynamic_select, ..
            } => {
                x.gather_dynamic_read_ranges(ranges);
                if let Some(d) = dynamic_select {
                    d.index_expr.gather_dynamic_read_ranges(ranges);
                }
            }
            Expression::String { op, .. } => {
                for x in op.children() {
                    x.gather_dynamic_read_ranges(ranges);
                }
            }
            Expression::Binary { x, y, .. } => {
                x.gather_dynamic_read_ranges(ranges);
                y.gather_dynamic_read_ranges(ranges);
            }
            Expression::Concatenation { elements, .. } => {
                for (expr, _, _) in elements {
                    expr.gather_dynamic_read_ranges(ranges);
                }
            }
            Expression::Ternary {
                cond,
                true_expr,
                false_expr,
                ..
            } => {
                cond.gather_dynamic_read_ranges(ranges);
                true_expr.gather_dynamic_read_ranges(ranges);
                false_expr.gather_dynamic_read_ranges(ranges);
            }
            Expression::DynamicVariable {
                base_offset,
                stride,
                index_expr,
                num_elements,
                dynamic_select,
                ..
            } => {
                index_expr.gather_dynamic_read_ranges(ranges);
                if let Some(dyn_sel) = dynamic_select {
                    dyn_sel.index_expr.gather_dynamic_read_ranges(ranges);
                }
                ranges.push((
                    base_offset.is_ff(),
                    base_offset.raw(),
                    *stride,
                    *num_elements,
                ));
            }
        }
    }
}

/// Whether `off` is an element of one of `ranges`, as recorded by
/// `gather_dynamic_read_ranges`.
pub fn dynamic_ranges_contain(ranges: &[(bool, isize, isize, usize)], off: VarOffset) -> bool {
    let raw = off.raw();
    ranges.iter().any(|&(is_ff, base, stride, num_elements)| {
        is_ff == off.is_ff()
            && stride > 0
            && raw >= base
            && raw < base.saturating_add(stride.saturating_mul(num_elements as isize))
            && (raw - base) % stride == 0
    })
}

/// One read gathered by `gather_reads_expanded_ranged`:
/// `(offset, static bit range when known, native byte span of the read)`.
pub type RangedRead = (VarOffset, Option<(usize, usize)>, usize);

/// Read-expansion cap for `gather_reads_expanded_ranged`.
pub const READ_EXPAND_CAP_BYTES: usize = (1 << 20) * 8;

/// The bits a sequential block writes, per offset.  A read of bits the block
/// writes itself stays internal; a read of any bit only other statements
/// write makes the variable an input, so the block is ordered after them.
/// Coverage ignores order within the block.
///
/// Per offset: `None` when some write covers the whole variable, otherwise
/// the written bits as sorted, merged, disjoint `(lo, hi)` spans.
struct BlockWrites(crate::HashMap<VarOffset, Option<Vec<(usize, usize)>>>);

impl BlockWrites {
    fn of(body: &[Statement]) -> Self {
        let mut outs = vec![];
        for s in body {
            crate::ir::analysis::access::gather_bit_aware_outputs(s, &mut outs);
        }
        let mut map: crate::HashMap<VarOffset, Option<Vec<(usize, usize)>>> =
            crate::HashMap::default();
        for (off, range) in outs {
            let e = map.entry(off).or_insert_with(|| Some(Vec::new()));
            match (e.as_mut(), range) {
                (Some(v), Some((h, l))) => v.push((l, h)),
                _ => *e = None,
            }
        }
        for spans in map.values_mut().flatten() {
            spans.sort_unstable();
            let mut merged: Vec<(usize, usize)> = Vec::with_capacity(spans.len());
            for &(l, h) in spans.iter() {
                match merged.last_mut() {
                    Some(last) if l <= last.1.saturating_add(1) => last.1 = last.1.max(h),
                    _ => merged.push((l, h)),
                }
            }
            *spans = merged;
        }
        BlockWrites(map)
    }

    fn covers(&self, off: VarOffset, read: BitRange) -> bool {
        let Some(writes) = self.0.get(&off) else {
            return false;
        };
        let Some(spans) = writes else {
            return true;
        };
        let Some((hi, lo)) = read else {
            return false;
        };
        let i = spans.partition_point(|&(l, _)| l <= lo);
        i > 0 && spans[i - 1].1 >= hi
    }
}
