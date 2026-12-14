use std::collections::{BTreeSet, HashMap, HashSet};

use veryl_analyzer::ir::{self as air, Statement};

use crate::conv::arith;
use crate::conv::expression::{
    emit_cube, emit_sop_bit, minimize_sop_cubes, reduce_and, reduce_or, synth_function_call_stmt,
    synthesize_expr, try_constant,
};
use crate::conv::ram;
use crate::conv::{CondTerm, ConvContext};
use crate::ir::{CellKind, NET_CONST0, NET_CONST1, NetId, RamWritePort};
use crate::synthesizer_error::{SynthesizerError, UnsupportedKind};

pub(crate) fn process_statements(
    ctx: &mut ConvContext,
    stmts: &[Statement],
    current: &mut HashMap<air::VarId, Vec<NetId>>,
) -> Result<(), SynthesizerError> {
    for stmt in stmts {
        process_statement(ctx, stmt, current)?;
    }
    Ok(())
}

/// A pattern item may supply a complete row. Evaluate each item once at
/// its full width, then distribute the sampled nets in row-major order.
fn assign_array(
    ctx: &mut ConvContext,
    dst: &air::AssignDestination,
    expr: &air::Expression,
    current: &mut HashMap<air::VarId, Vec<NetId>>,
) -> Result<(), SynthesizerError> {
    let ty = &dst.comptime.r#type;
    let items = veryl_analyzer::conv::utils::eval_array_literal(
        &mut ctx.eval_ctx,
        Some(&ty.array),
        Some(ty.width()),
        &mut expr.clone(),
    )
    .map_err(|_| SynthesizerError::unknown_width("array assignment", &dst.token))?;
    let mut writes = Vec::new();
    let mut sample = |element: air::AssignDestination, value: &air::Expression| {
        let width = dst_slice_width(ctx, &element)?;
        let row = &element.comptime.r#type.array;
        let total = row
            .total()
            .and_then(|n| n.checked_mul(width))
            .ok_or_else(|| SynthesizerError::unknown_width("array row", &dst.token))?;
        let bits = synthesize_expr(ctx, value, current, total)?;
        if row.is_empty() {
            writes.push((element, bits));
        } else if width != 0 {
            for (i, bits) in bits.chunks_exact(width).enumerate() {
                let mut scalar = element.clone();
                scalar.index.append(&air::VarIndex::from_index(i, row));
                scalar.comptime.r#type.array.clear();
                writes.push((scalar, bits.to_vec()));
            }
        }
        Ok::<_, SynthesizerError>(())
    };
    if let Some(items) = items {
        for item in items {
            let mut element = dst.clone();
            element.index.append(&item.to_var_index());
            element.comptime.r#type.array.drain(..item.index.len());
            sample(element, &item.expr)?;
        }
    } else {
        sample(dst.clone(), expr)?;
    }
    for (element, bits) in writes {
        write_to_dst(ctx, &element, &bits, current)?;
    }
    Ok(())
}

fn process_statement(
    ctx: &mut ConvContext,
    stmt: &Statement,
    current: &mut HashMap<air::VarId, Vec<NetId>>,
) -> Result<(), SynthesizerError> {
    match stmt {
        Statement::Assign(a) => {
            // Byte-write-enable fold: record a masked RMW as one masked write
            // port (see `ram::match_masked_write`), not a write + retention read.
            if a.dst.len() == 1 && ctx.ram_vars.contains_key(&a.dst[0].id) {
                let dst = &a.dst[0];
                if let Some((d_expr, m_expr)) = ram::match_masked_write(dst.id, &dst.index, &a.expr)
                {
                    return record_masked_ram_write(ctx, dst, d_expr, m_expr, current);
                }
            }
            if a.dst.len() > 1 {
                // Concat-LHS `{d, e, ...} = a` — slice MSB-first so dst[0]
                // gets the high bits.
                let mut widths: Vec<usize> = Vec::with_capacity(a.dst.len());
                for dst in &a.dst {
                    widths.push(dst_slice_width(ctx, dst)?);
                }
                let total: usize = widths.iter().sum();
                if total == 0 {
                    return Ok(());
                }
                let src = synthesize_expr(ctx, &a.expr, current, total)?;
                let mut lo = 0;
                for (dst, w) in a.dst.iter().zip(widths.iter()).rev() {
                    let slice = src[lo..lo + w].to_vec();
                    write_to_dst(ctx, dst, &slice, current)?;
                    lo += w;
                }
                return Ok(());
            }
            if a.dst.is_empty() {
                return Ok(());
            }
            let dst = &a.dst[0];
            let ty = &dst.comptime.r#type;
            if ty.is_array()
                && (matches!(a.expr, air::Expression::ArrayLiteral(..))
                    || (!dst.index.indices.is_empty() && dst.select.is_empty()))
            {
                return assign_array(ctx, dst, &a.expr, current);
            }
            let slice_width = dst_slice_width(ctx, dst)?;
            if slice_width == 0 {
                return Ok(());
            }
            let src = synthesize_expr(ctx, &a.expr, current, slice_width)?;
            write_to_dst(ctx, dst, &src, current)?;
            Ok(())
        }
        Statement::If(ifst) => {
            if try_fold_case_like(ctx, ifst, current)? {
                return Ok(());
            }
            let cond = synthesize_expr(ctx, &ifst.cond, current, 1)?[0];
            let mut true_branch = current.clone();
            // Thread the condition so a RAM write inside takes it as its
            // write-enable; pop before `?` to keep the stack balanced on error.
            ctx.cond_stack.push(CondTerm::Pos(cond));
            let r = process_statements(ctx, &ifst.true_side, &mut true_branch);
            ctx.cond_stack.pop();
            r?;
            let mut false_branch = current.clone();
            ctx.cond_stack.push(CondTerm::Neg(cond));
            let r = process_statements(ctx, &ifst.false_side, &mut false_branch);
            ctx.cond_stack.pop();
            r?;
            merge_branches(ctx, cond, current, &true_branch, &false_branch);
            Ok(())
        }
        Statement::Case(c) => {
            // Direct SOP path; fall back to lower-then-mux2 when the arm
            // pattern isn't recognizable.
            if let Some(chain) = case_chain_from_case_statement(c)
                && synth_case_chain(ctx, &chain, current)?
            {
                return Ok(());
            }
            let lowered = c.lower_to_nested_if();
            process_statements(ctx, &lowered, current)
        }
        Statement::IfReset(_) => Err(SynthesizerError::internal(
            "nested if_reset reached synthesizer",
        )),
        Statement::For(fs) => Err(SynthesizerError::unsupported(
            UnsupportedKind::ForStatement,
            &fs.token,
        )),
        // $display / $finish etc have no gate-level effect.
        Statement::SystemFunctionCall(_) => Ok(()),
        Statement::FunctionCall(call) => synth_function_call_stmt(ctx, call, current),
        Statement::TbMethodCall(_) => Err(SynthesizerError::internal(
            "testbench method call reached synthesizer",
        )),
        Statement::Break => Err(SynthesizerError::internal(
            "break statement reached synthesizer",
        )),
        Statement::Unsupported(_) | Statement::Null => Ok(()),
    }
}

/// Records a dynamic RAM write as a macro write port: `addr` from the index,
/// `data` from the synthesized source, `enable` from the branch path (see
/// [`current_write_enable`]).
fn record_ram_write(
    ctx: &mut ConvContext,
    dst: &air::AssignDestination,
    src: &[NetId],
    current: &mut HashMap<air::VarId, Vec<NetId>>,
) -> Result<(), SynthesizerError> {
    let cand = ctx.ram_vars[&dst.id];
    let idx_expr =
        dst.index.indices.first().ok_or_else(|| {
            SynthesizerError::internal(format!("RAM write {} has no index", dst.id))
        })?;
    let idx_bits = arith::index_bits_for(cand.depth);
    let addr = synthesize_expr(ctx, idx_expr, current, idx_bits)?;
    let mut data = src.to_vec();
    data.resize(cand.width, NET_CONST0);
    let enable = current_write_enable(ctx);
    if let Some(builder) = ctx.ram_builders.get_mut(&dst.id) {
        builder.writes.push(RamWritePort {
            addr,
            data,
            enable,
            mask: None,
        });
    }
    Ok(())
}

/// Records a masked RAM write as a single port carrying byte-enable `mask`; only
/// `d`/`m` are synthesized, the retention read folds into the mask. Detection is
/// [`ram::match_masked_write`], shared with port counting.
fn record_masked_ram_write(
    ctx: &mut ConvContext,
    dst: &air::AssignDestination,
    d_expr: &air::Expression,
    m_expr: &air::Expression,
    current: &mut HashMap<air::VarId, Vec<NetId>>,
) -> Result<(), SynthesizerError> {
    let cand = ctx.ram_vars[&dst.id];
    let idx_expr =
        dst.index.indices.first().ok_or_else(|| {
            SynthesizerError::internal(format!("RAM write {} has no index", dst.id))
        })?;
    let idx_bits = arith::index_bits_for(cand.depth);
    let addr = synthesize_expr(ctx, idx_expr, current, idx_bits)?;
    let mut data = synthesize_expr(ctx, d_expr, current, cand.width)?;
    data.resize(cand.width, NET_CONST0);
    let mut mask = synthesize_expr(ctx, m_expr, current, cand.width)?;
    mask.resize(cand.width, NET_CONST0);
    let enable = current_write_enable(ctx);
    if let Some(builder) = ctx.ram_builders.get_mut(&dst.id) {
        builder.writes.push(RamWritePort {
            addr,
            data,
            enable,
            mask: Some(mask),
        });
    }
    Ok(())
}

/// Records one lane of a byte/bit-masked RAM write, whose destination is a
/// compile-time-constant sub-word `mem[addr][lo..=hi]`. Lanes at one address
/// accumulate into a single masked port. Each bit takes `data` = the lane value
/// and `mask` = the lane's write condition; bits no lane writes keep mask 0
/// (held). The full condition (outer `ce`, lane `we[i]`) rides in the mask, so
/// the port `enable` stays high.
///
/// Lanes are grouped by their synthesized address nets, so two lanes only merge
/// when they resolve to the *same* address — a lane whose index was reassigned
/// earlier in the block gets its own port, exactly as the whole-word path would.
///
/// A bit two lanes both write is resolved with a priority mux matching SV
/// non-blocking last-write-wins: the later lane's value takes the bit where its
/// condition holds, else the earlier lane's; the conditions OR into the mask.
/// The common byte/bit-writable RAM has disjoint lanes, so that path is unused
/// and each bit is written exactly once with no extra gate.
fn record_subword_ram_write(
    ctx: &mut ConvContext,
    dst: &air::AssignDestination,
    src: &[NetId],
    current: &mut HashMap<air::VarId, Vec<NetId>>,
) -> Result<(), SynthesizerError> {
    let cand = ctx.ram_vars[&dst.id];
    let (lo, hi) = const_subword_range(ctx, dst)?;
    let idx_expr =
        dst.index.indices.first().ok_or_else(|| {
            SynthesizerError::internal(format!("RAM write {} has no index", dst.id))
        })?;
    let idx_bits = arith::index_bits_for(cand.depth);
    let addr = synthesize_expr(ctx, idx_expr, current, idx_bits)?;
    let enable = current_write_enable(ctx);
    let width = cand.width;

    // Get (or create) the port for this exact address and snapshot the bits this
    // lane touches (aligned with `src`, `None` for any out-of-range bit) so the
    // merge below can build muxes without holding the builder borrow.
    let (port_idx, old): (usize, Vec<Option<(NetId, NetId)>>) = {
        let Some(builder) = ctx.ram_builders.get_mut(&dst.id) else {
            return Ok(());
        };
        let idx = match builder.subword_ports.get(&addr) {
            Some(&idx) => idx,
            None => {
                let idx = builder.writes.len();
                builder.subword_ports.insert(addr.clone(), idx);
                builder.writes.push(RamWritePort {
                    addr,
                    data: vec![NET_CONST0; width],
                    enable: NET_CONST1,
                    mask: Some(vec![NET_CONST0; width]),
                });
                idx
            }
        };
        let port = &builder.writes[idx];
        let mask = port.mask.as_ref().expect("sub-word port carries a mask");
        let snap = (0..src.len())
            .map(|k| {
                let bit = lo + k;
                (bit <= hi && bit < width).then(|| (port.data[bit], mask[bit]))
            })
            .collect();
        (idx, snap)
    };

    let mut merged: Vec<(usize, NetId, NetId)> = Vec::with_capacity(old.len());
    for (k, slot) in old.iter().enumerate() {
        let Some((old_data, old_mask)) = *slot else {
            continue;
        };
        let bit = lo + k;
        let bit_net = src[k];
        let (data, mask) = if old_mask == NET_CONST0 {
            // First (or only) lane to write this bit.
            (bit_net, enable)
        } else {
            // `enable ? bit_net : old_data` — later lane wins where it fires.
            let data = ctx.add_cell(CellKind::Mux2, vec![enable, old_data, bit_net]);
            (data, or_nets(ctx, old_mask, enable))
        };
        merged.push((bit, data, mask));
    }

    if let Some(builder) = ctx.ram_builders.get_mut(&dst.id) {
        let port = &mut builder.writes[port_idx];
        let mask = port.mask.as_mut().expect("sub-word port carries a mask");
        for (bit, data, m) in merged {
            port.data[bit] = data;
            mask[bit] = m;
        }
    }
    Ok(())
}

/// The constant bit range `[lo, hi]` within the addressed word that a sub-word
/// RAM destination `mem[addr][sel]` writes. Errors on a dynamic select (which
/// `ram::is_dynamic_const_subword` already excludes from inference). Mirrors
/// `write_to_dst`'s static-select arm, folding the `part_select` member offset
/// into the returned range instead of tracking it separately.
fn const_subword_range(
    ctx: &mut ConvContext,
    dst: &air::AssignDestination,
) -> Result<(usize, usize), SynthesizerError> {
    let scalar_width = ctx
        .variables
        .get(&dst.id)
        .map(|s| s.scalar_width)
        .ok_or_else(|| SynthesizerError::internal(format!("unknown RAM target {}", dst.id)))?;
    let (member_offset, member_width) = match &dst.comptime.part_select {
        Some(ps) => {
            let offset: usize = ps.part_select.iter().map(|p| p.pos).sum();
            let width = ps
                .part_select
                .last()
                .and_then(|p| p.r#type.total_width())
                .unwrap_or(scalar_width);
            (offset, width)
        }
        None => (0, scalar_width),
    };
    // A non-empty select is already in whole-variable coordinates.
    let (lo, hi) = if dst.select.is_empty() {
        (member_offset, member_offset + member_width - 1)
    } else if dst.select.is_const() {
        let (hi, lo) = dst
            .select
            .eval_value(&mut ctx.eval_ctx, &dst.comptime.r#type, false)
            .ok_or_else(|| {
                SynthesizerError::dynamic_select(format!("dst {}", dst.id), &dst.token)
            })?;
        (lo, hi)
    } else {
        return Err(SynthesizerError::dynamic_select(
            format!("dst {}", dst.id),
            &dst.token,
        ));
    };
    Ok((lo, hi))
}

/// AND of every enclosing branch condition (`Neg` negated). Constants fold, so
/// an unconditional write stays tied high with no gate.
fn current_write_enable(ctx: &mut ConvContext) -> NetId {
    let terms = ctx.cond_stack.clone();
    let mut acc = NET_CONST1;
    for term in terms {
        let net = match term {
            CondTerm::Pos(n) => n,
            CondTerm::Neg(n) => match n {
                NET_CONST1 => NET_CONST0,
                NET_CONST0 => NET_CONST1,
                _ => ctx.add_cell(CellKind::Not, vec![n]),
            },
        };
        acc = and_nets(ctx, acc, net);
    }
    acc
}

/// `a & b` with constant folding (so a single-condition enable adds no gate).
fn and_nets(ctx: &mut ConvContext, a: NetId, b: NetId) -> NetId {
    if a == NET_CONST0 || b == NET_CONST0 {
        NET_CONST0
    } else if a == NET_CONST1 {
        b
    } else if b == NET_CONST1 {
        a
    } else {
        ctx.add_cell(CellKind::And2, vec![a, b])
    }
}

/// `a | b` with constant folding — the mask combiner for overlapping sub-word
/// write lanes (a bit is written if either lane's condition holds).
fn or_nets(ctx: &mut ConvContext, a: NetId, b: NetId) -> NetId {
    if a == NET_CONST1 || b == NET_CONST1 {
        NET_CONST1
    } else if a == NET_CONST0 {
        b
    } else if b == NET_CONST0 {
        a
    } else {
        ctx.add_cell(CellKind::Or2, vec![a, b])
    }
}

/// The index/select machinery addresses a single element, so `arr = expr`
/// has to be handled as one flat write instead.
fn is_whole_array_dst(
    dst: &air::AssignDestination,
    scalar_width: usize,
    total_width: usize,
) -> bool {
    dst.index.indices.is_empty()
        && dst.select.is_empty()
        && dst.comptime.part_select.is_none()
        && total_width > scalar_width
}

/// Computes how many source bits an `AssignDestination` consumes. Purely
/// structural — doesn't allocate any cells. `write_to_dst` produces the
/// dynamic-index/select nets later.
pub(crate) fn dst_slice_width(
    ctx: &mut ConvContext,
    dst: &air::AssignDestination,
) -> Result<usize, SynthesizerError> {
    let (scalar_width, total_width) = ctx
        .variables
        .get(&dst.id)
        .map(|s| (s.scalar_width, s.width))
        .ok_or_else(|| SynthesizerError::internal(format!("unknown assign target {}", dst.id)))?;
    let member_width = match &dst.comptime.part_select {
        Some(ps) => ps
            .part_select
            .last()
            .and_then(|p| p.r#type.total_width())
            .unwrap_or(scalar_width),
        None => scalar_width,
    };

    if dst.select.is_empty() {
        if is_whole_array_dst(dst, scalar_width, total_width) {
            return Ok(total_width);
        }
        Ok(member_width)
    } else if dst.select.is_const() {
        let (hi, lo) = dst
            .select
            .eval_value(&mut ctx.eval_ctx, &dst.comptime.r#type, false)
            .ok_or_else(|| {
                SynthesizerError::dynamic_select(format!("dst {}", dst.id), &dst.token)
            })?;
        Ok(hi + 1 - lo)
    } else if dst.select.is_range() {
        // Non-const range — endpoints must be constant to derive a fixed width.
        Err(SynthesizerError::unsupported(
            UnsupportedKind::DynamicRangeSelect {
                what: format!("dst {}", dst.id),
            },
            &dst.token,
        ))
    } else {
        // Dynamic single-bit select `a[idx] = ...`.
        Ok(1)
    }
}

/// Writes `src` (already sized to `dst_slice_width(dst)`) into `current`'s
/// entry for `dst.id`. Handles static / dynamic array index, static range /
/// dynamic single-bit select, and struct-member part_select by flattening
/// both dimensions into per-bit target positions with optional match nets.
/// Shared by single-dst Assign, concat-LHS, and inst-output wiring.
pub(crate) fn write_to_dst(
    ctx: &mut ConvContext,
    dst: &air::AssignDestination,
    src: &[NetId],
    current: &mut HashMap<air::VarId, Vec<NetId>>,
) -> Result<(), SynthesizerError> {
    // RAM-inferred arrays don't materialise per-element decode/mux. A whole-word
    // `mem[addr] = data` becomes the macro's write port; a constant sub-word
    // `mem[addr][lane] = data` becomes a byte/bit lane of a masked port.
    if ctx.ram_vars.contains_key(&dst.id) {
        if dst.select.is_empty() && dst.comptime.part_select.is_none() {
            return record_ram_write(ctx, dst, src, current);
        }
        return record_subword_ram_write(ctx, dst, src, current);
    }
    let (total_width, scalar_width, shape) = {
        let slot = ctx.variables.get(&dst.id).ok_or_else(|| {
            SynthesizerError::internal(format!("unknown assign target {}", dst.id))
        })?;
        (slot.width, slot.scalar_width, slot.shape.clone())
    };
    if total_width == 0 {
        return Ok(());
    }

    let (member_offset, member_width) = match &dst.comptime.part_select {
        Some(ps) => {
            let offset: usize = ps.part_select.iter().map(|p| p.pos).sum();
            let width = ps
                .part_select
                .last()
                .and_then(|p| p.r#type.total_width())
                .unwrap_or(scalar_width);
            (offset, width)
        }
        None => (0, scalar_width),
    };

    if is_whole_array_dst(dst, scalar_width, total_width) {
        let var_current = current.entry(dst.id).or_insert_with(|| {
            ctx.variables
                .get(&dst.id)
                .map(|s| s.nets.clone())
                .unwrap_or_default()
        });
        for (bit, &net) in src.iter().enumerate().take(var_current.len()) {
            var_current[bit] = net;
        }
        return Ok(());
    }

    enum SelectKind {
        Static { lo: usize, hi: usize },
        DynamicSingle { idx_nets: Vec<NetId> },
    }
    let select_kind = if dst.select.is_empty() {
        SelectKind::Static {
            lo: 0,
            hi: member_width - 1,
        }
    } else if dst.select.is_const() && !dst.select.is_range() {
        let (hi, lo) = dst
            .select
            .eval_value(&mut ctx.eval_ctx, &dst.comptime.r#type, false)
            .ok_or_else(|| {
                SynthesizerError::dynamic_select(format!("dst {}", dst.id), &dst.token)
            })?;
        SelectKind::Static { lo, hi }
    } else if dst.select.is_range() {
        if !dst.select.is_const() {
            return Err(SynthesizerError::unsupported(
                UnsupportedKind::DynamicRangeSelect {
                    what: format!("dst {}", dst.id),
                },
                &dst.token,
            ));
        }
        if let Some((_, end)) = &dst.select.1
            && !end.comptime().is_const
        {
            return Err(SynthesizerError::unsupported(
                UnsupportedKind::DynamicRangeEnd {
                    what: format!("dst {}", dst.id),
                },
                &dst.token,
            ));
        }
        let (hi, lo) = dst
            .select
            .eval_value(&mut ctx.eval_ctx, &dst.comptime.r#type, false)
            .ok_or_else(|| {
                SynthesizerError::dynamic_select(format!("dst {}", dst.id), &dst.token)
            })?;
        SelectKind::Static { lo, hi }
    } else {
        if dst.select.0.len() != 1 {
            return Err(SynthesizerError::unsupported(
                UnsupportedKind::MultiDimDynamicSelect {
                    what: format!("dst {}", dst.id),
                },
                &dst.token,
            ));
        }
        // The index is rebased into whole-variable coordinates: truncating it
        // to the member width cancels a power-of-two offset but corrupts any
        // other.
        let idx_bits = arith::index_bits_for(member_offset + member_width);
        let idx_nets = synthesize_expr(ctx, &dst.select.0[0], current, idx_bits)?;
        SelectKind::DynamicSingle { idx_nets }
    };

    let slice_width = match &select_kind {
        SelectKind::Static { lo, hi } => hi + 1 - lo,
        SelectKind::DynamicSingle { .. } => 1,
    };

    enum IndexKind {
        Static(usize),
        Dynamic {
            idx_nets: Vec<NetId>,
            num_elements: usize,
        },
    }

    let index_kind = if dst.index.indices.is_empty() {
        IndexKind::Static(0)
    } else if dst.index.is_const() {
        let indices = dst.index.eval_value(&mut ctx.eval_ctx).ok_or_else(|| {
            SynthesizerError::dynamic_select(format!("dst index {}", dst.id), &dst.token)
        })?;
        let flat = shape.calc_index(&indices).ok_or_else(|| {
            SynthesizerError::internal(format!(
                "array index out of range for {} (shape dims {})",
                dst.id,
                shape.dims()
            ))
        })?;
        IndexKind::Static(flat * scalar_width)
    } else {
        if shape.dims() != 1 {
            return Err(SynthesizerError::unsupported(
                UnsupportedKind::DynamicMultiDimIndex {
                    what: format!("assign destination {}", dst.id),
                },
                &dst.token,
            ));
        }
        let num_elements = shape.total().unwrap_or(0);
        if num_elements == 0 {
            return Err(SynthesizerError::internal(format!(
                "zero-element array in assign dst {}",
                dst.id
            )));
        }
        let idx_bits = arith::index_bits_for(num_elements);
        let idx_nets = synthesize_expr(ctx, &dst.index.indices[0], current, idx_bits)?;
        IndexKind::Dynamic {
            idx_nets,
            num_elements,
        }
    };

    let var_current = current.entry(dst.id).or_insert_with(|| {
        ctx.variables
            .get(&dst.id)
            .map(|s| s.nets.clone())
            .unwrap_or_default()
    });

    // Flatten index/select into per-element and per-bit coordinates plus
    // optional dynamic match nets, then write `Mux(match, old, src_bit)` at
    // each target bit (or a direct overwrite for fully-static dsts).
    let (element_offsets, element_match): (Vec<usize>, Option<Vec<NetId>>) = match index_kind {
        IndexKind::Static(off) => (vec![off], None),
        IndexKind::Dynamic {
            idx_nets,
            num_elements,
        } => {
            let offsets: Vec<usize> = (0..num_elements).map(|k| k * scalar_width).collect();
            let matches: Vec<NetId> = (0..num_elements)
                .map(|k| arith::eq_const(ctx, &idx_nets, k))
                .collect();
            (offsets, Some(matches))
        }
    };
    let (bit_positions, bit_match): (Vec<usize>, Option<Vec<NetId>>) = match select_kind {
        SelectKind::Static { lo, hi } => {
            // The analyzer rebased a non-empty select into whole-variable
            // coordinates (`PartSelectPath::to_base_select`); adding the offset
            // again pushes the write past the end, where it is silently dropped.
            let base = if dst.select.is_empty() {
                member_offset
            } else {
                0
            };
            ((lo..=hi).map(|p| base + p).collect(), None)
        }
        SelectKind::DynamicSingle { idx_nets } => {
            let positions: Vec<usize> = (0..member_width).map(|b| member_offset + b).collect();
            let matches: Vec<NetId> = (0..member_width)
                .map(|b| arith::eq_const(ctx, &idx_nets, member_offset + b))
                .collect();
            (positions, Some(matches))
        }
    };

    for (i, &b) in bit_positions.iter().enumerate() {
        // DynamicSingle gives one bit_position per member bit (all potential
        // targets), so we iterate every entry and gate with bit_match[i].
        // Static maps src[i] → bit_positions[i] one-for-one, so we stop at
        // slice_width / src.len().
        let new_val = if bit_match.is_some() {
            *src.first().unwrap_or(&NET_CONST0)
        } else {
            if i >= slice_width || i >= src.len() {
                break;
            }
            src[i]
        };
        for (e, &offset) in element_offsets.iter().enumerate() {
            let target_bit = offset + b;
            if target_bit >= var_current.len() {
                continue;
            }
            let combined = match (element_match.as_ref(), bit_match.as_ref()) {
                (None, None) => None,
                (Some(em), None) => Some(em[e]),
                (None, Some(bm)) => Some(bm[i]),
                (Some(em), Some(bm)) => Some(ctx.add_cell(CellKind::And2, vec![em[e], bm[i]])),
            };
            var_current[target_bit] = match combined {
                None => new_val,
                Some(m) => {
                    let old = var_current[target_bit];
                    ctx.add_cell(CellKind::Mux2, vec![m, old, new_val])
                }
            };
        }
    }
    Ok(())
}

fn merge_branches(
    ctx: &mut ConvContext,
    cond: NetId,
    base: &mut HashMap<air::VarId, Vec<NetId>>,
    tbranch: &HashMap<air::VarId, Vec<NetId>>,
    fbranch: &HashMap<air::VarId, Vec<NetId>>,
) {
    let mut keys: HashSet<air::VarId> = HashSet::new();
    for k in tbranch.keys() {
        keys.insert(*k);
    }
    for k in fbranch.keys() {
        keys.insert(*k);
    }

    for key in keys {
        let base_nets = base.entry(key).or_insert_with(|| {
            ctx.variables
                .get(&key)
                .map(|s| s.nets.clone())
                .unwrap_or_default()
        });
        let t_nets = tbranch
            .get(&key)
            .cloned()
            .unwrap_or_else(|| base_nets.clone());
        let f_nets = fbranch
            .get(&key)
            .cloned()
            .unwrap_or_else(|| base_nets.clone());

        let width = base_nets.len().max(t_nets.len()).max(f_nets.len());
        let mut new_nets = Vec::with_capacity(width);
        for i in 0..width {
            let tn = *t_nets.get(i).unwrap_or(&NET_CONST0);
            let fn_ = *f_nets.get(i).unwrap_or(&NET_CONST0);
            if tn == fn_ {
                new_nets.push(tn);
            } else {
                new_nets.push(ctx.add_cell(CellKind::Mux2, vec![cond, fn_, tn]));
            }
        }
        *base_nets = new_nets;
    }
}

/// Rewrite an if-else-if chain of `sel == K_i` (or half-open range) arms
/// into shared match signals fed through sum-of-products, replacing the
/// generic per-bit Mux2 cascade. Arm bodies are synthesised into a local
/// scope so nested folds still work; vars an arm doesn't touch fall back
/// to their pre-If value. Returns `true` when the fold fires.
fn try_fold_case_like(
    ctx: &mut ConvContext,
    ifst: &air::IfStatement,
    current: &mut HashMap<air::VarId, Vec<NetId>>,
) -> Result<bool, SynthesizerError> {
    let Some(chain) = collect_case_chain(ifst) else {
        return Ok(false);
    };
    synth_case_chain(ctx, &chain, current)
}

/// Multi-pattern arms expand into multiple chain arms sharing the same
/// body — case-equality means at most one pattern matches per scrutinee
/// value, so splitting preserves first-match-wins.
fn case_chain_from_case_statement(c: &air::CaseStatement) -> Option<CaseChain<'_>> {
    if c.arms.is_empty() {
        return None;
    }
    let mut arms = Vec::with_capacity(c.arms.len());
    for arm in &c.arms {
        for pat in &arm.patterns {
            let cond = arm_cond_from_pattern(pat)?;
            arms.push(CaseArm {
                cond,
                body: &arm.body,
            });
        }
    }
    Some(CaseChain {
        sel_expr: c.case_target.as_ref(),
        arms,
        default_body: &c.default,
    })
}

fn arm_cond_from_pattern(p: &air::CasePattern) -> Option<ArmCondition> {
    match p {
        air::CasePattern::Eq(e) => Some(ArmCondition::Eq(try_constant(e)?)),
        air::CasePattern::Range { lo, hi, inclusive } => {
            let lo_k = try_constant(lo)?;
            let hi_k = try_constant(hi)?;
            let hi_exclusive = if *inclusive {
                hi_k.checked_add(1)?
            } else {
                hi_k
            };
            Some(ArmCondition::Range(Some(lo_k), Some(hi_exclusive)))
        }
    }
}

/// Core SOP synthesis from a `CaseChain`.
fn synth_case_chain(
    ctx: &mut ConvContext,
    chain: &CaseChain<'_>,
    current: &mut HashMap<air::VarId, Vec<NetId>>,
) -> Result<bool, SynthesizerError> {
    // Need ≥ 3 arms to beat the generic path; below that the shared-match
    // overhead costs more than it saves.
    const MIN_ARMS: usize = 3;

    if chain.arms.len() < MIN_ARMS {
        return Ok(false);
    }

    // This fold processes arm bodies without pushing onto `cond_stack`, so a RAM
    // write inside would lose its arm condition. Fall back to nested-if lowering.
    if !ctx.ram_vars.is_empty()
        && (ram::stmts_write_ram(&ctx.ram_vars, chain.default_body)
            || chain
                .arms
                .iter()
                .any(|a| ram::stmts_write_ram(&ctx.ram_vars, a.body)))
    {
        return Ok(false);
    }

    let sel_width = chain.sel_expr.comptime().r#type.total_width().unwrap_or(0);
    if sel_width == 0 || sel_width > 32 {
        return Ok(false);
    }
    let sel_mask_u: u64 = if sel_width >= 64 {
        !0u64
    } else {
        (1u64 << sel_width) - 1
    };
    for arm in &chain.arms {
        let ok = match arm.cond {
            ArmCondition::Eq(k) => sel_width >= 64 || (k >> sel_width) == 0,
            ArmCondition::Range(lo, hi) => {
                lo.is_none_or(|v| sel_width >= 64 || v <= sel_mask_u + 1)
                    && hi.is_none_or(|v| sel_width >= 64 || v <= sel_mask_u + 1)
            }
        };
        if !ok {
            return Ok(false);
        }
    }

    // Match signal per arm: Eq → AND-reduce bit literals, Range → cached
    // `sel >= K` so worklist CSE can share thresholds across arms.
    let sel_nets = synthesize_expr(ctx, chain.sel_expr, current, sel_width)?;
    let mut matches: Vec<NetId> = Vec::with_capacity(chain.arms.len());
    let mut not_cache: HashMap<NetId, NetId> = HashMap::new();
    let mut ge_cache: HashMap<u64, NetId> = HashMap::new();
    for arm in &chain.arms {
        let m = match arm.cond {
            ArmCondition::Eq(match_const) => {
                let mut eq_bits = Vec::with_capacity(sel_width);
                for (i, &net) in sel_nets.iter().enumerate().take(sel_width) {
                    let bit_one = (match_const >> i) & 1 == 1;
                    if bit_one {
                        eq_bits.push(net);
                    } else {
                        let inv = *not_cache
                            .entry(net)
                            .or_insert_with(|| ctx.add_cell(CellKind::Not, vec![net]));
                        eq_bits.push(inv);
                    }
                }
                reduce_and(ctx, &eq_bits)
            }
            ArmCondition::Range(lo, hi) => synth_range_match(
                ctx,
                &sel_nets,
                lo,
                hi,
                sel_mask_u,
                &mut ge_cache,
                &mut not_cache,
            )?,
        };
        matches.push(m);
    }

    // Snapshot `current` so each arm synthesises in its own scope and
    // provides the fallback value for vars the arm doesn't write.
    let base = current.clone();

    let mut arm_currents: Vec<HashMap<air::VarId, Vec<NetId>>> =
        Vec::with_capacity(chain.arms.len());
    for arm in &chain.arms {
        let mut local = base.clone();
        process_statements(ctx, arm.body, &mut local)?;
        arm_currents.push(local);
    }
    let mut default_current = base.clone();
    process_statements(ctx, chain.default_body, &mut default_current)?;

    // Variables touched by any arm or the default. Arm-local `let`
    // bindings are filtered out (not present in `base`) so they don't
    // leak into the parent scope.
    let mut changed_vars: BTreeSet<air::VarId> = BTreeSet::new();
    let probe = |vars: &mut BTreeSet<air::VarId>, m: &HashMap<air::VarId, Vec<NetId>>| {
        for (var_id, nets) in m {
            if !base.contains_key(var_id) {
                continue;
            }
            if base.get(var_id) != Some(nets) {
                vars.insert(*var_id);
            }
        }
    };
    for arm_cur in &arm_currents {
        probe(&mut changed_vars, arm_cur);
    }
    probe(&mut changed_vars, &default_current);

    if changed_vars.is_empty() {
        // Returning true would swallow the statement; fall through so the
        // caller runs the usual (no-op) merge_branches.
        return Ok(false);
    }

    let mut default_active: Option<NetId> = None;

    // Narrow dense sels (≤ 4) always qualify for 2-level minimisation;
    // wider sels need `'x` don't-cares to beat match-based SOP, since
    // unused slots otherwise pin to default and inflate every cube.
    const MIN_WIDTH: usize = 1;
    const NARROW_WIDTH: usize = 4;
    const MAX_SOP_WIDTH: usize = 8;
    let width_ok = (MIN_WIDTH..=MAX_SOP_WIDTH).contains(&sel_width);

    // Pre-scan arm and default bodies for `'x` bits. Net-level state
    // collapses `'x` to CONST0 (indistinguishable from an explicit 0), so
    // the analyzer expression is the only place we can spot them.
    let default_dc = if width_ok {
        collect_body_dc(chain.default_body)
    } else {
        HashMap::new()
    };
    let arm_dc: Vec<HashMap<air::VarId, u64>> = if width_ok {
        chain
            .arms
            .iter()
            .map(|arm| collect_body_dc(arm.body))
            .collect()
    } else {
        Vec::new()
    };
    let has_dc =
        default_dc.values().any(|&m| m != 0) || arm_dc.iter().any(|m| m.values().any(|&v| v != 0));
    let sop_eligible = width_ok && (sel_width <= NARROW_WIDTH || has_dc);

    // F5 minimisation needs concrete per-sel-value constraints; it only
    // supports arms with equality conditions for now. Skip when any arm is
    // a Range (the fold still fires via match-based SOP above).
    let all_eq = chain
        .arms
        .iter()
        .all(|a| matches!(a.cond, ArmCondition::Eq(_)));
    let f5_eligible = sop_eligible && all_eq;
    let matched_sels: HashSet<u64> = if f5_eligible {
        chain
            .arms
            .iter()
            .filter_map(|a| match a.cond {
                ArmCondition::Eq(k) => Some(k),
                ArmCondition::Range(_, _) => None,
            })
            .collect()
    } else {
        HashSet::new()
    };
    let sel_universe_mask: u64 = if sel_width >= 64 {
        !0u64
    } else {
        (1u64 << sel_width) - 1
    };

    for var_id in changed_vars {
        let base_nets = base.get(&var_id).cloned().unwrap_or_default();
        let var_width = ctx
            .variables
            .get(&var_id)
            .map(|s| s.nets.len())
            .unwrap_or(0);
        let mut out_nets = Vec::with_capacity(var_width);
        for bit in 0..var_width {
            let base_bit = base_nets.get(bit).copied().unwrap_or(NET_CONST0);

            if sop_eligible
                && let Some(net) = try_minimize_bit(
                    ctx,
                    &sel_nets,
                    sel_width,
                    sel_universe_mask,
                    &matched_sels,
                    &chain.arms,
                    &arm_currents,
                    &default_current,
                    &arm_dc,
                    &default_dc,
                    var_id,
                    bit,
                    base_bit,
                    &mut not_cache,
                )
            {
                out_nets.push(net);
                continue;
            }

            let arm_bits: Vec<NetId> = arm_currents
                .iter()
                .map(|arm_cur| {
                    arm_cur
                        .get(&var_id)
                        .and_then(|v| v.get(bit))
                        .copied()
                        .unwrap_or(base_bit)
                })
                .collect();
            let default_bit = default_current
                .get(&var_id)
                .and_then(|v| v.get(bit))
                .copied()
                .unwrap_or(base_bit);
            out_nets.push(emit_sop_bit(
                ctx,
                &matches,
                &arm_bits,
                default_bit,
                &mut default_active,
            ));
        }
        current.insert(var_id, out_nets);
    }
    Ok(true)
}

/// Per-bit 2-level minimization entry point used by `try_fold_case_like`.
/// Returns `Some(net)` when the bit's value is a pure function of `sel`
/// (every arm + the default contribute a compile-time 0 / 1 / don't-care);
/// otherwise returns `None` so the caller falls back to match-gated SOP.
#[allow(clippy::too_many_arguments)]
fn try_minimize_bit(
    ctx: &mut ConvContext,
    sel_nets: &[NetId],
    sel_width: usize,
    sel_universe_mask: u64,
    matched_sels: &HashSet<u64>,
    arms: &[CaseArm<'_>],
    arm_currents: &[HashMap<air::VarId, Vec<NetId>>],
    default_current: &HashMap<air::VarId, Vec<NetId>>,
    arm_dc: &[HashMap<air::VarId, u64>],
    default_dc: &HashMap<air::VarId, u64>,
    var_id: air::VarId,
    bit: usize,
    base_bit: NetId,
    not_cache: &mut HashMap<NetId, NetId>,
) -> Option<NetId> {
    let bit_is_dc = |dc_map: &HashMap<air::VarId, u64>| {
        dc_map.get(&var_id).is_some_and(|m| (m >> bit) & 1 == 1)
    };

    let mut on: Vec<u64> = Vec::new();
    let mut off: Vec<u64> = Vec::new();
    for (i, arm_cur) in arm_currents.iter().enumerate() {
        let arm_bit = arm_cur
            .get(&var_id)
            .and_then(|v| v.get(bit))
            .copied()
            .unwrap_or(base_bit);
        // F5 is only invoked when every arm is an Eq — caller guarantees
        // this via `f5_eligible`, so this is an internal invariant.
        let ArmCondition::Eq(k) = arms[i].cond else {
            return None;
        };
        // `'x` bit in an arm: this arm's sel value is DC — don't constrain it.
        if bit_is_dc(&arm_dc[i]) {
            continue;
        }
        match arm_bit {
            NET_CONST0 => off.push(k),
            NET_CONST1 => on.push(k),
            _ => return None,
        }
    }
    let default_bit = default_current
        .get(&var_id)
        .and_then(|v| v.get(bit))
        .copied()
        .unwrap_or(base_bit);
    let default_bit_is_dc = bit_is_dc(default_dc);
    let default_class: Option<bool> = if default_bit_is_dc {
        None
    } else {
        match default_bit {
            NET_CONST0 => Some(false),
            NET_CONST1 => Some(true),
            _ => return None,
        }
    };

    // Distribute sel values not covered by any arm. Default `'x` bits let
    // every unused sel slot be don't-care; an explicit default value pins
    // them to ON or OFF.
    if let Some(default_is_one) = default_class {
        let mut s: u64 = 0;
        loop {
            if !matched_sels.contains(&s) {
                if default_is_one {
                    on.push(s);
                } else {
                    off.push(s);
                }
            }
            if s == sel_universe_mask {
                break;
            }
            s += 1;
        }
    }

    if on.is_empty() {
        return Some(NET_CONST0);
    }
    if off.is_empty() {
        return Some(NET_CONST1);
    }

    let cubes = minimize_sop_cubes(&on, &off, sel_width);
    if cubes.is_empty() {
        return Some(NET_CONST0);
    }
    let mut cube_nets = Vec::with_capacity(cubes.len());
    for (v, m) in cubes {
        cube_nets.push(emit_cube(ctx, sel_nets, v, m, not_cache));
    }
    Some(if cube_nets.len() == 1 {
        cube_nets[0]
    } else {
        reduce_or(ctx, &cube_nets)
    })
}

/// Build a match signal for an `ArmCondition::Range(lo, hi)` arm:
/// `match = (sel >= lo) & !(sel >= hi)`. Each `sel >= K` is synthesised
/// once per unique threshold via `ge_cache` so adjacent arms in the chain
/// share their compare chain — this is the key win on BCD decoders like
/// cnt60 where ge_K's arise at both `K <= sel` in one arm and as a
/// bound-check in the next.
fn synth_range_match(
    ctx: &mut ConvContext,
    sel_nets: &[NetId],
    lo: Option<u64>,
    hi: Option<u64>,
    sel_mask: u64,
    ge_cache: &mut HashMap<u64, NetId>,
    not_cache: &mut HashMap<NetId, NetId>,
) -> Result<NetId, SynthesizerError> {
    // `sel >= K` when K = 0 is tautology; when K > universe it is false.
    let synth_ge = |ctx: &mut ConvContext,
                    ge_cache: &mut HashMap<u64, NetId>,
                    k: u64|
     -> Result<NetId, SynthesizerError> {
        if k == 0 {
            return Ok(NET_CONST1);
        }
        if k > sel_mask {
            return Ok(NET_CONST0);
        }
        if let Some(&n) = ge_cache.get(&k) {
            return Ok(n);
        }
        let k_nets = (0..sel_nets.len())
            .map(|i| {
                if (k >> i) & 1 == 1 {
                    NET_CONST1
                } else {
                    NET_CONST0
                }
            })
            .collect::<Vec<_>>();
        let ge = arith::compare(
            ctx,
            sel_nets,
            &k_nets,
            veryl_analyzer::ir::Op::GreaterEq,
            false,
        )?;
        ge_cache.insert(k, ge);
        Ok(ge)
    };

    let mut terms: Vec<NetId> = Vec::new();
    if let Some(lo_k) = lo {
        let ge_lo = synth_ge(ctx, ge_cache, lo_k)?;
        if ge_lo != NET_CONST1 {
            terms.push(ge_lo);
        }
    }
    if let Some(hi_k) = hi {
        let ge_hi = synth_ge(ctx, ge_cache, hi_k)?;
        let lt_hi = match ge_hi {
            NET_CONST1 => NET_CONST0,
            NET_CONST0 => NET_CONST1,
            n => *not_cache
                .entry(n)
                .or_insert_with(|| ctx.add_cell(CellKind::Not, vec![n])),
        };
        if lt_hi != NET_CONST1 {
            terms.push(lt_hi);
        }
    }
    Ok(match terms.len() {
        0 => NET_CONST1,
        1 => terms[0],
        _ => reduce_and(ctx, &terms),
    })
}

/// Walk a body of (typically case-arm) statements and return the
/// accumulated `'x`/`'z` don't-care mask per variable whose assignment
/// rhs is a literal. Only flat `var = <literal>` (no bit-select, no
/// array index) contributes — slice/index assignments are conservatively
/// ignored (kept as explicit zeros). The map is consumed by
/// `try_minimize_bit` to relax ON/OFF constraints on DC bits.
fn collect_body_dc(stmts: &[Statement]) -> HashMap<air::VarId, u64> {
    use veryl_analyzer::value::Value;
    let mut dc: HashMap<air::VarId, u64> = HashMap::new();
    for st in stmts {
        if let Statement::Assign(a) = st {
            let Some(factor) = (match &a.expr {
                air::Expression::Term(f) => Some(f),
                _ => None,
            }) else {
                continue;
            };
            let ct = match factor.as_ref() {
                air::Factor::Value(ct) => ct,
                _ => continue,
            };
            let Ok(value) = ct.get_value() else { continue };
            let mask_xz = match value {
                Value::U64(v) => v.mask_xz,
                Value::BigUint(_) => continue,
            };
            if mask_xz == 0 {
                continue;
            }
            for d in &a.dst {
                // Skip anything with bit-select or array-index — we'd have to
                // shift mask_xz to match the slice range, which isn't worth
                // the complexity for the handful of case defaults that use
                // partial-width `'x` writes.
                if !d.select.is_empty() || d.index.dimension() != 0 {
                    continue;
                }
                *dc.entry(d.id).or_insert(0) |= mask_xz;
            }
        }
    }
    dc
}

struct CaseChain<'a> {
    /// The selector expression every `cond` compares against.
    sel_expr: &'a air::Expression,
    /// Ordered by source position.
    arms: Vec<CaseArm<'a>>,
    /// Body of the final `else {...}` (empty slice when the source had no
    /// explicit default — unassigned bits then keep their base value).
    default_body: &'a [Statement],
}

struct CaseArm<'a> {
    /// Condition under which this arm fires (in its own right, pre-cascade).
    cond: ArmCondition,
    /// Statements executed when the arm fires.
    body: &'a [Statement],
}

/// How an arm's own condition relates to `sel`. `Eq` covers the classic
/// `if sel == K` case-statement lowering; `Range(lo, hi)` covers range
/// chains like `if sel < 10 { } else if 10 <= sel && sel < 20 { } ...`
/// where each arm's cond is a half-open interval over sel.
#[derive(Clone, Copy, Debug)]
enum ArmCondition {
    Eq(u64),
    /// `lo` is the inclusive lower bound (`None` = open / `-inf`), `hi` the
    /// exclusive upper bound (`None` = open / `+inf`). At least one bound
    /// must be `Some`.
    Range(Option<u64>, Option<u64>),
}

/// Walk a nested-If chain and return a `CaseChain` when every `cond`
/// tests the same selector (equality or half-open range). Arm bodies are
/// borrowed verbatim — the SOP combiner re-processes them via
/// `process_statements`, so no statement-shape check is needed here.
fn collect_case_chain(ifst: &air::IfStatement) -> Option<CaseChain<'_>> {
    let (sel_expr, first_cond) = extract_chain_cond(&ifst.cond, None)?;

    let mut arms = vec![CaseArm {
        cond: first_cond,
        body: &ifst.true_side,
    }];

    let mut tail = &ifst.false_side;
    loop {
        if tail.is_empty() {
            return Some(CaseChain {
                sel_expr,
                arms,
                default_body: &[],
            });
        }
        if tail.len() == 1 && matches!(&tail[0], Statement::If(_)) {
            let Statement::If(next) = &tail[0] else {
                unreachable!()
            };
            let (next_sel, next_cond) = extract_chain_cond(&next.cond, Some(sel_expr))?;
            if !expression_eq(sel_expr, next_sel) {
                return None;
            }
            arms.push(CaseArm {
                cond: next_cond,
                body: &next.true_side,
            });
            tail = &next.false_side;
        } else {
            return Some(CaseChain {
                sel_expr,
                arms,
                default_body: tail,
            });
        }
    }
}

/// Accept either `sel == K` (Eq arm) or a range condition like `sel < K`,
/// `K <= sel`, or `K1 <= sel && sel < K2`. When `anchor` is provided the
/// detected `sel` must match it structurally (later arms in a chain).
fn extract_chain_cond<'a>(
    expr: &'a air::Expression,
    anchor: Option<&air::Expression>,
) -> Option<(&'a air::Expression, ArmCondition)> {
    if let Some((sel, k)) = extract_eq_with_const(expr)
        && anchor.is_none_or(|a| expression_eq(a, sel))
    {
        return Some((sel, ArmCondition::Eq(k)));
    }
    if let Some((sel, lo, hi)) = extract_range_cond(expr, anchor) {
        return Some((sel, ArmCondition::Range(lo, hi)));
    }
    None
}

/// Match a half-open range cond over `sel`. Returns `(sel, lo, hi)` with
/// `lo` inclusive (None = open), `hi` exclusive (None = open). Handles:
///   `sel < K`             → (None, Some(K))
///   `sel >= K` / `K <= sel` → (Some(K), None)
///   `K1 <= sel && sel < K2` (either conjunct order) → (Some(K1), Some(K2))
fn extract_range_cond<'a>(
    expr: &'a air::Expression,
    anchor: Option<&air::Expression>,
) -> Option<(&'a air::Expression, Option<u64>, Option<u64>)> {
    use veryl_analyzer::ir::{Expression, Op};
    // Combined `lo && hi`.
    if let Expression::Binary(l, Op::LogicAnd, r, _) = expr {
        let (sl, lo_l, hi_l) = extract_side_cond(l, anchor)?;
        let (sr, lo_r, hi_r) = extract_side_cond(r, Some(sl))?;
        if !expression_eq(sl, sr) {
            return None;
        }
        // Merge — at most one of each should be specified across the two sides.
        let lo = lo_l.or(lo_r);
        let hi = hi_l.or(hi_r);
        if lo_l.is_some() && lo_r.is_some() || hi_l.is_some() && hi_r.is_some() {
            return None;
        }
        if lo.is_none() && hi.is_none() {
            return None;
        }
        return Some((sl, lo, hi));
    }
    let (sel, lo, hi) = extract_side_cond(expr, anchor)?;
    Some((sel, lo, hi))
}

fn extract_side_cond<'a>(
    expr: &'a air::Expression,
    anchor: Option<&air::Expression>,
) -> Option<(&'a air::Expression, Option<u64>, Option<u64>)> {
    use veryl_analyzer::ir::{Expression, Op};
    let Expression::Binary(x, op, y, _) = expr else {
        return None;
    };
    // Figure out which side is the selector vs the constant.
    let (sel, k, swapped) = if let Some(k) = try_constant(y) {
        (x.as_ref(), k, false)
    } else {
        let k = try_constant(x)?;
        (y.as_ref(), k, true)
    };
    if anchor.is_some_and(|a| !expression_eq(a, sel)) {
        return None;
    }
    // Normalise "sel OP K" form (swap op when the analyzer wrote `K OP sel`).
    let op = if swapped {
        match op {
            Op::Less => Op::Greater,
            Op::LessEq => Op::GreaterEq,
            Op::Greater => Op::Less,
            Op::GreaterEq => Op::LessEq,
            other => *other,
        }
    } else {
        *op
    };
    match op {
        Op::Less => Some((sel, None, Some(k))),
        Op::LessEq => Some((sel, None, Some(k.saturating_add(1)))),
        Op::Greater => Some((sel, Some(k.saturating_add(1)), None)),
        Op::GreaterEq => Some((sel, Some(k), None)),
        _ => None,
    }
}

/// Shallow structural equality on analyzer expressions — good enough to
/// confirm that every `if sel == c` level uses the same selector. Full
/// equality would compare token ranges which vary across clones, so we
/// recurse only into the parts that would differ for distinct variables.
fn expression_eq(a: &air::Expression, b: &air::Expression) -> bool {
    use veryl_analyzer::ir::{Expression, Factor};
    match (a, b) {
        (Expression::Term(fa), Expression::Term(fb)) => match (fa.as_ref(), fb.as_ref()) {
            (Factor::Variable(ia, idxa, sela, _), Factor::Variable(ib, idxb, selb, _)) => {
                ia == ib
                    && format!("{:?}", idxa) == format!("{:?}", idxb)
                    && format!("{:?}", sela) == format!("{:?}", selb)
            }
            _ => false,
        },
        _ => false,
    }
}

/// If `expr` is `sel == const` (or `const == sel`), return the selector
/// side and the constant value. Accepts both `==` and `==?` because the
/// analyzer lowers SystemVerilog `case` to the wildcard form; for the
/// fully-specified constants we care about the two operators produce the
/// same gate-level result.
fn extract_eq_with_const(expr: &air::Expression) -> Option<(&air::Expression, u64)> {
    use veryl_analyzer::ir::{Expression, Op};
    let Expression::Binary(x, op, y, _) = expr else {
        return None;
    };
    if !matches!(op, Op::Eq | Op::EqWildcard) {
        return None;
    }
    if let Some(c) = try_constant(y) {
        Some((x, c))
    } else if let Some(c) = try_constant(x) {
        Some((y, c))
    } else {
        None
    }
}
