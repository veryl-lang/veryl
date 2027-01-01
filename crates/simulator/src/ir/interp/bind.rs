//! Statements and expressions of the simulation IR, bound to storage.

use crate::ir::interp::{self, ExternalComponentInst, ExternalConnectInst, OutputTarget};
use crate::ir::variable::native_bytes as calc_native_bytes;
use crate::ir::{Op, sir};
use std::sync::Arc;

impl sir::Statement {
    /// # Safety
    /// `to` must be the storage of an instance of the module this belongs to.
    pub unsafe fn bind(&self, to: &interp::Storage) -> interp::Statement {
        unsafe {
            match self {
                sir::Statement::Assign(x) => interp::Statement::Assign(x.bind(to)),
                sir::Statement::AssignDynamic(x) => interp::Statement::AssignDynamic(x.bind(to)),
                sir::Statement::If(x) => interp::Statement::If(x.bind(to)),
                sir::Statement::Case(x) => interp::Statement::Case(x.bind(to)),
                sir::Statement::SystemFunctionCall(x) => {
                    interp::Statement::SystemFunctionCall(x.bind(to))
                }
                sir::Statement::TemplateCall(x) => {
                    let h = &x.hier;
                    interp::Statement::HierClass(Box::new(crate::ir::run::hier::HierClassRun {
                        cells: Arc::clone(&h.cells),
                        class: h.class,
                        run: h.run,
                        pre_ran: std::cell::Cell::new(false),
                        partition: h.partition,
                        ff: (to.ff as *const u8).wrapping_offset(x.ff_delta_bytes),
                        comb: (to.comb as *const u8).wrapping_offset(x.comb_delta_bytes),
                        bits: std::ptr::null_mut(),
                        log_buf: std::ptr::null_mut(),
                        compare_inputs: true,
                        code: None,
                        interp: Default::default(),
                    }))
                }
                sir::Statement::For(x) => interp::Statement::For(x.bind(to)),
                sir::Statement::SequentialBlock(body) | sir::Statement::Gated(_, body) => {
                    let stmts = body.iter().map(|s| s.bind(to)).collect();
                    interp::Statement::SequentialBlock(stmts)
                }
                sir::Statement::Break => interp::Statement::Break,
                sir::Statement::TbMethodCall { inst, method } => interp::Statement::TbMethodCall {
                    inst: *inst,
                    method: method.bind(to),
                },
                &sir::Statement::HierAssign(_) => {
                    unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
                }
                &sir::Statement::HierEvents(_) => {
                    unreachable!("template events are expanded by expand_hier_events")
                }
            }
        }
    }
}

impl sir::AssignDynamicStatement {
    /// # Safety
    /// `to` must be the storage of an instance of the module this belongs to.
    pub unsafe fn bind(&self, to: &interp::Storage) -> interp::AssignDynamicStatement {
        unsafe {
            let nb = calc_native_bytes(self.dst_width);
            let dst_base_ptr = to.at(self.dst_base);
            // Element-0 current offset used as the base for
            // runtime index math in eval_step.  Same gate as
            // AssignStatement.  For packed arrays `dst_base`
            // points at `Ff(current)`, so naive `dst_base.raw()
            // - nb` would land OOB; the canonical current base
            // in `dst_ff_current_base_offset` is correct in both
            // packed and unpacked layouts.
            // No width cap: `eval_step` logs via `emit_ff_log`, which
            // splits wide elements into wide entries.
            let ff_log_base_current_offset = if self.dst_base.is_ff() && !self.comb_direct {
                Some(self.dst_ff_current_base_offset as u32)
            } else {
                None
            };
            // is_ff() so a comb-target dynamic write keeps its in-place
            // store, and `comb_direct` so does one that happens to land
            // in ff_values (see `AssignStatement::comb_direct`).
            let ff_is_packed = self.dst_base.is_ff()
                && !self.comb_direct
                && (self.dst_base.raw() == self.dst_ff_current_base_offset);
            let dst_index_expr = self.dst_index_expr.bind(to);
            let expr = self.expr.bind(to);
            let dynamic_select =
                self.dynamic_select
                    .as_ref()
                    .map(|dyn_sel| interp::DynamicBitSelect {
                        low_adjust: dyn_sel.low_adjust,
                        row_elements: dyn_sel.row_elements,
                        index_expr: Box::new(dyn_sel.index_expr.bind(to)),
                        elem_width: dyn_sel.elem_width,
                        window: dyn_sel.window,
                        num_elements: dyn_sel.num_elements,
                        limit: dyn_sel.limit,
                    });
            interp::AssignDynamicStatement {
                dst_base_ptr,
                dst_stride: self.dst_stride,
                dst_num_elements: self.dst_num_elements,
                dst_index_expr,
                dst_width: self.dst_width,
                dst_native_bytes: nb,
                dst_use_4state: to.use_4state,
                select: self.select,
                dynamic_select,
                rhs_select: self.rhs_select,
                expr,
                ff_log_base_current_offset,
                ff_is_packed,
                rhs_sign_extend: self.rhs_select.is_none()
                    && self.expr.store_sign_extend_from(self.dst_width).is_some(),
            }
        }
    }
}

impl sir::SystemFunctionCall {
    /// # Safety
    /// `to` must be the storage of an instance of the module this belongs to.
    pub unsafe fn bind(&self, to: &interp::Storage) -> interp::SystemFunctionCall {
        unsafe {
            match self {
                sir::SystemFunctionCall::Display { format_str, args } => {
                    let args = args.iter().map(|a| a.bind(to)).collect();
                    interp::SystemFunctionCall::Display {
                        format_str: format_str.clone(),
                        args,
                    }
                }
                sir::SystemFunctionCall::Readmemh {
                    filename,
                    elements,
                    width,
                    hier,
                } => {
                    debug_assert!(
                        hier.is_none(),
                        "a hierarchical $readmemh target was never resolved"
                    );
                    let nb = calc_native_bytes(*width);
                    let resolved: Arc<[_]> = elements
                        .iter()
                        .map(|elem| {
                            let current = to.at(elem.current);
                            let next = elem.next_offset.map(|off| to.ff.offset(off));
                            (current, next, nb, to.use_4state)
                        })
                        .collect();
                    interp::SystemFunctionCall::Readmemh {
                        filename: filename.bind(to),
                        elements: resolved,
                        width: *width,
                    }
                }
                sir::SystemFunctionCall::Assert {
                    kind,
                    condition,
                    format_str,
                    args,
                } => {
                    let condition = condition.bind(to);
                    let args: Vec<_> = args.iter().map(|e| e.bind(to)).collect();
                    interp::SystemFunctionCall::Assert {
                        kind: *kind,
                        condition,
                        format_str: format_str.clone(),
                        args,
                    }
                }
                sir::SystemFunctionCall::Write { format_str, args } => {
                    let args = args.iter().map(|a| a.bind(to)).collect();
                    interp::SystemFunctionCall::Write {
                        format_str: format_str.clone(),
                        args,
                    }
                }
                sir::SystemFunctionCall::Finish => interp::SystemFunctionCall::Finish,
            }
        }
    }
}

impl sir::ForStatement {
    /// # Safety
    /// `to` must be the storage of an instance of the module this belongs to.
    pub unsafe fn bind(&self, to: &interp::Storage) -> interp::ForStatement {
        unsafe {
            let var_ptr = to.at(self.var_offset);
            let body = self.body.iter().map(|s| s.bind(to)).collect();
            let convert_bound = |b: &sir::ForBound| -> interp::RuntimeForBound {
                match b {
                    sir::ForBound::Const(v, signed) => interp::RuntimeForBound::Const(*v, *signed),
                    sir::ForBound::Dynamic(sir_expr) => {
                        interp::RuntimeForBound::Dynamic(Box::new(sir_expr.bind(to)), b.shape())
                    }
                }
            };
            let range = match &self.range {
                sir::ForRange::Forward {
                    start,
                    end,
                    inclusive,
                    step,
                } => interp::RuntimeForRange {
                    start: convert_bound(start),
                    end: convert_bound(end),
                    inclusive: *inclusive,
                    step: *step,
                    op: None,
                    reverse: false,
                },
                sir::ForRange::Reverse {
                    start,
                    end,
                    inclusive,
                    step,
                } => interp::RuntimeForRange {
                    start: convert_bound(start),
                    end: convert_bound(end),
                    inclusive: *inclusive,
                    step: *step,
                    op: None,
                    reverse: true,
                },
                sir::ForRange::Stepped {
                    start,
                    end,
                    inclusive,
                    step,
                    op,
                } => interp::RuntimeForRange {
                    start: convert_bound(start),
                    end: convert_bound(end),
                    inclusive: *inclusive,
                    step: *step,
                    op: Some(*op),
                    reverse: false,
                },
            };
            interp::ForStatement {
                var_ptr,
                var_native_bytes: self.var_native_bytes,
                var_use_4state: to.use_4state,
                var_width: self.var_width,
                var_signed: self.var_signed,
                range,
                body,
                token: self.token,
            }
        }
    }
}

impl sir::TbMethodKind {
    /// # Safety
    /// `to` must be the storage of an instance of the module this belongs to.
    pub unsafe fn bind(&self, to: &interp::Storage) -> interp::TbMethodKind {
        unsafe {
            match self {
                sir::TbMethodKind::ClockNext { count, period }
                | sir::TbMethodKind::ClockStart {
                    max_cycles: count,
                    period,
                } => {
                    let count = count.as_ref().map(|e| e.bind(to));
                    let period = period.as_ref().map(|e| e.bind(to));
                    if matches!(self, sir::TbMethodKind::ClockNext { .. }) {
                        interp::TbMethodKind::ClockNext { count, period }
                    } else {
                        interp::TbMethodKind::ClockStart {
                            max_cycles: count,
                            period,
                        }
                    }
                }
                sir::TbMethodKind::ResetAssert { clock, duration } => {
                    let duration = duration.as_ref().map(|e| e.bind(to));
                    interp::TbMethodKind::ResetAssert {
                        clock: *clock,
                        duration,
                    }
                }
                sir::TbMethodKind::FileOpen { path, append } => interp::TbMethodKind::FileOpen {
                    path: path.bind(to),
                    append: *append,
                },
                sir::TbMethodKind::RuntimeArg { name, op, ret } => {
                    let bind = |x: &sir::Expression| x.bind(to);
                    interp::TbMethodKind::RuntimeArg {
                        name: interp::Text(bind(&name.0)),
                        op: match op {
                            sir::RuntimeArgOp::Exists => interp::RuntimeArgOp::Exists,
                            sir::RuntimeArgOp::GetInt(x) => interp::RuntimeArgOp::GetInt(bind(x)),
                            sir::RuntimeArgOp::GetString(x) => {
                                interp::RuntimeArgOp::GetString(interp::Text(bind(&x.0)))
                            }
                        },
                        ret: *ret,
                    }
                }
                sir::TbMethodKind::FileWrite { format_str, args } => {
                    let args = args.iter().map(|e| e.bind(to)).collect();
                    interp::TbMethodKind::FileWrite {
                        format_str: format_str.clone(),
                        args,
                    }
                }
                sir::TbMethodKind::FileClose => interp::TbMethodKind::FileClose,
                sir::TbMethodKind::FileFlush => interp::TbMethodKind::FileFlush,
                sir::TbMethodKind::Component { method, args, ret } => {
                    let args = args
                        .iter()
                        .map(|a| match a {
                            sir::ComponentArg::Text(x) => interp::ComponentArg::Text(x.bind(to)),
                            sir::ComponentArg::Expr(e) => interp::ComponentArg::Expr(e.bind(to)),
                            sir::ComponentArg::Ref(r) => match r.as_ref() {
                                sir::ComponentRef::Bound { kind, connects } => {
                                    interp::ComponentArg::Ref {
                                        kind: *kind,
                                        connects: connects.clone(),
                                    }
                                }
                                sir::ComponentRef::Unbound { .. } => unreachable!(
                                    "component references are bound during IR assembly"
                                ),
                            },
                        })
                        .collect();
                    interp::TbMethodKind::Component {
                        method: *method,
                        args,
                        ret: *ret,
                    }
                }
                sir::TbMethodKind::RandomSeed { value } => interp::TbMethodKind::RandomSeed {
                    value: value.bind(to),
                },
                sir::TbMethodKind::RandomGet { width, signed, ret } => {
                    interp::TbMethodKind::RandomGet {
                        width: *width,
                        signed: *signed,
                        ret: *ret,
                    }
                }
                sir::TbMethodKind::RandomGetRange {
                    min,
                    max,
                    width,
                    signed,
                    ret,
                } => interp::TbMethodKind::RandomGetRange {
                    min: min.bind(to),
                    max: max.bind(to),
                    width: *width,
                    signed: *signed,
                    ret: *ret,
                },
                sir::TbMethodKind::RandomGetSeed { ret } => {
                    interp::TbMethodKind::RandomGetSeed { ret: *ret }
                }
                sir::TbMethodKind::Queue {
                    op,
                    value,
                    width,
                    signed,
                    four_state,
                    capacity,
                    ret,
                } => interp::TbMethodKind::Queue {
                    op: *op,
                    value: value.as_ref().map(|v| v.bind(to)),
                    width: *width,
                    signed: *signed,
                    four_state: *four_state,
                    capacity: *capacity,
                    ret: *ret,
                },
            }
        }
    }
}

impl sir::AssignStatement {
    /// # Safety
    /// `to` must be the storage of an instance of the module this belongs to.
    pub unsafe fn bind(&self, to: &interp::Storage) -> interp::AssignStatement {
        unsafe {
            let nb = calc_native_bytes(self.dst_width);
            let _vs = if to.use_4state { nb * 2 } else { nb };
            let dst = if self.dst.is_ff() {
                #[cfg(debug_assertions)]
                debug_assert!(
                    (self.dst.raw() as usize) + _vs <= to.ff_len,
                    "bind Assign: ff dst {} + vs {} > to.ff_len {} (width={})",
                    self.dst.raw(),
                    _vs,
                    to.ff_len,
                    self.dst_width,
                );
                to.ff.add(self.dst.raw() as usize)
            } else {
                #[cfg(debug_assertions)]
                debug_assert!(
                    (self.dst.raw() as usize) + _vs <= to.comb_len,
                    "bind Assign: comb dst {} + vs {} > to.comb_len {} (width={})",
                    self.dst.raw(),
                    _vs,
                    to.comb_len,
                    self.dst_width,
                );
                to.comb.add(self.dst.raw() as usize)
            };

            let expr = self.expr.bind(to);

            let dynamic_select =
                self.dynamic_select
                    .as_ref()
                    .map(|dyn_sel| interp::DynamicBitSelect {
                        low_adjust: dyn_sel.low_adjust,
                        row_elements: dyn_sel.row_elements,
                        index_expr: Box::new(dyn_sel.index_expr.bind(to)),
                        elem_width: dyn_sel.elem_width,
                        window: dyn_sel.window,
                        num_elements: dyn_sel.num_elements,
                        limit: dyn_sel.limit,
                    });

            // FF write log offset = canonical current byte offset.
            // Packed FFs have dst == Ff(current), dual-slot FFs have
            // dst == Ff(next); the canonical offset is always
            // `dst_ff_current_offset`.
            // 4-state FFs emit a second log entry for the mask_xz portion
            // at `dst_ff_current_offset + nb` (see eval_step).
            // Wide FFs (>64 bits) emit one log entry per 8-byte word; the
            // ff_log_offset records the canonical base and eval_step and
            // compiled code split per word.
            // `comb_direct` separates "lands in ff_values" from "is a flop
            // write": a combinational write into an FF word stores directly
            // and logs nothing, or the log would deliver it one edge late.
            let emit_log = self.dst.is_ff() && !self.comb_direct;
            let ff_log_offset = if emit_log {
                Some(self.dst_ff_current_offset as u32)
            } else {
                None
            };
            let ff_is_packed = emit_log && (self.dst.raw() == self.dst_ff_current_offset);

            interp::AssignStatement {
                dst,
                dst_width: self.dst_width,
                dst_native_bytes: nb,
                dst_use_4state: to.use_4state,
                select: self.select,
                dynamic_select,
                rhs_select: self.rhs_select,
                expr,
                ff_log_offset,
                ff_is_packed,
                rhs_sign_extend: self.rhs_select.is_none()
                    && self.expr.store_sign_extend_from(self.dst_width).is_some(),
            }
        }
    }
}

impl sir::IfStatement {
    /// # Safety
    /// `to` must be the storage of an instance of the module this belongs to.
    pub unsafe fn bind(&self, to: &interp::Storage) -> interp::IfStatement {
        unsafe {
            let cond = self.cond.as_ref().map(|x| x.bind(to));
            let true_side: Vec<_> = self.true_side.iter().map(|x| x.bind(to)).collect();
            let false_side: Vec<_> = self.false_side.iter().map(|x| x.bind(to)).collect();

            interp::IfStatement {
                cond,
                true_side,
                false_side,
            }
        }
    }
}

impl sir::CaseStatement {
    /// # Safety
    /// `to` must be the storage of an instance of the module this belongs to.
    pub unsafe fn bind(&self, to: &interp::Storage) -> interp::CaseStatement {
        unsafe {
            let arms = self
                .arms
                .iter()
                .map(|arm| {
                    let cond = arm.cond.bind(to);
                    let body = arm.body.iter().map(|x| x.bind(to)).collect();
                    interp::CaseArm { cond, body }
                })
                .collect();
            let default = self.default.iter().map(|x| x.bind(to)).collect();

            interp::CaseStatement { arms, default }
        }
    }
}

impl sir::Expression {
    /// # Safety
    /// `to` must be the storage of an instance of the module this belongs to.
    // `to.ff_len` / `to.comb_len` are used by the debug_assert! bounds checks
    // below; release builds compile those out, which tricks clippy into
    // thinking the parameters are only passed through to recursive calls.
    #[allow(clippy::only_used_in_recursion)]
    pub unsafe fn bind(&self, to: &interp::Storage) -> interp::Expression {
        unsafe {
            match self {
                sir::Expression::StringBytes {
                    x,
                    bytes,
                    select,
                    dynamic_select,
                    expr_context,
                    ..
                } => interp::Expression::StringBytes {
                    x: Box::new(x.bind(to)),
                    bytes: *bytes,
                    use_4state: to.use_4state,
                    select: *select,
                    dynamic_select: dynamic_select.as_ref().map(|x| x.bind(to)),
                    signed: expr_context.signed,
                },
                sir::Expression::String { op, .. } => {
                    interp::Expression::String(op.map(|x| x.bind(to)))
                }
                sir::Expression::HierVariable(_) => {
                    unreachable!(
                        "hierarchical reference must be resolved by resolve_hier_refs first"
                    )
                }
                sir::Expression::Variable {
                    var_offset,
                    select,
                    dynamic_select,
                    width,
                    var_full_width,
                    expr_context,
                } => {
                    // Size `nb` from the variable's full width so a bit-
                    // select doesn't under-size the read (see the doc
                    // comment on `var_full_width` above).
                    let read_width = if let Some(dyn_sel) = dynamic_select {
                        std::cmp::max(*var_full_width, dyn_sel.storage_width())
                    } else {
                        match select {
                            Some((beg, _)) => {
                                std::cmp::max(*var_full_width, std::cmp::max(*width, *beg + 1))
                            }
                            None => std::cmp::max(*var_full_width, *width),
                        }
                    };
                    let nb = calc_native_bytes(read_width);
                    let _vs = if to.use_4state { nb * 2 } else { nb };
                    let value = if var_offset.is_ff() {
                        #[cfg(debug_assertions)]
                        debug_assert!(
                            (var_offset.raw() as usize) + _vs <= to.ff_len,
                            "bind: ff offset {} + vs {} > to.ff_len {} \
                             (width={}, read_width={}, select={:?})",
                            var_offset.raw(),
                            _vs,
                            to.ff_len,
                            width,
                            read_width,
                            select,
                        );
                        (to.ff as *const u8).add(var_offset.raw() as usize)
                    } else {
                        #[cfg(debug_assertions)]
                        debug_assert!(
                            (var_offset.raw() as usize) + _vs <= to.comb_len,
                            "bind: comb offset {} + vs {} > to.comb_len {} \
                             (width={}, read_width={}, select={:?})",
                            var_offset.raw(),
                            _vs,
                            to.comb_len,
                            width,
                            read_width,
                            select,
                        );
                        (to.comb as *const u8).add(var_offset.raw() as usize)
                    };
                    let dynamic_select = dynamic_select.as_ref().map(|dyn_sel| dyn_sel.bind(to));
                    interp::Expression::Variable {
                        value,
                        native_bytes: nb,
                        use_4state: to.use_4state,
                        select: *select,
                        dynamic_select,
                        width: *width,
                        signed: expr_context.signed,
                    }
                }
                sir::Expression::Value { value, .. } => {
                    let mut value = value.clone();
                    if !to.use_4state {
                        value.clear_xz();
                    }
                    interp::Expression::Value { value }
                }
                sir::Expression::Unary {
                    op,
                    x,
                    expr_context,
                    ..
                } => {
                    let x = x.bind(to);
                    interp::Expression::Unary {
                        op: *op,
                        x: Box::new(x),
                        expr_context: *expr_context,
                    }
                }
                sir::Expression::Binary {
                    x,
                    op,
                    y,
                    expr_context,
                    ..
                } => {
                    let operand_context = sir::ExpressionContext {
                        signed: expr_context.binary_operand_signed(
                            *op,
                            x.expr_context(),
                            y.expr_context(),
                        ),
                        ..*expr_context
                    };
                    let x = x.bind(to);
                    // The x bits of a wildcard pattern are the pattern, not
                    // unknown values.
                    let pattern = matches!(op, Op::EqWildcard | Op::NeWildcard) && {
                        let mut reads = vec![];
                        y.gather_variable_offsets(&mut reads);
                        reads.is_empty()
                    };
                    let y = y.bind(&interp::Storage {
                        use_4state: to.use_4state || pattern,
                        ..*to
                    });
                    interp::Expression::Binary {
                        x: Box::new(x),
                        op: *op,
                        y: Box::new(y),
                        operand_context,
                        signed: expr_context.signed,
                        two_state: !to.use_4state && matches!(op, Op::Div | Op::Rem | Op::Pow),
                    }
                }
                sir::Expression::Resize {
                    x,
                    width,
                    sign_extend,
                    expr_context,
                } => interp::Expression::Resize {
                    x: Box::new(x.bind(to)),
                    width: *width,
                    sign_extend: *sign_extend,
                    signed: expr_context.signed,
                },
                sir::Expression::Concatenation {
                    elements,
                    expr_context,
                    ..
                } => {
                    let elements = elements
                        .iter()
                        .map(|(expr, repeat, elem_width)| {
                            let expr = expr.bind(to);
                            (Box::new(expr), *repeat, *elem_width)
                        })
                        .collect();
                    interp::Expression::Concatenation {
                        elements,
                        signed: expr_context.signed,
                    }
                }
                sir::Expression::Ternary {
                    cond,
                    true_expr,
                    false_expr,
                    width,
                    expr_context,
                } => {
                    let both_signed =
                        true_expr.expr_context().signed && false_expr.expr_context().signed;
                    let cond = cond.bind(to);
                    let true_expr = true_expr.bind(to);
                    let false_expr = false_expr.bind(to);
                    interp::Expression::Ternary {
                        cond: Box::new(cond),
                        true_expr: Box::new(true_expr),
                        false_expr: Box::new(false_expr),
                        width: *width,
                        sign_extend: both_signed,
                        signed: expr_context.signed,
                    }
                }
                sir::Expression::DynamicVariable {
                    base_offset,
                    stride,
                    element_native_bytes,
                    index_expr,
                    num_elements,
                    select,
                    dynamic_select,
                    width,
                    expr_context,
                } => {
                    let nb = *element_native_bytes;
                    let _vs = if to.use_4state { nb * 2 } else { nb };
                    let base_ptr = if base_offset.is_ff() {
                        #[cfg(debug_assertions)]
                        debug_assert!(
                            (base_offset.raw() as usize) + _vs * *num_elements <= to.ff_len,
                            "bind: DynVar ff base_offset {} + vs {} * num {} > to.ff_len {}",
                            base_offset.raw(),
                            _vs,
                            num_elements,
                            to.ff_len,
                        );
                        (to.ff as *const u8).offset(base_offset.raw())
                    } else {
                        #[cfg(debug_assertions)]
                        debug_assert!(
                            (base_offset.raw() as usize) + _vs * *num_elements <= to.comb_len,
                            "bind: DynVar comb base_offset {} + vs {} * num {} > to.comb_len {}",
                            base_offset.raw(),
                            _vs,
                            num_elements,
                            to.comb_len,
                        );
                        (to.comb as *const u8).offset(base_offset.raw())
                    };
                    let index_expr = index_expr.bind(to);
                    let dynamic_select = dynamic_select.as_ref().map(|dyn_sel| dyn_sel.bind(to));
                    interp::Expression::DynamicVariable {
                        base_ptr,
                        native_bytes: nb,
                        use_4state: to.use_4state,
                        stride: *stride,
                        index_expr: Box::new(index_expr),
                        num_elements: *num_elements,
                        select: *select,
                        dynamic_select,
                        width: *width,
                        signed: expr_context.signed,
                    }
                }
            }
        }
    }
}

impl sir::DynamicBitSelect {
    /// # Safety
    /// As [`sir::Expression::bind`].
    pub(crate) unsafe fn bind(&self, to: &interp::Storage) -> interp::DynamicBitSelect {
        interp::DynamicBitSelect {
            low_adjust: self.low_adjust,
            row_elements: self.row_elements,
            index_expr: Box::new(unsafe { self.index_expr.bind(to) }),
            elem_width: self.elem_width,
            window: self.window,
            num_elements: self.num_elements,
            limit: self.limit,
        }
    }
}

impl sir::Text {
    /// # Safety
    /// As [`sir::Expression::bind`].
    pub unsafe fn bind(&self, to: &interp::Storage) -> interp::Text {
        interp::Text(unsafe { self.0.bind(to) })
    }
}

impl sir::ExternalComponent {
    /// # Safety
    /// `to` must be the storage of an instance of the module this belongs to.
    pub unsafe fn bind(&self, to: &interp::Storage) -> ExternalComponentInst {
        let connects = self
            .connects
            .iter()
            .map(|c| ExternalConnectInst {
                port: c.port,
                expr: unsafe { c.expr.bind(to) },
                output: c.output.as_ref().map(|x| OutputTarget {
                    offset: x.offset,
                    ptr: unsafe { to.at(x.offset) },
                    native_bytes: x.native_bytes,
                    width: x.width,
                    name: x.name,
                }),
                input: c.input,
                group: c.group,
                member: c.member,
                // An element other than the first is left unresolved, so the
                // load reports the connection as having no event source.
                event_var: c
                    .event_var
                    .and_then(|(id, element)| (element == 0).then_some(id)),
                is_clock: c.is_clock,
                is_reset: c.is_reset,
                width: c.width,
                deferred: c.deferred.clone(),
                token: c.token,
            })
            .collect();
        ExternalComponentInst {
            name: self.name,
            component: self.component,
            params: self.params.clone(),
            connects,
            is_var_form: self.is_var_form,
            token: self.token,
        }
    }
}
