//! The ports of an instance, wired to the parent.

//! Instances of modules.

use crate::ir::Value;
use crate::ir::convert::context::Context;
use crate::ir::convert::partial_index::partial_index_base;
use crate::ir::convert::select::build_dynamic_write_select;
use crate::ir::convert::statement::{
    array_literal_element_exprs, const_array_element_exprs, msb_first_window,
};
use crate::ir::sir::{self, size_literal_rhs};
use crate::ir::variable::{VarOffset, VariableMeta};
use crate::simulator_error::SimulatorError;
use crate::{HashMap, HashSet};
use veryl_analyzer::ir as air;
use veryl_parser::token_range::TokenRange;

/// Gives each input port wired to a whole variable of the parent the storage of
/// that. Returns the ports.
pub(crate) fn alias_inputs(
    context: &mut Context,
    src: &air::InstDeclaration,
    reference_ids: &HashSet<air::VarId>,
    child_variable_meta: &mut HashMap<air::VarId, VariableMeta>,
) -> HashSet<air::VarId> {
    let mut aliased = HashSet::default();
    for input in &src.inputs {
        if reference_ids.contains(&input.id) {
            continue;
        }
        let air::Expression::Term(factor) = &input.expr else {
            continue;
        };
        let air::Factor::Variable(parent_id, idx, sel, _) = factor.as_ref() else {
            continue;
        };
        if !idx.indices.is_empty() || !sel.is_empty() {
            continue;
        }
        // Reading parent storage directly during an event would
        // race the parent's own NBA commit; reject when the
        // parent has any always_ff writer.
        let parent_scope = context.scope();
        let parent_has_ff_writer = parent_scope.ff_table.has_ff_writer(*parent_id);
        if parent_has_ff_writer {
            continue;
        }
        let parent_meta = match parent_scope.variable_meta.get(parent_id) {
            Some(m) => m.clone(),
            None => continue,
        };
        let child_meta = match child_variable_meta.get(&input.id) {
            Some(m) => m,
            None => continue,
        };
        if parent_meta.elements.len() != child_meta.elements.len()
            || parent_meta.width != child_meta.width
            || parent_meta.native_bytes != child_meta.native_bytes
            || parent_meta.r#type.is_string() != child_meta.r#type.is_string()
        {
            continue;
        }
        let entry = child_variable_meta.get_mut(&input.id).unwrap();
        for (i, parent_elem) in parent_meta.elements.iter().enumerate() {
            entry.elements[i].current = parent_elem.current;
            entry.elements[i].next_offset = parent_elem.next_offset;
        }
        // Drop initial_values so fill_buffers_recursive doesn't
        // overwrite parent storage with the child port's default.
        if !entry.initial_values.is_empty() {
            std::sync::Arc::make_mut(&mut entry.shape)
                .initial_values
                .clear();
        }
        aliased.insert(input.id);
    }
    aliased
}

/// The same for output ports.
///
/// Output ports are aliased comb→comb only.  An FF on either side
/// has a separate next-slot write that would not reach the comb
/// slot the alias targets.
pub(crate) fn alias_outputs(
    context: &mut Context,
    src: &air::InstDeclaration,
    child_ff_table: &air::FfTable,
    reference_ids: &HashSet<air::VarId>,
    child_variable_meta: &mut HashMap<air::VarId, VariableMeta>,
) -> HashSet<air::VarId> {
    let mut aliased = HashSet::default();
    let mut already_aliased_parent_ids: HashSet<air::VarId> = HashSet::default();
    for output in &src.outputs {
        if reference_ids.contains(&output.id) {
            continue;
        }
        // A concat destructure (multiple dsts) maps each parent var
        // to a slice of the child port — no whole-var alias exists.
        let [parent_dst] = output.dst.as_slice() else {
            continue;
        };
        if !parent_dst.index.indices.is_empty() || !parent_dst.select.is_empty() {
            continue;
        }
        let child_output_is_ff = child_ff_table.has_ff_writer(output.id);
        if child_output_is_ff {
            continue;
        }
        let parent_scope = context.scope();
        let parent_has_ff_writer = parent_scope.ff_table.has_ff_writer(parent_dst.id);
        if parent_has_ff_writer {
            continue;
        }
        let parent_meta = match parent_scope.variable_meta.get(&parent_dst.id) {
            Some(m) => m.clone(),
            None => continue,
        };
        if parent_meta.elements.iter().any(|e| e.is_ff()) {
            continue;
        }
        let child_meta = match child_variable_meta.get(&output.id) {
            Some(m) => m,
            None => continue,
        };
        if parent_meta.elements.len() != child_meta.elements.len()
            || parent_meta.width != child_meta.width
            || parent_meta.native_bytes != child_meta.native_bytes
            || parent_meta.r#type.is_string() != child_meta.r#type.is_string()
        {
            continue;
        }
        if already_aliased_parent_ids.contains(&parent_dst.id) {
            continue;
        }
        let entry = child_variable_meta.get_mut(&output.id).unwrap();
        for (i, parent_elem) in parent_meta.elements.iter().enumerate() {
            entry.elements[i].current = parent_elem.current;
            entry.elements[i].next_offset = parent_elem.next_offset;
        }
        if !entry.initial_values.is_empty() {
            std::sync::Arc::make_mut(&mut entry.shape)
                .initial_values
                .clear();
        }
        aliased.insert(output.id);
        already_aliased_parent_ids.insert(parent_dst.id);
    }
    aliased
}

/// Assigns the input ports not `connected` yet what the parent gives them.
pub(crate) fn connect_inputs(
    context: &mut Context,
    src: &air::InstDeclaration,
    child_variable_meta: &HashMap<air::VarId, VariableMeta>,
    connected: &HashSet<air::VarId>,
) -> Result<Vec<sir::Statement>, SimulatorError> {
    let mut stmts = Vec::new();
    for input in &src.inputs {
        if connected.contains(&input.id) {
            continue;
        }
        let child_meta = child_variable_meta.get(&input.id).unwrap();

        let input_expr = &input.expr;
        if let Some(expressions) = input_port_array_elements(context, input_expr, child_meta)? {
            stmts.append(&mut context.pending_statements);
            for (element, expr) in child_meta.elements.iter().zip(expressions) {
                stmts.push(sir::Statement::Assign(sir::AssignStatement {
                    dst: element.current,
                    dst_width: child_meta.width,
                    select: None,
                    dynamic_select: None,
                    rhs_select: None,
                    expr,
                    dst_ff_current_offset: 0,
                    comb_direct: false,
                    token: src.token,
                }));
            }
            continue;
        }

        // A `string` port takes the handle of the text it is given.
        let mut sir_expr: sir::Expression =
            sir::Expression::conv_for(context, input_expr, &child_meta.r#type)?;
        // No assignment statement here to size the literal.
        size_literal_rhs(&mut sir_expr, None, None, child_meta.width);
        let element = &child_meta.elements[0];
        let assign = sir::Statement::Assign(sir::AssignStatement {
            dst: element.current,
            dst_width: child_meta.width,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: sir_expr.clone(),
            dst_ff_current_offset: 0, // not FF
            comb_direct: false,
            token: TokenRange::default(),
        });
        // A function call in the connection is inlined into pending
        // statements, which must run before the port is assigned; left
        // pending, they are flushed into whatever block converts next.
        // They form one block like a `let`, so the function's sequential
        // reassignments keep their order when statements are sorted.
        if context.pending_statements.is_empty() {
            stmts.push(assign);
        } else {
            let mut block = std::mem::take(&mut context.pending_statements);
            block.push(assign);
            stmts.push(sir::Statement::SequentialBlock(block));
        }
    }
    Ok(stmts)
}

/// Assigns the parent what the output ports not `connected` yet hold.  A concat
/// destructure (`o: {a, b}`) slices the port value MSB-first within the
/// concat's TOTAL width, truncated or zero-extended like `assign {a, b} = o`.
pub(crate) fn connect_outputs(
    context: &mut Context,
    src: &air::InstDeclaration,
    child_variable_meta: &HashMap<air::VarId, VariableMeta>,
    connected: &HashSet<air::VarId>,
) -> Result<Vec<sir::Statement>, SimulatorError> {
    let mut stmts = Vec::new();
    for output in &src.outputs {
        if connected.contains(&output.id) {
            continue;
        }
        let child_meta = child_variable_meta.get(&output.id).unwrap();
        let child_is_string = child_meta.r#type.is_string();
        let multi_dst = output.dst.len() > 1;
        let mut parent_is_string = Vec::with_capacity(output.dst.len());
        for parent_dst in &output.dst {
            let is_string = crate::ir::convert::string::is_var(context, &parent_dst.id);
            crate::ir::convert::string::check_dst(
                &parent_dst.comptime.r#type,
                &parent_dst.select,
                "a bit operation",
                &parent_dst.token,
            )?;
            // Several non-string destinations slice the port's value,
            // which for a `string` is its handle, not its text.
            if child_is_string && !is_string && multi_dst {
                return Err(SimulatorError::unsupported_string_operation(
                    "a bit operation",
                    &parent_dst.token,
                ));
            }
            parent_is_string.push(is_string);
        }
        // One dst per array element (`o: arr[2*n+:2]`) is element-wise
        // wiring, not a concat destructure of a single packed port value.
        let element_wise = multi_dst && child_meta.elements.len() == output.dst.len();
        let concat_dst = multi_dst && !element_wise;

        // Field widths for the windows below, which slice a single
        // packed child port value.
        let mut dst_widths: Vec<usize> = Vec::with_capacity(output.dst.len());
        if concat_dst {
            if child_meta.elements.len() != 1 {
                return Err(SimulatorError::unsupported_description(
                    &output.dst[0].token,
                ));
            }
            for parent_dst in &output.dst {
                // A dynamic bit-select field has no constant window.
                if !parent_dst.select.is_empty() && !parent_dst.select.is_const() {
                    return Err(SimulatorError::unsupported_description(&parent_dst.token));
                }
                let parent_scope = context.scope();
                let width = if parent_dst.select.is_empty() {
                    parent_scope
                        .variable_meta
                        .get(&parent_dst.id)
                        .ok_or_else(|| SimulatorError::unsupported_description(&parent_dst.token))?
                        .width
                } else {
                    let (beg, end) = parent_dst
                        .select
                        .eval_value(
                            &mut parent_scope.analyzer_context,
                            &parent_dst.comptime.r#type,
                            false,
                        )
                        .ok_or_else(|| {
                            SimulatorError::unsupported_description(&parent_dst.token)
                        })?;
                    beg - end + 1
                };
                dst_widths.push(width);
            }
        }
        let concat_width: usize = dst_widths.iter().sum();
        let mut remaining = concat_width;

        for (dst_idx, parent_dst) in output.dst.iter().enumerate() {
            let (
                parent_index,
                parent_select,
                parent_width,
                parent_need_dynamic,
                parent_width_shape,
                parent_kind_width,
                parent_index_is_absolute_bits,
            ) = {
                let parent_scope = context.scope();
                let unsupported = || SimulatorError::unsupported_description(&parent_dst.token);
                let parent_meta = parent_scope
                    .variable_meta
                    .get(&parent_dst.id)
                    .ok_or_else(unsupported)?;
                let parent_index = parent_dst
                    .index
                    .eval_value(&mut parent_scope.analyzer_context)
                    .ok_or_else(unsupported)?;

                let select = if !parent_dst.select.is_empty() {
                    parent_dst.select.eval_value(
                        &mut parent_scope.analyzer_context,
                        &parent_dst.comptime.r#type,
                        false,
                    )
                } else {
                    None
                };
                let need_dynamic = !parent_dst.select.is_empty() && !parent_dst.select.is_const();
                let select = if need_dynamic { None } else { select };
                let width = parent_meta.width;
                let width_shape = parent_meta.r#type.width().clone();
                let kind_width = parent_meta.r#type.kind.width().unwrap_or(1);
                let index_is_absolute_bits = !parent_meta.r#type.kind.is_enum();
                (
                    parent_index,
                    select,
                    width,
                    need_dynamic,
                    width_shape,
                    kind_width,
                    index_is_absolute_bits,
                )
            };

            let parent_dynamic_select = if parent_need_dynamic {
                Some(build_dynamic_write_select(
                    context,
                    &parent_width_shape,
                    &parent_dst.select,
                    parent_kind_width,
                    parent_index_is_absolute_bits,
                )?)
            } else {
                None
            };

            let connected_width = if concat_dst {
                concat_width
            } else if let Some(x) = &parent_dynamic_select {
                x.window
            } else {
                parent_select.map_or(parent_width, |(beg, end)| beg - end + 1)
            };
            let sign_extend =
                child_meta.r#type.signed && !child_is_string && child_meta.width < connected_width;
            let source_width = if sign_extend {
                connected_width
            } else {
                child_meta.width
            };

            // MSB-first window, clamped to the source: bits above it read
            // zero.
            let (rhs_select, field_above_port) = if concat_dst {
                let (msb, lsb) = msb_first_window(&mut remaining, dst_widths[dst_idx]);
                if lsb >= source_width {
                    (None, true)
                } else {
                    (Some((msb.min(source_width - 1), lsb)), false)
                }
            } else {
                (None, false)
            };

            let parent_scope = context.scope();
            let parent_meta = parent_scope.variable_meta.get(&parent_dst.id).unwrap();

            // Parent elements to connect: full index → 1, empty index →
            // whole array, partial constant prefix → contiguous slice.
            let parent_element_indices: Vec<usize> =
                if let Some(idx) = parent_meta.r#type.array.calc_index(&parent_index) {
                    vec![idx]
                } else if parent_index.is_empty() && !parent_meta.r#type.array.is_empty() {
                    (0..parent_meta.elements.len()).collect()
                } else if let Some(base) = partial_index_base(
                    parent_meta.r#type.array.as_slice(),
                    &parent_index,
                    child_meta.elements.len(),
                    parent_meta.elements.len(),
                ) {
                    (base..base + child_meta.elements.len()).collect()
                } else {
                    return Err(SimulatorError::unsupported_description(&parent_dst.token));
                };

            // A concat field spanning multiple parent array elements
            // has no single rhs_select window.
            if multi_dst && parent_element_indices.len() != 1 {
                return Err(SimulatorError::unsupported_description(&parent_dst.token));
            }

            // Outside element-wise wiring the child advances alongside the
            // parent, so the two element counts have to agree. They do not
            // when a port and its connection disagree on the unpacked
            // dimensions, which is illegal SystemVerilog (IEEE 1800-2023
            // 7.6) and which the analyzer reports as `mismatch_assignment`
            // -- at Warning severity, so the design still reaches here.
            // Too few child elements ran off the end; too many were
            // dropped without a word.
            if !element_wise && parent_element_indices.len() != child_meta.elements.len() {
                return Err(SimulatorError::unsupported_description(&parent_dst.token));
            }

            for (elem_idx, &parent_elem_idx) in parent_element_indices.iter().enumerate() {
                // Element-wise wiring puts one parent element per dst, so
                // the child element advances with the dst.
                let child_elem_idx = if element_wise { dst_idx } else { elem_idx };
                let child_element = &child_meta.elements[child_elem_idx];
                let parent_element = &parent_meta.elements[parent_elem_idx];

                let child_expr = if field_above_port {
                    let width = dst_widths[dst_idx];
                    sir::Expression::Value {
                        value: Value::new(0, width, false),
                        width,
                        expr_context: sir::ExpressionContext {
                            width,
                            signed: false,
                        },
                    }
                } else {
                    let read = sir::Expression::Variable {
                        var_offset: child_element.current,
                        select: None,
                        dynamic_select: None,
                        width: child_meta.width,
                        var_full_width: child_meta.width,
                        expr_context: sir::ExpressionContext {
                            width: child_meta.width,
                            signed: false,
                        },
                    };
                    // A `string` port's handle moves into a `string`; a
                    // non-string reads the port as the bytes of its text,
                    // at the width of the child's longest text.
                    if child_is_string {
                        crate::ir::convert::string::cast(
                            read,
                            child_meta.string_width,
                            parent_is_string[dst_idx],
                            "a bit operation",
                            &parent_dst.token,
                            // No context of its own: the bytes' width.
                            sir::ExpressionContext {
                                width: 0,
                                signed: false,
                            },
                        )?
                    } else if sign_extend {
                        sir::Expression::Resize {
                            x: Box::new(read),
                            width: source_width,
                            sign_extend: true,
                            expr_context: sir::ExpressionContext {
                                width: source_width,
                                signed: false,
                            },
                        }
                    } else {
                        read
                    }
                };

                let dst_var = if parent_element.is_ff() {
                    VarOffset::Ff(parent_element.next_offset)
                } else {
                    VarOffset::Comb(parent_element.current_offset())
                };

                let stmt = sir::Statement::Assign(sir::AssignStatement {
                    dst: dst_var,
                    dst_width: parent_width,
                    select: parent_select,
                    dynamic_select: parent_dynamic_select.clone().map(Box::new),
                    rhs_select,
                    expr: child_expr,
                    dst_ff_current_offset: parent_element.current_offset(),
                    comb_direct: false,
                    token: TokenRange::default(),
                });

                stmts.push(stmt);
            }
        }
    }
    Ok(stmts)
}

pub(crate) fn input_port_array_elements(
    context: &mut Context,
    input: &air::Expression,
    port: &VariableMeta,
) -> Result<Option<Vec<sir::Expression>>, SimulatorError> {
    let count = port.elements.len();
    let target = &port.r#type;
    let mut expressions = if let Some(elements) =
        crate::ir::convert::select::array_slice_elements(context, input, Some(target))?
    {
        if elements.len() != count {
            return Err(SimulatorError::unsupported_description(
                &input.token_range(),
            ));
        }
        elements
    } else if let Some(elements) = const_array_element_exprs(context, input, Some(target), count)? {
        return Ok(Some(elements));
    } else if let Some(elements) = array_literal_element_exprs(context, input, target, count)? {
        elements
    } else {
        return input_port_array_variable(context, input, port);
    };

    for expr in &mut expressions {
        size_literal_rhs(expr, None, None, port.width);
    }
    Ok(Some(expressions))
}

pub(crate) fn input_port_array_variable(
    context: &mut Context,
    input: &air::Expression,
    port: &VariableMeta,
) -> Result<Option<Vec<sir::Expression>>, SimulatorError> {
    // The shape also distinguishes a one-element array port from a scalar.
    if port.r#type.array.is_empty() {
        return Ok(None);
    }
    let air::Expression::Term(factor) = input else {
        return Ok(None);
    };
    let air::Factor::Variable(id, index, select, _) = factor.as_ref() else {
        return Ok(None);
    };
    if !select.is_empty() {
        return Ok(None);
    }

    let scope = context.scope();
    let Some(source) = scope.variable_meta.get(id) else {
        return Ok(None);
    };
    let count = port.elements.len();
    let base = if index.indices.is_empty() {
        Some(0)
    } else {
        index
            .eval_value(&mut scope.analyzer_context)
            .and_then(|indices| {
                partial_index_base(
                    source.r#type.array.as_slice(),
                    &indices,
                    count,
                    source.elements.len(),
                )
            })
    };
    let Some(base) = base else {
        return Ok(None);
    };
    let token = input.token_range();
    let elements = source
        .elements
        .get(base..base + count)
        .ok_or_else(|| SimulatorError::unsupported_description(&token))?;
    let mut expressions = Vec::with_capacity(count);
    let source_is_string = source.r#type.is_string();
    let width = if source_is_string {
        source.width
    } else {
        port.width
    };
    for element in elements {
        let read = sir::Expression::Variable {
            var_offset: element.current,
            select: None,
            dynamic_select: None,
            width,
            var_full_width: width,
            expr_context: sir::ExpressionContext {
                width,
                signed: false,
            },
        };
        let expr = if source_is_string {
            crate::ir::convert::string::cast(
                read,
                source.string_width,
                port.r#type.is_string(),
                "a bit operation",
                &token,
                sir::ExpressionContext {
                    width: port.width,
                    signed: false,
                },
            )?
        } else {
            read
        };
        expressions.push(expr);
    }
    Ok(Some(expressions))
}

/// At a hierarchy template's boundary, the parent net each clock or reset
/// port is wired to: the instance's events read it instead of the port, as
/// aliasing would.  The port copy settles with the comb logic, after the
/// derived edge that fires the event has already been taken from the parent
/// net.
pub(crate) fn clock_reset_inputs(
    context: &mut Context,
    src: &air::InstDeclaration,
    child: &air::Module,
    child_meta: &HashMap<air::VarId, VariableMeta>,
) -> HashMap<VarOffset, VarOffset> {
    let mut map: HashMap<VarOffset, VarOffset> = HashMap::default();
    let scope = context.scope();
    for input in &src.inputs {
        let Some(port) = child.variables.get(&input.id) else {
            continue;
        };
        if !(port.r#type.is_clock() || port.r#type.is_reset()) {
            continue;
        }
        let air::Expression::Term(factor) = &input.expr else {
            continue;
        };
        let air::Factor::Variable(parent_id, index, select, _) = factor.as_ref() else {
            continue;
        };
        if !index.indices.is_empty() || !select.is_empty() {
            continue;
        }
        // An event reading parent storage would race the parent's own NBA.
        if scope.ff_table.has_ff_writer(*parent_id) {
            continue;
        }
        let (Some(parent_meta), Some(child_port)) = (
            scope.variable_meta.get(parent_id),
            child_meta.get(&input.id),
        ) else {
            continue;
        };
        if parent_meta.elements.len() != child_port.elements.len()
            || parent_meta.width != child_port.width
            || parent_meta.native_bytes != child_port.native_bytes
        {
            continue;
        }
        for (c, p) in child_port.elements.iter().zip(&parent_meta.elements) {
            map.insert(c.current, p.current);
        }
    }
    map
}
