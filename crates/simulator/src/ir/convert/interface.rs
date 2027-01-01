//! Interfaces and what refers to them.

use crate::ir::analysis::access::{BitRange, gather_bit_aware_outputs};
use crate::ir::convert::context::Context;
use crate::ir::variable::{ModuleVariableMeta, VarOffset};
use crate::ir::{Event, Value, sir};
use crate::simulator_error::SimulatorError;
use crate::{HashMap, HashSet};
use std::collections::VecDeque;
use veryl_analyzer::ir as air;
use veryl_parser::token_range::TokenRange;

fn reference_copies(
    mask: &num_bigint::BigUint,
    from: &crate::ir::variable::VariableElement,
    to: &crate::ir::variable::VariableElement,
    full_width: usize,
    token: TokenRange,
    initial: bool,
) -> Vec<sir::Statement> {
    let mut statements = vec![];
    let mut bit = 0;
    while bit < full_width {
        if !mask.bit(bit as u64) {
            bit += 1;
            continue;
        }
        let lsb = bit;
        while bit + 1 < full_width && mask.bit((bit + 1) as u64) {
            bit += 1;
        }
        let msb = bit;
        let width = msb - lsb + 1;
        let select = (width != full_width).then_some((msb, lsb));
        let expr = sir::Expression::Variable {
            var_offset: from.current,
            select,
            dynamic_select: None,
            width,
            var_full_width: full_width,
            expr_context: sir::ExpressionContext {
                width,
                signed: false,
            },
        };
        let assign = sir::AssignStatement {
            dst: to.current,
            dst_width: full_width,
            select,
            dynamic_select: None,
            rhs_select: None,
            expr,
            dst_ff_current_offset: to.current_offset(),
            comb_direct: to.is_ff() && !initial,
            token,
        };
        // A dual-slot FF read-modify-write preserves other bits
        // from its next slot. Keep copied bits there too, matching
        // ordinary combinational assignment lowering.
        if to.is_ff() && to.next_offset != to.current_offset() {
            statements.push(sir::Statement::Assign(sir::AssignStatement {
                dst: VarOffset::Ff(to.next_offset),
                ..assign.clone()
            }));
        }
        statements.push(sir::Statement::Assign(assign));
        bit += 1;
    }
    statements
}

/// Port names may denote the same actual interface element. Resolve this
/// before lowering the child so procedural reads and writes use one slot.
pub(crate) fn interface_reference_bindings(
    analyzer: &mut veryl_analyzer::conv::Context,
    metas: &HashMap<air::VarId, crate::ir::variable::VariableMeta>,
    inst: &air::InstDeclaration,
    module: &air::Module,
) -> Result<Vec<air::InstInterfaceBinding>, SimulatorError> {
    fn targets(
        analyzer: &mut veryl_analyzer::conv::Context,
        metas: &HashMap<air::VarId, crate::ir::variable::VariableMeta>,
        module: &air::Module,
        binding: &air::InstInterfaceBinding,
    ) -> Option<Vec<VarOffset>> {
        let child = module.variables.get(&binding.child)?;
        let parent = metas.get(&binding.parent)?;
        if !binding.index.is_const()
            || !binding.select.is_empty()
            || child.r#type.total_width() != Some(parent.width)
        {
            return None;
        }
        let selection = binding
            .index
            .eval_selection(analyzer, &parent.r#type.array)?;
        if selection.result_start != 0 || child.r#type.total_array() != Some(selection.length) {
            return None;
        }
        Some(
            parent.elements[selection.source_start..selection.source_start + selection.length]
                .iter()
                .map(|e| e.current)
                .collect(),
        )
    }
    let mut bindings = vec![];
    let mut actuals = HashSet::default();
    for binding in &inst.interface_bindings {
        if !module
            .variables
            .get(&binding.child)
            .is_some_and(|v| v.kind == air::VarKind::Inout)
        {
            continue;
        }
        actuals.extend(
            targets(analyzer, metas, module, binding)
                .ok_or_else(|| SimulatorError::unsupported_description(&inst.token))?,
        );
        bindings.push(binding.clone());
    }
    if bindings.is_empty() {
        return Ok(bindings);
    }
    let is_modport = |id: &air::VarId| {
        module.variables.get(id).is_some_and(|v| {
            module.port_types.iter().any(|(path, (ty, _))| {
                matches!(ty.kind, air::TypeKind::Modport(..)) && v.path.starts_with(&path.0)
            })
        })
    };
    let mut candidates = vec![];
    for input in &inst.inputs {
        if is_modport(&input.id)
            && let air::Expression::Term(factor) = &input.expr
            && let air::Factor::Variable(parent, index, select, _) = factor.as_ref()
        {
            candidates.push(air::InstInterfaceBinding {
                child: input.id,
                parent: *parent,
                index: index.clone(),
                select: select.clone(),
            });
        }
    }
    for output in &inst.outputs {
        if is_modport(&output.id)
            && let [dst] = output.dst.as_slice()
        {
            candidates.push(air::InstInterfaceBinding {
                child: output.id,
                parent: dst.id,
                index: dst.index.clone(),
                select: dst.select.clone(),
            });
        }
    }
    for binding in candidates {
        if let Some(selected) = targets(analyzer, metas, module, &binding)
            && selected.iter().any(|offset| actuals.contains(offset))
        {
            bindings.push(binding);
        }
    }
    Ok(bindings)
}

pub(crate) fn interface_reference_aliases(
    context: &mut Context,
    inst: &air::InstDeclaration,
    module: &air::Module,
    bindings: &[air::InstInterfaceBinding],
) -> Result<Vec<Vec<(air::VarId, usize)>>, SimulatorError> {
    let mut groups: HashMap<VarOffset, Vec<(air::VarId, usize)>> = HashMap::default();
    for binding in bindings {
        let Some(child) = module.variables.get(&binding.child) else {
            continue;
        };
        let scope = context.scope();
        let parent = scope
            .variable_meta
            .get(&binding.parent)
            .ok_or_else(|| SimulatorError::unsupported_description(&inst.token))?;
        if !binding.index.is_const()
            || !binding.select.is_empty()
            || child.r#type.total_width() != Some(parent.width)
        {
            return Err(SimulatorError::unsupported_description(&inst.token));
        }
        let selection = binding
            .index
            .eval_selection(&mut scope.analyzer_context, &parent.r#type.array)
            .ok_or_else(|| SimulatorError::unsupported_description(&inst.token))?;
        if selection.result_start != 0 || child.r#type.total_array() != Some(selection.length) {
            return Err(SimulatorError::unsupported_description(&inst.token));
        }
        for element in 0..selection.length {
            let group = groups
                .entry(parent.elements[selection.source_start + element].current)
                .or_default();
            let member = (binding.child, element);
            if !group.contains(&member) {
                group.push(member);
            }
        }
    }
    Ok(groups.into_values().filter(|g| g.len() > 1).collect())
}

pub(crate) fn coalesce_interface_references(
    groups: &[Vec<(air::VarId, usize)>],
    metas: &mut HashMap<air::VarId, crate::ir::variable::VariableMeta>,
) {
    if groups.is_empty() {
        return;
    }
    for group in groups {
        // An FF writer needs FF storage. Combinational writes to that shared
        // slot use the existing direct-store and shadow-mirroring lowering.
        let uniform_ff = group
            .iter()
            .find(|(id, _)| metas[id].elements.iter().all(|e| e.is_ff()));
        let shared = uniform_ff
            .map(|(id, element)| &metas[id].elements[*element])
            .or_else(|| {
                group
                    .iter()
                    .map(|(id, element)| &metas[id].elements[*element])
                    .find(|e| e.is_ff())
            })
            .unwrap_or(&metas[&group[0].0].elements[group[0].1])
            .clone();
        for (id, element) in group {
            metas.get_mut(id).unwrap().elements[*element] = shared.clone();
        }
    }
    for meta in metas.values_mut() {
        if meta.elements.len() < 2 {
            continue;
        }
        let first = &meta.elements[0];
        let stride = meta.elements[1].current_offset() - first.current_offset();
        let uniform = meta.elements.iter().enumerate().all(|(i, element)| {
            element.is_ff() == first.is_ff()
                && element.current_offset() == first.current_offset() + stride * i as isize
                && (!first.is_ff()
                    || element.next_offset == first.next_offset + stride * i as isize)
        });
        if meta.uniform_buffer != uniform {
            std::sync::Arc::make_mut(&mut meta.shape).uniform_buffer = uniform;
        }
    }
}

pub(crate) fn connect_interface_references(
    context: &mut Context,
    inst: &air::InstDeclaration,
    module: &air::Module,
    child_metas: &HashMap<air::VarId, crate::ir::variable::VariableMeta>,
    bindings: &[air::InstInterfaceBinding],
) -> Result<Vec<sir::Statement>, SimulatorError> {
    let mut statements = vec![];
    let mut output_masks: HashMap<VarOffset, num_bigint::BigUint> = HashMap::default();
    for binding in bindings {
        if let Some(child) = child_metas.get(&binding.child) {
            let elements = child.elements.len();
            let masks = if module.is_direction_free_member(binding.child) {
                module.write_summary.driven_masks(binding.child, elements)
            } else if inst.outputs.iter().any(|o| o.id == binding.child) {
                vec![(num_bigint::BigUint::from(1u32) << child.width) - 1u32; elements]
            } else {
                vec![num_bigint::BigUint::default(); elements]
            };
            for (meta, mask) in child.elements.iter().zip(masks) {
                *output_masks.entry(meta.current).or_default() |= mask;
            }
        }
    }
    let mut connected = HashSet::default();
    for binding in bindings {
        let child = child_metas
            .get(&binding.child)
            .ok_or_else(|| SimulatorError::unsupported_description(&inst.token))?;
        let scope = context.scope();
        let parent = scope
            .variable_meta
            .get(&binding.parent)
            .cloned()
            .ok_or_else(|| SimulatorError::unsupported_description(&inst.token))?;
        if !binding.index.is_const() {
            return Err(SimulatorError::unsupported_description(&inst.token));
        }
        let selection = binding
            .index
            .eval_selection(&mut scope.analyzer_context, &parent.r#type.array)
            .ok_or_else(|| SimulatorError::unsupported_description(&inst.token))?;
        if !binding.select.is_empty()
            || parent.width != child.width
            || selection.result_start != 0
            || selection.length != child.elements.len()
        {
            return Err(SimulatorError::unsupported_description(&inst.token));
        }
        let full = (num_bigint::BigUint::from(1u32) << child.width) - 1u32;
        for (element, child_element) in child.elements.iter().enumerate() {
            let parent_element = &parent.elements[selection.source_start + element];
            if !connected.insert((parent_element.current, child_element.current)) {
                continue;
            }
            let output_mask = output_masks
                .get(&child_element.current)
                .cloned()
                .unwrap_or_default()
                & &full;
            let input_mask = &full ^ &output_mask;
            for (mask, from, to) in [
                (&input_mask, parent_element, child_element),
                (&output_mask, child_element, parent_element),
            ] {
                statements.extend(reference_copies(
                    mask,
                    from,
                    to,
                    child.width,
                    inst.token,
                    false,
                ));
            }
        }
    }
    Ok(statements)
}

/// Initial stores operate on the referenced net even when its runtime writer
/// lives in a child. Recover the binding tree from metas so cached subtrees
/// receive the same initialization as freshly lowered instances.
pub(crate) fn propagate_interface_initialization(
    module: &air::Module,
    metas: &HashMap<air::VarId, crate::ir::variable::VariableMeta>,
    children: &[ModuleVariableMeta],
    events: &mut HashMap<Event, Vec<sir::Statement>>,
) -> Result<(), SimulatorError> {
    if !events.keys().any(Event::is_initial) {
        return Ok(());
    }
    struct Binding {
        from: crate::ir::variable::VariableElement,
        to: crate::ir::variable::VariableElement,
        mask: num_bigint::BigUint,
        width: usize,
        token: TokenRange,
    }
    fn collect(
        module: &air::Module,
        metas: &HashMap<air::VarId, crate::ir::variable::VariableMeta>,
        children: &[ModuleVariableMeta],
        bindings: &mut Vec<Binding>,
    ) -> Result<(), SimulatorError> {
        let mut analyzer = None;
        for decl in &module.declarations {
            let air::Declaration::Inst(inst) = decl else {
                continue;
            };
            let air::Component::Module(child_module) = inst.component.as_ref() else {
                continue;
            };
            let Some(child_meta) = children
                .iter()
                .find(|m| m.name == inst.name && m.hierarchy == inst.hierarchy)
            else {
                continue;
            };
            let references = if inst.interface_bindings.iter().any(|b| {
                child_module
                    .variables
                    .get(&b.child)
                    .is_some_and(|v| v.kind == air::VarKind::Inout)
            }) {
                let analyzer = analyzer.get_or_insert_with(|| {
                    let mut analyzer = veryl_analyzer::conv::Context::default();
                    analyzer.variables = module.variables.clone();
                    analyzer.functions = module.functions.clone();
                    analyzer
                });
                interface_reference_bindings(analyzer, metas, inst, child_module)?
            } else {
                vec![]
            };
            for binding in &references {
                let (Some(parent), Some(child)) = (
                    metas.get(&binding.parent),
                    child_meta.variable_meta.get(&binding.child),
                ) else {
                    continue;
                };
                let analyzer = analyzer.get_or_insert_with(|| {
                    let mut analyzer = veryl_analyzer::conv::Context::default();
                    analyzer.variables = module.variables.clone();
                    analyzer.functions = module.functions.clone();
                    analyzer
                });
                let Some(selection) = binding.index.eval_selection(analyzer, &parent.r#type.array)
                else {
                    continue;
                };
                let direction_free = child_module.is_direction_free_member(binding.child);
                let elements = child.elements.len();
                let full = (num_bigint::BigUint::from(1u32) << child.width) - 1u32;
                let (output_masks, initial_masks) = if direction_free {
                    let summary = &child_module.write_summary;
                    let initial = if summary.writes(binding.child).next().is_some() {
                        summary.written_masks(binding.child, elements)
                    } else {
                        vec![full.clone(); elements]
                    };
                    (summary.driven_masks(binding.child, elements), initial)
                } else if inst.outputs.iter().any(|o| o.id == binding.child) {
                    (vec![full.clone(); elements], vec![full.clone(); elements])
                } else {
                    (
                        vec![num_bigint::BigUint::default(); elements],
                        vec![full.clone(); elements],
                    )
                };
                for ((element, child_element), (output_mask, initial_mask)) in child
                    .elements
                    .iter()
                    .enumerate()
                    .zip(output_masks.into_iter().zip(initial_masks))
                {
                    let parent_element = &parent.elements[selection.source_start + element];
                    if output_mask != 0u32.into() {
                        bindings.push(Binding {
                            from: parent_element.clone(),
                            to: child_element.clone(),
                            mask: output_mask,
                            width: child.width,
                            token: inst.token,
                        });
                    }
                    // Any initial store in the child reaches the same net,
                    // including bits with a runtime writer in the child.
                    if initial_mask != 0u32.into() {
                        bindings.push(Binding {
                            from: child_element.clone(),
                            to: parent_element.clone(),
                            mask: initial_mask,
                            width: child.width,
                            token: inst.token,
                        });
                    }
                }
            }
            collect(
                child_module,
                &child_meta.variable_meta,
                &child_meta.children,
                bindings,
            )?;
        }
        Ok(())
    }
    let mut bindings = vec![];
    collect(module, metas, children, &mut bindings)?;
    if bindings.is_empty() {
        return Ok(());
    }
    fn rewrite(statements: &mut Vec<sir::Statement>, bindings: &HashMap<VarOffset, Vec<&Binding>>) {
        let mut result = vec![];
        for mut statement in std::mem::take(statements) {
            match &mut statement {
                sir::Statement::If(x) => {
                    rewrite(&mut x.true_side, bindings);
                    rewrite(&mut x.false_side, bindings);
                    result.push(statement);
                    continue;
                }
                sir::Statement::Case(x) => {
                    for arm in &mut x.arms {
                        rewrite(&mut arm.body, bindings);
                    }
                    rewrite(&mut x.default, bindings);
                    result.push(statement);
                    continue;
                }
                sir::Statement::For(x) => {
                    rewrite(&mut x.body, bindings);
                    result.push(statement);
                    continue;
                }
                sir::Statement::SequentialBlock(body) | sir::Statement::Gated(_, body) => {
                    rewrite(body, bindings);
                    result.push(statement);
                    continue;
                }
                _ => {}
            }
            if let sir::Statement::AssignDynamic(x) = &statement {
                // Match only referenced elements, keeping unconnected storage
                // on the original path. Test the index before executing the
                // store so an RHS/LHS update cannot change which alias receives it.
                let mut indices: Vec<_> = bindings
                    .keys()
                    .filter_map(|offset| {
                        if offset.is_ff() != x.dst_base.is_ff() {
                            return None;
                        }
                        let delta = offset.raw() - x.dst_base.raw();
                        if x.dst_stride == 0 || delta % x.dst_stride != 0 {
                            return None;
                        }
                        let index = delta / x.dst_stride;
                        (index >= 0 && (index as usize) < x.dst_num_elements)
                            .then_some(index as usize)
                    })
                    .collect();
                if x.dst_stride == 0 && bindings.contains_key(&x.dst_base) {
                    indices.extend(0..x.dst_num_elements);
                }
                // A narrow index cannot address every element. Avoid
                // truncating an unreachable element into a matching index.
                let index_bits = x
                    .dst_index_expr
                    .width()
                    .saturating_sub(usize::from(x.dst_index_expr.expr_context().signed));
                indices.retain(|index| {
                    index_bits >= usize::BITS as usize || (*index >> index_bits) == 0
                });
                indices.sort_unstable();
                indices.dedup();
                if !indices.is_empty() {
                    let mut fallback = vec![statement.clone()];
                    for index in indices.into_iter().rev() {
                        let slot = x.dst_base.raw() + x.dst_stride * index as isize;
                        let mut body = vec![sir::Statement::Assign(sir::AssignStatement {
                            dst: VarOffset::new(x.dst_base.is_ff(), slot),
                            dst_width: x.dst_width,
                            select: x.select,
                            dynamic_select: x.dynamic_select.clone(),
                            rhs_select: x.rhs_select,
                            expr: x.expr.clone(),
                            dst_ff_current_offset: x.dst_ff_current_base_offset
                                + x.dst_stride * index as isize,
                            comb_direct: x.comb_direct,
                            token: TokenRange::default(),
                        })];
                        rewrite(&mut body, bindings);
                        let width = x.dst_index_expr.width();
                        let operand_context = x.dst_index_expr.expr_context();
                        let cond = sir::Expression::Binary {
                            x: Box::new(x.dst_index_expr.clone()),
                            op: air::Op::Eq,
                            y: Box::new(sir::Expression::Value {
                                value: Value::new(index as u64, width, operand_context.signed),
                                width,
                                expr_context: *operand_context,
                            }),
                            width: 1,
                            expr_context: sir::ExpressionContext {
                                width: 1,
                                signed: false,
                            },
                        };
                        fallback = vec![sir::Statement::If(sir::IfStatement {
                            cond: Some(cond),
                            true_side: body,
                            false_side: fallback,
                        })];
                    }
                    result.extend(fallback);
                    continue;
                }
            }
            let mut written = vec![];
            match &statement {
                sir::Statement::Assign(x) => written.push((x.dst, x.select)),
                sir::Statement::SystemFunctionCall(sir::SystemFunctionCall::Readmemh {
                    elements,
                    ..
                }) => {
                    written.extend(elements.iter().map(|e| (e.current, None)));
                }
                _ => {}
            }
            let mut stores = vec![statement];
            let coverage = |range: BitRange, width: usize| match range {
                Some((msb, lsb)) => {
                    ((num_bigint::BigUint::from(1u32) << (msb - lsb + 1)) - 1u32) << lsb
                }
                None => (num_bigint::BigUint::from(1u32) << width) - 1u32,
            };
            let mut seen: HashMap<VarOffset, num_bigint::BigUint> = HashMap::default();
            for (offset, range) in &written {
                if let Some(edges) = bindings.get(offset) {
                    *seen.entry(*offset).or_default() |= coverage(*range, edges[0].width);
                }
            }
            let mut pending: VecDeque<_> = written.into();
            while let Some((offset, range)) = pending.pop_front() {
                let Some(edges) = bindings.get(&offset) else {
                    continue;
                };
                for binding in edges {
                    let mask = coverage(range, binding.width) & &binding.mask;
                    let previous = seen.entry(binding.to.current).or_default();
                    let mask = &mask ^ (&mask & &*previous);
                    if mask == 0u32.into() {
                        continue;
                    }
                    *previous |= &mask;
                    let copies = reference_copies(
                        &mask,
                        &binding.from,
                        &binding.to,
                        binding.width,
                        binding.token,
                        true,
                    );
                    let mut outputs = vec![];
                    for copy in &copies {
                        gather_bit_aware_outputs(copy, &mut outputs);
                    }
                    pending.extend(outputs);
                    stores.extend(copies);
                }
            }
            // A testbench settles comb logic between statements. Keep the
            // original store and reference updates atomic, or the runtime
            // output copy can overwrite the new parent value first.
            if stores.len() > 1 {
                result.push(sir::Statement::SequentialBlock(stores));
            } else {
                result.extend(stores);
            }
        }
        *statements = result;
    }
    let mut edges: HashMap<VarOffset, Vec<&Binding>> = HashMap::default();
    for binding in &bindings {
        edges.entry(binding.from.current).or_default().push(binding);
    }
    for (event, statements) in events {
        if event.is_initial() {
            rewrite(statements, &edges);
        }
    }
    Ok(())
}
