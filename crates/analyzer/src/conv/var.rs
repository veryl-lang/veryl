use crate::analyzer_error::InvalidSelectKind;
use crate::conv::checker::separator::check_separator;
use crate::conv::{Context, Conv, generate_block_label};
use crate::ir::{self, IrResult, VarPath, VarPathSelect, VarSelect, VarSelectOp};
use crate::namespace::Namespace;
use crate::symbol::{Symbol, SymbolKind};
use crate::symbol_path::{GenericSymbol, GenericSymbolPath};
use crate::symbol_table;
use crate::{AnalyzerError, ir_error};
use veryl_parser::resource_table::StrId;
use veryl_parser::token_range::TokenRange;
use veryl_parser::veryl_grammar_trait::*;
use veryl_parser::veryl_token::Token;

impl Conv<&Identifier> for VarPath {
    fn conv(_context: &mut Context, value: &Identifier) -> IrResult<Self> {
        Ok(VarPath(vec![value.text()]))
    }
}

impl Conv<&ScopedIdentifier> for VarPath {
    fn conv(_context: &mut Context, value: &ScopedIdentifier) -> IrResult<Self> {
        let mut path = Vec::new();
        match value.scoped_identifier_group.as_ref() {
            ScopedIdentifierGroup::DollarIdentifier(x) => {
                path.push(x.dollar_identifier.dollar_identifier_token.token.text);
            }
            ScopedIdentifierGroup::IdentifierScopedIdentifierOpt(x) => {
                path.push(x.identifier.identifier_token.token.text);
            }
        }

        for x in &value.scoped_identifier_list {
            path.push(x.identifier.identifier_token.token.text);
        }

        Ok(VarPath(path))
    }
}

impl Conv<&SelectOperator> for VarSelectOp {
    fn conv(_context: &mut Context, value: &SelectOperator) -> IrResult<Self> {
        let ret = match value {
            SelectOperator::Colon(_) => VarSelectOp::Colon,
            SelectOperator::PlusColon(_) => VarSelectOp::PlusColon,
            SelectOperator::MinusColon(_) => VarSelectOp::MinusColon,
            SelectOperator::Step(_) => VarSelectOp::Step,
        };
        Ok(ret)
    }
}

fn check_select_type(context: &mut Context, expr: &mut ir::Expression, value: &Expression) {
    let token: TokenRange = value.into();
    let comptime = expr.eval_comptime(context, None);
    if comptime.r#type.is_type() {
        context.insert_error(AnalyzerError::invalid_factor(
            None,
            &comptime.r#type.to_string(),
            &token,
            &[],
        ));
    }
}

// Check before selections on different path components are flattened into one
// VarSelect. Only interface instances (including modport/interface ports) need
// constant indices; their data members may still be selected dynamically.
fn check_interface_instance_select(
    context: &mut Context,
    expr: &ir::Expression,
    source: &Expression,
) {
    let Some((path, _)) = context.select_paths.last() else {
        return;
    };
    if context
        .var_paths
        .get(path)
        .is_some_and(|(_, x)| x.r#type.is_interface())
        && !expr.comptime().is_elaboration_const()
    {
        context.insert_error(AnalyzerError::non_constant_interface_instance_select(
            &source.into(),
        ));
    }
}

// SystemVerilog requires constant bounds for part-selects: the width for
// indexed part-selects (`+:`/`-:`/`step`), and BOTH bounds for a `[msb:lsb]`
// range (`Colon`). A runtime bound is unsynthesizable, so reject it.
// The comptimes must already be evaluated (via check_select_type).
fn check_part_select_width(
    context: &mut Context,
    op: &VarSelectOp,
    base: &ir::Expression,
    bound: &ir::Expression,
) {
    let bound_const = bound.comptime().is_elaboration_const();
    if !bound_const
        && matches!(
            op,
            VarSelectOp::PlusColon
                | VarSelectOp::MinusColon
                | VarSelectOp::Step
                | VarSelectOp::Colon
        )
    {
        context.insert_error(AnalyzerError::non_constant_select_width(
            &bound.token_range(),
        ));
    }
    // A `[msb:lsb]` range also needs a constant base index (the msb).
    let base_const = base.comptime().is_elaboration_const();
    if matches!(op, VarSelectOp::Colon) && !base_const {
        context.insert_error(AnalyzerError::non_constant_select_width(
            &base.token_range(),
        ));
    }
}

impl Conv<&ScopedIdentifier> for VarPathSelect {
    fn conv(context: &mut Context, value: &ScopedIdentifier) -> IrResult<Self> {
        let var_path: VarPath = Conv::conv(context, value)?;
        let token: TokenRange = value.into();
        Ok(VarPathSelect(var_path, VarSelect::default(), token))
    }
}

/// Resolves one hop segment of a hierarchical reference. Within a known `scope`
/// (the previous hop's inner namespace) the lookup is direct; the first hop
/// crosses an instance boundary the symbol table treats as invisible, so its
/// target is recovered from where that walk stopped.
fn resolve_hop_symbol(
    generic_path: &GenericSymbolPath,
    scope: Option<&Namespace>,
    base_token: &Token,
) -> Option<Symbol> {
    if let Some(scope) = scope {
        Some((*symbol_table::resolve((base_token.text, scope)).ok()?.found).clone())
    } else {
        let i = generic_path.paths.len() - 1;
        let symbol = match symbol_table::resolve_base_path(generic_path, i, base_token.id) {
            Ok(symbol) => (*symbol.found).clone(),
            Err(err) => *err.last_found?,
        };
        // `last_found` is wherever the invisible walk stopped; require it to be
        // this segment so a deeper hop is not read as the node it stopped at.
        (symbol.token.text == base_token.text).then_some(symbol)
    }
}

/// The inner namespace of the module an instance instantiates, so a plain
/// instance hop (`u_mid`) can be descended before resolving a generate block
/// below it (`u_mid.g_leaf[0]`).
fn instance_module_scope(inst: &Symbol) -> Option<Namespace> {
    let SymbolKind::Instance(prop) = &inst.kind else {
        return None;
    };
    let type_symbol =
        symbol_table::resolve((&prop.type_name.generic_path(), &inst.namespace)).ok()?;
    Some(type_symbol.found.inner_namespace())
}

/// Folds a `g_leaf[0]` generate-block hop into one `label[index]` segment, the
/// form the IR stores the block (and its genvar variable path) under.
fn fold_generate_block_index(
    context: &mut Context,
    block: &Symbol,
    base_token: &Token,
    selects: &[ExpressionIdentifierList0List],
) -> Option<StrId> {
    if !matches!(block.kind, SymbolKind::Block) {
        return None;
    }
    const_generate_block_label(context, base_token, selects)
}

/// `label[index]` for a hop whose subscript is a constant.
fn const_generate_block_label(
    context: &mut Context,
    base_token: &Token,
    selects: &[ExpressionIdentifierList0List],
) -> Option<StrId> {
    // A generate block has one index dimension and no range.
    let [select] = selects else {
        return None;
    };
    if select.select.select_opt.is_some() {
        return None;
    }

    // Generate elaboration is static, so the subscript must be constant.
    let mut index: ir::Expression = Conv::conv(context, select.select.expression.as_ref()).ok()?;
    let comptime = index.eval_comptime(context, None);
    if !comptime.is_const {
        return None;
    }
    let index = comptime.get_value().ok()?.to_usize()?;
    Some(generate_block_label(base_token.text, index))
}

/// Whether the instance reached by `prefix` (from a testbench instance) holds
/// a generate block `label` right below it, or `None` while the testbench
/// instance is not converted yet.
fn elaborated_generate_block(context: &Context, prefix: &[StrId], label: StrId) -> Option<bool> {
    let (&head, mut rest) = prefix.split_first()?;
    let component = context.inst_components.get(&head)?;
    let mut component = component.as_ref();
    loop {
        let ir::Component::Module(module) = component else {
            return Some(false);
        };
        let opens_block = |path: &[StrId]| {
            path.len() > rest.len() && path[..rest.len()] == *rest && path[rest.len()] == label
        };
        if module.variables.values().any(|x| opens_block(&x.path.0))
            || module.declarations.iter().any(|x| match x {
                ir::Declaration::Inst(x) => opens_block(&x.hierarchy),
                _ => false,
            })
        {
            return Some(true);
        }
        let child = module.declarations.iter().find_map(|x| match x {
            ir::Declaration::Inst(x) => ir::qualified_prefix_len(&x.hierarchy, x.name, rest)
                .map(|consumed| (&x.component, consumed)),
            _ => None,
        });
        let Some((child, consumed)) = child else {
            return Some(false);
        };
        component = child.as_ref();
        rest = &rest[consumed..];
    }
}

impl Conv<&ExpressionIdentifier> for VarPathSelect {
    fn conv(context: &mut Context, value: &ExpressionIdentifier) -> IrResult<Self> {
        // Unwound here because the walk returns early on an invalid select.
        let select_paths = context.select_paths.len();
        let select_dims = context.select_dims.len();
        let ret = conv_expression_identifier(context, value);
        context.select_paths.truncate(select_paths);
        context.select_dims.truncate(select_dims);
        ret
    }
}

/// Whether `symbol` is declared as a scalar `logic`/`bit` (no width, no
/// array). A modport member stands for the interface variable behind it.
fn is_scalar_symbol(symbol: &Symbol) -> bool {
    let symbol = match &symbol.kind {
        SymbolKind::ModportVariableMember(x) => match symbol_table::get(x.variable) {
            Some(x) => x,
            None => return false,
        },
        _ => symbol.clone(),
    };
    symbol.kind.get_type().is_some_and(|x| x.is_scalar())
}

fn conv_expression_identifier(
    context: &mut Context,
    value: &ExpressionIdentifier,
) -> IrResult<VarPathSelect> {
    check_separator(context, value);

    let mut path: VarPath = Conv::conv(context, value.scoped_identifier.as_ref())?;
    let mut generic_path: GenericSymbolPath = value.scoped_identifier.as_ref().into();
    let mut select = VarSelect::default();
    let token: TokenRange = value.into();
    let mut end: Option<(VarSelectOp, ir::Expression)> = None;

    context.select_dims.push(0);

    // SV rejects a select on a scalar, and the IR cannot tell `logic` from
    // `logic<1>` (both carry a width of 1), so the declaration is checked here.
    if !value.expression_identifier_list.is_empty()
        && let Ok(symbol) = symbol_table::resolve(value.scoped_identifier.as_ref())
        && is_scalar_symbol(&symbol.found)
    {
        context.insert_error(AnalyzerError::invalid_select(
            &InvalidSelectKind::Scalar,
            &token,
            &[],
        ));
        return Err(ir_error!(token));
    }

    for x in &value.expression_identifier_list {
        if end.is_some() {
            context.insert_error(AnalyzerError::invalid_select(
                &InvalidSelectKind::SelectAfterRange,
                &token,
                &[],
            ));
            return Err(ir_error!(token));
        }
        context
            .select_paths
            .push((path.clone(), generic_path.clone()));
        let base_value = x.select.expression.as_ref();
        let mut base = Conv::conv(context, base_value)?;
        check_select_type(context, &mut base, base_value);
        check_interface_instance_select(context, &base, base_value);
        if let Some(x) = &x.select.select_opt {
            let op = Conv::conv(context, x.select_operator.as_ref())?;
            let mut bound = Conv::conv(context, x.expression.as_ref())?;
            check_select_type(context, &mut bound, &x.expression);
            check_part_select_width(context, &op, &base, &bound);
            end = Some((op, bound));
        }
        select.push(base);
        context.select_paths.pop();
        context.inc_select_dim();
    }

    let mut current_scope: Option<Namespace> = None;
    // The symbol table names only the first branch of an `if` generate after
    // its label, so below one the symbols may describe a branch that is not
    // live; the elaborated DUT decides there instead.
    let mut below_if_generate = false;
    for x in &value.expression_identifier_list0 {
        let base_token = x.identifier.identifier_token.token;
        path.push(base_token.text);
        generic_path.paths.push(GenericSymbol {
            base: base_token,
            arguments: vec![],
        });

        // Cross-instance hops only appear in test modules; gating the lookups
        // there keeps them off the hot path for ordinary RTL member accesses.
        let hop = if context.in_test_module {
            resolve_hop_symbol(&generic_path, current_scope.as_ref(), &base_token)
        } else {
            None
        };

        let indexed = !x.expression_identifier_list0_list.is_empty();
        let elaborated = if below_if_generate && indexed {
            const_generate_block_label(context, &base_token, &x.expression_identifier_list0_list)
                .and_then(|folded| {
                    let prefix = &path.0[..path.0.len() - 1];
                    elaborated_generate_block(context, prefix, folded).map(|x| (folded, x))
                })
        } else {
            None
        };
        if let Some((folded, true)) = elaborated {
            *path.0.last_mut().unwrap() = folded;
            current_scope = None;
            continue;
        }

        // Generate-block hop: absorb `[0]` into the segment, then descend so a
        // nested generate hop resolves in the block's scope.
        if elaborated.is_none()
            && let Some(symbol) = &hop
            && indexed
            && let Some(folded) = fold_generate_block_index(
                context,
                symbol,
                &base_token,
                &x.expression_identifier_list0_list,
            )
        {
            *path.0.last_mut().unwrap() = folded;
            current_scope = Some(symbol.inner_namespace());
            continue;
        }

        // An unindexed generate-block hop (`if` generate) descends into the
        // block; a plain-instance hop into the instantiated module, so a
        // following generate hop resolves there. Any other node ends the chain.
        current_scope = hop.as_ref().and_then(|symbol| {
            if matches!(symbol.kind, SymbolKind::Block) && !indexed {
                below_if_generate = true;
                Some(symbol.inner_namespace())
            } else {
                instance_module_scope(symbol)
            }
        });

        // Same scalar rule for a selected member (`s.x[0]` on a scalar `x`).
        if indexed
            && !below_if_generate
            && let Ok(symbol) = symbol_table::resolve_base_path(
                &generic_path,
                generic_path.paths.len() - 1,
                base_token.id,
            )
            && is_scalar_symbol(&symbol.found)
        {
            context.insert_error(AnalyzerError::invalid_select(
                &InvalidSelectKind::Scalar,
                &token,
                &[],
            ));
            return Err(ir_error!(token));
        }

        context
            .select_paths
            .push((path.clone(), generic_path.clone()));
        context.reset_select_dim();
        for x in &x.expression_identifier_list0_list {
            if end.is_some() {
                context.insert_error(AnalyzerError::invalid_select(
                    &InvalidSelectKind::SelectAfterRange,
                    &token,
                    &[],
                ));
                return Err(ir_error!(token));
            }
            let base_value = x.select.expression.as_ref();
            let mut base = Conv::conv(context, base_value)?;
            check_select_type(context, &mut base, base_value);
            check_interface_instance_select(context, &base, base_value);
            if let Some(x) = &x.select.select_opt {
                let op = Conv::conv(context, x.select_operator.as_ref())?;
                let mut bound = Conv::conv(context, x.expression.as_ref())?;
                check_select_type(context, &mut bound, &x.expression);
                check_part_select_width(context, &op, &base, &bound);
                end = Some((op, bound));
            }
            select.push(base);
            context.inc_select_dim();
        }
        context.select_paths.pop();
    }

    context.select_dims.pop();

    select.1 = end;

    Ok(VarPathSelect(path, select, token))
}

impl Conv<&HierarchicalIdentifier> for VarPathSelect {
    fn conv(context: &mut Context, value: &HierarchicalIdentifier) -> IrResult<Self> {
        // Unwound here because the walk returns early on an invalid select.
        let select_paths = context.select_paths.len();
        let select_dims = context.select_dims.len();
        let ret = conv_hierarchical_identifier(context, value);
        context.select_paths.truncate(select_paths);
        context.select_dims.truncate(select_dims);
        ret
    }
}

fn conv_hierarchical_identifier(
    context: &mut Context,
    value: &HierarchicalIdentifier,
) -> IrResult<VarPathSelect> {
    let mut path: VarPath = Conv::conv(context, value.identifier.as_ref())?;
    let mut generic_path: GenericSymbolPath = value.identifier.as_ref().into();
    let mut select = VarSelect::default();
    let token: TokenRange = value.into();
    let mut end: Option<(VarSelectOp, ir::Expression)> = None;

    context.select_dims.push(0);

    // An assignment target reaches here rather than through
    // `ExpressionIdentifier`; a select on a scalar is rejected the same way.
    if !value.hierarchical_identifier_list.is_empty()
        && let Ok(symbol) = symbol_table::resolve(value.identifier.as_ref())
        && is_scalar_symbol(&symbol.found)
    {
        context.insert_error(AnalyzerError::invalid_select(
            &InvalidSelectKind::Scalar,
            &token,
            &[],
        ));
        return Err(ir_error!(token));
    }

    for x in &value.hierarchical_identifier_list {
        if end.is_some() {
            context.insert_error(AnalyzerError::invalid_select(
                &InvalidSelectKind::SelectAfterRange,
                &token,
                &[],
            ));
            return Err(ir_error!(token));
        }
        context
            .select_paths
            .push((path.clone(), generic_path.clone()));
        let base_value = x.select.expression.as_ref();
        let mut base = Conv::conv(context, base_value)?;
        check_select_type(context, &mut base, base_value);
        check_interface_instance_select(context, &base, base_value);
        if let Some(x) = &x.select.select_opt {
            let op = Conv::conv(context, x.select_operator.as_ref())?;
            let mut bound = Conv::conv(context, x.expression.as_ref())?;
            check_select_type(context, &mut bound, &x.expression);
            check_part_select_width(context, &op, &base, &bound);
            end = Some((op, bound));
        }
        select.push(base);
        context.select_paths.pop();
        context.inc_select_dim();
    }

    for x in &value.hierarchical_identifier_list0 {
        path.push(x.identifier.identifier_token.token.text);
        let member_token = x.identifier.identifier_token.token;
        generic_path.paths.push(GenericSymbol {
            base: x.identifier.identifier_token.token,
            arguments: vec![],
        });

        // Same rule for a selected member as an assignment target.
        if !x.hierarchical_identifier_list0_list.is_empty()
            && let Ok(symbol) = symbol_table::resolve_base_path(
                &generic_path,
                generic_path.paths.len() - 1,
                member_token.id,
            )
            && is_scalar_symbol(&symbol.found)
        {
            context.insert_error(AnalyzerError::invalid_select(
                &InvalidSelectKind::Scalar,
                &token,
                &[],
            ));
            return Err(ir_error!(token));
        }

        context
            .select_paths
            .push((path.clone(), generic_path.clone()));
        context.reset_select_dim();
        for x in &x.hierarchical_identifier_list0_list {
            if end.is_some() {
                context.insert_error(AnalyzerError::invalid_select(
                    &InvalidSelectKind::SelectAfterRange,
                    &token,
                    &[],
                ));
                return Err(ir_error!(token));
            }
            let base_value = x.select.expression.as_ref();
            let mut base = Conv::conv(context, base_value)?;
            check_select_type(context, &mut base, base_value);
            check_interface_instance_select(context, &base, base_value);
            if let Some(x) = &x.select.select_opt {
                let op = Conv::conv(context, x.select_operator.as_ref())?;
                let mut bound = Conv::conv(context, x.expression.as_ref())?;
                check_select_type(context, &mut bound, &x.expression);
                check_part_select_width(context, &op, &base, &bound);
                end = Some((op, bound));
            }
            select.push(base);
            context.inc_select_dim();
        }
        context.select_paths.pop();
    }

    context.select_dims.pop();

    select.1 = end;

    Ok(VarPathSelect(path, select, token))
}

impl Conv<&Expression> for Vec<VarPathSelect> {
    fn conv(context: &mut Context, value: &Expression) -> IrResult<Self> {
        let mut ret = vec![];

        // An anonymous loop variable is also registered as `_`.
        if value.is_anonymous_expression() {
            return Ok(ret);
        }

        if let Some(x) = value.unwrap_factor() {
            match x {
                Factor::IdentifierFactor(x) => {
                    let x: VarPathSelect =
                        Conv::conv(context, x.identifier_factor.expression_identifier.as_ref())?;
                    ret.push(x);
                }
                Factor::LBraceConcatenationListRBrace(x) => {
                    let items: Vec<_> = x.concatenation_list.as_ref().into();
                    for item in items {
                        let mut x: Vec<VarPathSelect> =
                            Conv::conv(context, item.expression.as_ref())?;
                        ret.append(&mut x);
                    }
                }
                Factor::LParenExpressionRParen(x) => {
                    ret = Conv::conv(context, x.expression.as_ref())?;
                }
                _ => (),
            }
        }

        Ok(ret)
    }
}
