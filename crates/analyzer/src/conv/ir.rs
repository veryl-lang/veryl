use crate::conv::checker::alias::{AliasType, check_alias_target};
use crate::conv::checker::generic::check_generic_bound;
use crate::conv::checker::import::check_file_scope_import;
use crate::conv::checker::proto::check_proto;
use crate::conv::unit_cache::BodyReads;
use crate::conv::utils::{
    check_module_with_unevaluable_generic_parameters, get_component, get_component_body,
    identifiers_in,
};
use crate::conv::{Affiliation, Context, Conv};
use crate::ir::{self, IrResult, VarKind, VarPath, Variable};
use crate::namespace::DefineContext;
use crate::symbol::SymbolKind;
use crate::symbol_table;
use crate::{HashMap, ir_error};
use std::sync::Arc;
use veryl_parser::token_range::TokenRange;
use veryl_parser::veryl_grammar_trait::*;

/// Memo key for a top-level component's direct conversion, or `None` when
/// sharing must not apply: a non-`veryl test` run (instantiation clears bodies)
/// or a generic template.
fn top_level_memo_sig(context: &Context, identifier: &Identifier) -> Option<ir::Signature> {
    if context.config.retain_component_body && !context.in_generic {
        symbol_table::resolve(identifier).ok().map(|s| {
            let mut sig = ir::Signature::new(s.found.id);
            sig.normalize();
            sig
        })
    } else {
        None
    }
}

impl Conv<&Veryl> for ir::Ir {
    fn conv(context: &mut Context, value: &Veryl) -> IrResult<Self> {
        let mut components = vec![];

        for x in &value.veryl_list {
            // Dependency testbenches are skipped in pass1, so their symbols
            // don't exist here; exclude them from conversion as well.
            let items: Vec<&DescriptionItem> = if context.in_dependency {
                crate::attribute::description_items_excluding_tests(&x.description_group)
            } else {
                x.description_group.as_ref().into()
            };
            for item in &items {
                // An item behind an inactive `#[ifdef]` keeps its symbols, but
                // its body has been compiled out and must not be analyzed.
                let range: TokenRange = (*item).into();
                let define_context: DefineContext = range.beg.into();
                if !define_context.is_active(&context.config.defines) {
                    continue;
                }

                // ignore IrError of generic top-level components
                let in_generic = context.in_generic;
                if item.is_generic() {
                    context.in_generic = true;
                }

                match item {
                    DescriptionItem::DescriptionItemOptPublicDescriptionItem(x) => {
                        match x.public_description_item.as_ref() {
                            PublicDescriptionItem::ModuleDeclaration(x) => {
                                let decl = x.module_declaration.as_ref();
                                if let Some(sig) =
                                    top_level_memo_sig(context, decl.identifier.as_ref())
                                {
                                    let token: TokenRange = decl.identifier.as_ref().into();
                                    let simulated = &context.config.simulated;
                                    context.body_reads = simulated
                                        .contains(&decl.identifier.text())
                                        .then_some(BodyReads::All);
                                    let component = get_component_body(context, &sig, token);
                                    context.body_reads = None;
                                    if let Ok(component) = component
                                        && let ir::Component::Module(m) = component.as_ref()
                                    {
                                        let mut component = m.clone();
                                        if check_module_with_unevaluable_generic_parameters(
                                            &decl.identifier,
                                        ) {
                                            component.suppress_unassigned = true;
                                        }
                                        components.push(ir::Component::Module(component));
                                    }
                                } else {
                                    let ret: IrResult<ir::Module> = Conv::conv(context, decl);
                                    if let Ok(mut component) = ret {
                                        // suppress unassigned check for modules with unevaluable generic parameters
                                        if check_module_with_unevaluable_generic_parameters(
                                            &decl.identifier,
                                        ) {
                                            component.suppress_unassigned = true;
                                        }
                                        components.push(ir::Component::Module(component));
                                    }
                                }
                            }
                            PublicDescriptionItem::InterfaceDeclaration(x) => {
                                let decl = x.interface_declaration.as_ref();
                                if let Some(sig) =
                                    top_level_memo_sig(context, decl.identifier.as_ref())
                                {
                                    let token: TokenRange = decl.identifier.as_ref().into();
                                    let _ = get_component(context, &sig, token);
                                } else {
                                    let _: IrResult<ir::Interface> = Conv::conv(context, decl);
                                }
                            }
                            PublicDescriptionItem::PackageDeclaration(x) => {
                                let _: IrResult<()> =
                                    Conv::conv(context, x.package_declaration.as_ref());
                            }
                            PublicDescriptionItem::ProtoDeclaration(x) => {
                                match x.proto_declaration.proto_declaration_group.as_ref() {
                                    ProtoDeclarationGroup::ProtoModuleDeclaration(x) => {
                                        let _: IrResult<ir::Module> = Conv::conv(
                                            context,
                                            x.proto_module_declaration.as_ref(),
                                        );
                                    }
                                    ProtoDeclarationGroup::ProtoInterfaceDeclaration(x) => {
                                        let _: IrResult<()> = Conv::conv(
                                            context,
                                            x.proto_interface_declaration.as_ref(),
                                        );
                                    }
                                    ProtoDeclarationGroup::ProtoPackageDeclaration(x) => {
                                        let _: IrResult<()> = Conv::conv(
                                            context,
                                            x.proto_package_declaration.as_ref(),
                                        );
                                    }
                                }
                            }
                            PublicDescriptionItem::AliasDeclaration(x) => {
                                let _: IrResult<()> =
                                    Conv::conv(context, x.alias_declaration.as_ref());
                            }
                            PublicDescriptionItem::FunctionDeclaration(x) => {
                                conv_global_function(context, x.function_declaration.as_ref());
                            }
                        }
                    }
                    DescriptionItem::BindDeclaration(x) => {
                        let _: IrResult<()> = Conv::conv(context, x.bind_declaration.as_ref());
                    }
                    DescriptionItem::EmbedDeclaration(x) => {
                        let _: IrResult<()> = Conv::conv(context, x.embed_declaration.as_ref());
                    }
                    DescriptionItem::ImportDeclaration(x) => {
                        let _: IrResult<ir::DeclarationBlock> =
                            Conv::conv(context, x.import_declaration.as_ref());
                        check_file_scope_import(context, x.import_declaration.as_ref());
                    }
                    _ => (),
                }

                if item.is_generic() {
                    context.in_generic = in_generic;
                }
            }
        }

        Ok(ir::Ir { components })
    }
}

fn conv_global_function(context: &mut Context, value: &FunctionDeclaration) {
    let upper_context = context;
    let mut context = Context::default();
    context.inherit(upper_context);

    context.in_global_func = Some(value.identifier.identifier_token.token);
    let _: IrResult<()> = Conv::conv(&mut context, value);
    context.in_global_func = None;

    upper_context.inherit(&mut context);
}

fn collect_module_ports(context: &Context) -> HashMap<VarPath, ir::VarId> {
    // Function parameters share the port directions and the module's variable table.
    context
        .variables
        .iter()
        .filter(|(_, var)| var.kind.is_port() && var.affiliation != Affiliation::Function)
        .map(|(id, var)| (var.path.clone(), *id))
        .collect()
}

fn collect_interface_members(context: &Context) -> HashMap<ir::VarId, Variable> {
    // Rescanning every port per variable path is quadratic, and a module
    // without modport ports has no interface members at all.
    let modport_ports: Vec<(&VarPath, usize)> = context
        .port_types
        .iter()
        .filter(|(_, (r#type, _))| matches!(r#type.kind, ir::TypeKind::Modport(_, _)))
        .map(|(port, (r#type, _))| (port, r#type.array.dims()))
        .collect();
    if modport_ports.is_empty() {
        return HashMap::default();
    }

    context
        .var_paths
        .iter()
        .filter_map(|(path, (id, comptime))| {
            if context.variables.contains_key(id) {
                return None;
            }
            let (port, port_dimensions) = modport_ports
                .iter()
                .filter(|(port, _)| path.0.len() > port.0.len() && path.starts_with(&port.0))
                .max_by_key(|(port, _)| port.0.len())?;
            let mut variable = Variable::new(
                *id,
                path.clone(),
                VarKind::Variable,
                comptime.r#type.clone(),
                vec![],
                Affiliation::Module,
                &comptime.token,
                0,
            );
            variable.set_leading_array_path_offset(*port_dimensions, path.0.len() - port.0.len());
            Some((*id, variable))
        })
        .collect()
}

impl Conv<&ModuleDeclaration> for ir::Module {
    fn conv(context: &mut Context, value: &ModuleDeclaration) -> IrResult<Self> {
        Conv::conv(context, (value, false))
    }
}

impl Conv<(&ModuleDeclaration, bool)> for ir::Module {
    fn conv(context: &mut Context, value: (&ModuleDeclaration, bool)) -> IrResult<Self> {
        let (module_declaration, header_only) = value;

        let mut declarations = vec![];

        // each top-level component has independent context
        let upper_context = context;
        let mut context = Context::default();
        context.inherit(upper_context);

        let _guard = context.conv_profile_guard(module_declaration.identifier.text());

        // pop_affiliation is not necessary because the local `context` will be dropped
        context.push_affiliation(Affiliation::Module);

        let signature = if let Ok(symbol) =
            symbol_table::resolve(module_declaration.identifier.as_ref())
            && let SymbolKind::Module(x) = &symbol.found.kind
            && !x.is_proto
        {
            context.push_namespace(symbol.found.inner_namespace());
            context.in_test_module = x.test.is_some() || x.testbench;
            if context.in_test_module {
                // Its hierarchical references name every instance they pass.
                context.body_reads.get_or_insert_with(|| {
                    BodyReads::Named(Arc::new(identifiers_in(module_declaration)))
                });
            }
            if let Some(x) = x.default_clock {
                let path = VarPath::new(symbol_table::get(x).unwrap().token.text);
                context.set_default_clock(path, x);
            }
            if let Some(x) = x.default_reset {
                let path = VarPath::new(symbol_table::get(x).unwrap().token.text);
                context.set_default_reset(path, x);
            }
            ir::Signature::new(symbol.found.id)
        } else {
            let token: TokenRange = module_declaration.identifier.as_ref().into();
            return Err(ir_error!(token));
        };

        if let Some(x) = &module_declaration.module_declaration_opt {
            check_generic_bound(&mut context, &x.with_generic_parameter);
            let items: Vec<_> = x
                .with_generic_parameter
                .with_generic_parameter_list
                .as_ref()
                .into();
            for item in items {
                let _ret: IrResult<()> = Conv::conv(&mut context, item);
            }
        }

        if let Some(x) = &module_declaration.module_declaration_opt0 {
            check_proto(
                &mut context,
                &module_declaration.identifier,
                &x.scoped_identifier,
            );
        }

        if let Some(x) = &module_declaration.module_declaration_opt1
            && let Some(x) = &x.with_parameter.with_parameter_opt
        {
            let items: Vec<_> = x.with_parameter_list.as_ref().into();
            for item in items {
                let _ret: IrResult<()> = Conv::conv(&mut context, item);
            }
        }

        if let Some(x) = &module_declaration.module_declaration_opt2
            && let Some(x) = &x.port_declaration.port_declaration_opt
        {
            let items: Vec<_> = x.port_declaration_list.as_ref().into();
            for item in items {
                let _ret: IrResult<()> = Conv::conv(&mut context, item);
            }
        }

        if !header_only {
            let mut items = vec![];
            for x in &module_declaration.module_declaration_list {
                let group: Vec<_> = x.module_group.as_ref().into();
                items.extend(group);
            }

            // initial/final bodies consume state that other declarations
            // register during conversion (component parameters, elaborated
            // instance components), so they convert after everything else,
            // which `scope::is_deferred_block` mirrors for declaration order.
            // The declaration order in the resulting IR still follows the
            // source.
            let is_tb_block = |item: &&ModuleItem| {
                matches!(
                    item.generate_item.as_ref(),
                    GenerateItem::InitialDeclaration(_) | GenerateItem::FinalDeclaration(_)
                )
            };
            let mut blocks: Vec<Vec<ir::Declaration>> = Vec::new();
            blocks.resize_with(items.len(), Vec::new);
            for deferred in [false, true] {
                for (i, item) in items.iter().enumerate() {
                    if is_tb_block(item) != deferred {
                        continue;
                    }
                    let ret: IrResult<ir::DeclarationBlock> =
                        Conv::conv(&mut context, item.generate_item.as_ref());

                    if let Ok(block) = ret {
                        blocks[i] = block.0;
                    }
                    // Logic of the interfaces instantiated by the item.
                    blocks[i].append(&mut context.drain_declarations());
                }
            }
            for mut block in blocks {
                declarations.append(&mut block);
            }
        }

        declarations.retain(|x| !x.is_null());
        let write_summary = ir::WriteSummary::new(&mut context, &declarations);
        let ports = collect_module_ports(&context);
        let interface_members = collect_interface_members(&context);
        let port_types = context.drain_port_types();
        let variables = context.drain_variables();
        let functions = context.drain_functions();

        context.pop_namespace();
        let tb_handles = std::mem::take(&mut context.tb_handles);
        // A test module's names are its own, not those of the modules after it.
        let body_reads = upper_context.body_reads.take();
        upper_context.inherit(&mut context);
        upper_context.body_reads = body_reads;

        Ok(ir::Module {
            name: module_declaration.identifier.text(),
            signature,
            token: module_declaration.identifier.as_ref().into(),
            ports,
            port_types,
            variables,
            functions,
            interface_members,
            write_summary,
            declarations,
            suppress_unassigned: false,
            assign_tokens: HashMap::default(),
            ff_table: ir::FfTable::default(),
            tb_handles,
        })
    }
}

impl Conv<&InterfaceDeclaration> for () {
    fn conv(context: &mut Context, value: &InterfaceDeclaration) -> IrResult<Self> {
        if let Ok(symbol) = symbol_table::resolve(value.identifier.as_ref())
            && matches!(symbol.found.kind, SymbolKind::Interface(ref x) if !x.is_proto)
        {
            context.push_namespace(symbol.found.inner_namespace());
        } else {
            let token: TokenRange = value.identifier.as_ref().into();
            return Err(ir_error!(token));
        }

        if let Some(x) = &value.interface_declaration_opt {
            check_generic_bound(context, &x.with_generic_parameter);
            let items: Vec<_> = x
                .with_generic_parameter
                .with_generic_parameter_list
                .as_ref()
                .into();
            for item in items {
                let _ret: IrResult<()> = Conv::conv(context, item);
            }
        }

        if let Some(x) = &value.interface_declaration_opt0 {
            check_proto(context, &value.identifier, &x.scoped_identifier);
        }

        if let Some(x) = &value.interface_declaration_opt1
            && let Some(x) = &x.with_parameter.with_parameter_opt
        {
            let items: Vec<_> = x.with_parameter_list.as_ref().into();
            for item in items {
                let _ret: IrResult<()> = Conv::conv(context, item);
            }
        }

        for x in &value.interface_declaration_list {
            let items: Vec<_> = x.interface_group.as_ref().into();
            for item in items {
                match item {
                    InterfaceItem::GenerateItem(x) => {
                        let block: IrResult<ir::DeclarationBlock> =
                            Conv::conv(context, x.generate_item.as_ref());
                        if let Ok(block) = block {
                            for x in block.0 {
                                context.insert_declaration(x);
                            }
                        }
                    }
                    InterfaceItem::MixinDeclaration(x) => {
                        let _: IrResult<()> = Conv::conv(context, x.mixin_declaration.as_ref());
                    }
                    InterfaceItem::ModportDeclaration(x) => {
                        let _: IrResult<()> = Conv::conv(context, x.modport_declaration.as_ref());
                    }
                }
            }
        }

        context.pop_namespace();

        Ok(())
    }
}

impl Conv<&InterfaceDeclaration> for ir::Interface {
    fn conv(context: &mut Context, value: &InterfaceDeclaration) -> IrResult<Self> {
        // each top-level component has independent context
        let upper_context = context;
        let mut context = Context::default();
        context.inherit(upper_context);

        let _guard = context.conv_profile_guard(value.identifier.text());

        // pop_affiliation is not necessary because the local `context` will be dropped
        context.push_affiliation(Affiliation::Interface);

        let ret: IrResult<()> = Conv::conv(&mut context, value);

        let var_paths = context.drain_var_paths();
        let func_paths = context.drain_func_paths();
        let mut variables = context.drain_variables();
        let functions = context.drain_functions();
        let modports = context.drain_modports();

        let declarations = context.drain_declarations();

        let local_variables = variables
            .extract_if(|_, v| {
                matches!(
                    v.affiliation,
                    Affiliation::Function
                        | Affiliation::AlwaysComb
                        | Affiliation::AlwaysFf
                        | Affiliation::StatementBlock
                )
            })
            .collect();

        upper_context.inherit(&mut context);

        ret?;

        Ok(ir::Interface {
            name: value.identifier.text(),
            var_paths,
            func_paths,
            variables,
            functions,
            modports,
            declarations: Arc::new(declarations),
            local_variables: Arc::new(local_variables),
        })
    }
}

impl Conv<&PackageDeclaration> for () {
    fn conv(context: &mut Context, value: &PackageDeclaration) -> IrResult<Self> {
        // each top-level component has independent context
        let upper_context = context;
        let mut context = Context::default();
        context.inherit(upper_context);

        let _guard = context.conv_profile_guard(value.identifier.text());

        // pop_affiliation is not necessary because the local `context` will be dropped
        context.push_affiliation(Affiliation::Package);

        if let Ok(symbol) = symbol_table::resolve(value.identifier.as_ref())
            && matches!(symbol.found.kind, SymbolKind::Package(ref x) if !x.is_proto)
        {
            context.push_namespace(symbol.found.inner_namespace());
        } else {
            let token: TokenRange = value.identifier.as_ref().into();
            return Err(ir_error!(token));
        }

        if let Some(x) = &value.package_declaration_opt {
            check_generic_bound(&mut context, &x.with_generic_parameter);
        }

        if let Some(x) = &value.package_declaration_opt0 {
            check_proto(&mut context, &value.identifier, &x.scoped_identifier);
        }

        for x in &value.package_declaration_list {
            let items: Vec<_> = x.package_group.as_ref().into();
            for item in items {
                match item {
                    PackageItem::ConstDeclaration(x) => {
                        let _: IrResult<ir::Declaration> =
                            Conv::conv(&mut context, x.const_declaration.as_ref());
                    }
                    PackageItem::FunctionDeclaration(x) => {
                        let _: IrResult<()> =
                            Conv::conv(&mut context, x.function_declaration.as_ref());
                    }
                    PackageItem::StructUnionDeclaration(x) => {
                        let _: IrResult<()> =
                            Conv::conv(&mut context, x.struct_union_declaration.as_ref());
                    }
                    _ => (),
                }
            }
        }

        context.pop_namespace();
        upper_context.inherit(&mut context);

        Ok(())
    }
}

impl Conv<&ProtoModuleDeclaration> for ir::Module {
    fn conv(context: &mut Context, value: &ProtoModuleDeclaration) -> IrResult<Self> {
        // each top-level component has independent context
        let upper_context = context;
        let mut context = Context::default();
        context.inherit(upper_context);

        // pop_affiliation is not necessary because the local `context` will be dropped
        context.push_affiliation(Affiliation::ProtoModule);

        let signature = if let Ok(symbol) = symbol_table::resolve(value.identifier.as_ref())
            && matches!(symbol.found.kind, SymbolKind::Module(ref x) if x.is_proto)
        {
            context.push_namespace(symbol.found.inner_namespace());
            ir::Signature::new(symbol.found.id)
        } else {
            let token: TokenRange = value.identifier.as_ref().into();
            return Err(ir_error!(token));
        };

        if let Some(x) = &value.proto_module_declaration_opt
            && let Some(x) = &x.with_parameter.with_parameter_opt
        {
            let items: Vec<_> = x.with_parameter_list.as_ref().into();
            for item in items {
                let _ret: IrResult<()> = Conv::conv(&mut context, item);
            }
        }

        if let Some(x) = &value.proto_module_declaration_opt0
            && let Some(x) = &x.port_declaration.port_declaration_opt
        {
            let items: Vec<_> = x.port_declaration_list.as_ref().into();
            for item in items {
                let _ret: IrResult<()> = Conv::conv(&mut context, item);
            }
        }

        let ports = collect_module_ports(&context);
        let interface_members = collect_interface_members(&context);
        let port_types = context.drain_port_types();
        let variables = context.drain_variables();

        context.pop_namespace();
        upper_context.inherit(&mut context);

        Ok(ir::Module {
            name: value.identifier.text(),
            signature,
            token: value.identifier.as_ref().into(),
            ports,
            port_types,
            variables,
            functions: HashMap::default(),
            interface_members,
            write_summary: ir::WriteSummary::default(),
            declarations: vec![],
            suppress_unassigned: false,
            assign_tokens: HashMap::default(),
            ff_table: ir::FfTable::default(),
            tb_handles: ir::TbHandles::default(),
        })
    }
}

impl Conv<&ProtoInterfaceDeclaration> for () {
    fn conv(context: &mut Context, value: &ProtoInterfaceDeclaration) -> IrResult<Self> {
        context.push_affiliation(Affiliation::ProtoInterface);

        if let Ok(symbol) = symbol_table::resolve(value.identifier.as_ref())
            && matches!(symbol.found.kind, SymbolKind::Interface(ref x) if x.is_proto)
        {
            context.push_namespace(symbol.found.inner_namespace());
        } else {
            let token: TokenRange = value.identifier.as_ref().into();
            return Err(ir_error!(token));
        }

        for x in &value.proto_interface_declaration_list {
            if let ProtoInterfaceItem::ProtoAliasDeclaration(x) = x.proto_interface_item.as_ref() {
                let r#type = match x
                    .proto_alias_declaration
                    .proto_alias_declaration_group
                    .as_ref()
                {
                    ProtoAliasDeclarationGroup::Module(_) => AliasType::ProtoModule,
                    ProtoAliasDeclarationGroup::Interface(_) => AliasType::ProtoInterface,
                    ProtoAliasDeclarationGroup::Package(_) => AliasType::ProtoPackage,
                };
                check_alias_target(
                    context,
                    &x.proto_alias_declaration.scoped_identifier,
                    r#type,
                );
            }
        }

        context.pop_affiliation();
        context.pop_namespace();
        Ok(())
    }
}

impl Conv<&ProtoPackageDeclaration> for () {
    fn conv(context: &mut Context, value: &ProtoPackageDeclaration) -> IrResult<Self> {
        context.push_affiliation(Affiliation::ProtoPackage);

        if let Ok(symbol) = symbol_table::resolve(value.identifier.as_ref())
            && matches!(symbol.found.kind, SymbolKind::Package(ref x) if x.is_proto)
        {
            context.push_namespace(symbol.found.inner_namespace());
        } else {
            let token: TokenRange = value.identifier.as_ref().into();
            return Err(ir_error!(token));
        }

        for x in &value.proto_package_declaration_list {
            if let ProtoPacakgeItem::ProtoAliasDeclaration(x) = x.proto_pacakge_item.as_ref() {
                let r#type = match x
                    .proto_alias_declaration
                    .proto_alias_declaration_group
                    .as_ref()
                {
                    ProtoAliasDeclarationGroup::Module(_) => AliasType::ProtoModule,
                    ProtoAliasDeclarationGroup::Interface(_) => AliasType::ProtoInterface,
                    ProtoAliasDeclarationGroup::Package(_) => AliasType::ProtoPackage,
                };
                check_alias_target(
                    context,
                    &x.proto_alias_declaration.scoped_identifier,
                    r#type,
                );
            }
        }

        context.pop_affiliation();
        context.pop_namespace();
        Ok(())
    }
}
