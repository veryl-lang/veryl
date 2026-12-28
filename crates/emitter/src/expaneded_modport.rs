use crate::emitter::{SymbolContext, resolve_generic_path, symbol_string};
use std::collections::HashMap;
use veryl_analyzer::attribute::{ExpandItem, IfdefCondition};
use veryl_analyzer::attribute_table;
use veryl_analyzer::conv::{Context, Conv};
use veryl_analyzer::ir;
use veryl_analyzer::namespace::Namespace;
use veryl_analyzer::symbol::Direction as SymDirection;
use veryl_analyzer::symbol::Type as SymType;
use veryl_analyzer::symbol::{
    GenericMap, GenericTables, Port, Symbol, SymbolId, SymbolKind, VariableProperty,
};
use veryl_analyzer::symbol_table;
use veryl_parser::resource_table::StrId;
use veryl_parser::stringifier::Stringifier;
use veryl_parser::veryl_grammar_trait::*;
use veryl_parser::veryl_token::{Token, VerylToken};
use veryl_parser::veryl_walker::VerylWalker;

pub struct ExpandModportConnection {
    pub port_target: VerylToken,
    pub interface_target: VerylToken,
    pub defines: Vec<IfdefCondition>,
}

pub struct ExpandModportConnections {
    pub connections: Vec<ExpandModportConnection>,
}

impl ExpandModportConnections {
    fn new(
        port: &Port,
        modport: &Symbol,
        interface_name: &VerylToken,
        array_index: &[isize],
    ) -> Self {
        let connections: Vec<_> = collect_modport_member_variables(modport)
            .into_iter()
            .map(|member| {
                let variable_token = member.token;
                let (port_target, interface_target) = if array_index.is_empty() {
                    (
                        format!("__{}_{}", port.name(), variable_token),
                        format!("{interface_name}.{variable_token}"),
                    )
                } else {
                    let index: Vec<_> = array_index.iter().map(|x| format!("{x}")).collect();
                    let select: Vec<_> = array_index.iter().map(|x| format!("[{x}]")).collect();
                    (
                        format!("__{}_{}_{}", port.name(), index.join("_"), variable_token),
                        format!("{}{}.{}", interface_name, select.join(""), variable_token),
                    )
                };
                ExpandModportConnection {
                    port_target: port.token.replace(&port_target),
                    interface_target: interface_name.replace(&interface_target),
                    defines: member.defines,
                }
            })
            .collect();
        Self { connections }
    }
}

pub struct ExpandModportConnectionsTableEntry {
    id: StrId,
    index: usize,
    pub connections: Vec<ExpandModportConnections>,
}

pub struct ExpandModportConnectionsTable {
    entries: Vec<ExpandModportConnectionsTableEntry>,
}

impl ExpandModportConnectionsTable {
    fn new() -> Self {
        Self {
            entries: Vec::new(),
        }
    }

    pub fn create_from_inst_ports(
        defined_ports: &[Port],
        inst_ports: &Vec<&InstPortItem>,
        generic_map: &[GenericMap],
        namespace: &Namespace,
    ) -> Self {
        fn extract_connected_port(
            inst_port: &InstPortItem,
            defined_ports: &[Port],
            i: usize,
        ) -> Option<(StrId, VerylToken)> {
            if i >= defined_ports.len() {
                // Too much arguments are supplied.
                return None;
            }

            let arg_token = if let Some(opt_item) = &inst_port.inst_port_item_opt {
                let Some(arg_identifier) = opt_item.expression.unwrap_identifier() else {
                    // Given expression is an operation but not a simple identifier reference.
                    // Such expression is not reference to an interface.
                    return None;
                };

                let mut stringifier = Stringifier::new();
                stringifier.expression_identifier(arg_identifier);

                arg_identifier.identifier().replace(stringifier.as_str())
            } else {
                inst_port.identifier.identifier_token.clone()
            };
            Some((inst_port.identifier.identifier_token.token.text, arg_token))
        }

        let connected_ports: HashMap<StrId, VerylToken> = inst_ports
            .iter()
            .enumerate()
            .filter_map(|(i, inst_port)| extract_connected_port(inst_port, defined_ports, i))
            .collect();

        let mut ret = ExpandModportConnectionsTable::new();
        ret.expand(
            defined_ports,
            &connected_ports,
            generic_map,
            namespace,
            false,
        );
        ret
    }

    pub fn create_from_argument_list(
        defined_ports: &[Port],
        argument_list: &ArgumentList,
        generic_map: &[GenericMap],
        namespace: &Namespace,
    ) -> Self {
        fn extract_connected_port(
            arg: &ArgumentItem,
            defined_ports: &[Port],
            i: usize,
        ) -> Option<(StrId, VerylToken)> {
            if i >= defined_ports.len() {
                // Too much arguments are supplied.
                return None;
            }

            let Some(arg_identifier) = arg.argument_expression.expression.unwrap_identifier()
            else {
                // Given expression is an operation but not a simple identifier reference.
                // Such expression is not reference to an interface.
                return None;
            };

            if let Some(arg_opt_item) = &arg.argument_item_opt {
                let Some(arg_opt_identifier) = arg_opt_item.expression.unwrap_identifier() else {
                    // Given expression is an operation but not a simple identifier reference.
                    // Such expression is not reference to an interface.
                    return None;
                };

                let mut stringifier = Stringifier::new();
                stringifier.expression_identifier(arg_opt_identifier);

                let arg_token = arg_opt_identifier
                    .identifier()
                    .replace(stringifier.as_str());
                let param_name = arg_identifier.identifier().token.text;
                Some((param_name, arg_token))
            } else {
                let mut stringifier = Stringifier::new();
                stringifier.expression_identifier(arg_identifier);

                let arg_token = arg_identifier.identifier().replace(stringifier.as_str());
                let param_name = defined_ports[i].token.token.text;
                Some((param_name, arg_token))
            }
        }

        let mut list: Vec<_> = argument_list
            .argument_list_list
            .iter()
            .map(|x| x.argument_item.clone())
            .collect();
        list.insert(0, argument_list.argument_item.clone());

        let connected_ports: HashMap<StrId, VerylToken> = list
            .iter()
            .enumerate()
            .filter_map(|(i, arg)| extract_connected_port(arg, defined_ports, i))
            .collect();

        let mut ret = ExpandModportConnectionsTable::new();
        ret.expand(
            defined_ports,
            &connected_ports,
            generic_map,
            namespace,
            true,
        );
        ret
    }

    fn expand(
        &mut self,
        defined_ports: &[Port],
        connected_ports: &HashMap<StrId, VerylToken>,
        generic_map: &[GenericMap],
        namespace: &Namespace,
        in_function: bool,
    ) {
        for (modport, port, index) in collect_modports(defined_ports, namespace) {
            if !(in_function || attribute_table::is_expand(&port.token.token, ExpandItem::Modport))
            {
                continue;
            }

            let property = port.property();
            let array_size = evaluate_array_size(&property.r#type.array, generic_map);
            let mut array_index = expand_array_index(&array_size, &[]);
            if array_index.is_empty() {
                array_index.push(vec![]);
            }

            let connected_port = connected_ports.get(&port.name()).unwrap();
            let connections: Vec<_> = array_index
                .iter()
                .map(|index| ExpandModportConnections::new(&port, &modport, connected_port, index))
                .collect();

            let entry = ExpandModportConnectionsTableEntry {
                id: port.name(),
                index,
                connections,
            };
            self.entries.push(entry);
        }
    }

    pub fn remove(&mut self, token: &VerylToken) -> Option<ExpandModportConnectionsTableEntry> {
        let index = self.entries.iter().position(|x| x.id == token.token.text)?;
        Some(self.entries.remove(index))
    }

    pub fn pop_front(&mut self, port_index: usize) -> Option<ExpandModportConnectionsTableEntry> {
        if self
            .entries
            .first()
            .map(|x| x.index == port_index)
            .unwrap_or(false)
        {
            Some(self.entries.remove(0))
        } else {
            None
        }
    }
}

#[derive(Clone, Debug)]
pub struct ExpandedModportPort {
    pub id: StrId,
    pub array_index: Vec<isize>,
    pub identifier: VerylToken,
    pub r#type: SymType,
    pub interface_target: VerylToken,
    pub direction: SymDirection,
    pub direction_token: VerylToken,
    pub defines: Vec<IfdefCondition>,
    /// Binds the parameters of the interface the member was mixed in from.
    pub mixin_map: Option<GenericMap>,
}

#[derive(Clone, Debug)]
pub struct ExpandedModportPorts {
    pub ports: Vec<ExpandedModportPort>,
}

impl ExpandedModportPorts {
    fn new(
        port: &Port,
        modport: &Symbol,
        array_index: &[isize],
        generic_maps: &[GenericMap],
    ) -> Self {
        let ports: Vec<_> = collect_modport_member_variables(modport)
            .into_iter()
            .map(|member| {
                let ExpandedMember {
                    token: variable_token,
                    id,
                    variable,
                    direction,
                    defines,
                } = member;
                let (port_name, interface_target) = if array_index.is_empty() {
                    (
                        format!("__{}_{}", port.name(), variable_token),
                        format!("{}.{}", port.name(), variable_token),
                    )
                } else {
                    let index: Vec<_> = array_index.iter().map(|x| format!("{x}")).collect();
                    let select: Vec<_> = array_index.iter().map(|x| format!("[{x}]")).collect();
                    (
                        format!("__{}_{}_{}", port.name(), index.join("_"), variable_token),
                        format!("{}{}.{}", port.name(), select.join(""), variable_token),
                    )
                };
                let direction_token = if matches!(direction, SymDirection::Input) {
                    port.token.replace("input")
                } else {
                    port.token.replace("output")
                };
                ExpandedModportPort {
                    id: variable_token.text,
                    array_index: array_index.to_vec(),
                    identifier: port.token.replace(&port_name),
                    r#type: variable.r#type.clone(),
                    interface_target: port.token.replace(&interface_target),
                    direction,
                    direction_token,
                    defines,
                    mixin_map: symbol_table::mixin_member_map(id, generic_maps),
                }
            })
            .collect();
        Self { ports }
    }
}

#[derive(Clone, Debug)]
pub struct ExpandedModportPortTableEntry {
    id: StrId,
    pub identifier: VerylToken,
    pub interface_name: VerylToken,
    pub array_size: Vec<isize>,
    pub generic_maps: Vec<GenericMap>,
    pub ports: Vec<ExpandedModportPorts>,
}

pub struct ExpandedModportPortTable {
    entries: Vec<ExpandedModportPortTableEntry>,
}

impl ExpandedModportPortTable {
    fn new() -> Self {
        Self {
            entries: Vec::new(),
        }
    }

    pub fn create(
        defined_ports: &[Port],
        generic_map: &[GenericMap],
        namespace_token: &VerylToken,
        namespace: &Namespace,
        in_function: bool,
        context: &SymbolContext,
    ) -> Self {
        let mut ret = ExpandedModportPortTable::new();
        ret.expand(
            defined_ports,
            generic_map,
            namespace_token,
            namespace,
            in_function,
            context,
        );
        ret
    }

    fn expand(
        &mut self,
        defined_ports: &[Port],
        generic_map: &[GenericMap],
        namespace_token: &VerylToken,
        namespace: &Namespace,
        in_function: bool,
        context: &SymbolContext,
    ) {
        for (modport, port, _) in collect_modports(defined_ports, namespace) {
            if !(in_function || attribute_table::is_expand(&port.token.token, ExpandItem::Modport))
            {
                continue;
            }

            let Some((interface_symbol, interface_path, interface_tables)) =
                resolve_interface(&port, namespace, generic_map)
            else {
                unreachable!()
            };

            let property = port.property();
            let array_size = evaluate_array_size(&property.r#type.array, generic_map);
            let array_index = expand_array_index(&array_size, &[]);
            let interface_name = {
                let text = symbol_string(
                    namespace_token,
                    &interface_symbol,
                    &interface_symbol.namespace,
                    &interface_path,
                    &interface_tables,
                    context,
                    1,
                );
                port.token.replace(&text)
            };

            let generic_maps = interface_symbol.generic_maps();
            let ports = if array_index.is_empty() {
                vec![ExpandedModportPorts::new(
                    &port,
                    &modport,
                    &[],
                    &generic_maps,
                )]
            } else {
                array_index
                    .iter()
                    .map(|index| ExpandedModportPorts::new(&port, &modport, index, &generic_maps))
                    .collect()
            };

            let entry = ExpandedModportPortTableEntry {
                id: port.name(),
                identifier: port.token.clone(),
                interface_name,
                generic_maps,
                array_size,
                ports,
            };
            self.entries.push(entry);
        }
    }

    pub fn get(&self, token: &Token) -> Option<ExpandedModportPortTableEntry> {
        self.entries.iter().find(|x| x.id == token.text).cloned()
    }

    pub fn get_modport_member(
        &self,
        modport_token: &Token,
        member_token: &Token,
        array_index: &[isize],
    ) -> Option<ExpandedModportPort> {
        let entry = self.entries.iter().find(|x| x.id == modport_token.text)?;
        entry
            .ports
            .iter()
            .flat_map(|x| x.ports.iter())
            .find(|x| x.id == member_token.text && x.array_index == array_index)
            .cloned()
    }

    pub fn drain(&mut self) -> Vec<ExpandedModportPortTableEntry> {
        std::mem::take(&mut self.entries)
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

fn collect_modports(ports: &[Port], namespace: &Namespace) -> Vec<(Symbol, Port, usize)> {
    ports
        .iter()
        .enumerate()
        .filter_map(|(i, port)| {
            let property = port.property();
            if let Some((_, Some(symbol))) = property.r#type.trace_user_defined(Some(namespace)) {
                if matches!(symbol.kind, SymbolKind::Modport(_)) {
                    Some((symbol, port.clone(), i))
                } else {
                    None
                }
            } else {
                None
            }
        })
        .collect()
}

fn evaluate_array_size(array_size: &[Expression], generic_map: &[GenericMap]) -> Vec<isize> {
    let mut context = Context::default();
    context.push_generic_map(generic_map.to_vec());
    array_size
        .iter()
        .filter_map(|x| {
            let mut expr: ir::Expression = Conv::conv(&mut context, x).ok()?;
            let comptime = expr.eval_comptime(&mut context, None);
            let value = comptime.get_value().ok()?;
            Some(value.to_usize_saturating().unwrap_or(0) as isize)
        })
        .collect()
}

fn expand_array_index(array_size: &[isize], array_index: &[Vec<isize>]) -> Vec<Vec<isize>> {
    if array_size.is_empty() {
        return array_index.to_vec();
    }

    let mut array_size = array_size.to_owned();
    let size = array_size.pop().unwrap();

    let mut ret: Vec<_> = Vec::new();
    for s in 0..size {
        if array_index.is_empty() {
            ret.push(vec![s]);
        } else {
            let mut index: Vec<_> = array_index
                .iter()
                .map(|x| {
                    let mut x = x.clone();
                    x.insert(0, s);
                    x
                })
                .collect();
            ret.append(&mut index);
        }
    }

    if array_size.is_empty() {
        ret
    } else {
        expand_array_index(&array_size, &ret)
    }
}

/// The variables a modport expands into, each with the conditions its member is
/// declared under, so a guarded member expands into a guarded port.
fn collect_modport_member_variables(symbol: &Symbol) -> Vec<ExpandedMember> {
    let SymbolKind::Modport(modport) = &symbol.kind else {
        unreachable!()
    };

    modport
        .members
        .iter()
        .filter_map(|member| {
            let member_symbol = symbol_table::get(*member).unwrap();
            let SymbolKind::ModportVariableMember(ref member) = member_symbol.kind else {
                return None;
            };
            let variable_symbol = symbol_table::get(member.variable).unwrap();
            let SymbolKind::Variable(variable) = variable_symbol.kind else {
                return None;
            };
            Some(ExpandedMember {
                token: variable_symbol.token,
                id: variable_symbol.id,
                variable,
                direction: member.direction,
                defines: symbol_table::modport_member_conditions(&member_symbol),
            })
        })
        .collect()
}

struct ExpandedMember {
    token: Token,
    id: SymbolId,
    variable: VariableProperty,
    direction: SymDirection,
    defines: Vec<IfdefCondition>,
}

fn resolve_interface(
    port: &Port,
    namespace: &Namespace,
    generic_map: &[GenericMap],
) -> Option<(Symbol, Vec<SymbolId>, GenericTables)> {
    let property = port.property();
    let (user_defined, _) = property.r#type.trace_user_defined(Some(namespace))?;

    let mut path = user_defined.get_user_defined()?.path.clone();
    path.paths.pop(); // remove modport path

    let (result, _) = resolve_generic_path(
        &path,
        veryl_analyzer::scope::intern_namespace(namespace),
        &namespace.define_context,
        Some(&generic_map.to_vec()),
        None,
    );
    result.ok().map(|x| {
        (
            (*x.found).clone(),
            x.full_path.clone(),
            x.generic_tables.clone(),
        )
    })
}
