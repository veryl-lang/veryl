use crate::conv::Context;
use crate::generic_inference_table;
use crate::ir::ValueVariant;
use crate::namespace::Namespace;
use crate::symbol::GenericMap;
use crate::symbol::{
    AliasInterfaceProperty, AliasModuleProperty, GenericBoundKind, Symbol, SymbolId, SymbolKind,
    TypeKind,
};
use crate::symbol_path::GenericSymbolPath;
use crate::value::Value;
use crate::{scope, symbol_table};
use std::fmt;
use veryl_parser::resource_table::StrId;

#[derive(Clone, Debug, Hash, PartialEq, Eq, PartialOrd, Ord)]
pub struct Signature {
    pub symbol: SymbolId,
    pub full_path: Vec<StrId>,
    pub parameters: Vec<(StrId, ValueVariant)>,
    pub generic_parameters: Vec<(StrId, GenericSymbolPath)>,
    /// Signatures of the interface instances connected to this instance's
    /// generic interface or modport ports (port name -> interface signature).
    /// A module body is monomorphized by the parameters of its interface
    /// ports, so they must participate in the instance cache key; otherwise
    /// a module connected to `some_if #(W: 128)` reuses the body built for
    /// `some_if` at its default parameters (or vice versa).
    pub modport_signatures: Vec<(StrId, Signature)>,
    /// A forwarded modport can supply a declared interface type before a
    /// concrete interface binds its parameters. Keep that specialization
    /// distinct from an actual instance using all defaults.
    pub unbound_modport: bool,
}

impl Signature {
    pub fn new(symbol: SymbolId) -> Self {
        Self {
            symbol,
            full_path: vec![],
            parameters: vec![],
            generic_parameters: vec![],
            modport_signatures: vec![],
            unbound_modport: false,
        }
    }

    /// A connected interface counts only when it was itself overridden.
    pub fn has_overrides(&self) -> bool {
        !self.parameters.is_empty()
            || !self.generic_parameters.is_empty()
            || self
                .modport_signatures
                .iter()
                .any(|(_, sig)| sig.has_overrides())
    }

    /// A value with no plain rendering is left out rather than shown as bits.
    pub fn to_overridden_string(&self) -> String {
        let symbol = symbol_table::get_rc(self.symbol).unwrap();
        let mut ret = symbol.token.text.to_string();

        if !self.generic_parameters.is_empty() {
            let args: Vec<_> = self
                .generic_parameters
                .iter()
                .map(|(_, x)| x.to_string())
                .collect();
            ret.push_str(&format!("::<{}>", args.join(", ")));
        }

        let params: Vec<_> = self
            .parameters
            .iter()
            .filter_map(|(name, value)| {
                let value = match value {
                    ValueVariant::Numeric(x) => plain_number(x)?,
                    ValueVariant::Type(x) => x.to_string(),
                    ValueVariant::NumericArray(_) | ValueVariant::Unknown => return None,
                };
                Some(format!("{name}: {value}"))
            })
            .collect();
        if !params.is_empty() {
            ret.push_str(&format!(" #({})", params.join(", ")));
        }

        let ports: Vec<_> = self
            .modport_signatures
            .iter()
            .filter(|(_, sig)| sig.has_overrides())
            .map(|(name, sig)| format!("{name}: {}", sig.to_overridden_string()))
            .collect();
        if !ports.is_empty() {
            ret.push_str(&format!(" ({})", ports.join(", ")));
        }

        ret
    }

    pub fn is_compatible(
        &self,
        x: &Signature,
        ignore_params: bool,
        ignore_generic_params: bool,
    ) -> bool {
        if self.symbol != x.symbol {
            return false;
        }
        if !ignore_params && self.parameters != x.parameters {
            return false;
        }
        if !ignore_generic_params && self.generic_parameters != x.generic_parameters {
            return false;
        }
        true
    }

    pub fn add_parameter(&mut self, id: StrId, value: ValueVariant) {
        self.parameters.push((id, value));
    }

    pub fn add_generic_parameter(&mut self, id: StrId, value: GenericSymbolPath) {
        self.generic_parameters.push((id, value));
    }

    fn add_generic_arguments(&mut self, base: &Symbol, arguments: Vec<GenericSymbolPath>) {
        let params = base.generic_parameters();
        if arguments.len() == params.len() {
            for ((name, _), arg) in params.into_iter().zip(arguments) {
                self.add_generic_parameter(name, arg);
            }
        }
    }

    pub fn add_modport_signature(&mut self, id: StrId, sig: Signature) {
        self.modport_signatures.push((id, sig));
    }

    pub fn normalize(&mut self) {
        self.parameters.sort();
        self.generic_parameters.sort();
        self.modport_signatures.sort();
    }

    pub fn from_path(context: &mut Context, mut path: GenericSymbolPath) -> Option<Self> {
        let (scope, define_context) = scope::token_scope(path.paths[0].base.id).unwrap();

        // A function is converted as part of the component the conversion
        // started from, so the arguments of a global function are spelled as
        // seen from there.
        if let (Some(current), Some(root)) = (context.current_namespace(), context.root_namespace())
        {
            // Imports are those around the call, which can be in a block of `current`.
            path.resolve_imported(scope, &define_context, None);
            path.qualify_global_function_arguments(&current, &root);
        }

        // Apply generic maps before unaliasing: an alias reached through a
        // generic parameter bound by a proto package is the one of the package
        // given as its argument, not the proto one.
        let mut path = context.resolve_path(path);
        path.unalias(None);

        let symbol = symbol_table::resolve(&path).ok()?;

        generic_inference_table::apply_inferred_args(&mut path, &symbol.found);
        let mut sig = match &symbol.found.kind {
            SymbolKind::Function(x) if x.is_proto => {
                let resolved = context.resolve_path(path.clone());
                let symbol = symbol_table::resolve(&resolved).ok()?;
                match &symbol.found.kind {
                    SymbolKind::Function(_) => Self::new(symbol.found.id),
                    _ => return None,
                }
            }
            SymbolKind::Module(_)
            | SymbolKind::Interface(_)
            | SymbolKind::Modport(_)
            | SymbolKind::Function(_)
            | SymbolKind::SystemVerilog => Self::new(symbol.found.id),
            SymbolKind::ModportFunctionMember(x) => Self::new(x.function),
            SymbolKind::GenericParameter(_) => {
                let path = context.resolve_path(path.clone());
                let symbol = symbol_table::resolve(&path).ok()?;
                if let SymbolKind::GenericParameter(x) = &symbol.found.kind {
                    if let GenericBoundKind::Proto(x) = &x.bound {
                        if let TypeKind::UserDefined(x) = &x.kind {
                            let symbol = symbol_table::resolve(&x.path).ok()?;
                            return Some(Signature::new(symbol.found.id));
                        } else {
                            return None;
                        }
                    } else {
                        return None;
                    }
                }
                Self::new(symbol.found.id)
            }
            SymbolKind::AliasModule(AliasModuleProperty {
                target,
                is_proto: true,
            })
            | SymbolKind::AliasInterface(AliasInterfaceProperty {
                target,
                is_proto: true,
            }) => {
                let symbol = symbol_table::resolve(target).ok()?;
                return Some(Signature::new(symbol.found.id));
            }
            _ => return None,
        };

        if !context.in_generic {
            let namespace = scope::namespace(scope, &define_context);

            for (i, id) in symbol.full_path.iter().enumerate() {
                let path_symbol = if (i + 1) == symbol.full_path.len() {
                    symbol_table::get_rc(sig.symbol).unwrap()
                } else {
                    symbol_table::get_rc(*id).unwrap()
                };

                // Apply default value
                let params = path_symbol.generic_parameters();
                let n_args = path.paths[i].arguments.len();
                for (_, default_value) in params.iter().skip(n_args) {
                    if let Some(default_value) = &default_value.default_value {
                        let mut arg = default_value.clone();
                        arg.qualify_default_argument(&path_symbol, &namespace);
                        path.paths[i].arguments.push(arg)
                    }
                }

                for arg in path.paths[i].arguments.iter_mut() {
                    // A forwarded generic parameter is qualified by its value,
                    // and an alias by its target, as the generic instance was
                    // registered.
                    context.apply_generic_maps(arg);
                    arg.unalias(None);
                    if !path_symbol.is_global_function() {
                        arg.append_namespace_path(&namespace, &path_symbol.namespace);
                    }
                }
            }

            if path.is_generic() {
                let (scope, define_context) = scope::token_scope(path.paths[0].base.id).unwrap();
                path.resolve_imported(scope, &define_context, None);

                // Apply generic map
                let path = context.resolve_path(path);

                let function = symbol_table::get_rc(sig.symbol).unwrap();
                if function.is_global_function() {
                    // Take the arguments from the call. The instance is registered
                    // by the name seen from the namespace it is emitted into, which
                    // can differ from the one seen from the root caller.
                    let arguments = path.paths.last().unwrap().arguments.iter();
                    let arguments = arguments
                        .map(|x| context.canonical_generic_argument(x))
                        .collect();
                    sig.add_generic_arguments(&function, arguments);
                } else if let Some((found, full_path)) =
                    symbol_table::resolve_generic_structural(&path, path.paths[0].base.id)
                        .ok()
                        .map(|r| (r.found.clone(), r.full_path.clone()))
                {
                    let current_namespace = context.current_namespace();
                    for id in &full_path {
                        let symbol = symbol_table::get_rc(*id).unwrap();
                        let SymbolKind::GenericInstance(inst) = &symbol.kind else {
                            continue;
                        };

                        let base = symbol_table::get_rc(inst.base).unwrap();
                        let mut arguments = inst.arguments.clone();
                        if let Some(current_namespace) = &current_namespace {
                            for arg in &mut arguments {
                                arg.append_namespace_path(current_namespace, &base.namespace);
                            }
                        }
                        sig.add_generic_arguments(&base, arguments);
                    }

                    sig.full_path
                        .append(&mut found.inner_namespace().paths.to_vec());
                }
            }
        } else {
            // Known template arguments still size nested interfaces. Symbolic
            // caller arguments cannot be substituted by name in the callee.
            let path = context.resolve_path(path);
            for map in path.to_generic_maps() {
                for (name, arg) in map.map {
                    let literal = if arg.to_literal().is_some() {
                        Some(arg)
                    } else if let Ok(symbol) = symbol_table::resolve(&arg)
                        && let SymbolKind::GenericParameter(parameter) = &symbol.found.kind
                    {
                        parameter
                            .default_value
                            .as_ref()
                            .filter(|value| value.to_literal().is_some())
                            .cloned()
                    } else {
                        None
                    };
                    if let Some(literal) = literal {
                        sig.add_generic_parameter(name, literal);
                    }
                }
            }
        }

        Some(sig)
    }

    /// Identifies the signature across runs, where symbol IDs and tokens differ.
    pub fn stable_key(&self) -> String {
        let mut ret = String::new();
        self.write_stable_key(&mut ret);
        ret
    }

    fn write_stable_key(&self, ret: &mut String) {
        use std::fmt::Write;

        write_stable_symbol(self.symbol, ret);
        if self.unbound_modport {
            ret.push('?');
        }
        for x in &self.full_path {
            let _ = write!(ret, "/{x}");
        }
        for (name, value) in &self.parameters {
            let _ = match value {
                ValueVariant::Numeric(x) => write!(ret, "#{name}={x:?}"),
                ValueVariant::NumericArray(x) => write!(ret, "#{name}={x:?}"),
                ValueVariant::Type(x) => {
                    let _ = write!(ret, "#{name}:");
                    write_stable_type(x, ret);
                    Ok(())
                }
                ValueVariant::Unknown => write!(ret, "#{name}?"),
            };
        }
        for (name, path) in &self.generic_parameters {
            let _ = write!(ret, "<{name}={path}>");
        }
        for (name, sig) in &self.modport_signatures {
            let _ = write!(ret, "({name}=");
            sig.write_stable_key(ret);
            ret.push(')');
        }
    }

    pub fn to_generic_map(&self) -> Vec<GenericMap> {
        let mut ret = GenericMap {
            parameter_owner: Some(self.symbol),
            ..Default::default()
        };

        for (key, val) in &self.generic_parameters {
            ret.map.insert(*key, val.clone());
        }

        let symbol = symbol_table::get_rc(self.symbol).unwrap();
        symbol.eval_generic_consts(&mut ret);

        vec![ret]
    }

    pub fn namespace(&self) -> Namespace {
        if self.full_path.is_empty() {
            let symbol = symbol_table::get_rc(self.symbol).unwrap();
            symbol.inner_namespace()
        } else {
            let mut ret = Namespace::new();

            for path in &self.full_path {
                ret.push(*path);
            }

            ret
        }
    }
}

impl fmt::Display for Signature {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let symbol = symbol_table::get_rc(self.symbol).unwrap();
        let mut ret = symbol.token.text.to_string();

        for x in &self.generic_parameters {
            ret.push_str(&format!("::<{}>", x.1));
        }

        ret.fmt(f)
    }
}

fn write_stable_symbol(id: SymbolId, ret: &mut String) {
    use std::fmt::Write;

    let symbol = symbol_table::get_rc(id).unwrap();
    let _ = write!(ret, "{}::{}", symbol.namespace, symbol.token.text);
}

/// `x` as text that tells apart the types it is not equal to, across runs.
pub fn stable_type(x: &crate::ir::Type) -> String {
    let mut ret = String::new();
    write_stable_type(x, &mut ret);
    ret
}

/// The `Display` of a type leaves out what tells same-shaped types apart:
/// the name of an enum, struct or union, the parameters of a component, and
/// the expressions its width and array were written with.
fn write_stable_type(x: &crate::ir::Type, ret: &mut String) {
    use crate::ir::TypeKind;
    use std::fmt::Write;

    let _ = write!(ret, "{x}");
    if x.is_positive {
        ret.push('+');
    }
    for (mark, exprs) in [('w', x.width_expr()), ('a', x.array_expr())] {
        for expr in exprs {
            let _ = write!(ret, "{mark}({expr})");
        }
    }
    match &x.kind {
        TypeKind::Struct(x) => write_stable_symbol(x.id, ret),
        TypeKind::Union(x) => write_stable_symbol(x.id, ret),
        TypeKind::Enum(x) => write_stable_symbol(x.id, ret),
        TypeKind::Module(x)
        | TypeKind::Interface(x)
        | TypeKind::Modport(x, _)
        | TypeKind::Package(x)
        | TypeKind::Instance(x, _) => {
            ret.push('[');
            x.write_stable_key(ret);
            ret.push(']');
        }
        _ => (),
    }
}

fn plain_number(x: &Value) -> Option<String> {
    match x {
        Value::U64(v) if x.signed() => v.to_i64().map(|v| v.to_string()),
        _ => x.to_u64().map(|v| v.to_string()),
    }
}
