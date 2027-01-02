use crate::AnalyzerError;
use crate::generic_inference_table;
use crate::namespace::{DefineContext, Namespace};
use crate::post_pass1_scope::{self, PostPass1Scope};
use crate::scope;
use crate::symbol::{Direction, GenericMap, Symbol, SymbolId, SymbolKind, TbComponentKind};
use crate::symbol_path::{GenericSymbol, GenericSymbolPath, SymbolPath, SymbolPathNamespace};
use crate::symbol_table;
use crate::symbol_table::{ResolveError, ResolveErrorCause};
use crate::{HashMap, HashSet};
use serde::{Deserialize, Serialize};
use std::cell::RefCell;
use std::rc::Rc;
use veryl_parser::resource_table::{StrId, TokenId};
use veryl_parser::token_range::TokenRange;
use veryl_parser::veryl_grammar_trait::{
    ExpressionIdentifier, GenericArgIdentifier, HierarchicalIdentifier, Identifier,
    InstParameterItem, InstPortItem, ModportItem, MultipleImportItem, ScopedIdentifier,
    StructConstructorItem,
};
use veryl_parser::veryl_token::{Token, TokenSource, is_anonymous_text};

#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum ReferenceCandidate {
    Identifier {
        arg: Identifier,
    },
    HierarchicalIdentifier {
        arg: HierarchicalIdentifier,
    },
    ScopedIdentifier {
        arg: ScopedIdentifier,
        in_import_declaration: bool,
    },
    ExpressionIdentifier {
        arg: ExpressionIdentifier,
    },
    GenericArgIdentifier {
        arg: GenericArgIdentifier,
    },
    ImportItem {
        base: ScopedIdentifier,
        arg: Identifier,
    },
    ModportItem {
        arg: ModportItem,
    },
    InstParameterItem {
        arg: InstParameterItem,
    },
    InstPortItem {
        arg: InstPortItem,
    },
    StructConstructorItem {
        arg: StructConstructorItem,
        r#type: ExpressionIdentifier,
    },
    NamedArgument {
        arg: ExpressionIdentifier,
        function: ExpressionIdentifier,
    },
}

impl ReferenceCandidate {
    /// The first token of the reference, where it is written.
    fn location(&self) -> Token {
        let range: TokenRange = match self {
            ReferenceCandidate::Identifier { arg } => arg.into(),
            ReferenceCandidate::HierarchicalIdentifier { arg } => arg.into(),
            ReferenceCandidate::ScopedIdentifier { arg, .. } => arg.into(),
            ReferenceCandidate::ExpressionIdentifier { arg } => arg.into(),
            ReferenceCandidate::GenericArgIdentifier { arg } => arg.into(),
            ReferenceCandidate::ImportItem { arg, .. } => arg.into(),
            ReferenceCandidate::ModportItem { arg } => arg.into(),
            ReferenceCandidate::InstParameterItem { arg } => arg.into(),
            ReferenceCandidate::InstPortItem { arg } => arg.into(),
            ReferenceCandidate::StructConstructorItem { arg, .. } => arg.into(),
            ReferenceCandidate::NamedArgument { arg, .. } => arg.into(),
        };
        range.beg
    }
}

impl From<&Identifier> for ReferenceCandidate {
    fn from(value: &Identifier) -> Self {
        Self::Identifier { arg: value.clone() }
    }
}

impl From<&HierarchicalIdentifier> for ReferenceCandidate {
    fn from(value: &HierarchicalIdentifier) -> Self {
        Self::HierarchicalIdentifier { arg: value.clone() }
    }
}

impl From<(&ScopedIdentifier, bool)> for ReferenceCandidate {
    fn from(value: (&ScopedIdentifier, bool)) -> Self {
        Self::ScopedIdentifier {
            arg: value.0.clone(),
            in_import_declaration: value.1,
        }
    }
}

impl From<&ExpressionIdentifier> for ReferenceCandidate {
    fn from(value: &ExpressionIdentifier) -> Self {
        Self::ExpressionIdentifier { arg: value.clone() }
    }
}

impl From<&GenericArgIdentifier> for ReferenceCandidate {
    fn from(value: &GenericArgIdentifier) -> Self {
        Self::GenericArgIdentifier { arg: value.clone() }
    }
}

impl From<(&ScopedIdentifier, &MultipleImportItem)> for ReferenceCandidate {
    fn from(value: (&ScopedIdentifier, &MultipleImportItem)) -> Self {
        let (base, item) = value;
        Self::ImportItem {
            base: base.clone(),
            arg: item.identifier.as_ref().clone(),
        }
    }
}

impl From<&ModportItem> for ReferenceCandidate {
    fn from(value: &ModportItem) -> Self {
        Self::ModportItem { arg: value.clone() }
    }
}

impl From<&InstParameterItem> for ReferenceCandidate {
    fn from(value: &InstParameterItem) -> Self {
        Self::InstParameterItem { arg: value.clone() }
    }
}

impl From<&InstPortItem> for ReferenceCandidate {
    fn from(value: &InstPortItem) -> Self {
        Self::InstPortItem { arg: value.clone() }
    }
}

#[derive(Default, Debug)]
pub struct ReferenceTable {
    candidates: Vec<ReferenceCandidate>,
    errors: Vec<AnalyzerError>,
    collected_references: Option<Vec<(SymbolId, Token)>>,
    /// Alias symbols currently being expanded, to break cyclic alias chains.
    alias_stack: Vec<SymbolId>,
    /// Begin token of the expression-position candidate path currently
    /// being resolved. A hierarchical testbench reference is tolerated for
    /// that exact path only, not for aliases or generic arguments resolved
    /// recursively under it.
    testbench_hier_root: Option<TokenId>,
    /// Begin token of the candidate path checked against declaration order:
    /// aliases and generic arguments resolved under it are written elsewhere.
    declaration_order_root: Option<TokenId>,
    declaration_order: DeclarationOrder,
}

/// What the declaration order check needs to judge a call site, which may
/// precede the body of the function it calls.
#[derive(Default, Debug)]
struct DeclarationOrder {
    /// Variables and instances outside a function that its body refers to.
    function_dependencies: HashMap<SymbolId, Vec<Rc<Symbol>>>,
    function_callees: HashMap<SymbolId, Vec<SymbolId>>,
    call_sites: Vec<CallSite>,
}

#[derive(Debug)]
struct CallSite {
    callee: SymbolId,
    token: TokenRange,
    scope: scope::ScopeId,
}

impl DeclarationOrder {
    fn transitive_dependencies(&self, function: SymbolId) -> Vec<Rc<Symbol>> {
        let mut ret: Vec<Rc<Symbol>> = Vec::new();
        let mut seen = HashSet::default();
        let mut visited = HashSet::default();
        let mut stack = vec![function];
        while let Some(x) = stack.pop() {
            if !visited.insert(x) {
                continue;
            }
            if let Some(deps) = self.function_dependencies.get(&x) {
                for dep in deps {
                    if seen.insert(dep.id) {
                        ret.push(Rc::clone(dep));
                    }
                }
            }
            if let Some(callees) = self.function_callees.get(&x) {
                stack.extend(callees.iter().copied());
            }
        }
        ret
    }
}

fn is_declared_after(declaration: &Token, reference: &Token) -> bool {
    match (declaration.source, reference.source) {
        (TokenSource::File { path: x, .. }, TokenSource::File { path: y, .. }) => {
            x == y && (declaration.line, declaration.column) > (reference.line, reference.column)
        }
        _ => false,
    }
}

/// The IR registers declarations in source order, except that the
/// `initial`/`final` bodies of a module convert after the module's items.
fn is_declared_too_late(
    declaration: &Symbol,
    reference: &Token,
    enclosure: &scope::Enclosure,
) -> bool {
    is_declared_after(&declaration.token, reference)
        && !enclosure.child.is_some_and(scope::is_deferred_block)
        && !is_written_outside(declaration.scope, reference)
}

/// A bind connection is resolved in the bound module but written elsewhere,
/// so its position says nothing about the module's declaration order.
fn is_written_outside(scope: scope::ScopeId, reference: &Token) -> bool {
    scope::owner_of(scope)
        .and_then(symbol_table::get)
        .is_some_and(|owner| is_declared_after(&owner.token, reference))
}

/// A path whose first segment is a module instance inside a `#[test]` or
/// `#[testbench]` module is a hierarchical testbench reference.
fn is_testbench_hier_ref(
    path: &GenericSymbolPath,
    scope: scope::ScopeId,
    define_context: &DefineContext,
) -> bool {
    let Ok(symbol) = symbol_table::resolve_base_path(path, 0, (scope, define_context.clone()))
    else {
        return false;
    };
    if !matches!(symbol.found.kind, SymbolKind::Instance(_)) {
        return false;
    }
    if let Some(ns_symbol) = symbol_table::get_namespace_symbol(&symbol.found.namespace)
        && let SymbolKind::Module(x) = &ns_symbol.kind
    {
        x.test.is_some() || x.testbench
    } else {
        false
    }
}

impl ReferenceTable {
    fn record_reference(&mut self, id: SymbolId, token: Token) {
        if let Some(references) = self.collected_references.as_mut() {
            references.push((id, token));
        } else {
            self.check_exported_reference(id, &token);
            symbol_table::add_reference(id, &token);
        }
    }

    /// A package or an interface marked `#[export]` refers to exported
    /// packages only. Its members are reached through the package (a path
    /// or an import), so a reference to a package, an interface or a module
    /// not exported is the breach to report.
    fn check_exported_reference(&mut self, id: SymbolId, token: &Token) {
        let Some(target) = symbol_table::get_shared(id) else {
            return;
        };
        let item = target.namespace.depth() == 1
            && matches!(
                target.kind,
                SymbolKind::Package(_)
                    | SymbolKind::Interface(_)
                    | SymbolKind::Module(_)
                    | SymbolKind::AliasPackage(_)
                    | SymbolKind::AliasInterface(_)
                    | SymbolKind::AliasModule(_)
            );
        if item && !target.exported && post_pass1_scope::in_exported_token(token) {
            self.errors.push(AnalyzerError::invalid_export(
                &format!(
                    "package or interface can refer to packages with #[export] only, but refers to \"{}\"",
                    target.token
                ),
                &token.into(),
            ));
        }
    }

    pub fn new() -> Self {
        Self::default()
    }

    pub fn add(&mut self, cand: ReferenceCandidate) {
        self.candidates.push(cand);
    }

    fn push_resolve_error(
        &mut self,
        err: ResolveError,
        token: &TokenRange,
        generics_token: Option<&Token>,
        struct_token: Option<&Token>,
    ) {
        if let Some(last_found) = err.last_found {
            let name = last_found.token.to_string();
            match err.cause {
                ResolveErrorCause::NotFound(not_found) => {
                    let is_generic_if = if let SymbolKind::Port(ref port) = last_found.kind {
                        port.direction == Direction::Interface
                    } else {
                        false
                    };

                    if !is_generic_if {
                        let member = format!("{not_found}");
                        self.errors
                            .push(AnalyzerError::unknown_member(&name, &member, token));
                    }
                }
                ResolveErrorCause::Private => {
                    if matches!(last_found.kind, SymbolKind::Namespace) {
                        self.errors
                            .push(AnalyzerError::private_namespace(&name, token));
                    } else {
                        self.errors
                            .push(AnalyzerError::private_member(&name, token));
                    }
                }
                ResolveErrorCause::Invisible => {
                    self.errors
                        .push(AnalyzerError::invisible_identifier(&name, token));
                }
                ResolveErrorCause::Ambiguous(ambiguous) => {
                    let name = format!("{ambiguous}");
                    self.errors
                        .push(AnalyzerError::ambiguous_identifier(&name, token));
                }
            }
        } else if let ResolveErrorCause::Ambiguous(ambiguous) = err.cause {
            let name = format!("{ambiguous}");
            self.errors
                .push(AnalyzerError::ambiguous_identifier(&name, token));
        } else if let ResolveErrorCause::NotFound(not_found) = err.cause {
            let name = format!("{not_found}");
            if let Some(generics_token) = generics_token {
                self.errors
                    .push(AnalyzerError::unresolvable_generic_expression(
                        &name,
                        token,
                        &generics_token.into(),
                    ));
            } else if is_anonymous_text(not_found) {
                // AnonymousIdentifierUsage is handled at create_type_dag
            } else if let Some(struct_token) = struct_token {
                self.errors.push(AnalyzerError::unknown_member(
                    &struct_token.text.to_string(),
                    &name,
                    token,
                ));
            } else {
                self.errors
                    .push(AnalyzerError::undefined_identifier(&name, token));
            }
        } else {
            unreachable!();
        }
    }

    /// A name is visible throughout its scope, but a variable, constant,
    /// instance or package must be declared above where it is used, as in
    /// SystemVerilog.
    fn check_declaration_order(
        &mut self,
        symbol: &Rc<Symbol>,
        token: &TokenRange,
        scope: scope::ScopeId,
        define_context: &DefineContext,
    ) {
        let is_function = matches!(symbol.kind, SymbolKind::Function(ref x) if !x.is_proto);
        let is_ordered = match &symbol.kind {
            SymbolKind::Variable(_) | SymbolKind::Instance(_) => true,
            SymbolKind::Parameter(x) => !x.is_proto,
            SymbolKind::Package(x) => !x.is_proto,
            _ => false,
        };
        if !is_function && !is_ordered {
            return;
        }

        if !symbol_table::is_active(define_context) {
            return;
        }

        if is_function {
            // A function body converts where the function is first called or
            // else declared, and sees only what is declared above that point.
            let caller = scope::enclosing_function(scope);
            if let Some(caller) = caller {
                self.declaration_order
                    .function_callees
                    .entry(caller)
                    .or_default()
                    .push(symbol.id);
            }
            if caller != Some(symbol.id) {
                self.declaration_order.call_sites.push(CallSite {
                    callee: symbol.id,
                    token: *token,
                    scope,
                });
            }
            return;
        }

        let Some(enclosure) = scope::enclosure(scope, symbol.scope) else {
            return;
        };
        let define_context: DefineContext = symbol.token.into();
        if !symbol_table::is_active(&define_context) {
            self.errors
                .push(AnalyzerError::referring_inactive_definition(
                    &symbol.token.to_string(),
                    token,
                ));
        } else if is_declared_too_late(symbol, &token.beg, &enclosure) {
            self.errors.push(AnalyzerError::referring_before_definition(
                &symbol.token.to_string(),
                token,
            ));
        }

        // A constant is evaluated from its declaration wherever it is used, so
        // only what the IR registers in source order binds the call sites.
        if let Some(function) = enclosure.function
            && matches!(
                symbol.kind,
                SymbolKind::Variable(_) | SymbolKind::Instance(_)
            )
        {
            self.declaration_order
                .function_dependencies
                .entry(function)
                .or_default()
                .push(Rc::clone(symbol));
        }
    }

    fn check_call_sites(&mut self) {
        let order = std::mem::take(&mut self.declaration_order);
        let mut dependencies: HashMap<SymbolId, Vec<Rc<Symbol>>> = HashMap::default();
        for site in &order.call_sites {
            let deps = dependencies
                .entry(site.callee)
                .or_insert_with(|| order.transitive_dependencies(site.callee));
            let late = deps.iter().find(|dep| {
                scope::enclosure(site.scope, dep.scope)
                    .is_some_and(|x| is_declared_too_late(dep, &site.token.beg, &x))
            });
            if let Some(dep) = late {
                self.errors.push(AnalyzerError::referring_before_definition(
                    &dep.token.to_string(),
                    &site.token,
                ));
            }
        }
    }

    fn generic_symbol_path(
        &mut self,
        path: &GenericSymbolPath,
        scope: scope::ScopeId,
        define_context: &DefineContext,
        in_import_declaration: bool,
        generics_token: Option<&Token>,
        generic_maps: Option<&Vec<GenericMap>>,
    ) {
        let mut path = path.clone();
        let mut generic_maps = generic_maps.cloned().unwrap_or_default();
        let orig_len = path.len();

        path.resolve_imported(scope, define_context, Some(&generic_maps));
        let prefix_len = path.len() - orig_len;

        for i in 0..path.len() {
            // Checks for paths added by 'resolve_imported' should be skipped beucase
            // they have already been done.
            let impoted_path = i < prefix_len;
            match symbol_table::resolve_base_path(&path, i, (scope, define_context.clone())) {
                Ok(symbol) => {
                    if !impoted_path {
                        if self.declaration_order_root == Some(path.range.beg.id) {
                            self.check_declaration_order(
                                &symbol.found,
                                &path.range,
                                scope,
                                define_context,
                            );
                        }
                        self.record_reference(symbol.found.id, path.paths[i].base);
                    }

                    // A user-defined component takes its parameters as
                    // generic arguments in the `var` form; they are
                    // validated against the interface manifest, not against
                    // generic parameter declarations (it has none). The
                    // builtin `$tb` components take no generic arguments and
                    // keep the arity check.
                    if matches!(
                        symbol.found.kind,
                        SymbolKind::TbComponent(ref x)
                            if matches!(x.kind, TbComponentKind::External(_))
                    ) {
                        continue;
                    }

                    let mut inference_attempted_failed = false;
                    if i + 1 == path.paths.len() {
                        use generic_inference_table::InferredApply;
                        match generic_inference_table::apply_inferred_args(&mut path, &symbol.found)
                        {
                            InferredApply::Missing => inference_attempted_failed = true,
                            InferredApply::Applied | InferredApply::NotApplicable => {}
                        }
                    }

                    // Check number of arguments
                    let params = symbol.found.generic_parameters();
                    let n_args = path.paths[i].arguments.len();

                    if in_import_declaration
                        && i + 1 == path.paths.len()
                        && !params.is_empty()
                        && (matches!(
                            symbol.found.kind,
                            SymbolKind::Struct(_) | SymbolKind::Union(_)
                        ) || matches!(symbol.found.kind, SymbolKind::Function(ref x) if !x.is_proto)
                            || (matches!(
                                symbol.found.kind,
                                SymbolKind::Package(_)
                                    | SymbolKind::Module(_)
                                    | SymbolKind::Interface(_)
                            ) && n_args == 0))
                    {
                        // A generic definition is imported as-is so the use site
                        // can instantiate it. An imported instance is rejected by
                        // the import checker instead.
                        // https://github.com/veryl-lang/veryl/issues/1619
                        if !impoted_path && n_args != 0 {
                            self.errors.push(AnalyzerError::invalid_import(
                                crate::analyzer_error::InvalidImportKind::NotImportable,
                                &path.range,
                            ))
                        }
                        continue;
                    }

                    let match_artiy = if params.len() > n_args {
                        params[n_args].1.default_value.is_some()
                    } else {
                        params.len() == n_args
                    };
                    if !match_artiy {
                        if !impoted_path {
                            if inference_attempted_failed {
                                self.errors.push(AnalyzerError::generic_inference_failed(
                                    &path.paths[i].base.to_string(),
                                    &path.range,
                                ));
                            } else {
                                self.errors.push(AnalyzerError::mismatch_generics_arity(
                                    &path.paths[i].base.to_string(),
                                    params.len(),
                                    n_args,
                                    &path.range,
                                ));
                            }
                        }
                        continue;
                    }

                    if let Some(mut alias_target) = symbol.found.alias_target(true)
                        && !self.alias_stack.contains(&symbol.found.id)
                    {
                        // If the alias is in a generic instance namespace, include its maps
                        // so generic parameters in the alias target can be correctly resolved.
                        let mut alias_maps = generic_maps.clone();
                        if let Some(ns_sym) =
                            symbol_table::get_namespace_symbol(&symbol.found.namespace)
                            && matches!(ns_sym.kind, SymbolKind::GenericInstance(_))
                        {
                            alias_maps.extend(ns_sym.generic_maps());
                        }
                        alias_target.apply_map(&alias_maps);
                        // remember this alias while expanding it (cyclic-alias guard)
                        self.alias_stack.push(symbol.found.id);
                        self.generic_symbol_path(
                            &alias_target,
                            scope::intern_namespace(&symbol.found.namespace),
                            &symbol.found.namespace.define_context,
                            false,
                            None,
                            Some(&alias_maps),
                        );
                        self.alias_stack.pop();
                    }

                    if (params.len() + n_args) == 0 {
                        if self.collected_references.is_none() && symbol.found.is_global_function()
                        {
                            // A non-generic global function may call generic global functions.
                            // `insert_subordinate_generic_instances` is used to connect the current namespace
                            // and such functions.
                            let namespace = scope::namespace(scope, define_context);
                            Self::insert_subordinate_generic_instances(
                                &namespace,
                                &symbol.found,
                                None,
                                &generic_maps,
                                None,
                            );
                        }
                        continue;
                    }

                    let target_symbol = Rc::clone(&symbol.found);

                    // Namespace expansion below needs the query namespace; reconstruct
                    // it from the scope cursor only on this generic branch.
                    let namespace = scope::namespace(scope, define_context);

                    let mut args: Vec<_> = std::mem::take(&mut path.paths[i].arguments);
                    for param in params.iter().skip(n_args) {
                        //  apply default value
                        let mut arg = param.1.default_value.as_ref().unwrap().clone();
                        arg.qualify_default_argument(&target_symbol, &namespace);
                        args.push(arg);
                    }

                    for arg in args.iter_mut() {
                        // To ensure generic instances are emitted in the correct order,
                        // generic args must be processed before the base component is processed.
                        self.generic_symbol_path(arg, scope, define_context, false, None, None);

                        arg.unalias(None);
                        // Global function is emitted into the caller namespace.
                        // So namespace expansion is not needed.
                        if !target_symbol.is_global_function() {
                            arg.append_namespace_path(&namespace, &target_symbol.namespace);
                        }
                    }

                    path.paths[i].arguments.append(&mut args);
                    if path.is_generic_reference() {
                        if self.collected_references.is_none() {
                            Self::add_generic_reference(&target_symbol, &namespace, &path, i);
                        }
                    } else {
                        Self::insert_generic_instance(
                            &path,
                            i,
                            &namespace,
                            &target_symbol,
                            &mut generic_maps,
                            None,
                        );
                    }
                }
                Err(err) => {
                    let single_path = path.paths.len() == 1;
                    if single_path && !path.is_resolvable() {
                        return;
                    }

                    // Hierarchical testbench references (`dut.u_core.pc`) cross
                    // instance boundaries, which resolution reports as Invisible.
                    // They are validated by the IR conversion instead.
                    if self.testbench_hier_root == Some(path.range.beg.id)
                        && matches!(err.cause, ResolveErrorCause::Invisible)
                        && is_testbench_hier_ref(&path, scope, define_context)
                    {
                        return;
                    }

                    self.push_resolve_error(err, &path.range, generics_token, None);
                }
            }
        }
    }

    fn insert_generic_instance(
        path: &GenericSymbolPath,
        ith: usize,
        namespace: &Namespace,
        target: &Symbol,
        generic_maps: &mut Vec<GenericMap>,
        affiliation_symbol: Option<&Symbol>,
    ) {
        let instance_path = &path.paths[ith];
        let Some((token, mut symbol)) =
            Self::create_generic_instance(instance_path, target, namespace, affiliation_symbol)
        else {
            return;
        };

        if let Some(ref id) = symbol_table::insert(&token, symbol.clone()) {
            symbol_table::add_generic_instance(target.id, *id);
            // Register the instance in the structural identity index (queried by
            // `resolve_generic_structural`). `symbol.scope` is the instance's
            // enclosing scope, which encodes the parent instance for nested generics.
            symbol_table::index_generic_instance(
                symbol.scope,
                target.id,
                &instance_path.arguments,
                *id,
            );
            // Record the instance scope's owner so structural namespace
            // recovery can map an instance namespace segment back to its symbol
            // without resolve-by-name.
            let inst_inner = scope::inner_scope(symbol.scope, symbol.token.text);
            scope::set_kind_owner(inst_inner, scope::ScopeKind::Unknown, *id);
        } else {
            symbol_table::update_generic_instance_affiliation(target.id, &symbol);
            // The instances below are affiliated with the registered one. The ID of
            // `symbol` is always new, so `EXPANDED` would never stop a cycle.
            if let Some(id) = Self::find_registered_instance(target, &symbol) {
                symbol.id = id;
            }
        }

        // Register the instance's scope-tree node, whose member scope delegates
        // to the base template's — the delegation resolution navigates. The
        // mangled instance symbol persists only as the SV emission name and the
        // structural-index key, not as a resolution mechanism.
        scope::register_generic_instance(symbol.scope, target.token.text, symbol.token.text);

        generic_maps.push(GenericMap {
            id: None,
            parameter_owner: Some(target.id),
            map: target.generic_table(&instance_path.arguments),
        });

        // A design reaches the same instance from every use site, and the
        // walk below only re-derives what it registered the first time.  The
        // scope is part of the identity: the mangled name alone does not tell
        // apart instances bound under different enclosing generics.  The
        // registrations above stay: a global function is emitted into its
        // caller's namespace, so each caller records its own affiliation.
        let first_time = EXPANDED.with(|e| {
            e.borrow_mut().insert((
                token.text,
                symbol.scope,
                scope::intern_namespace(namespace),
                affiliation_symbol.map(|x| x.id),
            ))
        });
        if !first_time {
            return;
        }
        Self::insert_subordinate_generic_instances(
            namespace,
            target,
            Some(&symbol),
            generic_maps,
            affiliation_symbol,
        );
    }

    fn find_registered_instance(target: &Symbol, instance: &Symbol) -> Option<SymbolId> {
        let target = symbol_table::get_shared(target.id)?;
        target.generic_instances.iter().copied().find(|id| {
            symbol_table::get_shared(*id)
                .is_some_and(|x| x.token.text == instance.token.text && x.scope == instance.scope)
        })
    }

    fn create_generic_instance(
        symbol: &GenericSymbol,
        target: &Symbol,
        namespace: &Namespace,
        affiliation_symbol: Option<&Symbol>,
    ) -> Option<(Token, Symbol)> {
        if !target.is_global_function() {
            symbol.get_generic_instance(target, affiliation_symbol)
        } else if let Some(affiliation_symbol) = affiliation_symbol {
            if affiliation_symbol.is_component(true) {
                symbol.get_generic_instance(target, Some(affiliation_symbol))
            } else {
                symbol.get_generic_instance(
                    target,
                    affiliation_symbol.get_parent_component().as_deref(),
                )
            }
        } else if let Some(namespace_symbol) = symbol_table::get_namespace_symbol(namespace) {
            if namespace_symbol.is_component(true) {
                symbol.get_generic_instance(target, Some(&namespace_symbol))
            } else {
                symbol.get_generic_instance(
                    target,
                    namespace_symbol.get_parent_component().as_deref(),
                )
            }
        } else {
            symbol.get_generic_instance(target, None)
        }
    }

    fn insert_subordinate_generic_instances(
        namespace: &Namespace,
        target: &Symbol,
        inst_symbol: Option<&Symbol>,
        generic_maps: &[GenericMap],
        affiliation_symbol: Option<&Symbol>,
    ) {
        let is_global_func = target.is_global_function();
        let mut subordinate_paths = if !is_global_func {
            target.generic_references()
        } else if let Some(paths) = symbol_table::get_reference_functions(target.id) {
            paths
        } else {
            return;
        };

        if subordinate_paths.is_empty() {
            return;
        }

        let target_namespace = &target.inner_namespace();
        // A global function is emitted into the caller namespace, others stay
        // where they are defined.
        let caller = if is_global_func {
            namespace
        } else {
            target_namespace
        };
        // A function belongs to the module, interface or package defining it, or
        // to the caller if it is a global function. Select the symbol so that
        // the instances of generic functions are affiliated with that component.
        let affiliation = if matches!(target.kind, SymbolKind::Function(_)) {
            affiliation_symbol
        } else {
            inst_symbol
        };

        for path in &mut subordinate_paths {
            // check recursive reference
            if path.paths[0].base.text == target.token.text {
                continue;
            }

            let refers_global_function =
                path.qualify_global_function_arguments(target_namespace, caller);

            path.apply_map(generic_maps);
            path.unalias(None);
            // The subordinate path is written inside `target`, so it must be
            // qualified from `target`'s inner namespace: the caller's namespace
            // neither sees `target`'s imports nor tells whether the referred
            // symbol lives in another project.
            if !is_global_func && !refers_global_function {
                path.append_namespace_path(target_namespace, &target.namespace);
            }

            if let Ok(path_symbol) = symbol_table::resolve((&path.generic_path(), target_namespace))
            {
                let ith = path.len() - 1;
                if is_global_func && refers_global_function {
                    // The calls in a global function are recorded as written,
                    // without the inferred and default arguments.
                    if generic_inference_table::apply_inferred_args(path, &path_symbol.found)
                        == generic_inference_table::InferredApply::Applied
                    {
                        for arg in &mut path.paths[ith].arguments {
                            arg.apply_map(generic_maps);
                        }
                    }
                    let params = path_symbol.found.generic_parameters();
                    let n_args = path.paths[ith].arguments.len();
                    for (_, param) in params.iter().skip(n_args) {
                        let Some(default) = &param.default_value else {
                            break;
                        };
                        let mut arg = default.clone();
                        arg.qualify_default_argument(&path_symbol.found, caller);
                        arg.unalias(None);
                        path.paths[ith].arguments.push(arg);
                    }
                }
                Self::insert_generic_instance(
                    path,
                    ith,
                    caller,
                    &path_symbol.found,
                    &mut generic_maps.to_vec(),
                    affiliation,
                );
            }
        }
    }

    fn add_generic_reference(
        symbol: &Symbol,
        namespace: &Namespace,
        path: &GenericSymbolPath,
        ith: usize,
    ) {
        fn get_parent_generic_component(namespace: &Namespace) -> Option<Symbol> {
            let target = symbol_table::get_namespace_symbol(namespace)?;
            if target.has_generic_paramters() || target.has_generic_consts() {
                Some((*target).clone())
            } else {
                get_parent_generic_component(&target.namespace)
            }
        }

        let mut namespace = namespace.clone();
        namespace.strip_anonymous_path();

        let mut target = if let Some(target) = get_parent_generic_component(&namespace)
            && !target.is_global_function()
        {
            target
        } else {
            return;
        };
        let path = path.slice(ith);

        // existing generic maps means that the target symbol has
        // already been processed.
        // For this case, need to insert generic instance generated from
        // the given path explicitly.
        let generic_maps = target.generic_maps();
        for map in generic_maps {
            let affiliation_symbol = map.id.map(|id| symbol_table::get(id).unwrap());
            let mut path = path.clone();
            let ith = path.len() - 1;

            let mut maps = vec![map];
            path.apply_map(&maps);
            path.unalias(None);
            if !symbol.is_global_function() {
                path.append_namespace_path(&namespace, &symbol.namespace);
            }

            Self::insert_generic_instance(
                &path,
                ith,
                &namespace,
                symbol,
                &mut maps,
                affiliation_symbol.as_ref(),
            );
        }

        let kind = match target.kind {
            SymbolKind::Function(mut x) if !x.is_proto => {
                x.generic_references.push(path);
                SymbolKind::Function(x)
            }
            SymbolKind::Module(mut x) => {
                x.generic_references.push(path);
                SymbolKind::Module(x)
            }
            SymbolKind::Interface(mut x) => {
                x.generic_references.push(path);
                SymbolKind::Interface(x)
            }
            SymbolKind::Package(mut x) if !x.is_proto => {
                x.generic_references.push(path);
                SymbolKind::Package(x)
            }
            SymbolKind::Struct(mut x) => {
                x.generic_references.push(path);
                SymbolKind::Struct(x)
            }
            SymbolKind::Union(mut x) => {
                x.generic_references.push(path);
                SymbolKind::Union(x)
            }
            _ => return,
        };

        target.kind = kind;
        symbol_table::update(target);
    }

    fn check_simple_identifier(
        &mut self,
        path: &SymbolPathNamespace,
        token: &TokenRange,
        struct_token: Option<&Token>,
        written_here: bool,
    ) {
        match symbol_table::resolve(path) {
            Ok(symbol) => {
                if written_here
                    && let Some((scope, define_context)) = scope::token_scope(token.beg.id)
                {
                    self.check_declaration_order(&symbol.found, token, scope, &define_context);
                }
                for id in symbol.full_path.iter().copied() {
                    self.record_reference(id, token.beg);
                }
            }
            Err(err) => {
                self.push_resolve_error(err, token, None, struct_token);
            }
        }
    }

    fn check_array_member_access(
        &mut self,
        path: &GenericSymbolPath,
        token: &Token,
        selects_per_component: &[usize],
    ) {
        for i in 0..path.len().saturating_sub(1) {
            if let Ok(symbol) = symbol_table::resolve_base_path(path, i, token.id)
                && let Some(r#type) = symbol.found.kind.get_type()
            {
                let array_dims = r#type.array.len();
                let applied_selects = selects_per_component.get(i).copied().unwrap_or(0);
                if applied_selects < array_dims {
                    let member_name = if i + 1 < path.len() {
                        path.paths[i + 1].base.to_string()
                    } else {
                        String::new()
                    };
                    self.errors.push(AnalyzerError::member_access_on_array(
                        &symbol.found.token.to_string(),
                        &member_name,
                        array_dims,
                        &path.range,
                    ));
                    return;
                }
            }
        }
    }

    fn check_complex_identifier(
        &mut self,
        path: &GenericSymbolPath,
        token: &Token,
        in_import_declaration: bool,
    ) {
        let (scope, define_context) = scope::token_scope(token.id).unwrap();
        self.declaration_order_root = Some(path.range.beg.id);
        self.generic_symbol_path(
            path,
            scope,
            &define_context,
            in_import_declaration,
            None,
            None,
        );
        self.declaration_order_root = None;
    }

    pub fn apply(&mut self, scope: PostPass1Scope) -> Vec<AnalyzerError> {
        let candidates = scope.take(&mut self.candidates, |x| {
            post_pass1_scope::in_exported_token(&x.location())
        });
        self.apply_candidates(&candidates)
    }

    fn apply_candidates<'a>(
        &mut self,
        candidates: impl IntoIterator<Item = &'a ReferenceCandidate>,
    ) -> Vec<AnalyzerError> {
        symbol_table::suppress_cache_clear();
        EXPANDED.with(|e| e.borrow_mut().clear());

        for x in candidates {
            match x {
                ReferenceCandidate::Identifier { arg } => {
                    self.check_simple_identifier(&arg.into(), &arg.into(), None, false);
                }
                ReferenceCandidate::HierarchicalIdentifier { arg } => {
                    let token = arg.identifier.identifier_token.token;
                    let path: GenericSymbolPath = arg.into();
                    self.check_complex_identifier(&path, &token, false);
                    if !arg.hierarchical_identifier_list0.is_empty() {
                        let mut selects = vec![0usize; path.len()];
                        selects[0] = arg.hierarchical_identifier_list.len();
                        for (j, member) in arg.hierarchical_identifier_list0.iter().enumerate() {
                            if 1 + j < selects.len() {
                                selects[1 + j] = member.hierarchical_identifier_list0_list.len();
                            }
                        }
                        self.check_array_member_access(&path, &token, &selects);
                    }
                }
                ReferenceCandidate::ScopedIdentifier {
                    arg,
                    in_import_declaration,
                } => {
                    let token = arg.identifier().token;
                    self.check_complex_identifier(&arg.into(), &token, *in_import_declaration);
                }
                ReferenceCandidate::ExpressionIdentifier { arg } => {
                    let token = arg.scoped_identifier.identifier().token;
                    let path: GenericSymbolPath = arg.into();
                    self.testbench_hier_root = Some(path.range.beg.id);
                    self.check_complex_identifier(&path, &token, false);
                    self.testbench_hier_root = None;
                    if !arg.expression_identifier_list0.is_empty() {
                        let scoped_len = arg.scoped_identifier.scoped_identifier_list.len() + 1;
                        let mut selects = vec![0usize; path.len()];
                        if scoped_len <= selects.len() {
                            selects[scoped_len - 1] = arg.expression_identifier_list.len();
                        }
                        for (j, member) in arg.expression_identifier_list0.iter().enumerate() {
                            if scoped_len + j < selects.len() {
                                selects[scoped_len + j] =
                                    member.expression_identifier_list0_list.len();
                            }
                        }
                        self.check_array_member_access(&path, &token, &selects);
                    }
                }
                ReferenceCandidate::GenericArgIdentifier { arg } => {
                    let token = arg.scoped_identifier.identifier().token;
                    self.check_complex_identifier(&arg.into(), &token, false);
                }
                ReferenceCandidate::ImportItem { base, arg } => {
                    let mut base_path: GenericSymbolPath = base.into();
                    base_path.unalias(None);
                    let Ok(base_symbol) = symbol_table::resolve(&base_path) else {
                        continue;
                    };

                    let path: SymbolPathNamespace =
                        (arg, &base_symbol.found.inner_namespace()).into();
                    self.check_simple_identifier(&path, &arg.into(), None, false);
                }
                ReferenceCandidate::ModportItem { arg } => {
                    let mut path: SymbolPathNamespace = arg.identifier.as_ref().into();
                    path.pop_namespace();
                    self.check_simple_identifier(&path, &arg.into(), None, false);
                }
                ReferenceCandidate::InstParameterItem { arg } => {
                    if arg.inst_parameter_item_opt.is_none() {
                        // implicit port connection by name
                        let identifier = arg.identifier.as_ref();
                        self.check_simple_identifier(
                            &identifier.into(),
                            &identifier.into(),
                            None,
                            true,
                        );
                    }
                }
                ReferenceCandidate::InstPortItem { arg } => {
                    if arg.inst_port_item_opt.is_none() {
                        // implicit port connection by name
                        let identifier = arg.identifier.as_ref();
                        self.check_simple_identifier(
                            &identifier.into(),
                            &identifier.into(),
                            None,
                            true,
                        );
                    }
                }
                ReferenceCandidate::StructConstructorItem { arg, r#type } => {
                    if let Ok(symbol) = symbol_table::resolve(r#type)
                        && !matches!(symbol.found.kind, SymbolKind::SystemVerilog)
                    {
                        let identifier = arg.identifier.as_ref();

                        let namespace = Self::get_struct_namespace(&symbol.found);
                        let path: SymbolPathNamespace = (identifier, &namespace).into();

                        self.check_simple_identifier(
                            &path,
                            &identifier.into(),
                            Some(&symbol.found.token),
                            false,
                        );
                    }
                }
                ReferenceCandidate::NamedArgument { arg, function } => {
                    if let Ok(symbol) = symbol_table::resolve(function) {
                        let func_symbol =
                            if let SymbolKind::ModportFunctionMember(x) = &symbol.found.kind {
                                symbol_table::get(x.function).unwrap()
                            } else {
                                (*symbol.found).clone()
                            };
                        let namespace = func_symbol.inner_namespace();
                        let path: SymbolPath = arg.into();
                        let path: SymbolPathNamespace = (&path, &namespace).into();
                        self.check_simple_identifier(
                            &path,
                            &arg.into(),
                            Some(&func_symbol.token),
                            false,
                        );
                    }
                }
            }
        }

        self.check_call_sites();

        symbol_table::resume_cache_clear();
        std::mem::take(&mut self.errors)
    }

    fn get_struct_namespace(symbol: &Symbol) -> Namespace {
        if let SymbolKind::TypeDef(x) = &symbol.kind
            && let Some(r#type) = &x.r#type
        {
            let namespace = Some(&symbol.namespace);
            if let Some((_, Some(symbol))) = r#type.trace_user_defined(namespace) {
                return Self::get_struct_namespace(&symbol);
            }
        }
        symbol.inner_namespace()
    }
}

/// `(mangled name, instance scope, namespace, affiliation)`.
type ExpansionKey = (StrId, scope::ScopeId, scope::ScopeId, Option<SymbolId>);

thread_local!(
    static EXPANDED: RefCell<HashSet<ExpansionKey>> = RefCell::new(HashSet::default())
);

thread_local!(static REFERENCE_TABLE: RefCell<ReferenceTable> = RefCell::new(ReferenceTable::new()));

pub fn add(cand: ReferenceCandidate) {
    REFERENCE_TABLE.with(|f| f.borrow_mut().add(cand))
}

pub fn clear() {
    EXPANDED.with(|e| e.borrow_mut().clear());
    REFERENCE_TABLE.with(|f| *f.borrow_mut() = ReferenceTable::new());
}

/// Returns the current number of pending candidates. Used as a watermark
/// to delimit one file's pass1 additions for fragment caching.
pub fn candidates_len() -> usize {
    REFERENCE_TABLE.with(|f| f.borrow().candidates.len())
}

/// Exports the candidates added since the given watermark.
pub fn export_candidates_since(watermark: usize) -> Vec<ReferenceCandidate> {
    REFERENCE_TABLE.with(|f| f.borrow().candidates[watermark..].to_vec())
}

pub fn apply(scope: PostPass1Scope) -> Vec<AnalyzerError> {
    REFERENCE_TABLE.with(|f| f.borrow_mut().apply(scope))
}

/// Resolves the candidates against current declarations without replacing analyzed references.
pub fn collect_references<'a>(
    candidates: impl Iterator<Item = &'a ReferenceCandidate> + Clone,
) -> Vec<(SymbolId, Token)> {
    loop {
        let instances = symbol_table::generic_instance_count();
        let mut table = ReferenceTable {
            collected_references: Some(Vec::new()),
            ..ReferenceTable::new()
        };
        table.apply_candidates(candidates.clone());
        // Resolving one file can restore a specialization another file needs.
        if symbol_table::generic_instance_count() == instances {
            return table.collected_references.unwrap();
        }
    }
}
