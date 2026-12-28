mod connect;
mod r#enum;
mod function;
mod modport;
mod msb;

use crate::analyzer_error::DuplicatedIdentifierKind;
use crate::attribute::IfdefCondition;
use crate::attribute_table;
use crate::namespace::{DefineContext, Namespace};
use crate::post_pass1_scope::{self, PostPass1Scope};
use crate::scope;
use crate::sv_system_function;
use crate::symbol::{
    ConnectTarget, Direction, DocComment, GenericBoundKind, GenericMap, GenericTable,
    GenericTables, InstanceProperty, ModportDefault, ModportFunctionMemberProperty,
    ModportProperty, ModportVariableMemberProperty, Symbol, SymbolId, SymbolKind, TbComponentKind,
    TestProperty, TypeKind,
};
use crate::symbol_path::{
    GenericSymbol, GenericSymbolPath, GenericSymbolPathNamespace, SymbolPath, SymbolPathNamespace,
};
use crate::tb_component;
use crate::wavedrom::{self, DocTestTarget};
use crate::{AnalyzerError, HashMap, HashSet, SVec};
use connect::check_connect;
pub use function::mixin_member_map;
pub(crate) use function::{
    find_external_write, function_call_generic_maps, specialized_direct_effect,
};
use log::trace;
use msb::check_msb;
use serde::{Deserialize, Serialize};
use std::cell::RefCell;
use std::fmt;
use std::rc::Rc;
use veryl_parser::resource_table::{self, PathId, StrId, TokenId};
use veryl_parser::token_collector::TokenCollector;
use veryl_parser::token_range::TokenRange;
use veryl_parser::veryl_grammar_trait::{Expression, ExpressionIdentifier, HierarchicalIdentifier};
use veryl_parser::veryl_token::{Token, TokenSource};
use veryl_parser::veryl_walker::VerylWalker;

#[derive(Clone, Debug)]
pub struct ResolveResult {
    pub found: std::rc::Rc<Symbol>,
    pub full_path: Vec<SymbolId>,
    pub imported: bool,
    pub generic_tables: GenericTables,
}

#[derive(Clone, Debug)]
pub struct ResolveError {
    pub last_found: Option<Box<Symbol>>,
    pub cause: ResolveErrorCause,
}

#[derive(Clone, Debug)]
pub enum ResolveErrorCause {
    NotFound(StrId),
    Private,
    Invisible,
    /// The name resolved to two or more distinct symbols imported at equal
    /// priority (e.g. the same name from two wildcard-imported packages).
    Ambiguous(StrId),
}

impl ResolveError {
    pub fn new(last_found: Option<&Rc<Symbol>>, cause: ResolveErrorCause) -> Self {
        Self {
            last_found: last_found.map(|x| Box::new((**x).clone())),
            cause,
        }
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Import {
    pub path: GenericSymbolPathNamespace,
    pub namespace: Namespace,
    pub wildcard: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum ImportTarget {
    Explicit {
        name: StrId,
        id: SymbolId,
    },
    Wildcard {
        scope: scope::ScopeId,
        context: DefineContext,
    },
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Bind {
    pub token: Token,
    pub target: GenericSymbolPathNamespace,
    pub doc_comment: DocComment,
    pub property: InstanceProperty,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Msb {
    pub token: Token,
    pub path: SymbolPathNamespace,
    pub dimension: usize,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum Connect {
    Statement(ExpressionIdentifier, Expression),
    Declaration(HierarchicalIdentifier, Expression),
}

/// Pending-list lengths captured before one file's pass1; delimits the
/// file's additions for fragment caching.
#[derive(Clone, Copy, Debug)]
pub struct PendingWatermark {
    import: usize,
    bind: usize,
    msb: usize,
    connect: usize,
}

/// Outcome of a lexical `lookup_name` over the scope tree.
enum LexicalLookup {
    Found {
        symbol: SymbolId,
        imported: bool,
    },
    /// Two or more distinct, simultaneously-active bindings of the name in the
    /// nearest scope that binds it (e.g. a local and an explicit import, or two
    /// wildcard imports). The reference must be qualified.
    Ambiguous,
    NotFound,
}

/// One candidate binding gathered for a single scope during `lookup_name`.
struct LookupCandidate {
    /// Definition site (`token` source/line/column); generic instantiation
    /// clones one declaration into several `SymbolId`s, so candidates are
    /// deduplicated by this rather than by id.
    site: (TokenSource, u32, u32),
    /// Define context that gates this binding's activeness (the declaration's
    /// or the import statement's ifdef).
    define_context: DefineContext,
    depth: usize,
    id: SymbolId,
    imported: bool,
    /// Whether the symbol can hold `::member`, used to prefer a container over a
    /// same-named leaf when this candidate fills a non-final path segment.
    can_have_member: bool,
}

/// Resolves the candidates gathered within one scope (one precedence tier).
/// Ambiguous when two distinct definition sites could be active together;
/// otherwise picks the deepest binding (last wins ties) among generic clones
/// and ifdef variants, preferring the ifdef variant enabled by `defines`. When
/// `prefer_container` (a non-final path segment), a container outranks a
/// deeper same-named leaf.
fn resolve_tier(
    candidates: &[LookupCandidate],
    prefer_container: bool,
    defines: &HashSet<StrId>,
) -> LexicalLookup {
    let mut distinct: Vec<&LookupCandidate> = Vec::new();
    for candidate in candidates {
        if !distinct.iter().any(|x| x.site == candidate.site) {
            distinct.push(candidate);
        }
    }
    let ambiguous = distinct.iter().enumerate().any(|(i, ci)| {
        distinct
            .iter()
            .skip(i + 1)
            .any(|cj| !ci.define_context.exclusive(&cj.define_context))
    });
    if ambiguous {
        return LexicalLookup::Ambiguous;
    }

    let rank = |c: &LookupCandidate| {
        (
            prefer_container && c.can_have_member,
            c.define_context.is_active(defines),
            c.depth,
        )
    };
    let mut best = &candidates[0];
    for candidate in &candidates[1..] {
        if rank(candidate) >= rank(best) {
            best = candidate;
        }
    }
    LexicalLookup::Found {
        symbol: best.id,
        imported: best.imported,
    }
}

/// Everything one file's pass1 wrote into the symbol table, in a
/// serializable form. Part of the fragment cache payload.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SymbolTableFragment {
    pub symbols: Vec<Symbol>,
    pub imports: Vec<Import>,
    pub binds: Vec<Bind>,
    pub msbs: Vec<Msb>,
    pub connects: Vec<Connect>,
    pub reference_functions: Vec<(SymbolId, Vec<GenericSymbolPath>)>,
    pub references: Vec<(SymbolId, Vec<Token>)>,
}

#[derive(Clone, Default, Debug)]
pub struct SymbolTable {
    name_table: HashMap<StrId, Vec<SymbolId>>,
    symbol_table: HashMap<SymbolId, Rc<Symbol>>,
    namespace_index: HashMap<SVec<StrId>, Vec<SymbolId>>,
    project_local_table: HashMap<StrId, HashMap<StrId, StrId>>,
    import_list: Vec<Import>,
    bind_list: Vec<Bind>,
    msb_list: Vec<Msb>,
    connect_list: Vec<Connect>,
    reference_func_table: HashMap<SymbolId, Vec<GenericSymbolPath>>,
    reference_table: HashMap<SymbolId, Vec<Token>>,
    /// `$sv::` members whose insert lost the dedup to another file. Kept so
    /// every file's fragment can define the members it uses: the `$sv`
    /// namespace is shared, not owned by whichever file mentions one first.
    sv_shadows: Vec<Symbol>,
    suppress_cache_clear: bool,
    skip_generic_args: bool,
    /// Defines that select among mutually exclusive ifdef variants of a name.
    defines: HashSet<StrId>,
}

impl SymbolTable {
    pub fn new() -> Self {
        let mut ret = Self::default();

        // add builtin symbols to "" namespace
        let namespace = Namespace::new();

        for func in DEFINED_NAMESPACES {
            let token = Token::builtin_text(func);
            let symbol = Symbol::new(
                &token,
                SymbolKind::Namespace,
                &namespace,
                true,
                DocComment::default(),
            );
            let _ = ret.insert(&token, symbol);
        }

        sv_system_function::insert_symbols(&mut ret, &namespace);
        tb_component::insert_symbols(&mut ret, &namespace);

        ret
    }

    pub fn insert(&mut self, token: &Token, symbol: Symbol) -> Option<SymbolId> {
        let entry = self
            .name_table
            .entry(resource_table::canonical_str_id(token.text))
            .or_default();
        for id in entry.iter() {
            let item = self.symbol_table.get(id).unwrap();
            let symbol = &symbol.namespace;
            let item = &item.namespace;

            let same_namespace = symbol.paths == item.paths;
            let define_exclusive = symbol.define_context.exclusive(&item.define_context);

            let conflict = same_namespace && !define_exclusive;
            if conflict {
                return None;
            }
        }
        let id = symbol.id;
        let scope = symbol.scope;
        let ns_paths = symbol.namespace.paths.clone();
        entry.push(id);
        self.symbol_table.insert(id, Rc::new(symbol));
        self.namespace_index.entry(ns_paths).or_default().push(id);
        // Mirror the binding into the scope tree so lexical lookup sees every
        // inserted symbol regardless of which path created it.
        scope::add_local(scope, token.text, id);
        Some(id)
    }

    /// Registers a member synthesized for a `$sv::` reference; see `sv_shadows`.
    pub fn insert_sv_member(&mut self, token: &Token, symbol: Symbol) -> Option<SymbolId> {
        let ret = self.insert(token, symbol.clone());
        if ret.is_none() {
            self.sv_shadows.push(symbol);
        }
        ret
    }

    pub fn get(&self, id: SymbolId) -> Option<Symbol> {
        self.symbol_table.get(&id).map(|x| (**x).clone())
    }

    pub fn get_rc(&self, id: SymbolId) -> Option<Rc<Symbol>> {
        self.symbol_table.get(&id).cloned()
    }

    pub fn update(&mut self, symbol: Symbol) {
        let id = symbol.id;
        self.symbol_table.insert(id, Rc::new(symbol));
    }

    fn match_nested_generic_instance(&self, context: &ResolveContext, found: &Symbol) -> bool {
        if let Some(last_found) = context.last_found
            && let (SymbolKind::GenericInstance(_), SymbolKind::GenericInstance(_)) =
                (&last_found.kind, &found.kind)
        {
            let inner = scope::inner_scope(last_found.scope, last_found.token.text);
            return inner == found.scope
                && !last_found
                    .namespace
                    .define_context
                    .exclusive(&found.namespace.define_context);
        }
        false
    }

    fn trace_type_kind<'a>(
        &self,
        mut context: ResolveContext<'a>,
        kind: &TypeKind,
    ) -> Result<ResolveContext<'a>, ResolveError> {
        if let TypeKind::UserDefined(x) = kind {
            let mut path = x.path.clone();
            path.resolve_imported(context.scope, &context.define_context, None);
            path.unalias(None);
            let symbol = self.resolve(
                &path.generic_path(),
                &path.generic_arguments(),
                context.push(),
            )?;

            // cyclic-type guard: stop tracing if this type is already being
            // traced (a self- or mutually-referential type definition).
            let key = (symbol.found.id, ResolvePhase::TypeTrace);
            if context.visiting.contains(&key) {
                return Ok(context);
            }
            context.visiting.push(key);

            match &symbol.found.kind {
                SymbolKind::SystemVerilog => context.sv_member = true,
                // A user-defined component's interface is only known at
                // simulator load time; accept any member like a
                // SystemVerilog blackbox.
                SymbolKind::TbComponent(x) if matches!(x.kind, TbComponentKind::External(_)) => {
                    context.sv_member = true
                }
                SymbolKind::Parameter(x) if !x.is_proto => {
                    if matches!(x.r#type.kind, TypeKind::Type) {
                        let value = x.value.as_ref().unwrap();
                        return self.trace_type_parameter(context, value, &symbol.found);
                    }
                }
                SymbolKind::TypeDef(x) => {
                    if let Some(r#type) = &x.r#type {
                        context.set_namespace(
                            symbol.found.scope,
                            symbol.found.namespace.define_context.clone(),
                        );
                        return self.trace_type_kind(context, &r#type.kind);
                    }
                }
                SymbolKind::GenericParameter(x) => {
                    if matches!(x.bound, GenericBoundKind::Type) {
                        return self.trace_generic_parameter(context.clone(), &symbol.found);
                    }
                }
                _ => (),
            }
            context.set_inner(&symbol.found);
            context.last_found_type = Some(symbol.found.id);
            context.inner = true;
            context.generic_tables = symbol.generic_tables;
        } else {
            // assign a new empty namespace becuase
            // factor types and abstruct interface type have no members.
            context.set_namespace(scope::ScopeId::default(), DefineContext::default());
            context.inner = true;
        }
        Ok(context)
    }

    fn trace_type_path<'a>(
        &self,
        context: ResolveContext<'a>,
        path: &GenericSymbolPath,
    ) -> Result<ResolveContext<'a>, ResolveError> {
        let (mut context, found) = self.expand_alias(context, path)?;
        match &found.kind {
            SymbolKind::GenericInstance(_) => self.trace_generic_instance(context, &found),
            SymbolKind::GenericParameter(_) => self.trace_generic_parameter(context, &found),
            _ => {
                match &found.kind {
                    SymbolKind::SystemVerilog => context.sv_member = true,
                    // External component members are only known at simulator
                    // load time; accept any member like a SystemVerilog
                    // blackbox.
                    SymbolKind::TbComponent(x)
                        if matches!(x.kind, TbComponentKind::External(_)) =>
                    {
                        context.sv_member = true
                    }
                    _ => {}
                }
                context.set_inner(&found);
                context.last_found_type = Some(found.id);
                context.inner = true;
                Ok(context)
            }
        }
    }

    /// Follows an alias chain (`alias module`/`interface`/`package`) to its
    /// non-alias target, resolving each link in `context` and returning the
    /// terminal symbol. `context.visiting` breaks cyclic aliases used as a type.
    fn expand_alias<'a>(
        &self,
        mut context: ResolveContext<'a>,
        path: &GenericSymbolPath,
    ) -> Result<(ResolveContext<'a>, Rc<Symbol>), ResolveError> {
        let symbol = self.resolve(
            &path.generic_path(),
            &path.generic_arguments(),
            context.push(),
        )?;
        context.generic_tables = symbol.generic_tables.clone();

        // cyclic-alias guard (alias used as a type): report unresolvable if revisited.
        if matches!(
            symbol.found.kind,
            SymbolKind::AliasModule(_)
                | SymbolKind::AliasInterface(_)
                | SymbolKind::AliasPackage(_)
        ) {
            let key = (symbol.found.id, ResolvePhase::Alias);
            if context.visiting.contains(&key) {
                return Err(ResolveError::new(
                    Some(&symbol.found),
                    ResolveErrorCause::NotFound(symbol.found.token.text),
                ));
            }
            context.visiting.push(key);
        }

        match &symbol.found.kind {
            SymbolKind::AliasModule(x) => self.expand_alias(context, &x.target),
            SymbolKind::AliasInterface(x) => self.expand_alias(context, &x.target),
            SymbolKind::AliasPackage(x) => self.expand_alias(context, &x.target),
            _ => Ok((context, Rc::clone(&symbol.found))),
        }
    }

    fn trace_generic_instance<'a>(
        &self,
        mut context: ResolveContext<'a>,
        found: &Symbol,
    ) -> Result<ResolveContext<'a>, ResolveError> {
        if let SymbolKind::GenericInstance(x) = &found.kind {
            let base = self.symbol_table.get(&x.base).unwrap();

            // The scope-tree delegation built at instance creation must point
            // the instance's member scope at the same base member scope that
            // `set_inner(base)` below redirects to.
            #[cfg(debug_assertions)]
            {
                let inst_inner = scope::inner_scope(found.scope, found.token.text);
                let base_inner = scope::inner_scope(base.scope, base.token.text);
                debug_assert_eq!(
                    scope::generic_delegation(inst_inner),
                    Some(base_inner),
                    "generic instance delegation must match the base redirect"
                );
            }

            let prev_inst = context.inst_scope;
            context.set_inner(base);
            // Shadow cursor moves to the instance-side (mangled) scope instead of
            // the base, so the reconstructed namespace carries the mangled name.
            // For nested instances the mangled scope is rebased onto the outer
            // instance cursor; otherwise it is the registered instance scope.
            let base_inner = context.scope;
            context.inst_scope = if scope::generic_delegation(prev_inst) == Some(found.scope) {
                scope::register_generic_child(prev_inst, found.token.text, base_inner)
            } else {
                scope::inner_scope(found.scope, found.token.text)
            };
            context.last_found_type = Some(base.id);
            context.inner = true;
        }
        Ok(context)
    }

    fn trace_generic_parameter<'a>(
        &self,
        mut context: ResolveContext<'a>,
        found: &Symbol,
    ) -> Result<ResolveContext<'a>, ResolveError> {
        if let SymbolKind::GenericParameter(x) = &found.kind {
            if let Some(x) = self.resolve_generic_param_const(context.clone(), found) {
                return x;
            }

            let symbol = match &x.bound {
                GenericBoundKind::Type if x.default_value.is_some() => {
                    let path = x.default_value.as_ref().unwrap().generic_path();
                    let mut ctxt = ResolveContext::new(&found.namespace);
                    ctxt.depth = context.depth + 1;
                    &self.resolve(&path, &[], ctxt)?.found
                }
                GenericBoundKind::Inst(proto) => {
                    let mut ctxt = ResolveContext::new(&found.namespace);
                    ctxt.depth = context.depth + 1;
                    &self
                        .resolve(&proto.generic_path(), &proto.generic_arguments(), ctxt)?
                        .found
                }
                GenericBoundKind::Proto(proto) => {
                    if let Some(x) = proto.get_user_defined() {
                        let mut ctxt = ResolveContext::new(&found.namespace);
                        ctxt.depth = context.depth + 1;
                        &self.resolve(&x.path.generic_path(), &[], ctxt)?.found
                    } else {
                        found
                    }
                }
                _ => found,
            };

            context.set_inner(symbol);
            context.last_found_type = Some(symbol.id);
            context.inner = true;
        }
        Ok(context)
    }

    fn trace_generic_const<'a>(
        &self,
        mut context: ResolveContext<'a>,
        found: &Symbol,
    ) -> Result<ResolveContext<'a>, ResolveError> {
        if let SymbolKind::GenericConst(x) = &found.kind {
            if let Some(x) = self.resolve_generic_param_const(context.clone(), found) {
                return x;
            }

            let symbol = match &x.bound {
                GenericBoundKind::Type => {
                    if let Some(identifier) = x.value.unwrap_identifier() {
                        let path: GenericSymbolPath = identifier.into();
                        let mut ctxt = ResolveContext::new(&found.namespace);
                        ctxt.depth = context.depth + 1;
                        &self.resolve(&path.generic_path(), &[], ctxt)?.found
                    } else {
                        found
                    }
                }
                GenericBoundKind::Proto(proto) => {
                    if let Some(x) = proto.get_user_defined() {
                        let mut ctxt = ResolveContext::new(&found.namespace);
                        ctxt.depth = context.depth + 1;
                        &self.resolve(&x.path.generic_path(), &[], ctxt)?.found
                    } else {
                        found
                    }
                }
                _ => found,
            };

            context.set_inner(symbol);
            context.last_found_type = Some(symbol.id);
            context.inner = true;
        }
        Ok(context)
    }

    fn resolve_generic_param_const<'a>(
        &self,
        mut context: ResolveContext<'a>,
        found: &Symbol,
    ) -> Option<Result<ResolveContext<'a>, ResolveError>> {
        match &found.kind {
            SymbolKind::GenericParameter(_) | SymbolKind::GenericConst(_) => {
                if let Some(generic_table) = context
                    .generic_tables
                    .get(&(found.scope, found.namespace.define_context.clone()))
                    && let Some(path) = generic_table.get(&found.token.text)
                {
                    let result = self.resolve(
                        &path.generic_path(),
                        &path.generic_arguments(),
                        context.push(),
                    );
                    if let Ok(symbol) = result {
                        context.set_inner(&symbol.found);
                        context.last_found_type = Some(symbol.found.id);
                        context.inner = true;
                        return Some(Ok(context));
                    } else {
                        return result.err().map(Err);
                    }
                }
            }
            _ => {}
        }

        None
    }

    fn trace_type_parameter<'a>(
        &self,
        mut context: ResolveContext<'a>,
        expression: &Expression,
        found: &Symbol,
    ) -> Result<ResolveContext<'a>, ResolveError> {
        if let Some(identifier) = expression.unwrap_identifier() {
            let mut ctxt = ResolveContext::new(&found.namespace);
            ctxt.depth = context.depth + 1;

            let symbol = self.resolve(&identifier.into(), &[], ctxt)?;
            match &symbol.found.kind {
                SymbolKind::Parameter(x) if !x.is_proto => {
                    if matches!(x.r#type.kind, TypeKind::Type) {
                        let value = x.value.as_ref().unwrap();
                        return self.trace_type_parameter(context, value, &symbol.found);
                    }
                }
                SymbolKind::TypeDef(x) => {
                    if let Some(ref r#type) = x.r#type {
                        return self.trace_type_kind(context, &r#type.kind);
                    }
                }
                SymbolKind::GenericParameter(x) => {
                    if matches!(x.bound, GenericBoundKind::Type)
                        && let Some(x) =
                            self.resolve_generic_param_const(context.clone(), &symbol.found)
                    {
                        return x;
                    }
                }
                SymbolKind::GenericConst(x) => {
                    if matches!(x.bound, GenericBoundKind::Type)
                        && let Some(x) =
                            self.resolve_generic_param_const(context.clone(), &symbol.found)
                    {
                        return x;
                    }
                }
                _ => {}
            }

            context.set_inner(&symbol.found);
            context.last_found_type = Some(symbol.found.id);
            context.inner = true;
            context.generic_tables = symbol.generic_tables;
        }

        Ok(context)
    }

    /// Advances the cursor from a non-final path segment `found` to the scope
    /// holding the members the next segment resolves against. Dispatches on the
    /// symbol kind: typed members trace to their type's definition, aliases
    /// follow their target, generics instantiate, and containers descend into
    /// their inner scope.
    fn navigate_member<'a>(
        &self,
        mut context: ResolveContext<'a>,
        found: &Rc<Symbol>,
    ) -> Result<ResolveContext<'a>, ResolveError> {
        match &found.kind {
            SymbolKind::Variable(x) => {
                context = self.trace_type_kind(context, &x.r#type.kind)?;
            }
            SymbolKind::StructMember(x) => {
                context = self.trace_type_kind(context, &x.r#type.kind)?;
            }
            SymbolKind::UnionMember(x) => {
                context = self.trace_type_kind(context, &x.r#type.kind)?;
            }
            SymbolKind::Parameter(x) if x.is_proto => {
                context = self.trace_type_kind(context, &x.r#type.kind)?;
            }
            SymbolKind::Parameter(x) => {
                if matches!(x.r#type.kind, TypeKind::Type) {
                    let value = x.value.as_ref().unwrap();
                    context = self.trace_type_parameter(context, value, found)?;
                } else {
                    context = self.trace_type_kind(context, &x.r#type.kind)?;
                }
            }
            SymbolKind::TypeDef(x) => {
                if let Some(ref r#type) = x.r#type {
                    context = self.trace_type_kind(context, &r#type.kind)?;
                }
            }
            SymbolKind::Port(x) => {
                context = self.trace_type_kind(context, &x.r#type.kind)?;
            }
            SymbolKind::ModportVariableMember(_) => {
                let path = SymbolPath::new(&[found.token.text]);
                context.set_namespace(
                    scope::parent(found.scope).unwrap_or_default(),
                    found.namespace.define_context.clone(),
                );
                let symbol = self.resolve(&path, &[], context.push())?;
                if let SymbolKind::Variable(x) = &symbol.found.kind {
                    context = self.trace_type_kind(context, &x.r#type.kind)?;
                }
            }
            // proto module has no inner item to trace
            SymbolKind::Module(x) if x.is_proto => (),
            SymbolKind::Module(_) | SymbolKind::Interface(_) | SymbolKind::Package(_) => {
                context.set_inner(found);
                context.inner = true;
            }
            SymbolKind::AliasModule(x) => {
                context = self.trace_type_path(context, &x.target)?;
            }
            SymbolKind::AliasInterface(x) => {
                context = self.trace_type_path(context, &x.target)?;
            }
            SymbolKind::AliasPackage(x) => {
                context = self.trace_type_path(context, &x.target)?;
            }
            SymbolKind::Enum(_) | SymbolKind::Namespace | SymbolKind::PropNamespace => {
                context.set_inner(found);
                context.inner = true;
            }
            SymbolKind::TbComponent(x) => {
                context.set_inner(found);
                context.inner = true;
                // External components have no method symbols (the interface
                // is known only at simulator load time); accept any member
                // like a SystemVerilog blackbox.
                if matches!(x.kind, TbComponentKind::External(_)) {
                    context.sv_member = true;
                }
            }
            SymbolKind::SystemVerilog => {
                context.set_inner(found);
                context.inner = true;
                context.sv_member = true;
            }
            SymbolKind::Instance(x) => {
                let mut type_name = x.type_name.clone();
                type_name.resolve_imported(context.scope, &context.define_context, None);
                type_name.unalias(None);
                context = self.trace_type_path(context, &type_name)?;
            }
            SymbolKind::GenericInstance(_) => {
                context = self.trace_generic_instance(context, found)?;
            }
            SymbolKind::GenericParameter(_) => {
                context = self.trace_generic_parameter(context, found)?;
            }
            SymbolKind::GenericConst(_) => {
                context = self.trace_generic_const(context, found)?;
            }
            // don't trace inner item
            SymbolKind::Function(_)
            | SymbolKind::Struct(_)
            | SymbolKind::Union(_)
            | SymbolKind::Modport(_)
            | SymbolKind::ModportFunctionMember(_)
            | SymbolKind::EnumMember(_)
            | SymbolKind::EnumMemberMangled
            | SymbolKind::Block
            | SymbolKind::SystemFunction(_)
            | SymbolKind::Genvar
            | SymbolKind::ClockDomain
            | SymbolKind::Test(_)
            | SymbolKind::Embed
            | SymbolKind::ProjectProperty(_) => (),
        }
        Ok(context)
    }

    /// Checks that `found` is reachable from the current cursor: public across a
    /// project boundary (`is_public`) and visible through the container just
    /// navigated (`is_visible`).
    fn check_access(&self, context: &ResolveContext, found: &Symbol) -> Result<(), ResolveError> {
        if !self.is_public(context, found) {
            Err(ResolveError::new(context.found, ResolveErrorCause::Private))
        } else if !self.is_visible(context, found) {
            Err(ResolveError::new(
                context.found,
                ResolveErrorCause::Invisible,
            ))
        } else {
            Ok(())
        }
    }

    fn is_public(&self, context: &ResolveContext, found: &Symbol) -> bool {
        match found.kind {
            SymbolKind::Module(_)
            | SymbolKind::AliasModule(_)
            | SymbolKind::Interface(_)
            | SymbolKind::AliasInterface(_)
            | SymbolKind::Package(_)
            | SymbolKind::AliasPackage(_) => !context.other_prj || found.public,
            SymbolKind::Namespace => !context.root_prj || found.public,
            _ => true,
        }
    }

    fn is_visible(&self, context: &ResolveContext, found: &Symbol) -> bool {
        if context.last_found.is_none() || matches!(found.kind, SymbolKind::SystemVerilog) {
            return true;
        }

        let last_found = context.last_found.unwrap();
        let last_found_type = context.last_found_type.map(|x| {
            let symbol = self.symbol_table.get(&x).unwrap();
            symbol.kind.clone()
        });
        let via_modport = match &last_found.kind {
            SymbolKind::Port(x) => matches!(x.direction, Direction::Modport | Direction::Interface),
            _ => false,
        };
        let via_interface_instance = match &last_found.kind {
            SymbolKind::Instance(_) => matches!(
                last_found_type,
                Some(SymbolKind::Interface(_)) | Some(SymbolKind::AliasInterface(_))
            ),
            SymbolKind::GenericParameter(x) => {
                matches!(&x.bound, GenericBoundKind::Inst(_))
                    && matches!(last_found_type, Some(SymbolKind::Interface(_)))
            }
            _ => false,
        };
        let via_interface = match &last_found.kind {
            SymbolKind::Interface(_) | SymbolKind::AliasInterface(_) => true,
            SymbolKind::GenericInstance(_) => {
                matches!(last_found_type, Some(SymbolKind::Interface(ref x)) if !x.is_proto)
            }
            SymbolKind::GenericParameter(x) => {
                matches!(&x.bound, GenericBoundKind::Proto(_))
                    && matches!(last_found_type, Some(SymbolKind::Interface(ref x)) if x.is_proto)
            }
            _ => false,
        };
        let via_pacakge = match &last_found.kind {
            SymbolKind::Package(_) | SymbolKind::AliasPackage(_) => true,
            SymbolKind::GenericInstance(_) => {
                matches!(last_found_type, Some(SymbolKind::Package(_)))
            }
            SymbolKind::GenericParameter(_) => {
                matches!(last_found_type, Some(SymbolKind::Package(_)))
            }
            _ => false,
        };
        let via_enum = match &last_found.kind {
            SymbolKind::Enum(_) => true,
            SymbolKind::TypeDef(x) => {
                x.r#type.is_some() && matches!(last_found_type, Some(SymbolKind::Enum(_)))
            }
            _ => false,
        };
        let via_namespace = matches!(last_found.kind, SymbolKind::Namespace);
        let via_prop_namespace = matches!(last_found.kind, SymbolKind::PropNamespace);
        let via_tb_component = matches!(last_found_type, Some(SymbolKind::TbComponent(_)));

        match &found.kind {
            SymbolKind::Variable(_)
            | SymbolKind::ModportFunctionMember(_)
            | SymbolKind::ModportVariableMember(_) => via_modport || via_interface_instance,
            SymbolKind::StructMember(_) | SymbolKind::UnionMember(_) => matches!(
                last_found.kind,
                SymbolKind::Port(_)
                    | SymbolKind::ModportVariableMember(_)
                    | SymbolKind::Variable(_)
                    | SymbolKind::Parameter(_)
                    | SymbolKind::StructMember(_)
                    | SymbolKind::UnionMember(_)
                    | SymbolKind::GenericParameter(_)
            ),
            SymbolKind::Parameter(_)
            | SymbolKind::TypeDef(_)
            | SymbolKind::Enum(_)
            | SymbolKind::Struct(_)
            | SymbolKind::Union(_)
            | SymbolKind::AliasModule(_)
            | SymbolKind::AliasInterface(_)
            | SymbolKind::AliasPackage(_) => via_pacakge,
            SymbolKind::Function(x) if x.is_proto => via_pacakge,
            SymbolKind::Function(x) => {
                via_modport
                    || via_interface_instance
                    || via_pacakge
                    || via_tb_component
                    || via_namespace && x.is_global()
            }
            SymbolKind::EnumMember(_) | SymbolKind::EnumMemberMangled => via_enum,
            SymbolKind::Modport(_) => via_interface || via_interface_instance,
            SymbolKind::GenericInstance(_) => {
                // A generic instance in this context is for generic type or function
                // defined in a packge or for generic component defined in other project
                via_pacakge || via_namespace
            }
            SymbolKind::ProjectProperty(_) => via_prop_namespace,
            SymbolKind::PropNamespace => !via_namespace,
            _ => via_namespace,
        }
    }

    /// Member lookup (`a.b`): among the symbols sharing the segment's name,
    /// picks the one declared directly in the cursor scope — or a matching
    /// nested generic instance — with the deepest namespace winning. Unlike
    /// `lookup_name` it does not walk parent scopes.
    fn lookup_member<'a>(
        &'a self,
        context: &ResolveContext,
        name: StrId,
    ) -> Option<&'a Rc<Symbol>> {
        // For nested generic instances the member lives in the base instance's
        // inner scope, so include those locals too.
        let mut candidates = scope::locals_get(context.scope, name);
        if let Some(last_found) = context.last_found
            && matches!(last_found.kind, SymbolKind::GenericInstance(_))
        {
            let inner = scope::inner_scope(last_found.scope, last_found.token.text);
            candidates.extend(scope::locals_get(inner, name));
        }

        let mut max_rank = (false, 0);
        let mut found = None;
        for id in candidates {
            let Some(symbol) = self.symbol_table.get(&id) else {
                continue;
            };
            let matched = self.match_nested_generic_instance(context, symbol)
                || (context.scope == symbol.scope
                    && !context
                        .define_context
                        .exclusive(&symbol.namespace.define_context));
            let rank = (
                symbol.namespace.define_context.is_active(&self.defines),
                symbol.namespace.depth(),
            );
            if matched && rank >= max_rank {
                found = Some(symbol);
                max_rank = rank;
            }
        }

        if found.is_some() {
            return found;
        }

        for mixin in scope::mixin_get(context.scope) {
            if context.define_context.exclusive(&mixin.define_context) {
                continue;
            }
            for id in scope::locals_get(mixin.source, name) {
                let Some(symbol) = self.symbol_table.get(&id) else {
                    continue;
                };
                if !symbol
                    .namespace
                    .define_context
                    .exclusive(&mixin.source_define_context)
                {
                    return Some(symbol);
                }
            }
        }

        None
    }

    /// Lexical name lookup over the scope tree: walk from `scope` up the parent
    /// chain and resolve `name` in the nearest scope that binds it. Within a
    /// scope, explicit bindings (local declarations and explicit imports) take
    /// precedence over wildcard imports, matching SystemVerilog import rules; a
    /// binding in an inner scope shadows everything above it. Candidates whose
    /// define context is mutually exclusive with the query are not visible.
    fn lookup_name(
        &self,
        scope: scope::ScopeId,
        name: StrId,
        query_dctx: &DefineContext,
        prefer_container: bool,
    ) -> LexicalLookup {
        let candidate = |id: SymbolId, symbol: &Symbol, define_context, imported| LookupCandidate {
            site: (symbol.token.source, symbol.token.line, symbol.token.column),
            define_context,
            depth: symbol.namespace.depth(),
            id,
            imported,
            can_have_member: symbol.kind.can_have_path_member(),
        };

        // A non-final segment prefers a container: a nearer same-named leaf is
        // kept only as a fallback while the walk continues outward for a
        // container (the first one found is the deepest).
        let mut fallback: Option<LexicalLookup> = None;
        let mut current = Some(scope);
        while let Some(scope) = current {
            // A generic-instance scope holds no members of its own: resolve names
            // in the base template it delegates to, and continue up the base's
            // parent chain. For non-instance scopes this is the scope itself.
            let scope = scope::generic_delegation(scope).unwrap_or(scope);

            // Tier 1: explicit bindings — local declarations and explicit imports.
            let mut tier = Vec::new();
            for id in scope::locals_get(scope, name) {
                if let Some(symbol) = self.symbol_table.get(&id)
                    && !query_dctx.exclusive(&symbol.namespace.define_context)
                {
                    let dctx = symbol.namespace.define_context.clone();
                    tier.push(candidate(id, symbol, dctx, false));
                }
            }
            for binding in scope::imports_get(scope, name) {
                if !query_dctx.exclusive(&binding.define_context)
                    && let Some(symbol) = self.symbol_table.get(&binding.symbol)
                {
                    tier.push(candidate(
                        binding.symbol,
                        symbol,
                        binding.define_context,
                        true,
                    ));
                }
            }
            if !tier.is_empty()
                && let Some(result) = self.container_or_stash(
                    resolve_tier(&tier, prefer_container, &self.defines),
                    prefer_container,
                    &mut fallback,
                )
            {
                return result;
            }

            // Tier 2: wildcard imports, only when no explicit binding shadows them.
            let mut tier = Vec::new();
            for wildcard in scope::wildcards_get(scope) {
                if query_dctx.exclusive(&wildcard.define_context) {
                    continue;
                }
                for id in scope::locals_get(wildcard.source, name) {
                    if let Some(symbol) = self.symbol_table.get(&id)
                        && !symbol
                            .namespace
                            .define_context
                            .exclusive(&wildcard.source_define_context)
                    {
                        let dctx = symbol.namespace.define_context.clone();
                        tier.push(candidate(id, symbol, dctx, true));
                    }
                }
            }
            if !tier.is_empty()
                && let Some(result) = self.container_or_stash(
                    resolve_tier(&tier, prefer_container, &self.defines),
                    prefer_container,
                    &mut fallback,
                )
            {
                return result;
            }

            // Tier 3: Mixin
            let mut tier = Vec::new();
            for mixin in scope::mixin_get(scope) {
                if query_dctx.exclusive(&mixin.define_context) {
                    continue;
                }
                for id in scope::locals_get(mixin.source, name) {
                    if let Some(symbol) = self.symbol_table.get(&id)
                        && !symbol
                            .namespace
                            .define_context
                            .exclusive(&mixin.source_define_context)
                    {
                        let dctx = symbol.namespace.define_context.clone();
                        tier.push(candidate(id, symbol, dctx, true));
                    }
                }
            }
            if !tier.is_empty()
                && let Some(result) = self.container_or_stash(
                    resolve_tier(&tier, prefer_container, &self.defines),
                    prefer_container,
                    &mut fallback,
                )
            {
                return result;
            }

            current = scope::parent(scope);
        }
        fallback.unwrap_or(LexicalLookup::NotFound)
    }

    /// For a non-final path segment (`prefer_container`), a same-named leaf that
    /// is nearer than a container must not shadow it: such a leaf is stashed as
    /// the fallback (the first/nearest one) and the caller keeps walking outward.
    /// A container result, or any result for a final segment, is returned as-is.
    fn container_or_stash(
        &self,
        result: LexicalLookup,
        prefer_container: bool,
        fallback: &mut Option<LexicalLookup>,
    ) -> Option<LexicalLookup> {
        if prefer_container
            && let LexicalLookup::Found { symbol, .. } = &result
            && !self
                .symbol_table
                .get(symbol)
                .is_some_and(|s| s.kind.can_have_path_member())
        {
            if fallback.is_none() {
                *fallback = Some(result);
            }
            return None;
        }
        Some(result)
    }

    /// Registers the generic instantiation for `found` built from this segment's
    /// generic arguments, after normalizing them into the base component's
    /// namespace.
    fn instantiate_generic(
        &self,
        context: &mut ResolveContext,
        found: &Symbol,
        mut arguments: Vec<GenericSymbolPath>,
        namespace_generic_map: &NamespaceGenericMap,
        entry_scope: scope::ScopeId,
        entry_define_context: &DefineContext,
    ) {
        for arg in &mut arguments {
            // Generic arguments will be resolved in the namespace of base component.
            // Therefore, generic parameters given as generic arguments should be replaced
            // with their types.
            // See: https://github.com/veryl-lang/veryl/issues/1714#issuecomment-2967149726
            if let Some(map) = namespace_generic_map {
                arg.apply_map(map.as_slice());
            }

            // Path to generic arg should have its project prefix to make it visible from
            // the namespace of base component. An empty query namespace carries no project
            // to prepend, so there is nothing to append.
            // The comparison uses the base component's declaration scope rather than
            // the resolution cursor: a head reached through an import binding (or
            // its synthetic token scope) leaves the cursor in the importing project,
            // which would suppress the prefix and leave the argument unresolvable
            // from the base component's namespace.
            if let Some(prj) = scope::project_of(entry_scope)
                && Some(prj) != scope::project_of(found.scope)
            {
                self.append_project_path(arg, entry_scope, entry_define_context);
            }
        }

        context.generic_tables.insert(
            (
                scope::inner_scope(found.scope, found.token.text),
                found.namespace.define_context.clone(),
            ),
            found.generic_table(&arguments),
        );
    }

    /// Re-homes `found` to the namespace of the delegation it was reached
    /// through: a generic instance's mangled namespace, or the interface a mixin
    /// was mixed into. Members reached from elsewhere keep their own namespace.
    fn reconstruct_found_namespace(
        found: &Rc<Symbol>,
        inst_scope: scope::ScopeId,
        current_scope: scope::ScopeId,
        define_context: &DefineContext,
    ) -> Rc<Symbol> {
        let mixin_target = scope::get_mixin_target_scope(current_scope, found.scope);
        let via_generic_instance = if mixin_target.is_some() {
            scope::generic_delegation(inst_scope) == mixin_target
        } else {
            scope::generic_delegation(inst_scope) == Some(found.scope)
        };

        if via_generic_instance {
            // A member reached through a generic instance (a direct member, or one
            // mixed into it) takes the instance's mangled namespace.
            let mut found = (**found).clone();
            found.namespace = scope::namespace(inst_scope, define_context);
            Rc::new(found)
        } else if let Some(scope) = mixin_target {
            // A member mixed into a non-generic interface takes the mixed-into
            // interface's namespace.
            let mut found = (**found).clone();
            found.namespace = scope::namespace(scope, define_context);
            Rc::new(found)
        } else {
            // Members reached from elsewhere (aliases, imports, the instance's
            // own base) keep their own (table-owned) namespace.
            Rc::clone(found)
        }
    }

    fn resolve<'a>(
        &'a self,
        path: &SymbolPath,
        generic_arguments: &[Vec<GenericSymbolPath>],
        mut context: ResolveContext<'a>,
    ) -> Result<ResolveResult, ResolveError> {
        let entry_scope = context.scope;
        let entry_define_context = context.define_context.clone();
        let mut path = path.clone();

        // Replace project-local names. An empty namespace carries no project
        // context (e.g. resolving a numeric or builtin-type generic argument),
        // so there is no project-local aliasing to apply.
        if let Some(prj) = scope::project_of(entry_scope) {
            let path_head = path.0[0];
            if let Some(map) = self.project_local_table.get(&prj) {
                context.root_prj = false;
                if let Some(id) = map.get(&path_head) {
                    path.0[0] = *id;
                }
            }
        }

        trace!("symbol_table: {}resolve   '{}'", context.indent(), path);

        let namespace_generic_map = if self.skip_generic_args {
            None
        } else {
            self.get_namespace_generic_map(entry_scope, &context.define_context)
        };
        // Recursion entries pushed while navigating one segment's type must not
        // leak into the next segment: each segment's traversal starts from this
        // base (the outer call-path carried in via `push`).
        let visiting_base = context.visiting.len();
        for (i, name) in path.as_slice().iter().enumerate() {
            // For a non-final path segment, prefer a container (a kind that can
            // hold `::member`) over a same-named leaf, so an item imported under
            // its package's name cannot shadow the package as a prefix.
            let prefer_container = (i + 1) != path.len();
            context.found = None;

            let generic_argument = if self.skip_generic_args {
                None
            } else {
                generic_arguments.get(i).cloned()
            };

            if context.sv_member {
                let token = Token::new(&name.to_string(), 0, 0, 0, 0, TokenSource::External);
                let symbol = Symbol::new(
                    &token,
                    SymbolKind::SystemVerilog,
                    &context.namespace(),
                    false,
                    DocComment::default(),
                );
                return Ok(ResolveResult {
                    found: std::rc::Rc::new(symbol),
                    full_path: context.full_path,
                    imported: context.imported,
                    generic_tables: context.generic_tables,
                });
            }

            if self
                .name_table
                .contains_key(&resource_table::canonical_str_id(*name))
            {
                if context.inner {
                    if let Some(symbol) = self.lookup_member(&context, *name) {
                        context.found = Some(symbol);
                        context.imported = false;
                    }
                } else {
                    match self.lookup_name(
                        context.scope,
                        *name,
                        &context.define_context,
                        prefer_container,
                    ) {
                        LexicalLookup::Found { symbol, imported } => {
                            context.found = self.symbol_table.get(&symbol);
                            context.imported = imported;
                        }
                        LexicalLookup::Ambiguous => {
                            trace!("symbol_table: {}ambiguous '{}'", context.indent(), path);
                            return Err(ResolveError::new(
                                None,
                                ResolveErrorCause::Ambiguous(*name),
                            ));
                        }
                        LexicalLookup::NotFound => {}
                    }
                }

                if let Some(found) = context.found {
                    self.check_access(&context, found).map_err(|err| {
                        let kind = if matches!(err.cause, ResolveErrorCause::Private) {
                            "private"
                        } else {
                            "invisible"
                        };
                        trace!("symbol_table: {}{} '{}'", context.indent(), kind, path);
                        err
                    })?;

                    if let Some(arguments) = generic_argument {
                        self.instantiate_generic(
                            &mut context,
                            found,
                            arguments,
                            &namespace_generic_map,
                            entry_scope,
                            &entry_define_context,
                        );
                    }

                    context.last_found = context.found;
                    context.full_path.push(found.id);

                    trace!(
                        "symbol_table: {}- path    '{}' : {} @ {}",
                        context.indent(),
                        name,
                        found.kind,
                        context.namespace(),
                    );

                    if (i + 1) < path.len() {
                        context = self.navigate_member(context, found)?;
                        context.visiting.truncate(visiting_base);
                    }
                } else {
                    trace!(
                        "symbol_table: {}not found '{}' @ {}",
                        context.indent(),
                        path,
                        context.namespace()
                    );

                    return Err(ResolveError::new(
                        context.last_found,
                        ResolveErrorCause::NotFound(*name),
                    ));
                }
            } else {
                // If symbol is not found, the name is treated as namespace
                context.set_namespace(
                    scope::inner_scope(scope::ScopeId::default(), *name),
                    DefineContext::default(),
                );
                context.inner = true;
                context.other_prj = true;
            }
        }
        if let Some(found) = context.found {
            let found = Self::reconstruct_found_namespace(
                found,
                context.inst_scope,
                context.scope,
                &context.define_context,
            );

            trace!(
                "symbol_table: {}found     '{}' : {}",
                context.indent(),
                path,
                found.kind
            );

            Ok(ResolveResult {
                found,
                full_path: context.full_path,
                imported: context.imported,
                generic_tables: context.generic_tables,
            })
        } else {
            trace!("symbol_table: {}not found '{}'", context.indent(), path);

            let cause = ResolveErrorCause::NotFound(
                scope::name_path(context.scope).last().copied().unwrap(),
            );
            Err(ResolveError::new(context.last_found, cause))
        }
    }

    /// Structural counterpart of [`Self::resolve`] for a fully-formed generic
    /// instance path. Walks the segments reusing the same member-lookup and
    /// navigation machinery, but resolves a generic segment by looking up its
    /// *un-mangled* base template and navigating to the instance through the
    /// structural index — never constructing a mangled name. Returns a
    /// [`ResolveResult`] carrying the fields generic-instance callers consume;
    /// `generic_tables` is empty, matching the mangled resolution of an instance
    /// path (which passes no generic arguments, so it instantiates none). Returns
    /// `None` for cases this walk does not model (synthesized SystemVerilog
    /// members, pre-mangled degenerate paths), where the caller falls back to the
    /// mangled resolution.
    fn resolve_generic_structural<'a>(
        &'a self,
        path: &GenericSymbolPath,
        scope: scope::ScopeId,
        define_context: DefineContext,
    ) -> Option<ResolveResult> {
        let mut context = ResolveContext::from_scope(scope, define_context);
        let visiting_base = context.visiting.len();
        let segments = &path.paths;
        for (i, segment) in segments.iter().enumerate() {
            context.found = None;
            let prefer_container = (i + 1) != segments.len();

            let mut name = segment.base();
            if i == 0
                && let Some(prj) = scope::project_of(scope)
                && let Some(map) = self.project_local_table.get(&prj)
            {
                context.root_prj = false;
                if let Some(id) = map.get(&name) {
                    name = *id;
                }
            }

            // Synthesized SystemVerilog members carry a freshly allocated id each
            // time they are built, so they are neither structurally indexed nor
            // id-comparable. Defer such paths to the mangled-name fallback.
            if context.sv_member {
                return None;
            }

            if !self
                .name_table
                .contains_key(&resource_table::canonical_str_id(name))
            {
                context.set_namespace(
                    scope::inner_scope(scope::ScopeId::default(), name),
                    DefineContext::default(),
                );
                context.inner = true;
                context.other_prj = true;
                continue;
            }

            // Look up the (un-mangled) base name with the same lexical/member rules.
            let base: &'a Rc<Symbol> = if context.inner {
                let member = self.lookup_member(&context, name)?;
                context.imported = false;
                member
            } else {
                match self.lookup_name(
                    context.scope,
                    name,
                    &context.define_context,
                    prefer_container,
                ) {
                    LexicalLookup::Found { symbol, imported } => {
                        context.imported = imported;
                        self.symbol_table.get(&symbol)?
                    }
                    LexicalLookup::Ambiguous | LexicalLookup::NotFound => return None,
                }
            };
            self.check_access(&context, base).ok()?;

            // A segment whose arguments do not mangle to a distinct name (none, or
            // unresolved generic parameters) carries no instantiation — the mangled
            // walk resolves its base, so the structural walk does too. A testbench
            // component also resolves to its base: its generic arguments are
            // instance parameters validated against the interface manifest, not a
            // monomorphization. Otherwise navigate to the instance through the
            // structural index keyed by (enclosing scope, base template,
            // arguments), the identity the mangled name encodes.
            let found: &'a Rc<Symbol> = if segment.mangled() == segment.base()
                || matches!(base.kind, SymbolKind::TbComponent(_))
            {
                base
            } else {
                // When the base template is reached through a generic-instance
                // delegation (a nested instance, e.g. `Pkg::<1>::Struct::<2>`), the
                // enclosing scope keying the index is the parent instance's rebased
                // scope (the instance-side cursor), not the template's declaration
                // scope — mirroring the namespace rebasing applied to the final
                // found. Otherwise it is the base template's own enclosing scope.
                let enclosing = if scope::generic_delegation(context.inst_scope) == Some(base.scope)
                {
                    context.inst_scope
                } else {
                    scope::intern_namespace(&base.namespace)
                };
                let key = generic_instance_key(enclosing, base.id, &segment.arguments);
                let inst = GENERIC_INSTANCE_INDEX.with(|f| f.borrow().get(&key).copied())?;
                self.symbol_table.get(&inst)?
            };

            context.found = Some(found);
            context.last_found = context.found;
            context.full_path.push(found.id);

            if (i + 1) < segments.len() {
                context = self.navigate_member(context, found).ok()?;
                context.visiting.truncate(visiting_base);
            }
        }

        let found = context.found?;
        let found = Self::reconstruct_found_namespace(
            found,
            context.inst_scope,
            context.scope,
            &context.define_context,
        );
        Some(ResolveResult {
            found,
            full_path: context.full_path,
            imported: context.imported,
            generic_tables: context.generic_tables,
        })
    }

    fn get_namespace_generic_map(
        &self,
        scope: scope::ScopeId,
        define_context: &DefineContext,
    ) -> Option<Rc<Vec<GenericMap>>> {
        if scope::depth(scope) <= 1 {
            return None;
        }
        let key = (scope, define_context.clone());
        if let Some(cached) = NS_GENERIC_MAP_CACHE.with(|f| f.borrow().get(&key).cloned()) {
            return cached;
        }
        let namespace = scope::namespace(scope, define_context);
        let ret = self
            .get_namespace_generic_map_inner(&namespace)
            .map(Rc::new);
        NS_GENERIC_MAP_CACHE.with(|f| f.borrow_mut().insert(key, ret.clone()));
        ret
    }

    fn get_namespace_generic_map_inner(&self, namespace: &Namespace) -> Option<Vec<GenericMap>> {
        let mut namespace = namespace.clone();
        namespace.strip_anonymous_path();

        let path = namespace.pop().map(|x| SymbolPath::new(&[x]))?;
        let context = ResolveContext::new(&namespace);
        let param_list = self
            .resolve(&path, &[], context)
            .map(|x| self.collect_generic_bounds(&x.found))
            .ok()?;

        if param_list.is_empty() {
            return None;
        }

        let mut maps = Vec::new();
        for params in param_list {
            let mut map = GenericTable::default();
            for (key, bound) in params {
                if let GenericBoundKind::Proto(x) = bound {
                    let TypeKind::UserDefined(x) = x.kind else {
                        continue;
                    };
                    map.insert(key, x.path);
                }
            }

            maps.push(GenericMap {
                id: None,
                parameter_owner: None,
                map,
            });
        }

        Some(maps)
    }

    fn collect_generic_bounds(&self, symbol: &Symbol) -> Vec<Vec<(StrId, GenericBoundKind)>> {
        fn collect_generic_params(
            symbol_table: &SymbolTable,
            generic_params: &[SymbolId],
        ) -> Vec<(StrId, GenericBoundKind)> {
            generic_params
                .iter()
                .map(|param| {
                    let symbol = symbol_table.get(*param).unwrap();
                    let SymbolKind::GenericParameter(x) = symbol.kind else {
                        unreachable!();
                    };
                    (symbol.token.text, x.bound)
                })
                .collect()
        }

        // Namespace::get_symbol (used in Symbol::get_parent) uses symbol_table::resolve.
        // This causes 'RefCell already mutably borrowed' error.
        // The function below is to prevent this error.
        fn get_parent_symbol(symbol_table: &SymbolTable, symbol: &Symbol) -> Option<Symbol> {
            let mut namespace = symbol.namespace.clone();
            namespace.strip_anonymous_path();

            if let Some(path) = namespace.pop()
                && namespace.depth() >= 1
            {
                let context = ResolveContext::new(&namespace);
                let symbol_path = SymbolPath::new(&[path]);
                symbol_table
                    .resolve(&symbol_path, &[], context)
                    .map(|x| (*x.found).clone())
                    .ok()
            } else {
                None
            }
        }

        match &symbol.kind {
            SymbolKind::Module(x) => vec![collect_generic_params(self, &x.generic_parameters)],
            SymbolKind::Interface(x) => vec![collect_generic_params(self, &x.generic_parameters)],
            SymbolKind::Package(x) if !x.is_proto => {
                vec![collect_generic_params(self, &x.generic_parameters)]
            }
            SymbolKind::GenericInstance(x) => {
                let symbol = self.get_rc(x.base).unwrap();
                self.collect_generic_bounds(&symbol)
            }
            SymbolKind::Function(x) if !x.is_proto => {
                let mut bounds = if let Some(parent) = get_parent_symbol(self, symbol) {
                    self.collect_generic_bounds(&parent)
                } else {
                    vec![]
                };
                bounds.push(collect_generic_params(self, &x.generic_parameters));
                bounds
            }
            SymbolKind::Struct(x) => {
                let mut bounds = if let Some(parent) = get_parent_symbol(self, symbol) {
                    self.collect_generic_bounds(&parent)
                } else {
                    vec![]
                };
                bounds.push(collect_generic_params(self, &x.generic_parameters));
                bounds
            }
            SymbolKind::Union(x) => {
                let mut bounds = if let Some(parent) = get_parent_symbol(self, symbol) {
                    self.collect_generic_bounds(&parent)
                } else {
                    vec![]
                };
                bounds.push(collect_generic_params(self, &x.generic_parameters));
                bounds
            }
            SymbolKind::Block => {
                if let Some(parent) = get_parent_symbol(self, symbol) {
                    self.collect_generic_bounds(&parent)
                } else {
                    vec![]
                }
            }
            _ => vec![],
        }
    }

    fn append_project_path(
        &self,
        path: &mut GenericSymbolPath,
        scope: scope::ScopeId,
        define_context: &DefineContext,
    ) {
        let namespace = scope::namespace(scope, define_context);
        let context = ResolveContext::new(&namespace);
        let Ok(symbol) = self.resolve(&path.base_path(0), &[], context) else {
            return;
        };
        if !matches!(
            symbol.found.kind,
            SymbolKind::Module(_)
                | SymbolKind::AliasModule(_)
                | SymbolKind::Interface(_)
                | SymbolKind::AliasInterface(_)
                | SymbolKind::Package(_)
                | SymbolKind::AliasPackage(_)
        ) {
            return;
        }

        // A head reached through an import binding is declared in the exporting
        // project, not in the one the path is written in.
        if let Some(prj) = scope::project_of(symbol.found.scope)
            && let Some(project_symbol) = self.find_project_symbol(prj)
        {
            let project_path = GenericSymbol {
                base: project_symbol.token,
                arguments: vec![],
            };
            path.paths.insert(0, project_path);
        }
    }

    /// The paths only: the filelist would otherwise clone the whole table.
    fn get_test_files(&self, prj: &Namespace) -> HashSet<PathId> {
        let mut ret = HashSet::default();
        for symbol in self.symbol_table.values() {
            if matches!(symbol.kind, SymbolKind::Test(_))
                && symbol.namespace.included(prj)
                && let TokenSource::File { path, .. } = symbol.token.source
            {
                ret.insert(path);
            }
        }
        ret
    }

    pub fn get_generic_instance_owners(&self) -> Vec<Symbol> {
        self.symbol_table
            .values()
            .filter(|x| !x.generic_instances.is_empty())
            .map(|x| (**x).clone())
            .collect()
    }

    pub fn get_all(&self) -> Vec<Symbol> {
        let mut ret = Vec::new();
        for symbol in self.symbol_table.values() {
            ret.push((**symbol).clone());
        }
        ret
    }

    pub fn dump(&self) -> String {
        format!("{self}")
    }

    pub fn drop(&mut self, file_path: PathId, prj: Option<StrId>) {
        fn is_drop_symbol(symbol: &Symbol, file_path: PathId, prj: Option<StrId>) -> bool {
            if symbol.token.source != file_path {
                return false;
            }

            if let Some(prj) = prj {
                symbol
                    .namespace
                    .paths
                    .first()
                    .is_some_and(|x| resource_table::canonical_str_id(*x) == prj)
            } else {
                true
            }
        }

        fn is_drop_token(token: &Token, file_path: PathId, prj: Option<StrId>) -> bool {
            token.source == file_path && (prj.is_none() || scope::token_project(token.id) == prj)
        }

        let prj = prj.map(resource_table::canonical_str_id);

        let mut drop_list: HashSet<_> = self
            .symbol_table
            .iter()
            .filter(|x| is_drop_symbol(x.1, file_path, prj))
            .map(|x| *x.0)
            .collect();

        // A specialization can be registered by a different file than its base.
        let mut dropped_instance_scopes = HashSet::default();
        loop {
            let mut changed = false;
            for (id, symbol) in &self.symbol_table {
                let SymbolKind::GenericInstance(instance) = &symbol.kind else {
                    continue;
                };
                let mut enclosing = Some(symbol.scope);
                let mut dropped_parent = false;
                while !dropped_instance_scopes.is_empty()
                    && let Some(scope) = enclosing
                {
                    if dropped_instance_scopes.contains(&scope) {
                        dropped_parent = true;
                        break;
                    }
                    enclosing = scope::parent(scope);
                }
                if drop_list.contains(&instance.base) || dropped_parent {
                    changed |= drop_list.insert(*id);
                }
                if drop_list.contains(id)
                    && let Some(inner) = scope::child(symbol.scope, symbol.token.text)
                    && scope::owner_of(inner) == Some(*id)
                {
                    changed |= dropped_instance_scopes.insert(inner);
                }
            }
            if !changed {
                break;
            }
        }

        GENERIC_INSTANCE_INDEX.with(|index| {
            index.borrow_mut().retain(|(_, base, _), instance| {
                !drop_list.contains(base) && !drop_list.contains(instance)
            });
        });

        // Read while the symbols are still in the table.
        let dropped: Vec<_> = drop_list
            .iter()
            .filter_map(|id| {
                self.symbol_table
                    .get(id)
                    .map(|symbol| scope::DroppedSymbol {
                        scope: symbol.scope,
                        name: symbol.token.text,
                        id: *id,
                    })
            })
            .collect();

        for id in &drop_list {
            if let Some(symbol) = self.symbol_table.get(id)
                && let Some(ids) = self.namespace_index.get_mut(&symbol.namespace.paths)
            {
                ids.retain(|x| x != id);
            }
            self.symbol_table.remove(id);
            self.reference_table.remove(id);
        }

        for symbols in self.name_table.values_mut() {
            symbols.retain(|x| !drop_list.contains(x));
        }

        for symbol in self.symbol_table.values_mut() {
            if symbol
                .generic_instances
                .iter()
                .any(|id| drop_list.contains(id))
            {
                Rc::make_mut(symbol)
                    .generic_instances
                    .retain(|id| !drop_list.contains(id));
            }
            if let SymbolKind::GenericInstance(instance) = &symbol.kind
                && instance
                    .affiliation_symbols
                    .iter()
                    .any(|id| drop_list.contains(id))
                && let SymbolKind::GenericInstance(instance) = &mut Rc::make_mut(symbol).kind
            {
                instance
                    .affiliation_symbols
                    .retain(|id| !drop_list.contains(id));
            }
        }

        for tokens in self.reference_table.values_mut() {
            tokens.retain(|x| !is_drop_token(x, file_path, prj));
        }

        self.sv_shadows.retain(|x| x.token.source != file_path);

        scope::drop_symbols(&dropped);
    }

    pub fn add_reference(&mut self, target: SymbolId, token: &Token) {
        if self.symbol_table.contains_key(&target) {
            self.reference_table
                .entry(target)
                .or_default()
                .push(token.to_owned());
        }
    }

    /// Records the pending-list lengths before one file's pass1, so the
    /// file's additions can be exported afterwards for fragment caching.
    pub fn pending_watermark(&self) -> PendingWatermark {
        PendingWatermark {
            import: self.import_list.len(),
            bind: self.bind_list.len(),
            msb: self.msb_list.len(),
            connect: self.connect_list.len(),
        }
    }

    /// Exports everything one file's pass1 wrote into the symbol table:
    /// the symbols in the file's ID window plus the pending entries added
    /// since the watermark. Must be called before `analyze_post_pass1`
    /// (which drains the pending lists and mutates symbols).
    pub fn export_fragment(
        &self,
        symbol_window_start: usize,
        symbol_window_end: usize,
        watermark: &PendingWatermark,
    ) -> SymbolTableFragment {
        let in_window = |id: &SymbolId| id.0 > symbol_window_start && id.0 <= symbol_window_end;

        let mut symbols: Vec<Symbol> = self
            .symbol_table
            .iter()
            .filter(|(id, _)| in_window(id))
            .map(|(_, symbol)| (**symbol).clone())
            .collect();
        // Shadowed `$sv::` members too, deduped: a file usually mentions the
        // same member many times.
        let sv_member_key = |x: &Symbol| {
            (
                x.namespace.paths.clone(),
                resource_table::canonical_str_id(x.token.text),
            )
        };
        let mut defined: HashSet<_> = symbols
            .iter()
            .filter(|x| matches!(x.kind, SymbolKind::SystemVerilog))
            .map(sv_member_key)
            .collect();
        symbols.extend(
            self.sv_shadows
                .iter()
                .filter(|x| in_window(&x.id) && defined.insert(sv_member_key(x)))
                .cloned(),
        );
        symbols.sort_unstable_by_key(|x| x.id);

        let mut reference_functions: Vec<_> = self
            .reference_func_table
            .iter()
            .filter(|(id, _)| in_window(id))
            .map(|(id, x)| (*id, x.clone()))
            .collect();
        reference_functions.sort_unstable_by_key(|(id, _)| *id);

        let mut references: Vec<_> = self
            .reference_table
            .iter()
            .filter(|(id, _)| in_window(id))
            .map(|(id, x)| (*id, x.clone()))
            .collect();
        references.sort_unstable_by_key(|(id, _)| *id);

        SymbolTableFragment {
            symbols,
            imports: self.import_list[watermark.import..].to_vec(),
            binds: self.bind_list[watermark.bind..].to_vec(),
            msbs: self.msb_list[watermark.msb..].to_vec(),
            connects: self.connect_list[watermark.connect..].to_vec(),
            reference_functions,
            references,
        }
    }

    /// Re-inserts a previously exported fragment. Symbol IDs must already
    /// be rebased onto fresh ranges by the fragment codec. Fails if any
    /// symbol conflicts with an existing one; the caller is expected to
    /// fall back to a regular parse + pass1 after `drop`ping the file.
    pub fn restore_fragment(&mut self, fragment: SymbolTableFragment) -> Result<(), Box<Symbol>> {
        for mut symbol in fragment.symbols {
            // `scope` is not serialized (runtime-only intern handle); re-derive
            // it from the namespace so the restored binding lands in the right
            // scope instead of the default root.
            symbol.scope = scope::intern_namespace(&symbol.namespace);
            let token = symbol.token;
            let id = symbol.id;
            let scope = symbol.scope;
            let owned_scope_kind = scope::scope_kind_of(&symbol.kind);
            if self.insert(&token, symbol.clone()).is_none() {
                // `$sv::` members are shared: another file having registered
                // the same one is not a conflict.
                if matches!(symbol.kind, SymbolKind::SystemVerilog) {
                    continue;
                }
                return Err(Box::new(symbol));
            }
            // Re-establish the owned inner scope's kind/owner, which pass1 sets
            // in `insert_symbol` but the serialized fragment does not carry.
            // Without this, `scope::owner_of` is `None` for restored
            // declarations and structural navigation falls back to name
            // resolution on warm builds.
            if let Some(kind) = owned_scope_kind {
                let owned = scope::intern_child(scope, token.text, kind);
                scope::set_kind_owner(owned, kind, id);
            }
        }
        self.import_list.extend(fragment.imports);
        self.bind_list.extend(fragment.binds);
        self.msb_list.extend(fragment.msbs);
        self.connect_list.extend(fragment.connects);
        for (id, functions) in fragment.reference_functions {
            self.reference_func_table.insert(id, functions);
        }
        for (id, tokens) in fragment.references {
            self.reference_table.entry(id).or_default().extend(tokens);
        }
        Ok(())
    }

    pub fn add_generic_instance(&mut self, target: SymbolId, instance: SymbolId) {
        if let Some(symbol) = self.symbol_table.get_mut(&target).map(Rc::make_mut)
            && !symbol.generic_instances.contains(&instance)
        {
            symbol.generic_instances.push(instance);
        }
    }

    pub fn update_generic_instance_affiliation(&mut self, target: SymbolId, instance: &Symbol) {
        let Some(target_inst_ids) = self
            .symbol_table
            .get(&target)
            .map(|x| x.generic_instances.clone())
        else {
            return;
        };
        for target_inst_id in &target_inst_ids {
            if let Some(target_inst_symbol) =
                self.symbol_table.get_mut(target_inst_id).map(Rc::make_mut)
                && target_inst_symbol.token.text == instance.token.text
            {
                let SymbolKind::GenericInstance(target_inst) = &mut target_inst_symbol.kind else {
                    unreachable!();
                };
                let SymbolKind::GenericInstance(inst) = &instance.kind else {
                    unreachable!();
                };
                if let Some(affiliation_symbol) = inst.affiliation_symbols.first()
                    && !target_inst.affiliation_symbols.contains(affiliation_symbol)
                {
                    target_inst.affiliation_symbols.push(*affiliation_symbol);
                }
                break;
            }
        }
    }

    pub fn add_import(&mut self, import: Import) {
        self.import_list.push(import);
    }

    pub fn apply_import(&mut self, scope: PostPass1Scope) {
        let mut list = std::mem::take(&mut self.import_list);
        let imports = scope.take(&mut list, |x| {
            post_pass1_scope::in_exported_namespace_by(&x.namespace, &|id| self.is_exported(id))
        });
        self.import_list = list;
        self.apply_imports(&imports);
    }

    fn apply_imports(&mut self, imports: &[Import]) {
        // Resolving generic arguments can borrow the symbol table again.
        self.skip_generic_args = true;
        for import in imports {
            if let Some(target) = self.resolve_import(import) {
                Self::install_import(import, &target);
            }
        }
        self.skip_generic_args = false;
    }

    fn resolve_import(&self, import: &Import) -> Option<ImportTarget> {
        let context = ResolveContext::new(&import.path.1);
        let result = self
            .resolve(&import.path.0.generic_path(), &[], context)
            .ok()?;
        let symbol = &result.found;
        if import.wildcard {
            let target = if matches!(symbol.kind, SymbolKind::Enum(_)) {
                symbol.inner_namespace()
            } else {
                self.get_package(symbol, false, result.imported)?
                    .inner_namespace()
            };
            Some(ImportTarget::Wildcard {
                scope: scope::intern_namespace(&target),
                context: target.define_context,
            })
        } else if matches!(symbol.kind, SymbolKind::SystemVerilog) {
            None
        } else {
            Some(ImportTarget::Explicit {
                name: symbol.token.text,
                id: symbol.id,
            })
        }
    }

    fn install_import(import: &Import, target: &ImportTarget) {
        let target_scope = scope::intern_namespace(&import.namespace);
        let define_context = import.namespace.define_context.clone();
        match target {
            ImportTarget::Wildcard { scope, context } => scope::add_wildcard(
                target_scope,
                *scope,
                define_context,
                context.clone(),
                import.path.0.clone(),
            ),
            ImportTarget::Explicit { name, id } => {
                let mut package_path = import.path.0.clone();
                package_path.paths.pop();
                scope::add_import(target_scope, *name, *id, define_context, package_path);
            }
        }
    }

    fn reapply_imports(
        &mut self,
        imports: &[&Import],
        by_scope: &HashMap<scope::ScopeId, HashSet<TokenId>>,
    ) {
        self.skip_generic_args = true;
        let mut targets = vec![None; imports.len()];
        let mut history = HashMap::default();
        let mut cyclic = HashSet::default();

        loop {
            // Evaluate against the previous round as a whole. A successful
            // lookup can change when a later binding shadows its fallback.
            let next: Vec<_> = imports
                .iter()
                .enumerate()
                .map(|(i, import)| {
                    if cyclic.contains(&i) {
                        None
                    } else {
                        self.resolve_import(import)
                    }
                })
                .collect();
            if next == targets {
                break;
            }

            if let Some(&cycle_start) = history.get(&next) {
                // Invalid cyclic imports can oscillate. Drop the bindings that
                // vary across the cycle and resolve the remaining imports again.
                for state in history
                    .iter()
                    .filter(|&(_, &round)| round >= cycle_start)
                    .map(|(state, _)| state)
                    .chain(std::iter::once(&targets))
                {
                    cyclic.extend(
                        state
                            .iter()
                            .zip(&next)
                            .enumerate()
                            .filter_map(|(i, (old, new))| (old != new).then_some(i)),
                    );
                }
                history.clear();
                targets.fill(None);
            } else {
                let round = history.len();
                history.insert(targets, round);
                targets = next;
            }

            scope::remove_imports(by_scope);
            for (import, target) in imports.iter().zip(&targets) {
                if let Some(target) = target {
                    Self::install_import(import, target);
                }
            }
        }
        self.skip_generic_args = false;
    }

    fn get_package(
        &self,
        symbol: &Symbol,
        include_proto: bool,
        include_proto_alias: bool,
    ) -> Option<Symbol> {
        match &symbol.kind {
            SymbolKind::Package(x) if x.is_proto => {
                if include_proto {
                    return Some(symbol.clone());
                }
            }
            SymbolKind::Package(_) => return Some(symbol.clone()),
            SymbolKind::AliasPackage(x) if !x.is_proto || include_proto_alias => {
                let context = ResolveContext::new(&symbol.namespace);
                if let Ok(symbol) = self.resolve(&x.target.generic_path(), &[], context) {
                    let include_proto = if x.is_proto { true } else { include_proto };
                    return self.get_package(&symbol.found, include_proto, false);
                }
            }
            SymbolKind::GenericInstance(x) => {
                let symbol = self.get_rc(x.base).unwrap();
                return self.get_package(&symbol, false, false);
            }
            SymbolKind::GenericParameter(x) => {
                if let GenericBoundKind::Proto(proto) = &x.bound
                    && let Some(x) = proto.get_user_defined()
                {
                    let context = ResolveContext::new(&symbol.namespace);
                    if let Ok(symbol) = self.resolve(&x.path.generic_path(), &[], context) {
                        return self.get_package(&symbol.found, true, false);
                    }
                }
            }
            _ => {}
        }

        None
    }

    pub fn resolve_interfaces(&mut self, scope: PostPass1Scope) -> Vec<AnalyzerError> {
        let mut errors = Vec::new();
        // An interface resolved by the export run is not resolved again,
        // even as the mixin source of another.
        let mut visited: Vec<_> = if scope == PostPass1Scope::Rest {
            self.symbol_table
                .values()
                .filter(|x| matches!(x.kind, SymbolKind::Interface(_)) && x.exported)
                .map(|x| x.id)
                .collect()
        } else {
            Vec::new()
        };

        let interface_list: Vec<_> = self
            .symbol_table
            .values()
            .filter_map(|x| {
                if matches!(x.kind, SymbolKind::Interface(_)) && scope.includes_symbol(x) {
                    Some(x.id)
                } else {
                    None
                }
            })
            .collect();

        self.skip_generic_args = true;
        for id in interface_list {
            let if_symbol = self.get_rc(id).unwrap();
            self.resolve_interface(&if_symbol, &mut errors, &mut visited);
        }
        self.skip_generic_args = false;

        errors
    }

    fn resolve_interface(
        &mut self,
        if_symbol: &Symbol,
        errors: &mut Vec<AnalyzerError>,
        visited: &mut Vec<SymbolId>,
    ) {
        if visited.contains(&if_symbol.id) {
            // This interface has already been resolved.
            return;
        }
        visited.push(if_symbol.id);

        let mut members = HashMap::default();
        let mut modports = Vec::new();

        self.collect_interface_members(if_symbol, true, &mut members, &mut modports);
        self.apply_mixin_interfaces(if_symbol, &mut members, &mut modports, errors, visited);

        for modport in &modports {
            self.link_modport_members(*modport, &members);
        }
        self.link_modports(if_symbol, &members, &modports, errors);
        self.check_modport_function(&modports, errors);
    }

    fn collect_interface_members(
        &self,
        symbol: &Symbol,
        is_own_member: bool,
        members: &mut HashMap<StrId, SymbolId>,
        modports: &mut Vec<SymbolId>,
    ) {
        if let SymbolKind::Interface(x) = &symbol.kind {
            for id in &x.members {
                let symbol = self.symbol_table.get(id).unwrap();
                members.insert(symbol.token.text, symbol.id);
                if is_own_member && matches!(symbol.kind, SymbolKind::Modport(_)) {
                    modports.push(symbol.id);
                }
            }
        }
    }

    fn apply_mixin_interfaces(
        &mut self,
        symbol: &Symbol,
        members: &mut HashMap<StrId, SymbolId>,
        modports: &mut Vec<SymbolId>,
        errors: &mut Vec<AnalyzerError>,
        visited: &mut Vec<SymbolId>,
    ) {
        if !symbol.kind.has_mixin_sources() {
            return;
        }

        let if_namespace = symbol.inner_namespace();
        for mixin_source in symbol.kind.get_mixin_sources() {
            let Some(mixin_symbol) = self.resolve_mixin_interface(mixin_source, &if_namespace)
            else {
                continue;
            };

            if !self.is_valid_mixin_interface(symbol, &mixin_symbol, members, errors) {
                continue;
            }

            let target_scope = scope::intern_namespace(&if_namespace);
            let target_define_context = if_namespace.define_context.clone();
            let source_namespace = mixin_symbol.inner_namespace();
            let source_scope = scope::intern_namespace(&source_namespace);
            scope::add_mixin_source(
                target_scope,
                source_scope,
                target_define_context,
                source_namespace.define_context.clone(),
                mixin_source.clone(),
            );

            // The mixin source interface needs to be resolved before collecting its members.
            self.resolve_interface(&mixin_symbol, errors, visited);
            self.collect_interface_members(&mixin_symbol, false, members, modports);
        }
    }

    fn resolve_mixin_interface(
        &self,
        source_path: &GenericSymbolPath,
        namespace: &Namespace,
    ) -> Option<Rc<Symbol>> {
        let Ok(symbol) = self.resolve_generic_path(source_path, namespace) else {
            return None;
        };
        if let SymbolKind::AliasInterface(x) = &symbol.found.kind {
            self.resolve_mixin_interface(&x.target, namespace)
        } else {
            Some(symbol.found)
        }
    }

    fn is_valid_mixin_interface(
        &self,
        if_symbol: &Symbol,
        mixin_symbol: &Symbol,
        members: &HashMap<StrId, SymbolId>,
        errors: &mut Vec<AnalyzerError>,
    ) -> bool {
        if matches!(mixin_symbol.kind, SymbolKind::GenericParameter(_))
            || !mixin_symbol.is_interface(false)
        {
            errors.push(AnalyzerError::invalid_mixin(
                &mixin_symbol.token.to_string(),
                "it is not interface",
                &mixin_symbol.token.into(),
            ));
            return false;
        }

        if mixin_symbol.id == if_symbol.id {
            errors.push(AnalyzerError::invalid_mixin(
                &mixin_symbol.token.to_string(),
                "it mixes in itself",
                &mixin_symbol.token.into(),
            ));
            return false;
        }

        if mixin_symbol.kind.has_parameters() {
            errors.push(AnalyzerError::invalid_mixin(
                &mixin_symbol.token.to_string(),
                "it is parameterized",
                &mixin_symbol.token.into(),
            ));
            return false;
        }

        if mixin_symbol.kind.has_mixin_sources() {
            errors.push(AnalyzerError::invalid_mixin(
                &mixin_symbol.token.to_string(),
                "it mixes in other interfaces",
                &mixin_symbol.token.into(),
            ));
            return false;
        }

        let SymbolKind::Interface(mixin_prop) = &mixin_symbol.kind else {
            unreachable!();
        };

        for member in &mixin_prop.members {
            let member_symbol = self.symbol_table.get(member).unwrap();
            if members.contains_key(&member_symbol.token.text) {
                errors.push(AnalyzerError::invalid_mixin(
                    &mixin_symbol.token.to_string(),
                    &format!("{} is already defined", member_symbol.token.text),
                    &mixin_symbol.token.into(),
                ));
                return false;
            }
        }

        true
    }

    fn link_modport_members(&mut self, modport: SymbolId, members: &HashMap<StrId, SymbolId>) {
        let mp_symbol = self.get_rc(modport).unwrap();
        let SymbolKind::Modport(mp) = &mp_symbol.kind else {
            unreachable!();
        };

        for mp_member_id in &mp.members {
            let mut mp_member = self.get(*mp_member_id).unwrap();
            let Some(target_id) = members.get(&mp_member.token.text) else {
                continue;
            };
            match mp_member.kind {
                SymbolKind::ModportFunctionMember(x) => {
                    mp_member.kind =
                        SymbolKind::ModportFunctionMember(ModportFunctionMemberProperty {
                            function: *target_id,
                            generated_from: x.generated_from,
                        });
                    self.update(mp_member);
                }
                SymbolKind::ModportVariableMember(x) => {
                    mp_member.kind =
                        SymbolKind::ModportVariableMember(ModportVariableMemberProperty {
                            variable: *target_id,
                            direction: x.direction,
                            generated_from: x.generated_from,
                        });
                    self.update(mp_member);
                }
                _ => unreachable!(),
            }
        }
    }

    fn link_modports(
        &mut self,
        if_symbol: &Symbol,
        members: &HashMap<StrId, SymbolId>,
        modports: &Vec<SymbolId>,
        errors: &mut Vec<AnalyzerError>,
    ) {
        let mut visited = HashSet::default();
        let mut ordered = Vec::new();
        for mp_id in modports {
            self.order_modport(*mp_id, members, modports, &mut visited, &mut ordered);
        }

        for mp_id in &ordered {
            if let Some(mut mp_symbol) = self.get(*mp_id)
                && let SymbolKind::Modport(mp) = &mp_symbol.kind
            {
                let mut default_members = self.collect_modport_default_members(&mp_symbol, members);
                let mut mp_members = mp.members.clone();
                mp_members.append(&mut default_members);

                // The last member has no trailing comma to drop with it, so a
                // guarded one there would strand the previous member's comma.
                // Same rule `last_item_with_define` applies to a written list.
                if let Some(last) = mp_members.last()
                    && let Some(last_symbol) = self.get_rc(*last)
                    && matches!(last_symbol.token.source, TokenSource::Generated(_))
                    && let Some(source) = self.guard_source(&last_symbol)
                {
                    // The declaration the guard came from is legal on its own;
                    // only the modport says which generated list ends with it.
                    let token: TokenRange = (&mp_symbol.token).into();
                    let member_source: TokenRange = (&source.token).into();
                    errors.push(AnalyzerError::last_item_with_define_in_modport(
                        &source.token.to_string(),
                        &mp_symbol.token.to_string(),
                        &token,
                        &member_source,
                    ));
                }

                mp_symbol.kind = SymbolKind::Modport(ModportProperty {
                    interface: if_symbol.id,
                    members: mp_members,
                    default: mp.default.clone(),
                });
                self.update(mp_symbol);
            }
        }
    }

    /// Puts the `..same`/`..converse` targets of a modport before it, so their
    /// own default members are generated by the time it copies them.
    fn order_modport(
        &self,
        mp_id: SymbolId,
        members: &HashMap<StrId, SymbolId>,
        modports: &[SymbolId],
        visited: &mut HashSet<SymbolId>,
        ordered: &mut Vec<SymbolId>,
    ) {
        if !visited.insert(mp_id) {
            return;
        }

        if let Some(mp_symbol) = self.get_rc(mp_id)
            && let SymbolKind::Modport(mp) = &mp_symbol.kind
            && let Some(ModportDefault::Same(targets) | ModportDefault::Converse(targets)) =
                &mp.default
        {
            for target in targets {
                if let Some(target_id) = members.get(&target.text)
                    && modports.contains(target_id)
                {
                    self.order_modport(*target_id, members, modports, visited, ordered);
                }
            }
        }

        ordered.push(mp_id);
    }

    /// The declaration a modport member takes its guard from, if any. Resolves
    /// through `self`, so it can run while the table is borrowed mutably.
    fn guard_source(&self, member: &Symbol) -> Option<Symbol> {
        collect_guard_sources(member, |id| self.get(id))
            .into_iter()
            .find(|x| !attribute_table::ifdef_conditions(&x.token).is_empty())
    }

    fn collect_modport_default_members(
        &mut self,
        modport_symbol: &Symbol,
        members: &HashMap<StrId, SymbolId>,
    ) -> Vec<SymbolId> {
        let symbol_table = self;

        let mut ret = Vec::new();

        if let SymbolKind::Modport(x) = &modport_symbol.kind
            && let Some(default) = &x.default
        {
            let default_member_directions =
                symbol_table.collect_modport_default_member_target_directions(default, members);
            let explicit_members: HashSet<_> = x
                .members
                .iter()
                .map(|x| symbol_table.get(*x).unwrap().token.text)
                .collect();
            let mut default_members: Vec<_> = members
                .iter()
                .filter(|(text, id)| {
                    if explicit_members.contains(text) {
                        false
                    } else if matches!(default, ModportDefault::Same(_)) {
                        true
                    } else {
                        symbol_table
                            .get(**id)
                            .map(|x| matches!(x.kind, SymbolKind::Variable(_)))
                            .unwrap_or(false)
                    }
                })
                .collect();
            // Sort by SymbolId to keep inserting order as the same as definition order
            default_members.sort_by(|x, y| x.1.cmp(y.1));

            let namespace = modport_symbol.inner_namespace();
            for (text, id) in default_members {
                let target = default_member_directions.get(text);
                let direction = match default {
                    ModportDefault::Input => Some(Direction::Input),
                    ModportDefault::Output => Some(Direction::Output),
                    ModportDefault::Same(_) => target.map(|x| x.0),
                    ModportDefault::Converse(_) => target.map(|x| x.0.converse()),
                };
                let Some(direction) = direction else {
                    continue;
                };
                let generated_from = target.map(|x| x.1);

                let source_path = modport_symbol.token.source.get_path().unwrap();
                let token = Token::generate(*text, source_path);
                scope::insert_token(token.id, source_path, &namespace);
                symbol_table.add_reference(*id, &token);

                let kind = if matches!(direction, Direction::Import) {
                    SymbolKind::ModportFunctionMember(ModportFunctionMemberProperty {
                        function: *id,
                        generated_from,
                    })
                } else {
                    SymbolKind::ModportVariableMember(ModportVariableMemberProperty {
                        direction,
                        variable: *id,
                        generated_from,
                    })
                };
                let mut symbol =
                    Symbol::new(&token, kind, &namespace, false, DocComment::default());
                symbol.exported = modport_symbol.exported;
                if let Some(id) = symbol_table.insert(&token, symbol) {
                    ret.push(id);
                }
            }
        }

        ret
    }

    /// The direction each member of the `..same`/`..converse` targets is declared
    /// with, paired with the target member so its guard can be inherited.
    fn collect_modport_default_member_target_directions(
        &self,
        default: &ModportDefault,
        members: &HashMap<StrId, SymbolId>,
    ) -> HashMap<StrId, (Direction, SymbolId)> {
        let mut ret = HashMap::default();

        match default {
            ModportDefault::Same(targets) | ModportDefault::Converse(targets) => {
                for target in targets {
                    let Some(mp_id) = members.get(&target.text) else {
                        continue;
                    };
                    let Some(mp_symbol) = self.get_rc(*mp_id) else {
                        continue;
                    };
                    let SymbolKind::Modport(mp) = &mp_symbol.kind else {
                        continue;
                    };

                    for member in &mp.members {
                        let Some(member_symbol) = self.get_rc(*member) else {
                            continue;
                        };

                        if let SymbolKind::ModportVariableMember(ref member) = member_symbol.kind {
                            ret.insert(
                                member_symbol.token.text,
                                (member.direction, member_symbol.id),
                            );
                        } else if matches!(default, ModportDefault::Same(_))
                            && matches!(member_symbol.kind, SymbolKind::ModportFunctionMember(_))
                        {
                            ret.insert(
                                member_symbol.token.text,
                                (Direction::Import, member_symbol.id),
                            );
                        }
                    }
                }
            }
            _ => {}
        }

        ret
    }

    pub fn add_bind(&mut self, bind: Bind) {
        self.bind_list.push(bind);
    }

    pub fn apply_bind(&mut self, scope: PostPass1Scope) -> Vec<AnalyzerError> {
        let mut errors = Vec::new();

        let mut list = std::mem::take(&mut self.bind_list);
        let bind_list: Vec<Bind> = scope.take(&mut list, |x| {
            post_pass1_scope::in_exported_namespace_by(&x.target.1, &|id| self.is_exported(id))
        });
        self.bind_list = list;
        for bind in bind_list {
            let Ok(target) = self.resolve_generic_path(&bind.target.0, &bind.target.1) else {
                continue;
            };

            let Some(namespace) = self.resolve_bind_target_namespace(&target.found) else {
                continue;
            };
            let symbol = Symbol::new(
                &bind.token,
                SymbolKind::Instance(bind.property.clone()),
                &namespace,
                false,
                bind.doc_comment.clone(),
            );

            if self.insert(&bind.token, symbol).is_some() {
                if let TokenSource::File { path, .. } = bind.token.source {
                    scope::insert_token(bind.token.id, path, &namespace);

                    for target in bind.property.parameter_connects.values() {
                        Self::update_connect_target_namespace(target, path, &namespace);
                    }
                    for target in bind.property.port_connects.values() {
                        Self::update_connect_target_namespace(target, path, &namespace);
                    }
                }
            } else {
                errors.push(AnalyzerError::duplicated_identifier(
                    &bind.token.to_string(),
                    DuplicatedIdentifierKind::Normal,
                    &bind.token.into(),
                ));
            }
        }

        errors
    }

    fn add_msb(&mut self, msb: Msb) {
        self.msb_list.push(msb);
    }

    fn get_msb(&mut self, scope: PostPass1Scope) -> Vec<Msb> {
        let mut list = std::mem::take(&mut self.msb_list);
        let ret = scope.take(&mut list, |x| {
            post_pass1_scope::in_exported_namespace_by(&x.path.1, &|id| self.is_exported(id))
        });
        self.msb_list = list;
        ret
    }

    /// Whether a symbol is declared in an exported package or interface.
    fn is_exported(&self, id: SymbolId) -> bool {
        self.symbol_table.get(&id).is_some_and(|x| x.exported)
    }

    fn add_connect(&mut self, connect: Connect) {
        self.connect_list.push(connect);
    }

    fn get_connect(&mut self, scope: PostPass1Scope) -> Vec<Connect> {
        let mut list = std::mem::take(&mut self.connect_list);
        let ret = scope.take(&mut list, |x| {
            let token = match x {
                Connect::Statement(x, _) => x.scoped_identifier.identifier().token,
                Connect::Declaration(x, _) => x.identifier.identifier_token.token,
            };
            post_pass1_scope::in_exported_token_by(&token, &|id| self.is_exported(id))
        });
        self.connect_list = list;
        ret
    }

    fn resolve_generic_path(
        &self,
        path: &GenericSymbolPath,
        namespace: &Namespace,
    ) -> Result<ResolveResult, ResolveError> {
        let context = ResolveContext::new(namespace);
        self.resolve(&path.generic_path(), &[], context)
    }

    fn resolve_bind_target_namespace(&mut self, target: &Symbol) -> Option<Namespace> {
        match &target.kind {
            SymbolKind::Module(_) => Some(target.inner_namespace()),
            SymbolKind::AliasModule(x) => {
                let Ok(target) = self.resolve_generic_path(&x.target, &target.namespace) else {
                    return None;
                };
                self.resolve_bind_target_namespace(&target.found)
            }
            SymbolKind::Interface(_) => Some(target.inner_namespace()),
            SymbolKind::AliasInterface(x) => {
                let Ok(target) = self.resolve_generic_path(&x.target, &target.namespace) else {
                    return None;
                };
                self.resolve_bind_target_namespace(&target.found)
            }
            _ => None,
        }
    }

    fn update_connect_target_namespace(
        target: &ConnectTarget,
        path: PathId,
        namespace: &Namespace,
    ) {
        let mut collector = TokenCollector::new(false);
        collector.expression(&target.expression);

        for token in &collector.tokens {
            scope::insert_token(token.id, path, namespace);
        }
    }

    pub fn resolve_user_defined(&self, scope: PostPass1Scope) -> Vec<(SymbolId, SymbolId)> {
        let mut resolved = Vec::new();
        for symbol in self.symbol_table.values() {
            if scope.includes_symbol(symbol)
                && let Some(x) = symbol.kind.get_type()
                && let TypeKind::UserDefined(x) = &x.kind
            {
                let context = ResolveContext::new(&symbol.namespace);
                if let Ok(type_symbol) =
                    self.resolve(&x.path.generic_path(), &x.path.generic_arguments(), context)
                {
                    resolved.push((symbol.id, type_symbol.found.id));
                }
            }
        }
        resolved
    }

    pub fn set_user_defined(&mut self, resolved: Vec<(SymbolId, SymbolId)>) {
        for (id, type_id) in resolved {
            let symbol = Rc::make_mut(self.symbol_table.get_mut(&id).unwrap());
            if let Some(x) = symbol.kind.get_type_mut()
                && let TypeKind::UserDefined(x) = &mut x.kind
            {
                x.symbol = Some(type_id);
            }
        }
    }

    /// The symbols satisfying `f`, shared with the table: what is updated
    /// after leaves them as they were taken.
    pub fn get_filtered(&self, f: impl Fn(&Symbol) -> bool) -> Vec<Rc<Symbol>> {
        self.symbol_table
            .values()
            .filter(|x| f(x))
            .cloned()
            .collect()
    }

    pub fn find_project_symbol(&self, prj: StrId) -> Option<Symbol> {
        for symbol in self.symbol_table.values() {
            if matches!(symbol.kind, SymbolKind::Namespace) && symbol.token.text == prj {
                return Some((**symbol).clone());
            }
        }

        None
    }

    pub fn add_project_local(&mut self, prj: StrId, from: StrId, to: StrId) {
        self.project_local_table
            .entry(prj)
            .and_modify(|x| {
                x.insert(from, to);
            })
            .or_insert(HashMap::from_iter([(from, to)]));
    }

    pub fn add_reference_functions(&mut self, id: SymbolId, functions: Vec<GenericSymbolPath>) {
        self.reference_func_table.insert(id, functions);
    }

    pub fn get_reference_functions(&self, id: SymbolId) -> Option<Vec<GenericSymbolPath>> {
        self.reference_func_table.get(&id).cloned()
    }

    pub fn get_references(&self, id: SymbolId) -> Option<Vec<Token>> {
        self.reference_table.get(&id).cloned()
    }

    pub fn clear(&mut self) {
        // The scope arena must be reset before `Self::new` re-registers builtin
        // symbols (which intern their scopes), so the two tables stay in sync.
        scope::clear();
        self.clone_from(&Self::new());
    }

    fn unused_variables(&self) -> Vec<Rc<Symbol>> {
        self.symbol_table
            .values()
            .filter(|symbol| {
                matches!(symbol.kind, SymbolKind::Variable(_))
                    && self
                        .reference_table
                        .get(&symbol.id)
                        .is_none_or(|v| v.is_empty())
                    && !symbol.allow_unused
                    && !symbol.token.to_string().starts_with('_')
            })
            .cloned()
            .collect()
    }

    fn get_tests(&self, project_name: &str) -> Vec<(StrId, TestProperty)> {
        self.symbol_table
            .values()
            .filter(|s| s.namespace.to_string() == project_name)
            .filter_map(|symbol| match &symbol.kind {
                SymbolKind::Module(x) if x.test.is_some() => {
                    Some((symbol.token.text, x.test.clone().unwrap()))
                }
                SymbolKind::Test(x) => Some((symbol.token.text, x.clone())),
                _ => None,
            })
            .collect()
    }

    fn get_doc_tests(&self, project_name: &str) -> Vec<DocTestTarget> {
        self.symbol_table
            .values()
            .filter(|s| s.namespace.to_string() == project_name)
            .filter_map(|symbol| {
                if let SymbolKind::Module(ref module_prop) = symbol.kind {
                    let wavedrom_json = symbol.doc_comment.extract_wavedrom_test()?;
                    let ports = module_prop
                        .ports
                        .iter()
                        .map(|p| {
                            let prop = p.property();
                            let name = veryl_parser::resource_table::get_str_value(p.name())
                                .unwrap_or_default();
                            let dir = match prop.direction {
                                Direction::Input => "input",
                                Direction::Output => "output",
                                Direction::Inout => "inout",
                                _ => "unknown",
                            };
                            (name, dir.to_string())
                        })
                        .collect();
                    let path = symbol.token.source.get_path()?;
                    Some(DocTestTarget {
                        module_name: symbol.token.text,
                        wavedrom_json,
                        ports,
                        path,
                    })
                } else {
                    None
                }
            })
            .collect()
    }

    fn check_wavedrom(&self) -> Vec<AnalyzerError> {
        let mut ret = vec![];
        for symbol in self.symbol_table.values() {
            if let SymbolKind::Module(ref module_prop) = symbol.kind {
                let port_names: Vec<String> = module_prop
                    .ports
                    .iter()
                    .map(|p| {
                        veryl_parser::resource_table::get_str_value(p.name()).unwrap_or_default()
                    })
                    .collect();
                ret.extend(wavedrom::check_wavedrom(
                    &symbol.token,
                    symbol.doc_comment.extract_wavedrom_block(false),
                    symbol.doc_comment.extract_wavedrom_block(true),
                    &port_names,
                ));
            }
        }
        ret
    }
}

impl fmt::Display for SymbolTable {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        writeln!(f, "SymbolTable [")?;
        let mut symbol_width = 0;
        let mut namespace_width = 0;
        let mut reference_width = 0;
        let mut vec: Vec<_> = self.name_table.iter().collect();
        vec.sort_by(|x, y| format!("{}", x.0).cmp(&format!("{}", y.0)));
        for (k, v) in &vec {
            symbol_width = symbol_width.max(format!("{k}").len());
            for id in *v {
                let symbol = self.symbol_table.get(id).unwrap();
                namespace_width = namespace_width.max(format!("{}", symbol.namespace).len());
                reference_width = reference_width
                    .max(format!("{}", self.reference_table.get(id).map_or(0, |v| v.len())).len());
            }
        }
        for (k, v) in &vec {
            for id in *v {
                let symbol = self.symbol_table.get(id).unwrap();
                writeln!(
                    f,
                    "    {:symbol_width$} @ {:namespace_width$} {{ref: {:reference_width$}}}: {},",
                    k,
                    symbol.namespace,
                    self.reference_table.get(id).map_or(0, |v| v.len()),
                    symbol.kind,
                    symbol_width = symbol_width,
                    namespace_width = namespace_width,
                    reference_width = reference_width,
                )?;
            }
        }
        writeln!(f, "]")?;

        Ok(())
    }
}

/// Kind of recursion a symbol is being re-entered through, paired with its
/// `SymbolId` on `ResolveContext::visiting` to terminate cycles. Distinct
/// phases let the same symbol legitimately appear once per phase.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ResolvePhase {
    /// Following an alias (`alias module`/`interface`/`package`) to its target.
    Alias,
    /// Tracing a user-defined type to the scope holding its members.
    TypeTrace,
}

#[derive(Clone)]
struct ResolveContext<'a> {
    found: Option<&'a Rc<Symbol>>,
    last_found: Option<&'a Rc<Symbol>>,
    last_found_type: Option<SymbolId>,
    full_path: Vec<SymbolId>,
    /// Scope-tree cursor: the scope reference resolution searches from. Derived
    /// structurally (a symbol's `scope`/`inner_scope`) rather than by carrying a
    /// `Namespace`, which the cursor used to hold.
    scope: scope::ScopeId,
    /// Instance-side counterpart of `scope`: members are looked up in `scope`
    /// (where the base template's members physically live), but their emission
    /// namespace is reconstructed from `inst_scope`, which carries the mangled
    /// generic-instance prefix through navigation. This is the delegating view —
    /// members are not cloned per instance.
    inst_scope: scope::ScopeId,
    /// ifdef context of the cursor, kept alongside `scope` because it is not
    /// part of the scope's interned identity.
    define_context: DefineContext,
    generic_tables: GenericTables,
    /// Symbols currently being resolved through (alias expansion / type
    /// tracing). Re-entering a `(SymbolId, ResolvePhase)` already present is a
    /// cycle. Entries are pushed while descending and truncated back to the
    /// segment's base in the resolve loop, giving call-path (not monotonic)
    /// scope. Carried into nested resolves via `push`.
    visiting: SVec<(SymbolId, ResolvePhase)>,
    inner: bool,
    other_prj: bool,
    root_prj: bool,
    sv_member: bool,
    imported: bool,
    depth: usize,
}

impl ResolveContext<'_> {
    fn from_scope(scope: scope::ScopeId, define_context: DefineContext) -> Self {
        Self {
            found: None,
            last_found: None,
            last_found_type: None,
            full_path: vec![],
            scope,
            inst_scope: scope,
            define_context,
            generic_tables: GenericTables::default(),
            visiting: SVec::new(),
            inner: false,
            other_prj: false,
            root_prj: true,
            sv_member: false,
            imported: false,
            depth: 0,
        }
    }

    fn new(namespace: &Namespace) -> Self {
        Self::from_scope(
            scope::intern_namespace(namespace),
            namespace.define_context.clone(),
        )
    }

    fn push(&self) -> Self {
        // A nested resolve does not inherit the instance context: `inst_scope`
        // starts from the (base-side) cursor, scoped to a single resolve call.
        let mut ret = Self::from_scope(self.scope, self.define_context.clone());
        ret.generic_tables = self.generic_tables.clone();
        ret.visiting = self.visiting.clone();
        ret.depth = self.depth + 1;
        ret
    }

    /// Moves the cursor to `scope` under `define_context`. These jumps (type
    /// tracing, name-as-namespace) do not preserve a generic-instance context, so
    /// the shadow cursor follows `scope` directly.
    fn set_namespace(&mut self, scope: scope::ScopeId, define_context: DefineContext) {
        self.scope = scope;
        self.inst_scope = scope;
        self.define_context = define_context;
    }

    /// Moves the cursor into a symbol's inner scope (where its members live).
    fn set_inner(&mut self, symbol: &Symbol) {
        let base_inner = scope::inner_scope(symbol.scope, symbol.token.text);
        // Shadow cursor: rebase onto the instance-side cursor only when the symbol
        // is a direct member of the delegated base scope (it really lives in the
        // instance's template). Symbols reached from elsewhere (e.g. imports) keep
        // their own home; only the base segment is renamed.
        self.inst_scope = if scope::generic_delegation(self.inst_scope) == Some(symbol.scope) {
            scope::register_generic_child(self.inst_scope, symbol.token.text, base_inner)
        } else {
            base_inner
        };
        self.scope = base_inner;
        self.define_context = symbol.namespace.define_context.clone();
    }

    /// Reconstructs the cursor namespace from the scope tree on demand. Used by
    /// the few consumers that still need a `Namespace` value (import expansion,
    /// synthesized SystemVerilog members, trace logging).
    fn namespace(&self) -> Namespace {
        scope::namespace(self.scope, &self.define_context)
    }

    fn indent(&self) -> String {
        "  ".repeat(self.depth)
    }
}

const DEFINED_NAMESPACES: [&str; 5] = ["$sv", "$define", "$std", "$tb", "$comp"];

// Refer IEEE Std 1800-2023 Table B.1 - Reserved keywords
// This list must be sorted to enable binary search
const SYSTEMVERILOG_KEYWORDS: [&str; 248] = [
    "accept_on",
    "alias",
    "always",
    "always_comb",
    "always_ff",
    "always_latch",
    "and",
    "assert",
    "assign",
    "assume",
    "automatic",
    "before",
    "begin",
    "bind",
    "bins",
    "binsof",
    "bit",
    "break",
    "buf",
    "bufif0",
    "bufif1",
    "byte",
    "case",
    "casex",
    "casez",
    "cell",
    "chandle",
    "checker",
    "class",
    "clocking",
    "cmos",
    "config",
    "const",
    "constraint",
    "context",
    "continue",
    "cover",
    "covergroup",
    "coverpoint",
    "cross",
    "deassign",
    "default",
    "defparam",
    "design",
    "disable",
    "dist",
    "do",
    "edge",
    "else",
    "end",
    "endcase",
    "endchecker",
    "endclass",
    "endclocking",
    "endconfig",
    "endfunction",
    "endgenerate",
    "endgroup",
    "endinterface",
    "endmodule",
    "endpackage",
    "endprimitive",
    "endprogram",
    "endproperty",
    "endspecify",
    "endsequence",
    "endtable",
    "endtask",
    "enum",
    "event",
    "eventually",
    "expect",
    "export",
    "extends",
    "extern",
    "final",
    "first_match",
    "for",
    "force",
    "foreach",
    "forever",
    "fork",
    "forkjoin",
    "function",
    "generate",
    "genvar",
    "global",
    "highz0",
    "highz1",
    "if",
    "iff",
    "ifnone",
    "ignore_bins",
    "illegal_bins",
    "implements",
    "implies",
    "import",
    "incdir",
    "include",
    "initial",
    "inout",
    "input",
    "inside",
    "instance",
    "int",
    "integer",
    "interconnect",
    "interface",
    "intersect",
    "join",
    "join_any",
    "join_none",
    "large",
    "let",
    "liblist",
    "library",
    "local",
    "localparam",
    "logic",
    "longint",
    "macromodule",
    "matches",
    "medium",
    "modport",
    "module",
    "nand",
    "negedge",
    "nettype",
    "new",
    "nexttime",
    "nmos",
    "nor",
    "noshowcancelled",
    "not",
    "notif0",
    "notif1",
    "null",
    "or",
    "output",
    "package",
    "packed",
    "parameter",
    "pmos",
    "posedge",
    "primitive",
    "priority",
    "program",
    "property",
    "protected",
    "pull0",
    "pull1",
    "pulldown",
    "pullup",
    "pulsestyle_ondetect",
    "pulsestyle_onevent",
    "pure",
    "rand",
    "randc",
    "randcase",
    "randsequence",
    "rcmos",
    "real",
    "realtime",
    "ref",
    "reg",
    "reject_on",
    "release",
    "repeat",
    "restrict",
    "return",
    "rnmos",
    "rpmos",
    "rtran",
    "rtranif0",
    "rtranif1",
    "s_always",
    "s_eventually",
    "s_nexttime",
    "s_until",
    "s_until_with",
    "scalared",
    "sequence",
    "shortint",
    "shortreal",
    "showcancelled",
    "signed",
    "small",
    "soft",
    "solve",
    "specify",
    "specparam",
    "static",
    "string",
    "strong",
    "strong0",
    "strong1",
    "struct",
    "super",
    "supply0",
    "supply1",
    "sync_accept_on",
    "sync_reject_on",
    "table",
    "tagged",
    "task",
    "this",
    "throughout",
    "time",
    "timeprecision",
    "timeunit",
    "tran",
    "tranif0",
    "tranif1",
    "tri",
    "tri0",
    "tri1",
    "triand",
    "trior",
    "trireg",
    "type",
    "typedef",
    "union",
    "unique",
    "unique0",
    "unsigned",
    "until",
    "until_with",
    "untyped",
    "use",
    "uwire",
    "var",
    "vectored",
    "virtual",
    "void",
    "wait",
    "wait_order",
    "wand",
    "weak",
    "weak0",
    "weak1",
    "while",
    "wildcard",
    "wire",
    "with",
    "within",
    "wor",
    "xnor",
    "xor",
];

pub fn is_sv_keyword(s: &str) -> bool {
    SYSTEMVERILOG_KEYWORDS.binary_search(&s).is_ok()
}

thread_local!(static SYMBOL_TABLE: RefCell<SymbolTable> = RefCell::new(SymbolTable::new()));
// Resolve caches are keyed by the resolution start (scope + ifdef context)
// rather than a materialized namespace, so a reference's scope is enough to hit
// the cache without reconstructing its namespace path.
type ResolveCacheKey = (SymbolPath, scope::ScopeId, DefineContext);
thread_local!(static SYMBOL_CACHE: RefCell<HashMap<ResolveCacheKey, Rc<ResolveResult>>> = RefCell::new(HashMap::default()));

// Cache for get_namespace_generic_map; its result only depends on the symbol
// table state, so it is invalidated together with SYMBOL_CACHE.
type NamespaceGenericMap = Option<Rc<Vec<GenericMap>>>;
thread_local!(static NS_GENERIC_MAP_CACHE: RefCell<HashMap<(scope::ScopeId, DefineContext), NamespaceGenericMap>> = RefCell::new(HashMap::default()));

// Cache for resolve failures. A new symbol can turn a cached NotFound into a
// successful resolution, so `insert` invalidates this cache even while cache
// clear is suppressed.
thread_local!(static SYMBOL_ERR_CACHE: RefCell<HashMap<ResolveCacheKey, ResolveError>> = RefCell::new(HashMap::default()));

// Cache for the structural walk of `resolve_generic_structural`, whose `None`
// falls back to the mangled name. Unused while cache clear is suppressed: an
// instance's affiliations change meanwhile without clearing it.
type StructuralCache =
    HashMap<(scope::ScopeId, DefineContext), HashMap<GenericSymbolPath, Option<Rc<ResolveResult>>>>;
thread_local!(static STRUCTURAL_CACHE: RefCell<StructuralCache> = RefCell::new(HashMap::default()));

// Structural identity index for generic instances. An instance is keyed by its
// enclosing scope, its base template symbol, and its argument signature instead
// of the mangled string `__Foo__8`. The enclosing scope distinguishes nested
// instances of the same `base::<args>` living under different parent instances
// (e.g. `Func::<1>` in `PkgB::<PkgA::<1>>` vs `PkgB::<PkgA::<2>>`), which the
// mangled identity encodes via the namespace. Built during `insert_generic_instance`
// (instances are never restored from fragments — they are post-pass1, outside the
// pass1 capture window — so the index is complete on cold and warm builds) and
// queried by `resolve_generic_structural` to reach an instance without resolving
// its mangled name.
type GenericInstanceKey = (scope::ScopeId, SymbolId, Vec<SymbolPath>);
thread_local!(static GENERIC_INSTANCE_INDEX: RefCell<HashMap<GenericInstanceKey, SymbolId>> = RefCell::new(HashMap::default()));

pub(crate) fn generic_instance_count() -> usize {
    GENERIC_INSTANCE_INDEX.with(|index| index.borrow().len())
}

fn generic_instance_key(
    enclosing: scope::ScopeId,
    base: SymbolId,
    arguments: &[GenericSymbolPath],
) -> GenericInstanceKey {
    (
        enclosing,
        base,
        arguments.iter().map(|a| a.mangled_path()).collect(),
    )
}

/// Registers a generic instance under its structural identity key, asserting the
/// key is injective: no two distinct instances may share
/// `(enclosing_scope, base, args)`.
pub fn index_generic_instance(
    enclosing: scope::ScopeId,
    base: SymbolId,
    arguments: &[GenericSymbolPath],
    instance: SymbolId,
) {
    let key = generic_instance_key(enclosing, base, arguments);
    GENERIC_INSTANCE_INDEX.with(|f| {
        let mut index = f.borrow_mut();
        if let Some(prev) = index.get(&key) {
            debug_assert_eq!(
                *prev, instance,
                "structural generic-instance key collides with a distinct instance"
            );
        }
        index.insert(key, instance);
    });
}

fn clear_resolve_caches() {
    SYMBOL_CACHE.with(|f| f.borrow_mut().clear());
    SYMBOL_ERR_CACHE.with(|f| f.borrow_mut().clear());
    NS_GENERIC_MAP_CACHE.with(|f| f.borrow_mut().clear());
    STRUCTURAL_CACHE.with(|f| f.borrow_mut().clear());
}

/// Suppress resolve-cache invalidation for bulk mutations that modify symbol
/// metadata without affecting name resolution results. Must be paired with
/// `resume_cache_clear`. `insert` still invalidates the caches.
pub fn suppress_cache_clear() {
    STRUCTURAL_CACHE.with(|f| f.borrow_mut().clear());
    SYMBOL_TABLE.with(|f| f.borrow_mut().suppress_cache_clear = true);
}

/// Resume resolve-cache invalidation after `suppress_cache_clear`.
pub fn resume_cache_clear() {
    SYMBOL_TABLE.with(|f| f.borrow_mut().suppress_cache_clear = false);
}

fn clear_cache() {
    let suppress = SYMBOL_TABLE.with(|f| f.borrow().suppress_cache_clear);
    if !suppress {
        clear_resolve_caches();
    }
}

pub fn insert(token: &Token, symbol: Symbol) -> Option<SymbolId> {
    let ret = SYMBOL_TABLE.with(|f| f.borrow_mut().insert(token, symbol));
    if ret.is_some() {
        clear_resolve_caches();
    }
    ret
}

pub fn insert_sv_member(token: &Token, symbol: Symbol) {
    let ret = SYMBOL_TABLE.with(|f| f.borrow_mut().insert_sv_member(token, symbol));
    if ret.is_some() {
        clear_resolve_caches();
    }
}

pub fn get(id: SymbolId) -> Option<Symbol> {
    SYMBOL_TABLE.with(|f| f.borrow().get(id))
}

pub fn get_shared(id: SymbolId) -> Option<Rc<Symbol>> {
    SYMBOL_TABLE.with(|table| table.borrow().symbol_table.get(&id).cloned())
}

/// The declarations whose guards a modport member is subject to, outermost
/// first. `..same`/`..converse` can chain, so `generated_from` is followed to
/// the end.
fn collect_guard_sources(member: &Symbol, get: impl Fn(SymbolId) -> Option<Symbol>) -> Vec<Symbol> {
    let mut ret = Vec::new();
    let mut visited = Vec::new();
    let mut current = Some(member.clone());

    while let Some(member) = current {
        if visited.contains(&member.id) {
            break;
        }
        visited.push(member.id);

        let (target, generated_from) = match member.kind {
            SymbolKind::ModportVariableMember(ref x) => (x.variable, x.generated_from),
            SymbolKind::ModportFunctionMember(ref x) => (x.function, x.generated_from),
            _ => break,
        };
        ret.push(member);
        ret.extend(get(target));
        current = generated_from.and_then(&get);
    }

    ret
}

/// The conditions a modport member must be emitted under, outermost first.
pub fn modport_member_conditions(member: &Symbol) -> Vec<IfdefCondition> {
    let mut ret: Vec<IfdefCondition> = Vec::new();
    for source in collect_guard_sources(member, get) {
        for condition in attribute_table::ifdef_conditions(&source.token) {
            if !ret.contains(&condition) {
                ret.push(condition);
            }
        }
    }
    ret
}

pub fn get_rc(id: SymbolId) -> Option<Rc<Symbol>> {
    SYMBOL_TABLE.with(|f| f.borrow().get_rc(id))
}

pub fn update(symbol: Symbol) {
    clear_resolve_caches();
    SYMBOL_TABLE.with(|f| f.borrow_mut().update(symbol))
}

pub fn resolve<T: Into<SymbolPathNamespace>>(path: T) -> Result<Rc<ResolveResult>, ResolveError> {
    let path: SymbolPathNamespace = path.into();
    let scope = path.2.unwrap_or_else(|| scope::intern_namespace(&path.1));
    let define_context = path.1.define_context.clone();
    let key: ResolveCacheKey = (path.0, scope, define_context.clone());

    if let Some(x) = SYMBOL_CACHE.with(|f| f.borrow().get(&key).cloned()) {
        Ok(x)
    } else if let Some(e) = SYMBOL_ERR_CACHE.with(|f| f.borrow().get(&key).cloned()) {
        Err(e)
    } else {
        match SYMBOL_TABLE.with(|f| {
            f.borrow().resolve(
                &key.0,
                &[],
                ResolveContext::from_scope(scope, define_context),
            )
        }) {
            Ok(x) => {
                let x = Rc::new(x);
                SYMBOL_CACHE.with(|f| f.borrow_mut().insert(key, Rc::clone(&x)));
                Ok(x)
            }
            Err(e) => {
                SYMBOL_ERR_CACHE.with(|f| f.borrow_mut().insert(key, e.clone()));
                Err(e)
            }
        }
    }
}

/// How a structural generic resolution is rooted: at an explicit scope, or at a
/// token or namespace it is derived from. Mirrors the general [`resolve`]
/// accepting an `Into<SymbolPathNamespace>`.
pub enum StructuralRoot {
    Scope(scope::ScopeId, DefineContext),
    Token(resource_table::TokenId),
}

impl From<(scope::ScopeId, DefineContext)> for StructuralRoot {
    fn from((scope, define_context): (scope::ScopeId, DefineContext)) -> Self {
        StructuralRoot::Scope(scope, define_context)
    }
}

impl From<resource_table::TokenId> for StructuralRoot {
    fn from(token: resource_table::TokenId) -> Self {
        StructuralRoot::Token(token)
    }
}

impl From<&Namespace> for StructuralRoot {
    fn from(namespace: &Namespace) -> Self {
        StructuralRoot::Scope(
            scope::intern_namespace(namespace),
            namespace.define_context.clone(),
        )
    }
}

impl StructuralRoot {
    /// The scope (and ifdef context) the structural walk starts from, if known.
    fn structural_scope(&self) -> Option<(scope::ScopeId, DefineContext)> {
        match self {
            StructuralRoot::Scope(scope, define_context) => Some((*scope, define_context.clone())),
            StructuralRoot::Token(token) => scope::token_scope(*token),
        }
    }

    /// The mangled-name path the structural walk falls back to when it declines.
    fn fallback_path(&self, path: SymbolPath) -> SymbolPathNamespace {
        match self {
            StructuralRoot::Scope(scope, define_context) => {
                SymbolPathNamespace::from_scope(path, *scope, define_context.clone())
            }
            StructuralRoot::Token(token) => SymbolPathNamespace::from_token(path, *token),
        }
    }
}

/// Resolve a generic instance path structurally — navigating generic segments
/// through the scope-tree index instead of a mangled name — rooted at a scope,
/// token, or namespace. Falls back to the mangled resolution for the paths the
/// structural walk does not model (synthesized SystemVerilog members). General
/// resolve sites pass arbitrary (possibly non-generic or already-mangled) paths;
/// a degenerate path keeps the mangled behaviour (e.g. double-mangle → not found)
/// these sites' diagnostics rely on.
pub fn resolve_generic_structural(
    path: &GenericSymbolPath,
    root: impl Into<StructuralRoot>,
) -> Result<Rc<ResolveResult>, ResolveError> {
    let root = root.into();
    let structural = root.structural_scope().and_then(|(scope, define_context)| {
        let walk = |define_context| {
            SYMBOL_TABLE.with(|f| {
                f.borrow()
                    .resolve_generic_structural(path, scope, define_context)
                    .map(Rc::new)
            })
        };
        if SYMBOL_TABLE.with(|f| f.borrow().suppress_cache_clear) {
            return walk(define_context);
        }
        let start = (scope, define_context);
        let cached =
            STRUCTURAL_CACHE.with(|f| f.borrow().get(&start).and_then(|x| x.get(path).cloned()));
        if let Some(cached) = cached {
            return cached;
        }
        let ret = walk(start.1.clone());
        STRUCTURAL_CACHE.with(|f| {
            f.borrow_mut()
                .entry(start)
                .or_default()
                .insert(path.clone(), ret.clone());
        });
        ret
    });
    match structural {
        Some(structural) => Ok(structural),
        None => resolve(root.fallback_path(path.mangled_path())),
    }
}

/// Resolve the symbol at depth `i` of `path` — segment `i` taken as a template
/// (its arguments ignored), reached by navigating the prefix `[0..i)` through the
/// instance index, never constructing a mangled prefix name. The structural
/// replacement for the `resolve(path.base_path(i), ..)` idiom: `base_path(i)`
/// mangled the prefix and dropped segment `i`'s arguments, which this reproduces
/// by slicing to `[0..=i]` and clearing the last segment's arguments.
pub fn resolve_base_path(
    path: &GenericSymbolPath,
    i: usize,
    root: impl Into<StructuralRoot>,
) -> Result<Rc<ResolveResult>, ResolveError> {
    let mut sliced = path.slice(i);
    if let Some(last) = sliced.paths.last_mut() {
        last.arguments.clear();
    }
    resolve_generic_structural(&sliced, root)
}

/// Resolve the symbol that `namespace` points to (its deepest segment resolved
/// in the enclosing namespace).
pub fn get_namespace_symbol(namespace: &Namespace) -> Option<std::rc::Rc<Symbol>> {
    let mut namespace = namespace.clone();
    namespace.strip_anonymous_path();

    if let Some(path) = namespace.pop()
        && namespace.depth() >= 1
    {
        resolve((path, &namespace)).map(|x| x.found.clone()).ok()
    } else {
        None
    }
}

pub fn get_generic_instance_owners() -> Vec<Symbol> {
    SYMBOL_TABLE.with(|f| f.borrow().get_generic_instance_owners())
}

pub fn get_all() -> Vec<Symbol> {
    SYMBOL_TABLE.with(|f| f.borrow().get_all())
}

/// The symbols satisfying `f`, shared with the table: what is updated
/// after leaves them as they were taken.
pub fn get_filtered(f: impl Fn(&Symbol) -> bool) -> Vec<Rc<Symbol>> {
    SYMBOL_TABLE.with(|t| t.borrow().get_filtered(f))
}

pub fn get_test_files(prj: &Namespace) -> HashSet<PathId> {
    SYMBOL_TABLE.with(|f| f.borrow().get_test_files(prj))
}

pub fn dump() -> String {
    SYMBOL_TABLE.with(|f| f.borrow().dump())
}

pub fn drop(file_path: PathId, prj: Option<StrId>) {
    clear_resolve_caches();
    SYMBOL_TABLE.with(|f| f.borrow_mut().drop(file_path, prj))
}

pub fn add_reference(target: SymbolId, token: &Token) {
    SYMBOL_TABLE.with(|f| f.borrow_mut().add_reference(target, token))
}

pub fn add_generic_instance(target: SymbolId, instance: SymbolId) {
    clear_cache();
    SYMBOL_TABLE.with(|f| f.borrow_mut().add_generic_instance(target, instance))
}

pub fn update_generic_instance_affiliation(target: SymbolId, instance: &Symbol) {
    clear_cache();
    SYMBOL_TABLE.with(|f| {
        f.borrow_mut()
            .update_generic_instance_affiliation(target, instance)
    })
}

pub fn add_import(import: Import) {
    clear_resolve_caches();
    SYMBOL_TABLE.with(|f| f.borrow_mut().add_import(import))
}

pub fn apply_import(scope: PostPass1Scope) {
    clear_resolve_caches();
    SYMBOL_TABLE.with(|f| f.borrow_mut().apply_import(scope));
}

fn import_tokens_by_scope<'a>(
    imports: impl IntoIterator<Item = &'a Import>,
) -> HashMap<scope::ScopeId, HashSet<TokenId>> {
    let mut by_scope = HashMap::<_, HashSet<_>>::default();
    for import in imports {
        let target = scope::intern_namespace(&import.namespace);
        by_scope
            .entry(target)
            .or_default()
            .insert(import.path.0.range.beg.id);
    }
    by_scope
}

/// Removes the resolved bindings of these import statements.
pub fn remove_imports<'a>(imports: impl IntoIterator<Item = &'a Import>) {
    clear_resolve_caches();
    scope::remove_imports(&import_tokens_by_scope(imports));
}

/// Rebinds a batch of imports after declarations have been replaced.
pub fn reapply_imports(imports: Vec<&Import>) {
    let by_scope = import_tokens_by_scope(imports.iter().copied());
    clear_resolve_caches();
    scope::remove_imports(&by_scope);
    SYMBOL_TABLE.with(|table| table.borrow_mut().reapply_imports(&imports, &by_scope));
}

pub fn export_imports_since(watermark: PendingWatermark) -> Vec<Import> {
    SYMBOL_TABLE.with(|table| table.borrow().import_list[watermark.import..].to_vec())
}

pub fn resolve_interfaces(scope: PostPass1Scope) -> Vec<AnalyzerError> {
    clear_resolve_caches();
    SYMBOL_TABLE.with(|f| f.borrow_mut().resolve_interfaces(scope))
}

pub fn add_bind(bind: Bind) {
    clear_resolve_caches();
    SYMBOL_TABLE.with(|f| f.borrow_mut().add_bind(bind))
}

pub fn apply_bind(scope: PostPass1Scope) -> Vec<AnalyzerError> {
    clear_resolve_caches();
    SYMBOL_TABLE.with(|f| f.borrow_mut().apply_bind(scope))
}

pub fn add_msb(msb: Msb) {
    SYMBOL_TABLE.with(|f| f.borrow_mut().add_msb(msb))
}

pub fn apply_msb(scope: PostPass1Scope) -> Vec<AnalyzerError> {
    let msb_list = SYMBOL_TABLE.with(|f| f.borrow_mut().get_msb(scope));
    check_msb(msb_list)
}

pub fn add_connect(connect: Connect) {
    SYMBOL_TABLE.with(|f| f.borrow_mut().add_connect(connect))
}

pub fn apply_connect(scope: PostPass1Scope) -> Vec<AnalyzerError> {
    let connect_list = SYMBOL_TABLE.with(|f| f.borrow_mut().get_connect(scope));
    check_connect(connect_list)
}

pub fn resolve_user_defined(scope: PostPass1Scope) {
    clear_resolve_caches();
    let resolved = SYMBOL_TABLE.with(|f| f.borrow().resolve_user_defined(scope));
    SYMBOL_TABLE.with(|f| f.borrow_mut().set_user_defined(resolved));
}

pub fn resolve_function(scope: PostPass1Scope) -> Vec<AnalyzerError> {
    // Side effects propagate from callees, which the rest may find among
    // the exported functions; the exported ones call no others.
    let effects = get_filtered(|x| {
        matches!(x.kind, SymbolKind::Function(_))
            && (scope != PostPass1Scope::Export || scope.includes_symbol(x))
    });
    function::resolve_function(&effects, |x| scope.includes_symbol(x))
}

pub fn resolve_enum(scope: PostPass1Scope) -> Vec<AnalyzerError> {
    let list = get_filtered(|x| matches!(x.kind, SymbolKind::Enum(_)) && scope.includes_symbol(x));
    r#enum::resolve_enum(&list)
}

pub fn add_project_local(prj: StrId, from: StrId, to: StrId) {
    clear_resolve_caches();
    SYMBOL_TABLE.with(|f| f.borrow_mut().add_project_local(prj, from, to))
}

pub fn add_reference_functions(id: SymbolId, functions: Vec<GenericSymbolPath>) {
    clear_resolve_caches();
    SYMBOL_TABLE.with(|f| f.borrow_mut().add_reference_functions(id, functions))
}

pub fn get_reference_functions(id: SymbolId) -> Option<Vec<GenericSymbolPath>> {
    SYMBOL_TABLE.with(|f| f.borrow().get_reference_functions(id))
}

pub fn get_references(id: SymbolId) -> Option<Vec<Token>> {
    SYMBOL_TABLE.with(|f| f.borrow().get_references(id))
}

/// The callback runs with the symbol table borrowed and must not mutate it.
pub fn for_each_symbol_with_references(mut visit: impl FnMut(&Symbol, &[Token])) {
    SYMBOL_TABLE.with(|table| {
        let table = table.borrow();
        for (id, symbol) in &table.symbol_table {
            let references = table.reference_table.get(id).map_or(&[][..], Vec::as_slice);
            visit(symbol, references);
        }
    });
}

/// See [`SymbolTable::pending_watermark`].
pub fn pending_watermark() -> PendingWatermark {
    SYMBOL_TABLE.with(|f| f.borrow().pending_watermark())
}

/// See [`SymbolTable::export_fragment`].
pub fn export_fragment(
    symbol_window_start: usize,
    symbol_window_end: usize,
    watermark: &PendingWatermark,
) -> SymbolTableFragment {
    SYMBOL_TABLE.with(|f| {
        f.borrow()
            .export_fragment(symbol_window_start, symbol_window_end, watermark)
    })
}

/// See [`SymbolTable::restore_fragment`].
pub fn restore_fragment(fragment: SymbolTableFragment) -> Result<(), Box<Symbol>> {
    let ret = SYMBOL_TABLE.with(|f| f.borrow_mut().restore_fragment(fragment));
    clear_resolve_caches();
    ret
}

pub fn is_active(define_context: &DefineContext) -> bool {
    SYMBOL_TABLE.with(|f| define_context.is_active(&f.borrow().defines))
}

/// Sets the defines that pick the active variant of an ifdef-ed declaration.
pub fn set_defines(defines: &HashSet<StrId>) {
    let changed = SYMBOL_TABLE.with(|f| {
        let mut table = f.borrow_mut();
        let changed = table.defines != *defines;
        if changed {
            table.defines = defines.clone();
        }
        changed
    });
    if changed {
        clear_resolve_caches();
    }
}

pub fn clear() {
    clear_resolve_caches();
    GENERIC_INSTANCE_INDEX.with(|f| f.borrow_mut().clear());
    SYMBOL_TABLE.with(|f| f.borrow_mut().clear())
}

pub fn check_unused_variable() -> Vec<AnalyzerError> {
    // Collected before resolving, since `resolve` borrows the table again.
    let unused = SYMBOL_TABLE.with(|f| f.borrow().unused_variables());
    unused
        .iter()
        .map(|symbol| {
            let name = symbol.token.to_string();
            AnalyzerError::unused_variable(
                &name,
                unused_variable_rename(&name, &symbol.namespace),
                &symbol.token.into(),
            )
        })
        .collect()
}

/// The `_`-prefixed name for an unused variable, or `None` when that name is
/// already visible from the declaring scope and renaming would capture
/// references to the existing symbol.
fn unused_variable_rename(name: &str, namespace: &Namespace) -> Option<String> {
    let renamed = format!("_{}", name.strip_prefix("r#").unwrap_or(name));
    let path = SymbolPath::new(&[resource_table::insert_str(&renamed)]);
    resolve((&path, namespace)).is_err().then_some(renamed)
}

pub fn get_tests(project_name: &str) -> Vec<(StrId, TestProperty)> {
    SYMBOL_TABLE.with(|f| f.borrow().get_tests(project_name))
}

pub fn get_doc_tests(project_name: &str) -> Vec<DocTestTarget> {
    SYMBOL_TABLE.with(|f| f.borrow().get_doc_tests(project_name))
}

pub fn check_wavedrom() -> Vec<AnalyzerError> {
    SYMBOL_TABLE.with(|f| f.borrow().check_wavedrom())
}

#[cfg(test)]
mod tests {
    use crate::namespace::Namespace;
    use crate::symbol::SymbolKind;
    use crate::symbol_path::GenericSymbolPath;
    use crate::symbol_table::{ResolveError, ResolveResult, SymbolPath};
    use crate::{Analyzer, symbol_table};
    use veryl_metadata::Metadata;
    use veryl_parser::veryl_token::Token;
    use veryl_parser::{Parser, resource_table};

    const CODE: &str = r##"
    module ModuleA #(
        param paramA: u32 = 1,
        param paramB: PackageA::StructA = 1,
    ) (
        portA: input logic<10>,
        portB: modport InterfaceA::modportA,
    ) {
        const localA: u32 = 1;
        const localB: PackageA::StructA = 1;

        type TypeA = PackageA::StructA;

        var memberA: logic;
        var memberB: PackageA::StructA;
        var memberC: TypeA;
        var memberD: $sv::SvTypeA;
        var memberE: PackageA::UnionA;
        var memberF: $define::DefineTypeA;
        var memberG: $define::DefinePkgA::DefineTypeA;

        inst instA: InterfaceA;
    }

    interface InterfaceA #(
        param paramA: u32 = 1,
        param paramB: PackageA::StructA = 1,
    ) {
        const localA: u32 = 1;
        const localB: PackageA::StructA = 1;

        type TypeA = PackageA::StructA;

        var memberA: logic;
        var memberB: PackageA::StructA;
        var memberC: TypeA;

        modport modportA {
            memberA: input,
            memberB: output,
            memberC: output,
        }
    }

    package PackageA {
        const localA: u32 = 1;

        struct StructA {
            memberA: logic,
            memberB: StructB,
        }

        struct StructB {
            memberA: logic,
        }

        enum EnumA: logic<2> {
            memberA,
        }

        union UnionA {
            memberA: logic<2>,
            memberB: EnumA,
        }
    }
    "##;

    fn parse() {
        let metadata = Metadata::create_default("prj").unwrap();
        let parser = Parser::parse(CODE, &"").unwrap();
        let analyzer = Analyzer::new(&metadata);
        analyzer.analyze_pass1("prj", &parser.veryl);
    }

    #[track_caller]
    fn check_found(result: Result<std::rc::Rc<ResolveResult>, ResolveError>, expect: &str) {
        assert_eq!(format!("{}", result.unwrap().found.namespace), expect);
    }

    #[track_caller]
    fn check_not_found(result: Result<std::rc::Rc<ResolveResult>, ResolveError>) {
        assert!(result.is_err());
    }

    fn create_path(paths: &[&str]) -> SymbolPath {
        let mut ret = SymbolPath::default();

        for path in paths {
            ret.push(resource_table::insert_str(path));
        }

        ret
    }

    fn create_namespace(paths: &[&str]) -> Namespace {
        // The fixture is analyzed under project "prj", so anchor queries at that
        // project root, matching the namespace pass1 builds for its symbols.
        let mut ret = Namespace::new();
        ret.push(resource_table::insert_str("prj"));

        for path in paths {
            ret.push(resource_table::insert_str(path));
        }

        ret
    }

    fn resolve(
        paths: &[&str],
        namespace: &[&str],
    ) -> Result<std::rc::Rc<ResolveResult>, ResolveError> {
        let path = create_path(paths);
        let namespace = create_namespace(namespace);
        symbol_table::resolve((&path, &namespace))
    }

    #[test]
    fn module() {
        parse();

        let symbol = resolve(&["ModuleA"], &[]);
        check_found(symbol, "prj");

        let symbol = resolve(&["ModuleA"], &["ModuleA"]);
        check_found(symbol, "prj");

        let symbol = resolve(&["ModuleA"], &["InterfaceA"]);
        check_found(symbol, "prj");

        let symbol = resolve(&["ModuleA"], &["PackageA"]);
        check_found(symbol, "prj");
    }

    #[test]
    fn interface() {
        parse();

        let symbol = resolve(&["InterfaceA"], &[]);
        check_found(symbol, "prj");

        let symbol = resolve(&["InterfaceA"], &["ModuleA"]);
        check_found(symbol, "prj");

        let symbol = resolve(&["InterfaceA"], &["InterfaceA"]);
        check_found(symbol, "prj");

        let symbol = resolve(&["InterfaceA"], &["PackageA"]);
        check_found(symbol, "prj");
    }

    #[test]
    fn package() {
        parse();

        let symbol = resolve(&["PackageA"], &[]);
        check_found(symbol, "prj");

        let symbol = resolve(&["InterfaceA"], &["ModuleA"]);
        check_found(symbol, "prj");

        let symbol = resolve(&["InterfaceA"], &["InterfaceA"]);
        check_found(symbol, "prj");

        let symbol = resolve(&["InterfaceA"], &["PackageA"]);
        check_found(symbol, "prj");
    }

    #[test]
    fn param() {
        parse();

        let symbol = resolve(&["paramA"], &[]);
        check_not_found(symbol);

        let symbol = resolve(&["paramA"], &["ModuleA"]);
        check_found(symbol, "prj::ModuleA");

        let symbol = resolve(&["paramA"], &["InterfaceA"]);
        check_found(symbol, "prj::InterfaceA");

        let symbol = resolve(&["paramA"], &["PackageA"]);
        check_not_found(symbol);

        let symbol = resolve(&["paramB", "memberB"], &["ModuleA"]);
        check_found(symbol, "prj::PackageA::StructA");

        let symbol = resolve(&["paramB", "memberB"], &["InterfaceA"]);
        check_found(symbol, "prj::PackageA::StructA");

        let symbol = resolve(&["paramB", "memberB", "memberA"], &["ModuleA"]);
        check_found(symbol, "prj::PackageA::StructB");

        let symbol = resolve(&["paramB", "memberB", "memberA"], &["InterfaceA"]);
        check_found(symbol, "prj::PackageA::StructB");
    }

    #[test]
    fn local() {
        parse();

        let symbol = resolve(&["localA"], &[]);
        check_not_found(symbol);

        let symbol = resolve(&["localA"], &["ModuleA"]);
        check_found(symbol, "prj::ModuleA");

        let symbol = resolve(&["localA"], &["InterfaceA"]);
        check_found(symbol, "prj::InterfaceA");

        let symbol = resolve(&["localA"], &["PackageA"]);
        check_found(symbol, "prj::PackageA");

        let symbol = resolve(&["localB", "memberB"], &["ModuleA"]);
        check_found(symbol, "prj::PackageA::StructA");

        let symbol = resolve(&["localB", "memberB"], &["InterfaceA"]);
        check_found(symbol, "prj::PackageA::StructA");

        let symbol = resolve(&["localB", "memberB", "memberA"], &["ModuleA"]);
        check_found(symbol, "prj::PackageA::StructB");

        let symbol = resolve(&["localB", "memberB", "memberA"], &["InterfaceA"]);
        check_found(symbol, "prj::PackageA::StructB");
    }

    #[test]
    fn port() {
        parse();

        let symbol = resolve(&["portA"], &[]);
        check_not_found(symbol);

        let symbol = resolve(&["portA"], &["ModuleA"]);
        check_found(symbol, "prj::ModuleA");

        let symbol = resolve(&["portA"], &["InterfaceA"]);
        check_not_found(symbol);

        let symbol = resolve(&["portA"], &["PackageA"]);
        check_not_found(symbol);
    }

    #[test]
    fn variable() {
        parse();

        let symbol = resolve(&["memberA"], &[]);
        check_not_found(symbol);

        let symbol = resolve(&["memberA"], &["ModuleA"]);
        check_found(symbol, "prj::ModuleA");

        let symbol = resolve(&["memberA"], &["InterfaceA"]);
        check_found(symbol, "prj::InterfaceA");

        let symbol = resolve(&["memberA"], &["PackageA"]);
        check_not_found(symbol);
    }

    #[test]
    fn r#struct() {
        parse();

        let symbol = resolve(&["StructA"], &[]);
        check_not_found(symbol);

        let symbol = resolve(&["StructA"], &["ModuleA"]);
        check_not_found(symbol);

        let symbol = resolve(&["StructA"], &["InterfaceA"]);
        check_not_found(symbol);

        let symbol = resolve(&["StructA"], &["PackageA"]);
        check_found(symbol, "prj::PackageA");
    }

    #[test]
    fn struct_member() {
        parse();

        let symbol = resolve(&["memberA"], &[]);
        check_not_found(symbol);

        let symbol = resolve(&["memberA"], &["PackageA", "StructA"]);
        check_found(symbol, "prj::PackageA::StructA");

        let symbol = resolve(&["memberB", "memberA"], &["ModuleA"]);
        check_found(symbol, "prj::PackageA::StructA");

        let symbol = resolve(&["memberB", "memberX"], &["ModuleA"]);
        check_not_found(symbol);
    }

    #[test]
    fn r#enum() {
        parse();

        let symbol = resolve(&["EnumA"], &[]);
        check_not_found(symbol);

        let symbol = resolve(&["EnumA"], &["ModuleA"]);
        check_not_found(symbol);

        let symbol = resolve(&["EnumA"], &["InterfaceA"]);
        check_not_found(symbol);

        let symbol = resolve(&["EnumA"], &["PackageA"]);
        check_found(symbol, "prj::PackageA");
    }

    #[test]
    fn enum_member() {
        parse();

        let symbol = resolve(&["EnumA", "memberA"], &[]);
        check_not_found(symbol);

        let symbol = resolve(&["EnumA", "memberA"], &["ModuleA"]);
        check_not_found(symbol);

        let symbol = resolve(&["EnumA", "memberA"], &["InterfaceA"]);
        check_not_found(symbol);

        let symbol = resolve(&["EnumA", "memberA"], &["PackageA"]);
        check_found(symbol, "prj::PackageA::EnumA");
    }

    #[test]
    fn union() {
        parse();

        let symbol = resolve(&["UnionA"], &[]);
        check_not_found(symbol);

        let symbol = resolve(&["UnionA"], &["ModuleA"]);
        check_not_found(symbol);

        let symbol = resolve(&["UnionA"], &["InterfaceA"]);
        check_not_found(symbol);

        let symbol = resolve(&["UnionA"], &["PackageA"]);
        check_found(symbol, "prj::PackageA");
    }

    #[test]
    fn union_member() {
        parse();

        let symbol = resolve(&["memberE"], &[]);
        check_not_found(symbol);

        let symbol = resolve(&["memberE"], &["ModuleA"]);
        check_found(symbol, "prj::ModuleA");

        let symbol = resolve(&["memberE", "memberA"], &["ModuleA"]);
        check_found(symbol, "prj::PackageA::UnionA");

        let symbol = resolve(&["memberE", "memberB"], &["ModuleA"]);
        check_found(symbol, "prj::PackageA::UnionA");
    }

    #[test]
    fn modport() {
        parse();

        let symbol = resolve(&["portB"], &[]);
        check_not_found(symbol);

        let symbol = resolve(&["portB"], &["ModuleA"]);
        check_found(symbol, "prj::ModuleA");

        let symbol = resolve(&["portB", "memberA"], &["ModuleA"]);
        check_found(symbol, "prj::InterfaceA::modportA");

        let symbol = resolve(&["portB", "memberB"], &["ModuleA"]);
        check_found(symbol, "prj::InterfaceA::modportA");

        let symbol = resolve(&["portB", "memberB", "memberA"], &["ModuleA"]);
        check_found(symbol, "prj::PackageA::StructA");

        let symbol = resolve(&["portB", "memberB", "memberB"], &["ModuleA"]);
        check_found(symbol, "prj::PackageA::StructA");

        let symbol = resolve(&["portB", "memberB", "memberB", "memberA"], &["ModuleA"]);
        check_found(symbol, "prj::PackageA::StructB");

        let symbol = resolve(&["portB", "memberC"], &["ModuleA"]);
        check_found(symbol, "prj::InterfaceA::modportA");

        let symbol = resolve(&["portB", "memberC", "memberA"], &["ModuleA"]);
        check_found(symbol, "prj::PackageA::StructA");

        let symbol = resolve(&["portB", "memberC", "memberB"], &["ModuleA"]);
        check_found(symbol, "prj::PackageA::StructA");

        let symbol = resolve(&["portB", "memberC", "memberB", "memberA"], &["ModuleA"]);
        check_found(symbol, "prj::PackageA::StructB");
    }

    #[test]
    fn typedef() {
        parse();

        let symbol = resolve(&["memberC"], &[]);
        check_not_found(symbol);

        let symbol = resolve(&["memberC"], &["ModuleA"]);
        check_found(symbol, "prj::ModuleA");

        let symbol = resolve(&["memberC", "memberA"], &["ModuleA"]);
        check_found(symbol, "prj::PackageA::StructA");

        let symbol = resolve(&["memberC", "memberX"], &["ModuleA"]);
        check_not_found(symbol);
    }

    #[test]
    fn sv_member() {
        parse();

        let symbol = resolve(&["memberD"], &[]);
        check_not_found(symbol);

        let symbol = resolve(&["memberD"], &["ModuleA"]);
        check_found(symbol, "prj::ModuleA");

        let symbol = resolve(&["memberD", "memberA"], &["ModuleA"]);
        check_found(symbol, "$sv::SvTypeA");

        let symbol = resolve(&["memberD", "memberA", "memberA", "memberA"], &["ModuleA"]);
        check_found(symbol, "$sv::SvTypeA");
    }

    #[test]
    fn define_member() {
        parse();

        let symbol = resolve(&["memberF"], &["ModuleA"]);
        check_found(symbol, "prj::ModuleA");

        let symbol = resolve(&["memberF", "memberA"], &["ModuleA"]);
        check_found(symbol, "$define::DefineTypeA");

        let symbol = resolve(&["memberG"], &["ModuleA"]);
        check_found(symbol, "prj::ModuleA");

        let symbol = resolve(&["memberG", "memberA"], &["ModuleA"]);
        check_found(symbol, "$define::DefinePkgA::DefineTypeA");
    }

    #[test]
    fn inst() {
        parse();

        let symbol = resolve(&["instA"], &[]);
        check_not_found(symbol);

        let symbol = resolve(&["instA"], &["ModuleA"]);
        check_found(symbol, "prj::ModuleA");

        let symbol = resolve(&["instA", "memberA"], &["ModuleA"]);
        check_found(symbol, "prj::InterfaceA");

        let symbol = resolve(&["instA", "memberB", "memberB", "memberA"], &["ModuleA"]);
        check_found(symbol, "prj::PackageA::StructB");
    }

    const IMPORT_PRECEDENCE_CODE: &str = r##"
    package PkgA {
        enum EnumA: u32 {
            val = 100,
        }
    }
    package PkgB {
        const val: u32 = 200;
    }
    module ModLocal {
        import PkgA::EnumA::*;
        const val: u32 = 7;
    }
    module ModExplicit {
        import PkgA::EnumA::*;
        import PkgB::val;
    }
    module ModAmbiguous {
        import PkgA::EnumA::*;
        import PkgB::*;
    }
    "##;

    #[test]
    fn generic_resolution_follows_the_table() {
        parse();
        let token = Token::from_external_text("ModuleA");
        let path = GenericSymbolPath::from(&token);
        let root = create_namespace(&[]);
        let resolve = || symbol_table::resolve_generic_structural(&path, &root);

        let first = resolve().unwrap().found.id;
        assert_eq!(resolve().unwrap().found.id, first);
        symbol_table::clear();
        assert!(resolve().is_err());
        parse();
        assert_ne!(resolve().unwrap().found.id, first);
    }

    /// Bulk mutations change the instances without clearing the caches.
    #[test]
    fn generic_resolution_follows_affiliations_while_clear_is_suppressed() {
        let code = "package PackageA { function FuncA::<N: u32> () -> logic<N> { return 0; } }\nmodule ModuleA {}\nmodule ModuleB {}";
        let metadata = Metadata::create_default("prj").unwrap();
        let parser = Parser::parse(code, &"").unwrap();
        let analyzer = Analyzer::new(&metadata);
        analyzer.clear();
        analyzer.analyze_pass1("prj", &parser.veryl);

        let find = |name: &str, namespace: &[&str]| {
            let ret = resolve(&[name], namespace).unwrap();
            ret.found.clone()
        };
        let base = find("FuncA", &["PackageA"]);
        let users = ["ModuleA", "ModuleB"].map(|x| find(x, &[]));
        let mut path = GenericSymbolPath::from(&Token::from_external_text("FuncA"));
        path.paths[0].arguments = vec![GenericSymbolPath::from(&Token::from_external_text("8"))];
        let root = create_namespace(&["PackageA"]);
        let affiliations = || {
            let ret = symbol_table::resolve_generic_structural(&path, &root).unwrap();
            let SymbolKind::GenericInstance(x) = &ret.found.kind else {
                panic!("{:?}", ret.found.kind);
            };
            x.affiliation_symbols.clone()
        };

        let instance = |x| path.paths[0].get_generic_instance(&base, Some(x)).unwrap();
        let (token, symbol) = instance(&users[0]);
        let id = symbol_table::insert(&token, symbol).unwrap();
        symbol_table::add_generic_instance(base.id, id);
        symbol_table::index_generic_instance(
            crate::scope::intern_namespace(&base.namespace),
            base.id,
            &path.paths[0].arguments,
            id,
        );
        assert_eq!(affiliations(), [users[0].id]);

        symbol_table::suppress_cache_clear();
        assert_eq!(affiliations(), [users[0].id]);
        symbol_table::update_generic_instance_affiliation(base.id, &instance(&users[1]).1);
        let both = affiliations();
        symbol_table::resume_cache_clear();
        assert_eq!(both, [users[0].id, users[1].id]);
        assert_eq!(affiliations(), both);
    }

    /// SystemVerilog import precedence: a local declaration or an explicit
    /// import shadows a wildcard import in the same scope without error, while
    /// two wildcard imports of the same name are ambiguous.
    #[test]
    fn import_precedence() {
        let handle = std::thread::Builder::new()
            .stack_size(16 * 1024 * 1024)
            .spawn(|| {
                let metadata = Metadata::create_default("prj").unwrap();
                let parser = Parser::parse(IMPORT_PRECEDENCE_CODE, &"").unwrap();
                let analyzer = Analyzer::new(&metadata);
                analyzer.analyze_pass1("prj", &parser.veryl);
                Analyzer::analyze_post_pass1();

                // Local declaration wins over the wildcard-imported enum member.
                check_found(resolve(&["val"], &["ModLocal"]), "prj::ModLocal");
                // Explicit import wins over the wildcard import.
                check_found(resolve(&["val"], &["ModExplicit"]), "prj::PkgB");
                // Two wildcard imports of the same name are ambiguous.
                check_not_found(resolve(&["val"], &["ModAmbiguous"]));
            })
            .unwrap();
        handle.join().unwrap();
    }
}
