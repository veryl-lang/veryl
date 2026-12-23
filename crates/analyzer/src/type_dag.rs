use crate::AnalyzerError;
use crate::namespace::Namespace;
use crate::post_pass1_scope::{self, PostPass1Scope};
use crate::symbol::{GenericMap, ParameterKind, Symbol, SymbolId, SymbolKind};
use crate::symbol_path::{GenericSymbolPath, GenericSymbolPathNamespace, SymbolPath};
use crate::symbol_table;
use crate::{HashMap, HashSet};
use bimap::BiMap;
use daggy::petgraph::visit::{Dfs, Reversed};
use daggy::{Dag, NodeIndex, Walker, petgraph::Direction, petgraph::algo};
use serde::{Deserialize, Serialize};
use std::cell::RefCell;
use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::rc::Rc;
use veryl_parser::resource_table::PathId;
use veryl_parser::veryl_token::{Token, TokenSource};

#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum TypeDagCandidate {
    Path {
        path: Box<GenericSymbolPath>,
        namespace: Namespace,
        parent: Option<(SymbolId, Context)>,
    },
    Symbol {
        id: SymbolId,
        context: Context,
        parent: Option<(SymbolId, Context)>,
        import: Vec<GenericSymbolPathNamespace>,
    },
}

impl TypeDagCandidate {
    pub fn set_parent(&mut self, x: (SymbolId, Context)) {
        match self {
            TypeDagCandidate::Path { parent, .. } => {
                *parent = Some(x);
            }
            TypeDagCandidate::Symbol { parent, .. } => {
                *parent = Some(x);
            }
        }
    }
}

#[derive(Clone, Default)]
pub struct TypeDag {
    dag: Dag<(), Context, u32>,
    /// One-to-one relation between SymbolId and DAG NodeIdx
    nodes: BiMap<SymbolId, u32>,
    /// Map between NodeIdx and Symbol Resolve Information
    paths: HashMap<u32, TypeResolveInfo>,
    symbols: HashMap<u32, Rc<Symbol>>,
    source: u32,
    candidates: Vec<TypeDagCandidate>,
    errors: Vec<DagError>,
    dag_owned: HashMap<u32, HashSet<u32>>,
    file_dag: Dag<(), (), u32>,
    file_nodes: BiMap<PathId, u32>,
}

#[derive(Clone, Debug)]
pub struct TypeResolveInfo {
    pub symbol_id: SymbolId,
    pub name: String,
    pub token: Token,
}

#[derive(Default, Clone, Copy, Debug, PartialOrd, Ord, PartialEq, Eq, Serialize, Deserialize)]
pub enum Context {
    #[default]
    Irrelevant,
    Struct,
    Union,
    Enum,
    Function,
    TypeDef,
    Const,
    Alias,
    Module,
    Interface,
    Package,
    Modport,
    GenericInstance,
    Embed,
}

#[derive(Debug, Clone)]
pub enum DagError {
    CyclicType(Box<Symbol>, Box<Symbol>),
    CyclicFile(Box<Symbol>, PathId, Box<Symbol>, PathId),
}

impl From<DagError> for AnalyzerError {
    fn from(value: DagError) -> Self {
        match value {
            DagError::CyclicType(ssym, esym) => AnalyzerError::cyclic_type_dependency(
                &ssym.token.to_string(),
                &esym.token.to_string(),
                &esym.token.into(),
            ),
            DagError::CyclicFile(_, sfile, esym, efile) => AnalyzerError::cyclic_file_dependency(
                &sfile.to_string(),
                &efile.to_string(),
                &esym.token.into(),
            ),
        }
    }
}

impl TypeDag {
    #[allow(dead_code)]
    fn new() -> Self {
        let mut dag = Dag::<(), Context, u32>::new();
        let source = dag.add_node(()).index() as u32;
        Self {
            dag,
            nodes: BiMap::new(),
            paths: HashMap::default(),
            symbols: HashMap::default(),
            source,
            candidates: Vec::new(),
            errors: Vec::new(),
            dag_owned: HashMap::default(),
            file_dag: Dag::new(),
            file_nodes: BiMap::new(),
        }
    }

    fn add(&mut self, cand: TypeDagCandidate) {
        self.candidates.push(cand);
    }

    fn apply(&mut self, scope: PostPass1Scope) -> Vec<AnalyzerError> {
        symbol_table::suppress_cache_clear();
        let candidates: Vec<_> = scope.take(&mut self.candidates, |x| match x {
            TypeDagCandidate::Path { namespace, .. } => {
                post_pass1_scope::in_exported_namespace(namespace)
            }
            TypeDagCandidate::Symbol { id, .. } => {
                symbol_table::get_rc(*id).is_some_and(|x| x.exported)
            }
        });

        // Process symbol declarations at first to construct dag_owned
        for cand in &candidates {
            if let TypeDagCandidate::Symbol {
                id,
                context,
                parent,
                import,
            } = cand
                && let Some(symbol) = symbol_table::get_rc(*id)
                && let Some(child) = self.insert_declaration_symbol(&symbol, parent)
            {
                for x in import {
                    if let Ok(import) = symbol_table::resolve(x)
                        && let Some(import) = self.insert_symbol(&import.found)
                    {
                        self.insert_dag_edge(child, import, *context, false);
                    }
                }

                for map in symbol.generic_maps() {
                    for arg_path in map.map.values() {
                        if arg_path.is_empty() {
                            continue;
                        }

                        // A global function is emitted into its caller, which
                        // records a call-site argument as its own dependency.
                        if symbol.is_global_function() && !Self::is_written_in(&symbol, arg_path) {
                            continue;
                        }

                        let arg_namespace = Self::get_arg_namespace(&symbol, arg_path);

                        // insert edge between given generic arg and base symbol
                        self.insert_path(arg_path.clone(), &arg_namespace, &Some((*id, *context)));
                    }
                }
            }
        }

        // Process symbol references using dag_owned
        for cand in candidates {
            if let TypeDagCandidate::Path {
                path,
                namespace,
                parent,
            } = cand
            {
                if let Some(parent) = parent {
                    self.insert_generic_path(&path, parent);
                }
                self.insert_path(*path, &namespace, &parent);
            }
        }

        symbol_table::resume_cache_clear();
        self.errors.drain(..).map(|x| x.into()).collect()
    }

    /// Insert edges for a path starting with a generic parameter, like
    /// `PKG::ALIAS::x`. The alias is resolved to what the output refers to only
    /// after the given arguments are applied.
    fn insert_generic_path(&mut self, path: &GenericSymbolPath, parent: (SymbolId, Context)) {
        // Most paths are not related to generic parameters. Return before cloning.
        match symbol_table::resolve(&path.paths[0].base) {
            Ok(x) if matches!(x.found.kind, SymbolKind::GenericParameter(_)) => {}
            Ok(x) if x.found.alias_target(false).is_some() => {}
            _ => return,
        }

        let mut path = path.clone();
        path.unalias(None);

        let Ok(head) = symbol_table::resolve(&path.paths[0].base) else {
            return;
        };
        // A path of the generic parameter alone is skipped: it refers to the given
        // argument itself, whose edge has already been inserted from `generic_maps`.
        if path.len() < 2 || !matches!(head.found.kind, SymbolKind::GenericParameter(_)) {
            return;
        }
        let Some(owner) = head.found.get_parent() else {
            return;
        };

        for map in owner.generic_maps() {
            let mut path = path.clone();
            path.apply_map(std::slice::from_ref(&map));
            let Some(namespace) = Namespace::from_token(path.paths[0].base) else {
                continue;
            };
            path.unalias(None);

            // A global function is emitted into its callers.
            let parents = if owner.is_global_function() {
                Self::get_callers(&map)
            } else {
                vec![parent.0]
            };
            for id in parents {
                self.insert_path(path.clone(), &namespace, &Some((id, parent.1)));
            }
        }
    }

    fn get_callers(map: &GenericMap) -> Vec<SymbolId> {
        let base = |id: SymbolId| match symbol_table::get_rc(id)?.kind {
            SymbolKind::GenericInstance(ref x) => Some(x.base),
            _ => Some(id),
        };
        match map
            .id
            .and_then(symbol_table::get_rc)
            .map(|x| x.kind.clone())
        {
            Some(SymbolKind::GenericInstance(x)) => {
                x.affiliation_symbols.into_iter().filter_map(base).collect()
            }
            _ => Vec::new(),
        }
    }

    fn is_written_in(symbol: &Symbol, path: &GenericSymbolPath) -> bool {
        path.paths
            .first()
            .and_then(|x| Namespace::from_token(x.base))
            .is_some_and(|x| x.included(&symbol.inner_namespace()))
    }

    fn get_arg_namespace(base_symbol: &Symbol, path: &GenericSymbolPath) -> Namespace {
        if base_symbol.is_global_function() {
            // A global function is emitted into the caller namespace, so its arguments
            // keep the template namespace.
            base_symbol.namespace.clone()
        } else {
            // A generic argument is written at the instantiation site, not
            // at the base template's declaration, so it must be resolved from
            // the scope its head token belongs to.
            let head = path.paths.first().unwrap();
            Namespace::from_token(head.base).unwrap_or_else(|| base_symbol.namespace.clone())
        }
    }

    fn insert_path(
        &mut self,
        mut path: GenericSymbolPath,
        namespace: &Namespace,
        parent: &Option<(SymbolId, Context)>,
    ) {
        path.resolve_imported(
            crate::scope::intern_namespace(namespace),
            &namespace.define_context,
            None,
        );

        for i in 0..path.len() {
            let Some(base_symbol) =
                Self::resolve_symbol_path(&path.slice(i).generic_path(), namespace)
            else {
                continue;
            };

            if let Some((parent_symbol, parent_context)) =
                parent.map(|(id, context)| (symbol_table::get_rc(id).unwrap(), context))
            {
                if !base_symbol.namespace.included(&parent_symbol.namespace) {
                    // An alias emits nothing; it is substituted by its target at
                    // the use site, so it carries no dependency of its own. The
                    // bubbling below would attribute the target to the alias'
                    // enclosing component, manufacturing a component-level
                    // dependency the output does not have and closing a false
                    // cycle against the target's real dependency on that
                    // component's consts.
                    if matches!(parent_context, Context::Alias) {
                        continue;
                    }

                    let (parent_symbol, parent_context) =
                        if let Some(symbol) = parent_symbol.get_parent_component() {
                            let context = if symbol.is_module(true) {
                                Context::Module
                            } else if symbol.is_interface(true) {
                                Context::Interface
                            } else {
                                Context::Package
                            };
                            (symbol, context)
                        } else {
                            (parent_symbol, parent_context)
                        };
                    let base_symbol = if let Some(symbol) = base_symbol.get_parent_component() {
                        symbol
                    } else {
                        base_symbol
                    };
                    // Both sides bubbled up to the same component: an
                    // intra-component reference (e.g. a const calling a sibling
                    // function), whose self-edge would be a false
                    // `cyclic_type_dependency`. Real cross-function cycles keep
                    // distinct endpoints (`else` below).
                    if parent_symbol.id == base_symbol.id {
                        continue;
                    }
                    let recursive_ref = namespace.included(&base_symbol.inner_namespace());
                    self.insert_path_symbols(
                        &parent_symbol,
                        parent_context,
                        &base_symbol,
                        recursive_ref,
                    );
                } else {
                    let recursive_ref = namespace.included(&base_symbol.inner_namespace());
                    self.insert_path_symbols(
                        &parent_symbol,
                        parent_context,
                        &base_symbol,
                        recursive_ref,
                    );
                }
            } else {
                self.insert_symbol(&base_symbol);
            }
        }
    }

    fn resolve_symbol_path(path: &SymbolPath, namespace: &Namespace) -> Option<Rc<Symbol>> {
        Self::resolve_symbol_path_inner(path, namespace, &mut Vec::new())
    }

    fn resolve_symbol_path_inner(
        path: &SymbolPath,
        namespace: &Namespace,
        visited: &mut Vec<SymbolId>,
    ) -> Option<Rc<Symbol>> {
        let symbol = symbol_table::resolve((path, namespace)).ok()?;
        if let Some(alias_path) = symbol.found.alias_target(false) {
            // alias referenced as generic arg for generic instance put on the same namespace
            // causes cyclic dependency error.
            // https://github.com/veryl-lang/veryl/blob/52b46337148340b43f8ab1c8f2ab67f58cd3c943/crates/analyzer/src/tests.rs#L3740-L3743
            // Need to use the target symbol of the alias instead of it to prevent this situation.
            // cyclic-alias guard: stop (return None) if already visited.
            if visited.contains(&symbol.found.id) {
                return None;
            }
            visited.push(symbol.found.id);
            Self::resolve_symbol_path_inner(
                &alias_path.generic_path(),
                &symbol.found.namespace,
                visited,
            )
        } else {
            Some(Rc::clone(&symbol.found))
        }
    }

    fn insert_path_symbols(
        &mut self,
        parent_symbol: &Symbol,
        parent_context: Context,
        base_symbol: &Symbol,
        recursive_ref: bool,
    ) {
        let Some(base) = self.insert_symbol(base_symbol) else {
            return;
        };
        if let Some(parent) = self.insert_symbol(parent_symbol)
            && !self.is_dag_owned(parent, base)
        {
            self.insert_dag_edge(parent, base, parent_context, recursive_ref);
        }
    }

    fn insert_symbol(&mut self, symbol: &Symbol) -> Option<u32> {
        let is_dag_symbol = match symbol.kind {
            SymbolKind::AliasModule(_)
            | SymbolKind::AliasInterface(_)
            | SymbolKind::Modport(_)
            | SymbolKind::AliasPackage(_)
            | SymbolKind::Enum(_)
            | SymbolKind::Struct(_)
            | SymbolKind::Union(_)
            | SymbolKind::Test(_)
            | SymbolKind::Embed => true,
            SymbolKind::TypeDef(ref x) if !x.is_proto => true,
            SymbolKind::Module(ref x) if !x.is_proto => true,
            SymbolKind::Interface(ref x) if !x.is_proto => true,
            SymbolKind::Function(ref x) if !x.is_proto => true,
            SymbolKind::Package(ref x) if !x.is_proto => true,
            SymbolKind::Parameter(ref x) if !x.is_proto => matches!(x.kind, ParameterKind::Const),
            _ => false,
        };
        if !is_dag_symbol {
            return None;
        }

        let name = symbol.token.to_string();
        match self.insert_node(symbol.id, &name) {
            Ok(n) => Some(n),
            Err(x) => {
                self.errors.push(x);
                None
            }
        }
    }

    fn insert_declaration_symbol(
        &mut self,
        symbol: &Symbol,
        parent: &Option<(SymbolId, Context)>,
    ) -> Option<u32> {
        if let Some(child) = self.insert_symbol(symbol) {
            if let Some(parent) = parent {
                let parent_symbol = symbol_table::get_rc(parent.0).unwrap();
                let parent_context = parent.1;
                if let Some(parent) = self.insert_symbol(&parent_symbol) {
                    self.insert_dag_owned(parent, child);
                    self.insert_dag_edge(child, parent, parent_context, false);
                }
            }
            Some(child)
        } else {
            None
        }
    }

    fn insert_dag_edge(&mut self, parent: u32, child: u32, context: Context, recursive_ref: bool) {
        // Skip existing edges: stored edge weights are never read back, and
        // each daggy add_edge runs a costly cycle check.
        if self.exist_edge(child, parent) {
            return;
        }
        // Reversing this order to make traversal work
        if let Err(x) = self.insert_edge(child, parent, context, recursive_ref) {
            self.errors.push(x);
        }
    }

    fn insert_dag_owned(&mut self, parent: u32, child: u32) {
        // If there is already edge to owned type, remove it.
        // Argument order should be the same as insert_edge.
        if self.exist_edge(child, parent) {
            self.remove_edge(child, parent);
        }
        self.dag_owned.entry(parent).or_default().insert(child);
    }

    fn is_dag_owned(&self, parent: u32, child: u32) -> bool {
        if let Some(owned) = self.dag_owned.get(&parent) {
            owned.contains(&child)
        } else {
            false
        }
    }

    fn insert_node(&mut self, symbol_id: SymbolId, name: &str) -> Result<u32, DagError> {
        let symbol = symbol_table::get_rc(symbol_id).unwrap();
        let trinfo = TypeResolveInfo {
            symbol_id,
            name: name.into(),
            token: symbol.token,
        };
        if let Some(node_index) = self.nodes.get_by_left(&symbol_id) {
            Ok(*node_index)
        } else {
            if let Some(path) = symbol.token.source.get_path()
                && !self.file_nodes.contains_left(&path)
            {
                let file_node = self.file_dag.add_node(()).index() as u32;
                self.file_nodes.insert(path, file_node);
            }

            let node_index = self.dag.add_node(()).index() as u32;
            self.insert_edge(self.source, node_index, Context::Irrelevant, false)?;
            self.nodes.insert(symbol_id, node_index);
            self.paths.insert(node_index, trinfo);
            self.symbols.insert(node_index, symbol);
            Ok(node_index)
        }
    }

    fn get_symbol(&self, node: u32) -> Symbol {
        match self.symbols.get(&node) {
            Some(x) => (**x).clone(),
            None => {
                panic!("Must insert node before accessing");
            }
        }
    }

    fn insert_edge(
        &mut self,
        start: u32,
        end: u32,
        edge: Context,
        recursive_ref: bool,
    ) -> Result<(), DagError> {
        match self.dag.add_edge(start.into(), end.into(), edge) {
            Ok(_) => self.insert_file_edge(start, end),
            Err(_) => {
                let is_allowed_direct_reference = match edge {
                    Context::Module | Context::Interface | Context::Function => {
                        // Direct recursion of module/interface/function is allowed
                        start == end
                    }
                    Context::Package => {
                        // Self reference given as generic arg
                        start == end && !recursive_ref
                    }
                    _ => false,
                };
                if is_allowed_direct_reference {
                    Ok(())
                } else {
                    let ssym = self.get_symbol(start);
                    let esym = self.get_symbol(end);
                    Err(DagError::CyclicType(Box::new(ssym), Box::new(esym)))
                }
            }
        }
    }

    fn insert_file_edge(&mut self, start: u32, end: u32) -> Result<(), DagError> {
        if start == self.source {
            return Ok(());
        }

        let ssym = start;
        let esym = end;

        let start_path = self.paths.get(&ssym).map(|x| x.token);
        let end_path = self.paths.get(&esym).map(|x| x.token);
        let (Some(start_file), Some(end_file)) = (
            start_path.and_then(|x| x.source.get_path()),
            end_path.and_then(|x| x.source.get_path()),
        ) else {
            return Ok(());
        };

        let start = self.file_nodes.get_by_left(&start_file).unwrap();
        let end = self.file_nodes.get_by_left(&end_file).unwrap();
        let start: NodeIndex = (*start).into();
        let end: NodeIndex = (*end).into();
        if start != end && self.file_dag.find_edge(start, end).is_none() {
            let err = self.file_dag.add_edge(start, end, ());
            if err.is_err() {
                let ssym = self.get_symbol(ssym);
                let esym = self.get_symbol(esym);
                return Err(DagError::CyclicFile(
                    Box::new(ssym),
                    start_file,
                    Box::new(esym),
                    end_file,
                ));
            }
        }

        Ok(())
    }

    fn exist_edge(&self, start: u32, end: u32) -> bool {
        self.dag.find_edge(start.into(), end.into()).is_some()
    }

    fn remove_edge(&mut self, start: u32, end: u32) {
        while let Some(x) = self.dag.find_edge(start.into(), end.into()) {
            self.dag.remove_edge(x);
        }
    }

    /// Files in dependency order.
    ///
    /// Where the graph allows a choice, an opaque file goes last: its content is
    /// embedded SystemVerilog, so dependencies it really has can be absent from
    /// the graph. Ties then fall back to the path, as node insertion order
    /// differs between full and incremental builds.
    fn toposort_file(&self) -> Vec<PathId> {
        let graph = self.file_dag.graph();

        let mut opaque: HashSet<u32> = self.file_nodes.right_values().copied().collect();
        for symbol in self.symbols.values() {
            if matches!(
                symbol.kind,
                SymbolKind::Module(_) | SymbolKind::Interface(_) | SymbolKind::Package(_)
            ) && let Some(path) = symbol.token.source.get_path()
                && let Some(node) = self.file_nodes.get_by_left(&path)
            {
                opaque.remove(node);
            }
        }

        let path_of = |node: u32| self.file_nodes.get_by_right(&node).copied();
        let sort_key = |node: u32| {
            let path = path_of(node).map(|x| x.to_string()).unwrap_or_default();
            (u8::from(opaque.contains(&node)), path)
        };

        let mut in_degree = HashMap::default();
        let mut ready = BinaryHeap::new();
        for node in graph.node_indices() {
            let node = node.index() as u32;
            let degree = graph
                .neighbors_directed(node.into(), Direction::Incoming)
                .count();
            if degree == 0 {
                ready.push(Reverse((sort_key(node), node)));
            } else {
                in_degree.insert(node, degree);
            }
        }

        let mut ret = vec![];
        while let Some(Reverse((_, node))) = ready.pop() {
            if let Some(path) = path_of(node) {
                ret.push(path);
            }
            for child in graph.neighbors_directed(node.into(), Direction::Outgoing) {
                let child = child.index() as u32;
                if let Some(degree) = in_degree.get_mut(&child) {
                    *degree -= 1;
                    if *degree == 0 {
                        in_degree.remove(&child);
                        ready.push(Reverse((sort_key(child), child)));
                    }
                }
            }
        }
        ret
    }

    /// Files holding a symbol the project's own symbols reach through the DAG.
    /// `move_to` keeps the visited set, so the seeds share one traversal.
    fn connected_files(&self, prj: &Namespace) -> HashSet<PathId> {
        // Reverse edge to traverse nodes which are called from parent node
        let graph = Reversed(self.dag.graph());

        let mut ret = HashSet::default();
        let mut dfs = Dfs::empty(graph);
        for (node, symbol) in &self.symbols {
            if !symbol.namespace.included(prj) {
                continue;
            }
            dfs.move_to((*node).into());
            while let Some(x) = dfs.next(graph) {
                if let Some(symbol) = self.symbols.get(&(x.index() as u32))
                    && let TokenSource::File { path, .. } = symbol.token.source
                {
                    ret.insert(path);
                }
            }
        }

        ret
    }

    /// `files` and the files they depend on, transitively.
    /// `move_to` keeps the visited set, so the seeds share one traversal.
    fn required_files(&self, files: &HashSet<PathId>) -> HashSet<PathId> {
        // Reverse edge to traverse files which the given file depends on
        let graph = Reversed(self.file_dag.graph());

        let mut ret = HashSet::default();
        let mut dfs = Dfs::empty(graph);
        for file in files {
            // A file whose symbols never entered the DAG has no node
            let Some(node) = self.file_nodes.get_by_left(file) else {
                ret.insert(*file);
                continue;
            };
            dfs.move_to((*node).into());
            while let Some(x) = dfs.next(graph) {
                if let Some(path) = self.file_nodes.get_by_right(&(x.index() as u32)) {
                    ret.insert(*path);
                }
            }
        }

        ret
    }

    fn dependent_files(&self) -> HashMap<PathId, Vec<PathId>> {
        let mut ret = HashMap::default();
        let graph = self.file_dag.graph().clone();

        for node in self.file_nodes.right_values() {
            let mut dependents = Vec::new();
            let mut dfs = Dfs::new(&graph, (*node).into());
            while let Some(x) = dfs.next(&graph) {
                let index = x.index() as u32;
                if index != *node
                    && let Some(x) = self.file_nodes.get_by_right(&index)
                {
                    dependents.push(*x);
                }
            }
            if !dependents.is_empty()
                && let Some(x) = self.file_nodes.get_by_right(node)
            {
                ret.insert(*x, dependents);
            }
        }

        ret
    }

    fn dump(&self) -> String {
        let mut nodes = algo::toposort(self.dag.graph(), None).unwrap();
        let mut ret = "".to_string();

        nodes.sort_by_key(|x| {
            let idx = x.index() as u32;
            if let Some(path) = self.paths.get(&idx) {
                path.name.clone()
            } else {
                "".to_string()
            }
        });

        let mut max_width = 0;
        for node in &nodes {
            let idx = node.index() as u32;
            if let Some(path) = self.paths.get(&idx) {
                max_width = max_width.max(path.name.len());
                for parent in self.dag.parents(*node).iter(&self.dag) {
                    let node = parent.1.index() as u32;
                    if let Some(path) = self.paths.get(&node) {
                        max_width = max_width.max(path.name.len() + 4);
                    }
                }
            }
        }

        for node in &nodes {
            let idx = node.index() as u32;
            if let Some(path) = self.paths.get(&idx) {
                let symbol = self.symbols.get(&idx).unwrap();
                ret.push_str(&format!(
                    "{}{} : {}\n",
                    path.name,
                    " ".repeat(max_width - path.name.len()),
                    symbol.kind
                ));
                let mut set = HashSet::default();
                for parent in self.dag.parents(*node).iter(&self.dag) {
                    let node = parent.1.index() as u32;
                    if !set.contains(&node) {
                        set.insert(node);
                        if let Some(path) = self.paths.get(&node) {
                            let symbol = self.symbols.get(&node).unwrap();
                            ret.push_str(&format!(
                                " |- {}{} : {}\n",
                                path.name,
                                " ".repeat(max_width - path.name.len() - 4),
                                symbol.kind
                            ));
                        }
                    }
                }
            }
        }
        ret
    }

    fn dump_file(&self) -> String {
        let nodes = algo::toposort(self.file_dag.graph(), None).unwrap();
        let mut ret = "".to_string();

        for node in &nodes {
            let idx = node.index() as u32;
            if let Some(path) = self.file_nodes.get_by_right(&idx) {
                ret.push_str(&format!("{path}\n"));
                for parent in self.file_dag.parents(*node).iter(&self.file_dag) {
                    let idx = parent.1.index() as u32;
                    if let Some(path) = self.file_nodes.get_by_right(&idx) {
                        ret.push_str(&format!(" |- {path}\n"));
                    }
                }
            }
        }
        ret
    }

    fn clear(&mut self) {
        self.clone_from(&Self::new());
    }
}

thread_local!(static TYPE_DAG: RefCell<TypeDag> = RefCell::new(TypeDag::new()));

pub fn add(cand: TypeDagCandidate) {
    TYPE_DAG.with(|f| f.borrow_mut().add(cand))
}

/// Returns the current number of pending candidates. Used as a watermark
/// to delimit one file's pass1 additions for fragment caching.
pub fn candidates_len() -> usize {
    TYPE_DAG.with(|f| f.borrow().candidates.len())
}

/// Exports the candidates added since the given watermark.
pub fn export_candidates_since(watermark: usize) -> Vec<TypeDagCandidate> {
    TYPE_DAG.with(|f| f.borrow().candidates[watermark..].to_vec())
}

pub fn apply(scope: PostPass1Scope) -> Vec<AnalyzerError> {
    TYPE_DAG.with(|f| f.borrow_mut().apply(scope))
}

pub fn toposort_file() -> Vec<PathId> {
    TYPE_DAG.with(|f| f.borrow().toposort_file())
}

pub fn connected_files(prj: &Namespace) -> HashSet<PathId> {
    TYPE_DAG.with(|f| f.borrow().connected_files(prj))
}

pub fn dependent_files() -> HashMap<PathId, Vec<PathId>> {
    TYPE_DAG.with(|f| f.borrow().dependent_files())
}

pub fn required_files(files: &HashSet<PathId>) -> HashSet<PathId> {
    TYPE_DAG.with(|f| f.borrow().required_files(files))
}

pub fn dump() -> String {
    TYPE_DAG.with(|f| f.borrow().dump())
}

pub fn dump_file() -> String {
    TYPE_DAG.with(|f| f.borrow().dump_file())
}

pub fn clear() {
    TYPE_DAG.with(|f| f.borrow_mut().clear())
}
