use crate::analyzer_error::{AnalyzerError, ExceedLimitKind};
use crate::attribute_table;
use crate::comb_loop_detect;
use crate::connect_operation_table;
use crate::conv::{Context, Conv};
use crate::definition_table;
use crate::driver_check;
use crate::generic_inference_table;
use crate::handlers::*;
use crate::ir::{Ir, IrResult};
use crate::msb_table;
use crate::namespace::Namespace;
use crate::post_pass1_scope::PostPass1Scope;
use crate::reference_table;
use crate::reset_value_table;
use crate::resolved_type_table;
use crate::scope;
use crate::symbol::{DocComment, ProjectPropertyValueProperty, Symbol, SymbolKind};
use crate::symbol_table;
use crate::type_dag;
use crate::unsafe_table;
use std::collections::BTreeMap;
use veryl_metadata::export_description::ExportDescription;
use veryl_metadata::{Build, Lint, Metadata, ProjectProperty};
use veryl_parser::doc_comment_table;
use veryl_parser::resource_table::{self, PathId, StrId};
use veryl_parser::text_table;
use veryl_parser::veryl_grammar_trait::*;
use veryl_parser::veryl_token::Token;
use veryl_parser::veryl_walker::{Handler, VerylWalker};

pub struct AnalyzerPass1 {
    handlers: Pass1Handlers,
    is_dependency: bool,
}

impl AnalyzerPass1 {
    pub fn new(
        lint_opt: &Lint,
        is_dependency: bool,
        project_name: StrId,
        exports_declared: bool,
    ) -> Self {
        AnalyzerPass1 {
            handlers: Pass1Handlers::new(lint_opt, is_dependency, project_name, exports_declared),
            is_dependency,
        }
    }
}

impl VerylWalker for AnalyzerPass1 {
    fn get_handlers(&mut self) -> Option<Vec<&mut dyn Handler>> {
        Some(self.handlers.get_handlers())
    }

    // Dependency testbenches are not part of the consumer's design, like
    // dependency tests in cargo. Their symbols may not even resolve in the
    // consumer's context (e.g. bare `$comp` names).
    fn skip_description_group(&mut self, arg: &DescriptionGroup) -> bool {
        self.is_dependency && crate::attribute::has_test_attribute(arg)
    }
}

#[derive(Clone)]
pub struct Analyzer {
    project_name: String,
    build_opt: Build,
    lint_opt: Lint,
    /// Whether the project declares an `[[exports]]` package to receive the
    /// description of what it marks `#[export]`.
    exports_declared: bool,
}

fn insert_namespace_symbol(name: &str, public: bool) -> StrId {
    let token = Token::from_external_text(name);
    let symbol = Symbol::new(
        &token,
        SymbolKind::Namespace,
        &Namespace::new(),
        public,
        DocComment::default(),
    );
    symbol_table::insert(&token, symbol);
    token.text
}

fn insert_project_property_symbols(
    project_name: StrId,
    properties: &BTreeMap<String, ProjectProperty>,
) {
    let prop_symbol = create_prop_namespace_symbol(project_name);

    let namespace = prop_symbol.inner_namespace();
    for (prop_name, prop_value) in properties {
        let token = Token::from_external_text(prop_name);
        let value_property = ProjectPropertyValueProperty::new(prop_value, token.into());
        let symbol = Symbol::new(
            &token,
            SymbolKind::ProjectProperty(value_property),
            &namespace,
            false,
            DocComment::default(),
        );
        symbol_table::insert(&token, symbol);
    }
}

fn create_prop_namespace_symbol(project_name: StrId) -> Symbol {
    let mut namespace = Namespace::new();
    namespace.push(project_name);

    let token = Token::builtin_text("$prop");
    let symbol = Symbol::new(
        &token,
        SymbolKind::PropNamespace,
        &namespace,
        false,
        DocComment::default(),
    );
    symbol_table::insert(&token, symbol.clone());

    symbol
}

impl Analyzer {
    pub fn new(metadata: &Metadata) -> Self {
        let ret = Self::new_without_components(metadata);
        Self::register_components(metadata);
        ret
    }

    /// Like [`Self::new`], leaving the user-defined components to
    /// [`Self::register_components`]: they are built after the exported
    /// packages and interfaces are described, which needs pass1 and
    /// [`PostPass1Scope::Export`] but no component.
    pub fn new_without_components(metadata: &Metadata) -> Self {
        let prj = insert_namespace_symbol(&metadata.project.name, true);
        insert_project_property_symbols(prj, &metadata.properties);
        for locks in metadata.lockfile.lock_table.values() {
            for lock in locks {
                let prj = insert_namespace_symbol(&lock.name, lock.visible);
                insert_project_property_symbols(prj, &lock.properties);

                for lock_dep in &lock.dependencies {
                    let from = resource_table::insert_str(&lock_dep.name);
                    let to = metadata
                        .lockfile
                        .lock_table
                        .get(&lock_dep.source.to_url())
                        .unwrap();

                    let to = to.iter().find(|x| x.source == lock_dep.source).unwrap();
                    let to_prj = insert_namespace_symbol(&to.name, to.visible);
                    insert_project_property_symbols(to_prj, &to.properties);

                    symbol_table::add_project_local(prj, from, to_prj);
                }
            }
        }
        Analyzer {
            project_name: metadata.project.name.clone(),
            build_opt: metadata.build.clone(),
            lint_opt: metadata.lint.clone(),
            exports_declared: !metadata.exports.is_empty(),
        }
    }

    /// Registers the user-defined components (`$comp::<name>`) and their
    /// manifests, as built or published. Called before post pass1 resolves
    /// the references to them ([`PostPass1Scope::Rest`]).
    pub fn register_components(metadata: &Metadata) {
        // A package whose manifest is not available (never built nor
        // published) contributes no symbols; references then fail to
        // resolve as usual. Export names are validated to be identifiers
        // during collection, so a `::` can only be a dependency prefix.
        let manifests = metadata.collect_component_manifests();
        let mut own_names: Vec<&str> = vec![];
        let mut dep_names: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
        for (key, _) in &manifests {
            match key.split_once("::") {
                None => own_names.push(key),
                Some((project, name)) => dep_names.entry(project).or_default().push(name),
            }
        }
        crate::tb_component::insert_external_components(&own_names);
        for (project, names) in &dep_names {
            crate::tb_component::insert_dependency_components(project, names);
        }
        for (key, manifest) in manifests {
            let key = resource_table::insert_str(&key);
            crate::component_manifest_table::insert(key, manifest);
        }
    }

    pub fn analyze_pass1(&self, project_name: &str, input: &Veryl) -> Vec<AnalyzerError> {
        let mut ret = Vec::new();

        let is_dependency = project_name != self.project_name;
        let project_name_id: StrId = project_name.into();
        scope::set_project(project_name_id, !is_dependency);
        let mut pass1 = AnalyzerPass1::new(
            &self.lint_opt,
            is_dependency,
            project_name_id,
            self.exports_declared,
        );
        pass1.veryl(input);
        ret.append(&mut pass1.handlers.get_errors());

        ret
    }

    pub fn analyze_post_pass1() -> Vec<AnalyzerError> {
        Self::analyze_post_pass1_scoped(PostPass1Scope::All, None)
    }

    /// Runs post pass1 over a part of the design (see [`PostPass1Scope`]):
    /// the exported packages and interfaces first, so that their description
    /// is put into `export` (when given) before the rest is resolved.
    pub fn analyze_post_pass1_scoped(
        scope: PostPass1Scope,
        export: Option<&mut std::collections::HashMap<String, ExportDescription>>,
    ) -> Vec<AnalyzerError> {
        let mut ret = Vec::new();

        symbol_table::apply_import(scope);
        symbol_table::resolve_user_defined(scope);
        ret.append(&mut symbol_table::resolve_interfaces(scope));
        ret.append(&mut symbol_table::resolve_enum(scope));
        ret.append(&mut symbol_table::apply_bind(scope));
        ret.append(&mut symbol_table::apply_msb(scope));
        ret.append(&mut symbol_table::apply_connect(scope));
        // Function effects for diamond connections depend on the linked
        // modports and validated connection pairs produced above.
        ret.append(&mut symbol_table::resolve_function(scope));
        generic_inference_table::resolve_pending(scope);
        ret.append(&mut reference_table::apply(scope));
        ret.append(&mut type_dag::apply(scope));
        ret.append(&mut reset_value_table::apply(scope));

        if scope != PostPass1Scope::Rest {
            ret.append(&mut crate::export_description::describe(export));
        }

        ret
    }

    fn create_ir(context: &mut Context, input: &Veryl) -> (Ir, Vec<AnalyzerError>) {
        let ir: IrResult<Ir> = Conv::conv(context, input);

        let (ir, mut errors) = if let Ok(mut ir) = ir {
            ir.eval_assign(context);
            let errors = context.drain_errors();
            (ir, errors)
        } else {
            let errors = context.drain_errors();
            (Ir::default(), errors)
        };

        // The eval path is error-tolerant and may swallow this, so surface it here.
        if let Some((token, depth)) = context.function_eval_overflow.take() {
            errors.push(AnalyzerError::exceed_limit(
                ExceedLimitKind::HierarchyDepth,
                depth,
                &token,
            ));
        }
        if let Some(token) = context.comptime_for_overflow.take() {
            errors.push(AnalyzerError::exceed_limit(
                ExceedLimitKind::EvaluateSize,
                context.config.evaluate_size_limit,
                &token,
            ));
        }

        (ir, errors)
    }

    pub fn analyze_pass2(
        &self,
        input: &Veryl,
        context: &mut Context,
        ir: Option<&mut Ir>,
    ) -> Vec<AnalyzerError> {
        let mut ret = Vec::new();

        symbol_table::set_defines(&context.config.defines);
        context.config.retain_component_body = ir.is_some();
        context.in_dependency = context
            .project_name()
            .is_some_and(|x| x != self.project_name);
        context.config.instance_depth_limit = self.build_opt.instance_depth_limit;
        context.config.instance_total_limit = self.build_opt.instance_total_limit;
        context.config.function_instance_depth_limit = self.build_opt.function_instance_depth_limit;
        context.config.symbol_eval_depth_limit = self.build_opt.symbol_eval_depth_limit;
        context.config.evaluate_size_limit = self.build_opt.evaluate_size_limit;
        context.config.lint_implicit_extension = self.lint_opt.width.implicit_extension;
        context.config.evaluate_array_limit = self.build_opt.evaluate_array_limit;

        let mut ir_result = Self::create_ir(context, input);
        if let Some(x) = ir {
            x.append(&mut ir_result.0);
        }
        ret.append(&mut ir_result.1);

        ret
    }

    pub fn analyze_post_pass2(ir: &Ir) -> Vec<AnalyzerError> {
        let mut ret = Vec::new();

        ret.append(&mut symbol_table::check_unused_variable());
        ret.append(&mut symbol_table::check_wavedrom());
        ret.append(&mut driver_check::check(ir));
        ret.append(&mut comb_loop_detect::check(ir));

        ret
    }

    /// Removes what one file registered in the global tables, so it can be
    /// re-analyzed or a partial fragment restore rolled back.
    ///
    /// `prj` scopes the drop to one project: the same source can be registered
    /// under several at once — two dependencies aliasing one path — and each
    /// registration must only remove what it added. `None` removes all of them,
    /// which is what a deleted file needs.
    ///
    /// `text_table` / `attribute_table` / `unsafe_table` are keyed by position
    /// rather than by project, so they are dropped whole and re-registered
    /// identically by the next parse.
    pub fn drop_file(path: PathId, prj: Option<StrId>) {
        // Must precede `drop_tokens`: it matches reference tokens against
        // their token scope.
        symbol_table::drop(path, prj);
        scope::drop_tokens(path, prj);
        text_table::drop(path);
        attribute_table::drop(path);
        unsafe_table::drop(path);
        definition_table::drop(path, prj);
    }

    pub fn clear(&self) {
        attribute_table::clear();
        crate::component_manifest_table::clear();
        connect_operation_table::clear();
        definition_table::clear();
        msb_table::clear();
        reference_table::clear();
        // `symbol_table::clear` also resets the scope arena (it re-registers
        // builtins that intern their scopes), keeping the two tables in sync.
        symbol_table::clear();
        type_dag::clear();
        resolved_type_table::clear();
        generic_inference_table::clear();
        reset_value_table::clear();
        unsafe_table::clear();
        doc_comment_table::clear();
    }
}
