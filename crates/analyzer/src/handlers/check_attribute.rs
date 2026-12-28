use crate::analyzer_error::AnalyzerError;
use crate::attribute::Attribute as Attr;
use crate::attribute::{AllowItem, AttributeError};
use crate::attribute_table;
use veryl_metadata::{Lint, NonPortableItem};
use veryl_parser::ParolError;
use veryl_parser::resource_table::StrId;
use veryl_parser::token_range::{TokenExt, TokenRange};
use veryl_parser::veryl_grammar_trait::*;
use veryl_parser::veryl_walker::{Handler, HandlerPoint};

#[derive(Default, PartialEq, Eq, Clone, Copy)]
enum IfdefState {
    #[default]
    None,
    SingleIfdef,
    MultiIfdef,
    Elsif,
}

#[derive(Default)]
pub struct CheckAttribute {
    pub errors: Vec<AnalyzerError>,
    point: HandlerPoint,
    ifdef_state: IfdefState,
    ifdef_pos: Vec<StrId>,
    ifdef_neg: Vec<StrId>,
    allow_in_dependencies: Vec<NonPortableItem>,
    is_dependency: bool,
    project_name: StrId,
    /// Whether the attributes being checked belong to a package or an
    /// interface declaration, the only places `#[export]` is allowed.
    export_allowed: bool,
    /// Whether the attributes being checked belong to a module, an interface
    /// or a package declaration, the only places `#[omit_project_prefix]` is
    /// allowed.
    omit_project_prefix_allowed: bool,
    /// Whether the project declares an `[[exports]]` package, where the
    /// description of what `#[export]` marks is written.
    exports_declared: bool,
}

impl CheckAttribute {
    pub fn new(
        lint_opt: &Lint,
        is_dependency: bool,
        project_name: StrId,
        exports_declared: bool,
    ) -> Self {
        Self {
            allow_in_dependencies: lint_opt.portability.allow_in_dependencies.clone(),
            is_dependency,
            project_name,
            exports_declared,
            ..Default::default()
        }
    }

    /// The attribute is the dependency author's call for their own target, so
    /// accepting it is the consumer's; otherwise an ASIC project would absorb
    /// FPGA-only constructs silently.
    fn check_portability(&mut self, attr: &Attr, arg: &Attribute) {
        if !self.is_dependency {
            return;
        }

        let Attr::Allow(item) = attr else {
            return;
        };

        let non_portable = match item {
            AllowItem::InitialAssign => NonPortableItem::InitialAssign,
            AllowItem::MultipleAssign => NonPortableItem::MultipleAssign,
            AllowItem::MissingPort
            | AllowItem::MissingResetStatement
            | AllowItem::UnusedVariable
            | AllowItem::UnassignVariable => return,
        };

        if self.allow_in_dependencies.contains(&non_portable) {
            return;
        }

        self.errors.push(AnalyzerError::non_portable_dependency(
            &non_portable.to_string(),
            &self.project_name.to_string(),
            &arg.identifier.as_ref().into(),
        ));
    }

    /// `#[export]` is attached to a package or an interface, whose description
    /// is written into an `[[exports]]` package. A dependency's own
    /// `[[exports]]` is its author's, so it is not checked here.
    fn check_export(&mut self, arg: &Attribute) {
        let reason = if !self.export_allowed {
            "can be attached to a package or an interface only"
        } else if !self.is_dependency && !self.exports_declared {
            "needs an [[exports]] entry in Veryl.toml, where its description is written"
        } else {
            return;
        };
        self.errors.push(AnalyzerError::invalid_export(
            reason,
            &arg.identifier.as_ref().into(),
        ));
    }

    fn gen_attrs(&mut self, args: &[&Attribute]) -> Vec<Option<(Attr, TokenRange)>> {
        let mut ret = Vec::new();

        for arg in args {
            let attr: Result<crate::attribute::Attribute, crate::attribute::AttributeError> =
                (*arg).try_into();
            match attr {
                Ok(attr) => {
                    self.check_portability(&attr, arg);
                    if matches!(attr, Attr::Export) {
                        self.check_export(arg);
                    }
                    if matches!(attr, Attr::OmitProjectPrefix) && !self.omit_project_prefix_allowed
                    {
                        self.errors.push(AnalyzerError::invalid_omit_project_prefix(
                            &arg.identifier.as_ref().into(),
                        ));
                    }
                    ret.push(Some((attr, arg.range())));
                }
                Err(err) => {
                    ret.push(None);
                    match err {
                        AttributeError::UnknownAttribute => {
                            self.errors.push(AnalyzerError::unknown_attribute(
                                &arg.identifier.identifier_token.to_string(),
                                &arg.identifier.as_ref().into(),
                            ));
                        }
                        AttributeError::MismatchArgs(x) => {
                            self.errors.push(AnalyzerError::mismatch_attribute_args(
                                &arg.identifier.identifier_token.to_string(),
                                x,
                                &arg.identifier.as_ref().into(),
                            ));
                        }
                    }
                }
            }
        }

        ret
    }

    fn set_attrs(&mut self, attrs: Vec<Option<(Attr, TokenRange)>>, range: TokenRange) {
        for attr in attrs {
            if let Some((attr, _)) = attr {
                attribute_table::begin(range.beg, Some(attr));
            } else {
                attribute_table::begin(range.beg, None);
            }
            attribute_table::end(range.end);
        }
    }

    fn check_ifdef(&mut self, attrs: &mut [Option<(Attr, TokenRange)>], last: bool) {
        let mut attrs: Vec<_> = attrs
            .iter_mut()
            .filter_map(|x| x.as_mut().filter(|x| x.0.is_ifdef()))
            .collect();

        // Last item can't have ifdef
        if last && !attrs.is_empty() {
            let (_, range) = &attrs[0];
            self.errors
                .push(AnalyzerError::last_item_with_define(range));
        }

        #[allow(clippy::comparison_chain)]
        if attrs.len() > 1 {
            if attrs
                .iter()
                .all(|x| matches!(x.0, Attr::Ifdef(_) | Attr::Ifndef(_)))
            {
                self.ifdef_state = IfdefState::MultiIfdef;
            } else {
                let (_, range) = &attrs[0];
                self.errors.push(AnalyzerError::ambiguous_elsif(
                    "mixed ifdef/ifndef/elsif/else in the same position",
                    range,
                ));
            }
        } else if attrs.len() == 1 {
            let (attr, range) = &mut attrs[0];
            match attr {
                Attr::Ifdef(x) => {
                    self.ifdef_state = IfdefState::SingleIfdef;
                    self.ifdef_pos.clear();
                    self.ifdef_neg.clear();
                    self.ifdef_neg.push(*x);
                }
                Attr::Ifndef(x) => {
                    self.ifdef_state = IfdefState::SingleIfdef;
                    self.ifdef_pos.clear();
                    self.ifdef_neg.clear();
                    self.ifdef_pos.push(*x);
                }
                Attr::Elsif(x, _, _) => {
                    if matches!(
                        self.ifdef_state,
                        IfdefState::SingleIfdef | IfdefState::Elsif
                    ) {
                        self.ifdef_state = IfdefState::Elsif;
                        let x = *x;
                        *attr = Attr::Elsif(x, self.ifdef_pos.clone(), self.ifdef_neg.clone());
                        self.ifdef_neg.push(x);
                    } else {
                        let msg = if self.ifdef_state == IfdefState::MultiIfdef {
                            "elsif can't be used with multiple ifdef/ifndef"
                        } else {
                            "elsif should be placed just after ifdef/ifndef"
                        };
                        self.errors.push(AnalyzerError::ambiguous_elsif(msg, range));
                    }
                }
                Attr::Else(_, _) => {
                    if matches!(
                        self.ifdef_state,
                        IfdefState::SingleIfdef | IfdefState::Elsif
                    ) {
                        *attr = Attr::Else(self.ifdef_pos.clone(), self.ifdef_neg.clone());
                        self.ifdef_state = IfdefState::None;
                    } else {
                        // Error
                        let msg = if self.ifdef_state == IfdefState::MultiIfdef {
                            "else can't be used with multiple ifdef/ifndef"
                        } else {
                            "else should be placed just after ifdef/ifndef"
                        };
                        self.errors.push(AnalyzerError::ambiguous_elsif(msg, range));
                    }
                }
                _ => unreachable!(),
            }
        } else {
            self.ifdef_state = IfdefState::None;
        }
    }

    fn attrs(&mut self, args: &[&Attribute], range: TokenRange, last: bool) {
        let mut attrs = self.gen_attrs(args);
        self.check_ifdef(&mut attrs, last);
        self.set_attrs(attrs, range);
    }

    /// An elsif/else can only chain to an ifdef/ifndef in the same group
    /// list; clear the state left by a previous list or an enclosing scope,
    /// which would otherwise let an orphan #[else] emit an unmatched `else.
    fn reset_ifdef(&mut self) {
        self.ifdef_state = IfdefState::None;
        self.ifdef_pos.clear();
        self.ifdef_neg.clear();
    }

    fn restore_ifdef(&mut self, saved: (IfdefState, Vec<StrId>, Vec<StrId>)) {
        self.ifdef_state = saved.0;
        self.ifdef_pos = saved.1;
        self.ifdef_neg = saved.2;
    }

    fn walk_module_group(&mut self, x: &ModuleGroup) {
        let attrs: Vec<_> = x
            .module_group_list
            .iter()
            .map(|x| x.attribute.as_ref())
            .collect();
        self.attrs(&attrs, x.range(), false);

        if let ModuleGroupGroup::LBraceModuleGroupGroupListRBrace(inner) =
            x.module_group_group.as_ref()
        {
            let saved_ifdef = (
                self.ifdef_state,
                self.ifdef_pos.clone(),
                self.ifdef_neg.clone(),
            );
            self.reset_ifdef();

            for item in &inner.module_group_group_list {
                self.walk_module_group(item.module_group.as_ref());
            }

            self.restore_ifdef(saved_ifdef);
        }
    }

    fn walk_generate_group(&mut self, x: &GenerateGroup) {
        let attrs: Vec<_> = x
            .generate_group_list
            .iter()
            .map(|x| x.attribute.as_ref())
            .collect();
        self.attrs(&attrs, x.range(), false);

        if let GenerateGroupGroup::LBraceGenerateGroupGroupListRBrace(inner) =
            x.generate_group_group.as_ref()
        {
            let saved_ifdef = (
                self.ifdef_state,
                self.ifdef_pos.clone(),
                self.ifdef_neg.clone(),
            );
            self.reset_ifdef();

            for item in &inner.generate_group_group_list {
                self.walk_generate_group(item.generate_group.as_ref());
            }

            self.restore_ifdef(saved_ifdef);
        }
    }
}

/// Whether a description group is a single package or interface
/// declaration.
fn is_component_declaration(group: &DescriptionGroup) -> bool {
    let DescriptionGroupGroup::DescriptionItem(x) = group.description_group_group.as_ref() else {
        return false;
    };
    let DescriptionItem::DescriptionItemOptPublicDescriptionItem(x) = x.description_item.as_ref()
    else {
        return false;
    };
    matches!(
        x.public_description_item.as_ref(),
        PublicDescriptionItem::ModuleDeclaration(_)
            | PublicDescriptionItem::PackageDeclaration(_)
            | PublicDescriptionItem::InterfaceDeclaration(_)
    )
}

fn is_package_or_interface(group: &DescriptionGroup) -> bool {
    let DescriptionGroupGroup::DescriptionItem(x) = group.description_group_group.as_ref() else {
        return false;
    };
    let DescriptionItem::DescriptionItemOptPublicDescriptionItem(x) = x.description_item.as_ref()
    else {
        return false;
    };
    matches!(
        x.public_description_item.as_ref(),
        PublicDescriptionItem::PackageDeclaration(_)
            | PublicDescriptionItem::InterfaceDeclaration(_)
    )
}

impl Handler for CheckAttribute {
    fn set_point(&mut self, p: HandlerPoint) {
        self.point = p;
    }
}

impl VerylGrammarTrait for CheckAttribute {
    fn statement_block(&mut self, arg: &StatementBlock) -> Result<(), ParolError> {
        if let HandlerPoint::Before = self.point {
            self.reset_ifdef();
            for x in &arg.statement_block_list {
                let x = x.statement_block_group.as_ref();
                let attrs: Vec<_> = x
                    .statement_block_group_list
                    .iter()
                    .map(|x| x.attribute.as_ref())
                    .collect();
                self.attrs(&attrs, x.range(), false);
            }
        }
        Ok(())
    }

    fn modport_list(&mut self, arg: &ModportList) -> Result<(), ParolError> {
        if let HandlerPoint::Before = self.point {
            self.reset_ifdef();
            let mut groups = vec![arg.modport_group.as_ref()];
            groups.extend(
                arg.modport_list_list
                    .iter()
                    .map(|x| x.modport_group.as_ref()),
            );
            let len = groups.len();
            for (i, x) in groups.iter().enumerate() {
                let attrs: Vec<_> = x
                    .modport_group_list
                    .iter()
                    .map(|x| x.attribute.as_ref())
                    .collect();
                let last = i == len - 1;
                self.attrs(&attrs, x.range(), last);
            }
        }
        Ok(())
    }

    fn enum_list(&mut self, arg: &EnumList) -> Result<(), ParolError> {
        if let HandlerPoint::Before = self.point {
            self.reset_ifdef();
            let mut groups = vec![arg.enum_group.as_ref()];
            groups.extend(arg.enum_list_list.iter().map(|x| x.enum_group.as_ref()));
            let len = groups.len();
            for (i, x) in groups.iter().enumerate() {
                let attrs: Vec<_> = x
                    .enum_group_list
                    .iter()
                    .map(|x| x.attribute.as_ref())
                    .collect();
                let last = i == len - 1;
                self.attrs(&attrs, x.range(), last);
            }
        }
        Ok(())
    }

    fn struct_union_list(&mut self, arg: &StructUnionList) -> Result<(), ParolError> {
        if let HandlerPoint::Before = self.point {
            self.reset_ifdef();
            let mut groups = vec![arg.struct_union_group.as_ref()];
            groups.extend(
                arg.struct_union_list_list
                    .iter()
                    .map(|x| x.struct_union_group.as_ref()),
            );
            let len = groups.len();
            for (i, x) in groups.iter().enumerate() {
                let attrs: Vec<_> = x
                    .struct_union_group_list
                    .iter()
                    .map(|x| x.attribute.as_ref())
                    .collect();
                let last = i == len - 1;
                self.attrs(&attrs, x.range(), last);
            }
        }
        Ok(())
    }

    fn inst_parameter_list(&mut self, arg: &InstParameterList) -> Result<(), ParolError> {
        if let HandlerPoint::Before = self.point {
            self.reset_ifdef();
            let mut groups = vec![arg.inst_parameter_group.as_ref()];
            groups.extend(
                arg.inst_parameter_list_list
                    .iter()
                    .map(|x| x.inst_parameter_group.as_ref()),
            );
            let len = groups.len();
            for (i, x) in groups.iter().enumerate() {
                let attrs: Vec<_> = x
                    .inst_parameter_group_list
                    .iter()
                    .map(|x| x.attribute.as_ref())
                    .collect();
                let last = i == len - 1;
                self.attrs(&attrs, x.range(), last);
            }
        }
        Ok(())
    }

    fn inst_port_list(&mut self, arg: &InstPortList) -> Result<(), ParolError> {
        if let HandlerPoint::Before = self.point {
            self.reset_ifdef();
            let mut groups = vec![arg.inst_port_group.as_ref()];
            groups.extend(
                arg.inst_port_list_list
                    .iter()
                    .map(|x| x.inst_port_group.as_ref()),
            );
            let len = groups.len();
            for (i, x) in groups.iter().enumerate() {
                let attrs: Vec<_> = x
                    .inst_port_group_list
                    .iter()
                    .map(|x| x.attribute.as_ref())
                    .collect();
                let last = i == len - 1;
                self.attrs(&attrs, x.range(), last);
            }
        }
        Ok(())
    }

    fn with_parameter_list(&mut self, arg: &WithParameterList) -> Result<(), ParolError> {
        if let HandlerPoint::Before = self.point {
            self.reset_ifdef();
            let mut groups = vec![arg.with_parameter_group.as_ref()];
            groups.extend(
                arg.with_parameter_list_list
                    .iter()
                    .map(|x| x.with_parameter_group.as_ref()),
            );
            let len = groups.len();
            for (i, x) in groups.iter().enumerate() {
                let attrs: Vec<_> = x
                    .with_parameter_group_list
                    .iter()
                    .map(|x| x.attribute.as_ref())
                    .collect();
                let last = i == len - 1;
                self.attrs(&attrs, x.range(), last);
            }
        }
        Ok(())
    }

    fn port_declaration_list(&mut self, arg: &PortDeclarationList) -> Result<(), ParolError> {
        if let HandlerPoint::Before = self.point {
            self.reset_ifdef();
            let mut groups = vec![arg.port_declaration_group.as_ref()];
            groups.extend(
                arg.port_declaration_list_list
                    .iter()
                    .map(|x| x.port_declaration_group.as_ref()),
            );
            let len = groups.len();
            for (i, x) in groups.iter().enumerate() {
                let attrs: Vec<_> = x
                    .port_declaration_group_list
                    .iter()
                    .map(|x| x.attribute.as_ref())
                    .collect();
                let last = i == len - 1;
                self.attrs(&attrs, x.range(), last);
            }
        }
        Ok(())
    }

    fn module_declaration(&mut self, arg: &ModuleDeclaration) -> Result<(), ParolError> {
        if let HandlerPoint::Before = self.point {
            self.reset_ifdef();
            for x in &arg.module_declaration_list {
                self.walk_module_group(x.module_group.as_ref());
            }
        }
        Ok(())
    }

    fn interface_declaration(&mut self, arg: &InterfaceDeclaration) -> Result<(), ParolError> {
        if let HandlerPoint::Before = self.point {
            self.reset_ifdef();
            for x in &arg.interface_declaration_list {
                let x = x.interface_group.as_ref();
                let attrs: Vec<_> = x
                    .interface_group_list
                    .iter()
                    .map(|x| x.attribute.as_ref())
                    .collect();
                self.attrs(&attrs, x.range(), false);
            }
        }
        Ok(())
    }

    fn generate_named_block(&mut self, arg: &GenerateNamedBlock) -> Result<(), ParolError> {
        if let HandlerPoint::Before = self.point {
            self.reset_ifdef();
            for x in &arg.generate_named_block_list {
                self.walk_generate_group(x.generate_group.as_ref());
            }
        }
        Ok(())
    }

    fn generate_optional_named_block(
        &mut self,
        arg: &GenerateOptionalNamedBlock,
    ) -> Result<(), ParolError> {
        if let HandlerPoint::Before = self.point {
            self.reset_ifdef();
            for x in &arg.generate_optional_named_block_list {
                self.walk_generate_group(x.generate_group.as_ref());
            }
        }
        Ok(())
    }

    fn package_declaration(&mut self, arg: &PackageDeclaration) -> Result<(), ParolError> {
        if let HandlerPoint::Before = self.point {
            self.reset_ifdef();
            for x in &arg.package_declaration_list {
                let x = x.package_group.as_ref();
                let attrs: Vec<_> = x
                    .package_group_list
                    .iter()
                    .map(|x| x.attribute.as_ref())
                    .collect();
                self.attrs(&attrs, x.range(), false);
            }
        }
        Ok(())
    }

    fn veryl(&mut self, arg: &Veryl) -> Result<(), ParolError> {
        if let HandlerPoint::Before = self.point {
            self.reset_ifdef();
            for x in &arg.veryl_list {
                let x = x.description_group.as_ref();
                let attrs: Vec<_> = x
                    .description_group_list
                    .iter()
                    .map(|x| x.attribute.as_ref())
                    .collect();
                self.export_allowed = is_package_or_interface(x);
                self.omit_project_prefix_allowed = is_component_declaration(x);
                self.attrs(&attrs, x.range(), false);
                self.export_allowed = false;
                self.omit_project_prefix_allowed = false;
            }
        }
        Ok(())
    }
}
