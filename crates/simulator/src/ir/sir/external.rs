use super::{ComponentRefMember, Expression};
use crate::ir::variable::{VarOffset, native_bytes as calc_native_bytes};
use veryl_analyzer::ir as air;
use veryl_analyzer::ir::ExternalParamValue;
use veryl_component_sys::{PortDesc, PortDescDir};
use veryl_parser::resource_table::{self, StrId};
use veryl_parser::token_range::TokenRange;

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct ExternalComponent {
    /// Instance name in the testbench.
    pub name: StrId,
    /// Component export name (`$comp::<name>`).
    pub component: StrId,
    pub params: Vec<(StrId, ExternalParamValue)>,
    pub connects: Vec<ExternalConnect>,
    /// True for the method-only `var` form; checked against the
    /// component's declared kind at load time.
    pub is_var_form: bool,
    #[serde(with = "crate::ir::keep::encode::token")]
    pub token: TokenRange,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct ExternalConnect {
    pub port: StrId,
    pub expr: Expression,
    /// The connected variable when the connection is a plain (unindexed,
    /// unselected) variable reference — the only form usable as a
    /// component output.
    pub output: Option<ExternalOutput>,
    /// Whether the port is offered to the component as an input (false
    /// for modport output members).
    pub input: bool,
    /// Unused-port check group for modport-expanded members.
    pub group: Option<StrId>,
    /// The interface member name of a modport-expanded connection; the
    /// component's ports bind to it by the manifest's (group, member)
    /// record.
    pub member: Option<StrId>,
    /// The variable, and its element, that a clock/reset event fires on.
    /// Matches `output` for plain connections; modport input members carry
    /// it separately.
    pub event_var: Option<(air::VarId, u32)>,
    pub is_clock: bool,
    pub is_reset: bool,
    pub width: u32,
    /// For a variable a method call passes by reference: what the component
    /// is told about the port. It is bound when the component is built and
    /// handed to the component, its clock or reset firing it, from the call.
    #[serde(with = "crate::ir::keep::encode::port_desc")]
    pub deferred: Option<Box<PortDesc>>,
    #[serde(with = "crate::ir::keep::encode::token")]
    pub token: TokenRange,
}

impl ExternalComponent {
    pub(crate) fn deferred_connect(
        &mut self,
        member: ComponentRefMember,
        token: TokenRange,
    ) -> u32 {
        let dir = member.desc.dir;
        let offset = plain_offset(&member.expr);
        if offset.is_some()
            && let Some(idx) = self.connects.iter().position(|c| {
                c.deferred.as_deref() == Some(&member.desc) && plain_offset(&c.expr) == offset
            })
        {
            return idx as u32;
        }
        let output = match (dir, &member.expr) {
            (
                PortDescDir::Output,
                Expression::Variable {
                    var_offset,
                    var_full_width,
                    ..
                },
            ) => Some(ExternalOutput {
                offset: *var_offset,
                native_bytes: calc_native_bytes(*var_full_width),
                width: *var_full_width,
                name: resource_table::insert_str(&member.desc.path),
            }),
            _ => None,
        };
        self.connects.push(ExternalConnect {
            port: StrId::default(),
            expr: member.expr,
            output,
            input: dir != PortDescDir::Output,
            group: None,
            member: None,
            event_var: member.event_var,
            is_clock: dir == PortDescDir::Clock,
            is_reset: dir == PortDescDir::Reset,
            width: member.desc.width,
            deferred: Some(Box::new(member.desc)),
            token,
        });
        (self.connects.len() - 1) as u32
    }
}

/// The variable a component output drives, located by storage rather than
/// by id: a component of a nested test module drives a variable of a child
/// scope, whose id means nothing at the top.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct ExternalOutput {
    pub offset: VarOffset,
    pub native_bytes: usize,
    pub width: usize,
    /// Hierarchical variable name, for diagnostics.
    pub name: StrId,
}

pub(crate) fn plain_offset(expr: &Expression) -> Option<VarOffset> {
    match expr {
        Expression::Variable {
            var_offset,
            select: None,
            dynamic_select: None,
            ..
        } => Some(*var_offset),
        _ => None,
    }
}
