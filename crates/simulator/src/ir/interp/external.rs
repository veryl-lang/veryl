//! User-defined component instances (`inst x: $comp::<name>`), bound to storage.
//!
//! Port directions are unknown until the component library is loaded, so a
//! connection carries both the readable expression (input use) and, for
//! plain variable connections, the variable id (output use). The runtime
//! resolves outputs through `ModuleVariables`, and turns input expressions
//! into pointer-bound `Expression`s when bound.

use crate::ir::interp;
use crate::ir::variable::VarOffset;
use veryl_analyzer::ir as air;
use veryl_analyzer::ir::ExternalParamValue;
use veryl_component_sys::PortDesc;
use veryl_parser::resource_table::StrId;
use veryl_parser::token_range::TokenRange;

/// Bound form of [`ExternalOutput`].
#[derive(Clone, Debug)]
pub struct OutputTarget {
    pub offset: VarOffset,
    pub ptr: *mut u8,
    pub native_bytes: usize,
    pub width: usize,
    pub name: StrId,
}

/// Bound form: input expressions are pointer-bound.
pub struct ExternalComponentInst {
    pub name: StrId,
    pub component: StrId,
    pub params: Vec<(StrId, ExternalParamValue)>,
    pub connects: Vec<ExternalConnectInst>,
    pub is_var_form: bool,
    pub token: TokenRange,
}

pub struct ExternalConnectInst {
    pub port: StrId,
    pub expr: interp::Expression,
    pub output: Option<OutputTarget>,
    pub input: bool,
    pub group: Option<StrId>,
    pub member: Option<StrId>,
    pub event_var: Option<air::VarId>,
    pub is_clock: bool,
    pub is_reset: bool,
    pub width: u32,
    pub deferred: Option<Box<PortDesc>>,
    pub token: TokenRange,
}
