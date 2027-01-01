//! What of a design is compiled, and what tells statement lists apart.

use crate::ir::Config;
use crate::ir::sir;

/// What a configuration compiles statements with.
#[derive(Clone, Copy, Default)]
pub struct Compiler {
    /// Off, every statement is left to the interpreter.
    native: bool,
}

impl Compiler {
    #[cfg(target_family = "wasm")]
    pub fn for_config(_: &Config) -> Self {
        Self::default()
    }

    #[cfg(not(target_family = "wasm"))]
    pub fn for_config(config: &Config) -> Self {
        Self {
            native: config.use_jit && super::lir::enabled(),
        }
    }

    /// Whether anything is compiled at all.
    pub fn compiles(&self) -> bool {
        self.native
    }

    /// Whether a cell may hold `stmt`.
    pub fn takes(&self, stmt: &sir::Statement) -> bool {
        #[cfg(not(target_family = "wasm"))]
        return self.native && super::lir::may_convert(stmt, false);
        #[cfg(target_family = "wasm")]
        {
            let _ = stmt;
            false
        }
    }
}
