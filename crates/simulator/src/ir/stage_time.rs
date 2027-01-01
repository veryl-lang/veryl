//! Time taken by the stages of a build, for a diagnostic.

use crate::switches::Diag;
/// `VERYL_SIM_DIAG=stage`: wall time per elaboration stage.
///
/// On a large design the build dwarfs the simulation, and nothing else measures
/// it: the log lines between stages say what ran, never how long it took, so
/// the only way to find the expensive one was to timestamp the log from outside
/// and match lines up by eye.
pub(crate) struct StageTimer {
    last: Option<std::time::Instant>,
    scope: String,
}

/// Whether `VERYL_SIM_DIAG=stage` asked for stage timings.  Read once: the sort
/// consults it per call, and there are thousands of calls on a large design.
///
/// `Instant::now` panics on wasm, where the playground elaborates the same IR,
/// so the clock must stay behind this gate.
pub(crate) fn stage_time_enabled() -> bool {
    Diag::Stage.on()
}

impl StageTimer {
    pub(crate) fn new(scope: impl std::fmt::Display) -> Self {
        Self {
            last: stage_time_enabled().then(std::time::Instant::now),
            scope: scope.to_string(),
        }
    }

    pub(crate) fn mark(&mut self, stage: &str) {
        if let Some(last) = &mut self.last {
            log::info!(
                "stage_time ({}): {stage} {:.3}s",
                self.scope,
                last.elapsed().as_secs_f64()
            );
            *last = std::time::Instant::now();
        }
    }
}
