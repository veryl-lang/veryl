//! Switches for developing the simulator, read once.  Each variable takes a
//! comma-separated list of names: `VERYL_SIM_DIAG` reports on stderr,
//! `VERYL_SIM_CHECK` verifies while running, `VERYL_SIM_OFF` leaves a step out
//! for comparison.  None of them may change what a simulation computes.

use std::sync::OnceLock;

/// The entries of `set`, the value of `var`: each a name with what follows a
/// `:` in it.
fn parse(var: &str, set: &str, known: &[&str]) -> Vec<(String, Option<String>)> {
    let mut ret = Vec::new();
    for x in set.split(',').map(str::trim).filter(|x| !x.is_empty()) {
        let (name, value) = match x.split_once(':') {
            Some((n, v)) => (n, Some(v.to_string())),
            None => (x, None),
        };
        if known.contains(&name) {
            ret.push((name.to_string(), value));
        } else {
            eprintln!(
                "warning: {var} has no `{name}`; it takes {}",
                known.join(", ")
            );
        }
    }
    ret
}

macro_rules! switches {
    ($(#[$m:meta])* $t:ident, $var:literal, $($(#[$vm:meta])* $v:ident = $name:literal,)*) => {
        $(#[$m])*
        #[derive(Clone, Copy)]
        pub enum $t {
            $($(#[$vm])* $v,)*
        }

        impl $t {
            const NAMES: &'static [&'static str] = &[$($name),*];

            fn entry(self) -> Option<&'static (String, Option<String>)> {
                static SET: OnceLock<Vec<(String, Option<String>)>> = OnceLock::new();
                let set = SET.get_or_init(|| {
                    parse($var, &std::env::var($var).unwrap_or_default(), Self::NAMES)
                });
                set.iter().find(|x| x.0 == Self::NAMES[self as usize])
            }

            /// Whether the variable names it.
            pub fn on(self) -> bool {
                self.entry().is_some()
            }
        }
    };
}

switches! {
    /// `VERYL_SIM_DIAG`
    Diag, "VERYL_SIM_DIAG",
    /// Per event and for the comb, how much is compiled and how much is left
    /// to the interpreter.
    Backend = "backend",
    /// Statements left to the interpreter in the settle loop.
    Interp = "interp",
    /// What native code generation refused, and why.
    Native = "native",
    /// Machine code symbols for `perf`.
    Perfmap = "perfmap",
    /// Why a module gets no dataflow settle, and what its settles did.
    Dataflow = "dataflow",
    EventGate = "event-gate",
    /// Why clock events are not run on threads.
    EventThreads = "event-threads",
    /// Time per statement of the events.
    Event = "event",
    WriteLog = "write-log",
    /// A hash of the flops after every step.
    StateDigest = "state-digest",
    DerivedClock = "derived-clock",
    MasterCone = "master-cone",
    /// Every variable that `VERYL_STEP_WATCH` can name.
    Variables = "variables",
    /// The storage offset of every variable element.
    Varmap = "varmap",
    /// Wall time per build stage.
    Stage = "stage",
    /// Why the comb needs more than one pass.
    Pass = "pass",
    /// Combinational cycles, by statement.
    Scc = "scc",
    /// The statements of those cycles with their sources.
    SccTrace = "scc-trace",
    Owners = "owners",
    Hier = "hier",
    CombLayout = "comb-layout",
    InstLayout = "inst-layout",
    SiteTable = "site-table",
    DeadVar = "dead-var",
    FieldUnfuse = "field-unfuse",
    ResetFuse = "reset-fuse",
    MultiWrite = "multi-write",
}

switches! {
    /// `VERYL_SIM_CHECK`
    Check, "VERYL_SIM_CHECK",
    /// One more settle pass must change nothing.
    Settle = "settle",
    /// Every Nth settle through cells (`dataflow:N`, else 64) against all
    /// comb statements.
    Dataflow = "dataflow",
    /// Fail where `dataflow` would report.
    Panic = "panic",
    /// A master cone settle against a full one.
    MasterCone = "master-cone",
    /// Every template cell again after each settle.
    HierCells = "hier-cells",
    /// A variable that moved without its wave granule marked.
    Wave = "wave",
}

impl Check {
    /// What follows its name and a `:`.
    pub fn value(self) -> Option<&'static str> {
        self.entry()?.1.as_deref()
    }
}

switches! {
    /// `VERYL_SIM_OFF`
    Off, "VERYL_SIM_OFF",
    /// Every settle runs the whole comb: slow.
    Dataflow = "dataflow",
    EventGate = "event-gate",
    CombFusion = "comb-fusion",
    CombLayout = "comb-layout",
    DeadVar = "dead-var",
    FieldUnfuse = "field-unfuse",
    PackedArrays = "packed-arrays",
    PortAlias = "port-alias",
    ResetFuse = "reset-fuse",
    VersionSplit = "version-split",
    /// Every testbench statement settles.
    TbFilter = "tb-filter",
    /// Every wave granule is compared.
    WaveGate = "wave-gate",
    /// Instructions not every x86-64 processor has.
    #[cfg_attr(not(target_arch = "x86_64"), allow(dead_code))]
    CpuFeatures = "cpu-features",
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn entries_are_known_names_with_their_values() {
        let set = parse("X", "a, b:16,,c,a:", &["a", "b"]);
        let set: Vec<_> = set.iter().map(|(n, v)| (&n[..], v.as_deref())).collect();
        assert_eq!(set, [("a", None), ("b", Some("16")), ("a", Some(""))]);
    }
}
