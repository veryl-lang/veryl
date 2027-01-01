//! What of a run went slower than asked for, for `veryl test --format json`.
//!
//! `dataflow_declined:<module>` in `degraded_modules` is a module that settles
//! all of its comb every time (`VERYL_SIM_DIAG=dataflow` prints why).  One built
//! under `VERYL_SIM_OFF=dataflow` is not expected to do better and is not listed.

use crate::{HashMap, HashSet};
use std::sync::{Mutex, OnceLock};

fn seen() -> &'static Mutex<HashSet<String>> {
    static SEEN: OnceLock<Mutex<HashSet<String>>> = OnceLock::new();
    SEEN.get_or_init(|| Mutex::new(HashSet::default()))
}

/// Repeats collapse to one entry per (kind, module).
pub fn record_fallback(kind: &str, module: &str) {
    let Ok(mut seen) = seen().lock() else { return };
    seen.insert(format!("{kind}:{module}"));
}

fn interpreted() -> &'static Mutex<HashMap<String, usize>> {
    static INTERPRETED: OnceLock<Mutex<HashMap<String, usize>>> = OnceLock::new();
    INTERPRETED.get_or_init(|| Mutex::new(HashMap::default()))
}

/// Records that building `module` for a backend left it `statements` to
/// interpret, each of them slower than compiled ones by far.  What is always
/// interpreted is not meant: testbench blocks and large reset events.
pub fn record_interpreted(module: &str, statements: usize) {
    if statements == 0 {
        return;
    }
    let Ok(mut all) = interpreted().lock() else {
        return;
    };
    let most = all.entry(module.to_string()).or_insert(0);
    *most = statements.max(*most);
}

/// `(module, statements)` per module with statements left to interpret,
/// sorted.
pub fn interpreted_statements() -> Vec<(String, usize)> {
    let Ok(all) = interpreted().lock() else {
        return Vec::new();
    };
    let mut out: Vec<(String, usize)> = all.iter().map(|(k, v)| (k.clone(), *v)).collect();
    out.sort();
    out
}

/// Every recorded `kind:module`, sorted.
pub fn degraded_modules() -> Vec<String> {
    let Ok(seen) = seen().lock() else {
        return Vec::new();
    };
    let mut out: Vec<String> = seen.iter().cloned().collect();
    out.sort();
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fallbacks_are_recorded_once_and_sorted() {
        record_fallback("dataflow", "resid_test_b");
        record_fallback("whole_event", "resid_test_a");
        record_fallback("dataflow", "resid_test_b");
        let listed: Vec<String> = degraded_modules()
            .into_iter()
            .filter(|s| s.contains("resid_test_"))
            .collect();
        assert_eq!(
            listed,
            ["dataflow:resid_test_b", "whole_event:resid_test_a"],
            "one entry per (kind, module), sorted"
        );
    }
}
