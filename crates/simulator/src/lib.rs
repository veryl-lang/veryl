pub mod backend;
pub mod component;
#[cfg(not(target_family = "wasm"))]
mod event_threads;
pub mod file_table;
pub mod ir;
pub mod output_buffer;
pub mod queue_table;
pub mod random_table;
pub mod residency;
pub mod runtime_arg;
pub mod sim_status;
mod sim_threads;
pub mod simulator;
pub mod simulator_error;
pub mod string_pool;
pub(crate) mod tb_dirty;
pub mod testbench;
pub mod wave_dumper;
pub mod wavedrom;
pub mod wide_ops;

pub use ir::Config;
pub use sim_threads::set_threads;
pub use simulator::Simulator;
pub use simulator_error::SimulatorError;

/// Stack size for threads that walk user-design IR (conv over nested
/// statements, the AOT-C expression emitter): the recursion depth is bounded
/// by design nesting, but a deep decoder chain exceeds the 2 MiB
/// spawned-thread default under debug frame sizes.  Reserved virtual memory
/// only — untouched pages are never committed.
pub const IR_WALK_STACK_BYTES: usize = 64 * 1024 * 1024;

// 4th arg `ff_delta`: byte delta from the base the chunk was compiled at to this
// instance's ff base, added to baked FF write-log offsets so a relocated
// (cache-reused) chunk records absolute `ff_values` offsets. 0 when not reused.
pub type FuncPtr = unsafe extern "system" fn(*const u8, *const u8, *mut u8, isize);
/// `FuncPtr` returning nonzero when the comb it watches changed.
pub type ReportFuncPtr = unsafe extern "system" fn(*const u8, *const u8, *mut u8, isize) -> u64;

#[cfg(test)]
mod tests;

type HashMap<K, V> = fxhash::FxHashMap<K, V>;
type HashSet<V> = fxhash::FxHashSet<V>;

/// Local diagnostic: `VERYL_TIMELINE=1` prints `TL <unix_s> <event>` to stderr.
#[cfg(not(target_family = "wasm"))]
pub fn timeline(ev: std::fmt::Arguments) {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    if *ON.get_or_init(|| std::env::var("VERYL_TIMELINE").is_ok()) {
        let t = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_secs_f64();
        eprintln!("TL {t:.3} {ev}");
    }
    // Local diagnostic: `VERYL_PERF_CTL=<ctl fifo>:<ack fifo>` drives
    // `perf stat/record --delay=-1 --control fifo:...` so the counters
    // cover the simulation only.
    let ev = ev.to_string();
    let cmd = match ev.as_str() {
        "run_start" => "enable",
        "run_end" => "disable",
        _ => return,
    };
    if let Ok(v) = std::env::var("VERYL_PERF_CTL") {
        use std::io::{Read, Write};
        if let Some((ctl, ack)) = v.split_once(':') {
            if let Ok(mut f) = std::fs::OpenOptions::new().write(true).open(ctl) {
                let _ = writeln!(f, "{cmd}");
            }
            if let Ok(mut f) = std::fs::File::open(ack) {
                let mut buf = [0u8; 5];
                let _ = f.read(&mut buf);
            }
        }
    }
}
