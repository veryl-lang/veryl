pub mod backend;
pub mod component;
mod edge_levels;
#[cfg(not(target_family = "wasm"))]
mod event_threads;
pub mod file_table;
mod fingerprint;
pub(crate) mod format;
mod helper;
pub mod ir;
pub(crate) mod marks;
pub mod output_buffer;
mod parallel;
pub mod queue_table;
pub mod random_table;
pub mod residency;
pub mod runtime_arg;
pub mod sim_status;
mod sim_threads;
pub mod simulator;
pub mod simulator_error;
pub mod string_pool;
pub(crate) mod switches;
pub(crate) mod tb_dirty;
pub mod testbench;
pub mod wave_dumper;
pub mod wavedrom;
pub mod wide_ops;
pub(crate) mod write_log;

pub use ir::Config;
pub use sim_threads::set_threads;
pub use simulator::Simulator;
pub use simulator_error::SimulatorError;

/// Stack size for threads that walk user-design IR (conv over nested
/// statements, code generation): the recursion depth is bounded
/// by design nesting, but a deep decoder chain exceeds the 2 MiB
/// spawned-thread default under debug frame sizes.  Reserved virtual memory
/// only — untouched pages are never committed.
pub const IR_WALK_STACK_BYTES: usize = 64 * 1024 * 1024;

pub use backend::FuncPtr;

#[cfg(test)]
mod tests;

type HashMap<K, V> = fxhash::FxHashMap<K, V>;
type HashSet<V> = fxhash::FxHashSet<V>;
