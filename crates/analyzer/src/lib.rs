pub mod analyzer;
pub mod analyzer_error;
pub mod attribute;
pub mod attribute_table;
pub mod comb_loop_detect;
pub mod component_manifest_table;
pub mod connect_operation_table;
pub mod conv;
pub mod definition_table;
pub mod driver_check;
pub mod export_description;
pub mod fragment_cache;
pub mod fragment_codec;
pub mod generic_inference_table;
pub mod handlers;
pub mod ir;
pub mod literal;
pub mod literal_table;
pub mod msb_table;
pub mod multi_sources;
pub mod namespace;
pub mod post_pass1_scope;
pub mod range_table;
pub mod reference_table;
pub mod reset_value_table;
pub mod resolved_type_table;
pub mod scope;
pub mod stopwatch;
pub mod sv_system_function;
pub mod symbol;
pub mod symbol_path;
pub mod symbol_table;
pub mod tb_component;
pub mod type_dag;
pub mod r#unsafe;
pub mod unsafe_table;
mod utils;
pub mod value;
pub mod wavedrom;
pub use analyzer::Analyzer;
pub use analyzer_error::{AnalyzerError, CachedDiagnostic, InstanceNote, SuggestedFix};
pub mod diagnostic_docs {
    include!(concat!(env!("OUT_DIR"), "/diagnostic_docs.rs"));
}
pub use conv::Context;
pub use diagnostic_docs::{DIAGNOSTIC_DOCS, DiagnosticDoc};
#[cfg(test)]
mod tests;

type HashMap<K, V> = fxhash::FxHashMap<K, V>;
type HashSet<V> = fxhash::FxHashSet<V>;
type BigInt = num_bigint::BigInt;
type BigUint = num_bigint::BigUint;
type Sign = num_bigint::Sign;

pub use smallvec::smallvec as svec;
pub type SVec<T> = smallvec::SmallVec<[T; 4]>;
