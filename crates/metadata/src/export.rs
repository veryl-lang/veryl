use serde::{Deserialize, Serialize};
use std::path::PathBuf;

/// A cargo package importing the packages and interfaces marked `#[export]`
/// with `veryl_component::import!`, declared as an `[[exports]]` entry.
/// Their description (`veryl.types.json`) is written into it.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Export {
    /// Path to the cargo package, relative to the directory containing
    /// Veryl.toml.
    pub path: PathBuf,
}
