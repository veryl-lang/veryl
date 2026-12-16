use serde::{Deserialize, Serialize};
use std::fmt;
use std::path::PathBuf;
use std::str::FromStr;

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Test {
    #[serde(default)]
    pub simulator: SimType,
    #[serde(default)]
    pub dsim: DsimProperty,
    #[serde(default)]
    pub vcs: VcsProperty,
    #[serde(default)]
    pub verilator: VerilatorProperty,
    #[serde(default)]
    pub vivado: VivadoProperty,
    #[serde(default)]
    pub waveform_target: WaveFormTarget,
    #[serde(default)]
    pub waveform_format: WaveFormFormat,
    /// Time one native-simulator time step stands for in a dumped waveform,
    /// such as "1ns" or "2500ps".
    #[serde(default)]
    pub waveform_timescale: WaveFormTimescale,
    #[serde(default)]
    pub include_files: Vec<PathBuf>,
    /// `NAME` or `NAME=VALUE`, as a SystemVerilog `+define+` takes them.
    #[serde(default)]
    pub defines: Vec<String>,
    /// Base seed for per-instance component seeds. Unset draws a fresh random
    /// seed each `veryl test` run; set a value (or pass --seed) to reproduce one.
    #[serde(default)]
    pub seed: Option<u64>,
    #[serde(default)]
    pub four_state: bool,
    /// Pins the verification-component transport. Unset: build from source
    /// when cargo is available, fall back to a committed prebuilt wasm
    /// otherwise.
    #[serde(default)]
    pub component_backend: Option<ComponentBackendKind>,
    /// Modules whose instances share one schedule and one compiled code in
    /// the native simulator. Worth it for a large module instantiated many
    /// times; the boundary between the instances and their parent costs some
    /// run time.
    #[serde(default)]
    pub shared_modules: Vec<String>,
}

impl Test {
    /// Adds `overrides` to `defines`, each replacing an entry of the same name.
    pub fn merge_defines(&mut self, overrides: &[String]) {
        for define in overrides {
            let (name, _) = split_define(define);
            self.defines.retain(|x| split_define(x).0 != name);
            self.defines.push(define.clone());
        }
    }
}

/// Splits a `NAME=VALUE` define into its name and value.
pub fn split_define(define: &str) -> (&str, Option<&str>) {
    match define.split_once('=') {
        Some((name, value)) => (name, Some(value)),
        None => (define, None),
    }
}

#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub enum ComponentBackendKind {
    #[serde(rename = "native")]
    Native,
    #[serde(rename = "wasm")]
    Wasm,
}

#[derive(Clone, Copy, Debug, Default, Serialize, Deserialize, PartialEq, Eq)]
pub enum SimType {
    #[default]
    #[serde(rename = "verilator")]
    Verilator,
    #[serde(rename = "vcs")]
    Vcs,
    #[serde(rename = "dsim")]
    Dsim,
    #[serde(rename = "vivado")]
    Vivado,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DsimProperty {
    #[serde(default)]
    pub compile_args: Vec<String>,
    #[serde(default)]
    pub simulate_args: Vec<String>,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VcsProperty {
    #[serde(default)]
    pub compile_args: Vec<String>,
    #[serde(default)]
    pub simulate_args: Vec<String>,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VerilatorProperty {
    #[serde(default)]
    pub compile_args: Vec<String>,
    #[serde(default)]
    pub simulate_args: Vec<String>,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VivadoProperty {
    #[serde(default)]
    pub compile_args: Vec<String>,
    #[serde(default)]
    pub elaborate_args: Vec<String>,
    #[serde(default)]
    pub simulate_args: Vec<String>,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize, PartialEq, Eq)]
#[serde(tag = "type")]
pub enum WaveFormTarget {
    #[default]
    #[serde(rename = "target")]
    Target,
    #[serde(rename = "directory")]
    Directory { path: PathBuf },
}

#[derive(Clone, Copy, Debug, Default, Serialize, Deserialize, PartialEq, Eq)]
pub enum WaveFormFormat {
    #[default]
    #[serde(rename = "vcd")]
    Vcd,
    #[serde(rename = "fst")]
    Fst,
}

impl WaveFormFormat {
    pub fn extension(self) -> &'static str {
        match self {
            WaveFormFormat::Vcd => "vcd",
            WaveFormFormat::Fst => "fst",
        }
    }
}

/// The time one native-simulator time step stands for in a waveform: a
/// positive integer followed by a unit (`s`, `ms`, `us`, `ns`, `ps` or `fs`),
/// such as `"1us"` or `"2500ps"`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(try_from = "String", into = "String")]
pub struct WaveFormTimescale {
    magnitude: u64,
    /// Power of ten of the unit, e.g. -9 for `ns`.
    unit_exponent: i8,
}

const TIMESCALE_UNITS: [(&str, i8); 6] = [
    ("s", 0),
    ("ms", -3),
    ("us", -6),
    ("ns", -9),
    ("ps", -12),
    ("fs", -15),
];

impl Default for WaveFormTimescale {
    fn default() -> Self {
        WaveFormTimescale {
            magnitude: 1,
            unit_exponent: -6,
        }
    }
}

impl WaveFormTimescale {
    /// The step as `multiplier * 10^exponent`, with as many trailing zeros of
    /// the multiplier moved into the exponent as keep it at most 0 (seconds).
    /// Waveform formats only hold a power-of-ten timescale, so the rest of the
    /// step goes into a multiplier on each timestamp.
    pub fn normalized(self) -> (u64, i8) {
        let mut multiplier = self.magnitude;
        let mut exponent = self.unit_exponent;
        while multiplier.is_multiple_of(10) && exponent < 0 {
            multiplier /= 10;
            exponent += 1;
        }
        (multiplier, exponent)
    }
}

impl FromStr for WaveFormTimescale {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        let s = s.trim();
        let split = s.find(|c: char| !c.is_ascii_digit()).unwrap_or(s.len());
        let (number, unit) = s.split_at(split);
        let invalid = |reason: &str| format!("invalid waveform timescale \"{s}\": {reason}");
        let magnitude: u64 = number
            .parse()
            .map_err(|_| invalid("expected an integer and a unit, e.g. \"1ns\""))?;
        if magnitude == 0 {
            return Err(invalid("must be greater than zero"));
        }
        let unit = unit.trim();
        let unit_exponent = TIMESCALE_UNITS
            .iter()
            .find(|(name, _)| *name == unit)
            .map(|(_, exp)| *exp)
            .ok_or_else(|| invalid("unit must be one of s, ms, us, ns, ps, fs"))?;
        Ok(WaveFormTimescale {
            magnitude,
            unit_exponent,
        })
    }
}

impl TryFrom<String> for WaveFormTimescale {
    type Error = String;

    fn try_from(value: String) -> Result<Self, Self::Error> {
        value.parse()
    }
}

impl From<WaveFormTimescale> for String {
    fn from(value: WaveFormTimescale) -> Self {
        value.to_string()
    }
}

impl fmt::Display for WaveFormTimescale {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let unit = TIMESCALE_UNITS
            .iter()
            .find(|(_, exp)| *exp == self.unit_exponent)
            .map_or("s", |(name, _)| *name);
        write!(f, "{}{}", self.magnitude, unit)
    }
}
