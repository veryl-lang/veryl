use clap::{Args, Parser, Subcommand, ValueEnum};
use std::ffi::OsString;
use std::path::PathBuf;

pub mod cmd_build;
pub mod cmd_check;
pub mod cmd_clean;
pub mod cmd_doc;
pub mod cmd_dump;
pub mod cmd_fmt;
pub mod cmd_init;
pub mod cmd_mcp;
pub mod cmd_metadata;
pub mod cmd_migrate;
pub mod cmd_new;
pub mod cmd_publish;
pub mod cmd_register;
pub mod cmd_synth;
pub mod cmd_test;
pub mod cmd_translate;
pub mod cmd_update;
pub mod component_publish;
pub mod context;
pub mod diff;
pub mod doc;
mod explain;
pub mod export_types;
pub mod external_subcommand;
pub mod incremental;
pub(crate) mod mcp_docs;
pub mod pipeline;
pub mod runner;
pub mod stopwatch;
pub mod utils;
pub use stopwatch::StopWatch;

// ---------------------------------------------------------------------------------------------------------------------
// Opt
// ---------------------------------------------------------------------------------------------------------------------

#[derive(Parser)]
#[command(author, version, about, long_about = None)]
#[command(override_usage = "veryl [OPTIONS] <COMMAND>")]
#[command(after_help = "\n... See all commands with --list")]
#[command(propagate_version = true)]
#[clap(version(veryl_metadata::VERYL_VERSION))]
#[clap(long_version(veryl_metadata::VERYL_VERSION))]
pub struct Opt {
    /// No output printed to stdout
    #[arg(long, global = true)]
    pub quiet: bool,

    /// Use verbose output
    #[arg(long, global = true)]
    pub verbose: bool,

    /// Use trace output
    #[arg(long, global = true)]
    pub trace: bool,

    /// Generate tab-completion
    #[arg(long, global = true, hide = true)]
    pub completion: Option<CompletionShell>,

    /// List all commands
    #[arg(long)]
    pub list: bool,

    #[command(subcommand)]
    pub command: Option<Commands>,
}

#[derive(Clone, ValueEnum)]
#[clap(rename_all = "lower")]
pub enum CompletionShell {
    Bash,
    Elvish,
    Fish,
    PowerShell,
    Zsh,
}

#[derive(Subcommand)]
pub enum Commands {
    New(OptNew),
    Init(OptInit),
    Fmt(OptFmt),
    Check(OptCheck),
    Build(OptBuild),
    Clean(OptClean),
    Update(OptUpdate),
    Publish(OptPublish),
    Register(OptRegister),
    Migrate(OptMigrate),
    Doc(OptDoc),
    Metadata(OptMetadata),
    Dump(OptDump),
    Test(OptTest),
    Synth(OptSynth),
    Translate(OptTranslate),
    Mcp(OptMcp),
    #[command(external_subcommand)]
    External(Vec<OsString>),
}

/// Run a Model Context Protocol (MCP) server over stdio
#[derive(Args, Clone, Debug, Default)]
pub struct OptMcp {}

/// Translate SystemVerilog files into Veryl source
#[derive(Args)]
pub struct OptTranslate {
    /// Input SystemVerilog files. Each `foo.sv` produces a sibling `foo.veryl`.
    pub files: Vec<PathBuf>,

    /// Write the result to stdout instead of writing files. Useful for piping
    /// or redirecting to a non-default path.
    #[arg(long)]
    pub stdout: bool,

    /// Fail if any unsupported constructs are encountered
    #[arg(long)]
    pub strict: bool,

    /// Skip the Veryl formatter pass and emit the raw translator output
    #[arg(long = "no-format")]
    pub no_format: bool,
}

/// Create a new project
#[derive(Args)]
pub struct OptNew {
    pub path: PathBuf,

    /// Create a user-defined verification component (a Rust cargo package
    /// usable as `$comp::<name>`) instead of a Veryl project
    #[arg(long)]
    pub component: bool,

    /// Generate an AGENTS.md guide for AI agents working in the project
    #[arg(long)]
    pub agent: bool,
}

/// Create a new project in an existing directory
#[derive(Args)]
pub struct OptInit {
    #[arg(default_value = ".")]
    pub path: PathBuf,

    /// Generate an AGENTS.md guide for AI agents working in the project
    #[arg(long)]
    pub agent: bool,
}

/// Format the current project
#[derive(Args)]
pub struct OptFmt {
    /// Target files
    pub files: Vec<PathBuf>,

    /// Run fmt in check mode
    #[arg(long)]
    pub check: bool,
}

/// Analyze the current project
#[derive(Args, Clone, Debug, Default)]
pub struct OptCheck {
    /// Target files
    pub files: Vec<PathBuf>,

    /// Automatically apply fixes for supported diagnostics (e.g. unused variables and wrong separators)
    #[arg(long)]
    pub fix: bool,

    /// Output format: `pretty` (human-readable summary, default) or `json`
    /// (machine-readable report on stdout)
    #[arg(long, value_enum, default_value_t)]
    pub format: Format,

    /// Report format version (only with `--format json`; currently 1)
    #[arg(long = "format-version")]
    pub format_version: Option<u32>,

    /// Explain an analyzer diagnostic code (e.g. `unused_variable`), or list
    /// every code when CODE is omitted. Runs without a project.
    #[arg(long, value_name = "CODE", conflicts_with_all = ["files", "fix"])]
    pub explain: Option<Option<String>>,
}

/// Build the target codes corresponding to the current project
#[derive(Args)]
pub struct OptBuild {
    /// Target files
    pub files: Vec<PathBuf>,

    /// Run build in check mode
    #[arg(long)]
    pub check: bool,

    /// Directory for build outputs, overriding the project path derived
    /// from Veryl.toml. Relative paths resolve against the current
    /// working directory.
    #[arg(long, value_name = "DIR")]
    pub out_dir: Option<PathBuf>,
}

/// Clean-up the current project
#[derive(Args)]
pub struct OptClean {}

/// Update dependencies
#[derive(Args)]
pub struct OptUpdate {}

/// Publish the current project
#[derive(Args)]
pub struct OptPublish {
    /// Bump version
    #[arg(long)]
    pub bump: Option<BumpKind>,
}

/// Register the current project with the Veryl registry
#[derive(Args)]
pub struct OptRegister {
    /// Register without the confirmation prompt
    #[arg(long)]
    pub yes: bool,
}

/// Migrate breaking changes from the previous version
#[derive(Args)]
pub struct OptMigrate {
    /// Target files
    pub files: Vec<PathBuf>,

    /// Run fmt in check mode
    #[arg(long)]
    pub check: bool,
}

/// Build the document corresponding to the current project
#[derive(Args)]
pub struct OptDoc {
    /// Target files
    pub files: Vec<PathBuf>,
}

/// Execute tests
#[derive(Args)]
pub struct OptTest {
    /// Target files
    pub files: Vec<PathBuf>,

    /// Test name filter (substring match)
    #[arg(short = 't', long = "test")]
    pub test: Option<String>,

    /// Simulator
    #[arg(long, value_enum)]
    pub sim: Option<SimType>,

    /// Dump waveform
    #[arg(long)]
    pub wave: bool,

    /// Native-simulator code-generation backend (default: cranelift)
    #[arg(long, value_enum, default_value = "cranelift")]
    pub backend: Backend,

    /// Check the compiled code of the native simulator against its
    /// interpreter, panicking on divergence.  Takes an optional stride: check
    /// only every Nth event fire and settle (default 64 when given with no
    /// value); `--backend-validate 1` = every one.
    #[arg(long, num_args = 0..=1, default_missing_value = "64", value_name = "STRIDE")]
    pub backend_validate: Option<u64>,

    /// Native simulator only: evaluate the independent clock events of an
    /// edge, and the instances of `[test].shared_modules`, on N threads.
    /// 0 or 1 runs serially. Overrides `VERYL_SIM_THREADS`.
    #[arg(long, value_name = "N")]
    pub sim_threads: Option<usize>,

    /// Disable FF classification optimization (force all always_ff variables to FF)
    #[arg(long)]
    pub disable_ff_opt: bool,

    /// Settle combinational logic that has no one-pass evaluation order in
    /// several passes instead of reporting it as an error
    #[arg(long)]
    pub allow_multi_pass: bool,

    /// Run only ignored tests
    #[arg(long)]
    pub ignored: bool,

    /// Run both ignored and non-ignored tests
    #[arg(long)]
    pub include_ignored: bool,

    /// Define a name visible to `#[ifdef]`, optionally with a value read by
    /// `$define::NAME` (can be specified multiple times).
    /// Overrides the same name in `[test].defines` from Veryl.toml.
    #[arg(short = 'D', long = "define", value_name = "NAME[=VALUE]")]
    pub define: Vec<String>,

    /// Stream `$display`/`$write` output live instead of buffering it per test.
    /// Output from concurrently-running tests may interleave. Buffering is also
    /// skipped automatically when tests run on a single worker.
    #[arg(long, alias = "nocapture")]
    pub no_capture: bool,

    /// Base seed for user-defined component instances. Unset (and no
    /// `[test].seed`) draws a fresh random seed each run; pass a value to
    /// reproduce a previous run. Overrides `[test].seed` in Veryl.toml.
    #[arg(long)]
    pub seed: Option<u64>,

    /// Runtime argument passed to every test run: `NAME` gives a flag,
    /// `NAME=VALUE` a value (split at the first `=`). Can be specified
    /// multiple times; the last one given for a name wins. Read with
    /// `$tb::runtime_args`, by components, and passed to SystemVerilog
    /// simulators as `+NAME` / `+NAME=VALUE`.
    #[arg(long = "runtime-arg", value_name = "NAME[=VALUE]")]
    pub runtime_arg: Vec<String>,

    /// Run native tests in four-state (X/Z) mode. Also settable via
    /// `[test].four_state`.
    #[arg(long = "4state")]
    pub four_state: bool,

    /// Output format: `pretty` (human-readable summary, default) or `json`
    /// (machine-readable report on stdout)
    #[arg(long, value_enum, default_value_t)]
    pub format: Format,

    /// Report format version (only with `--format json`; currently only 1)
    #[arg(long = "format-version")]
    pub format_version: Option<u32>,
}

/// Native-simulator code-generation backend selected by `veryl test --backend`.
/// Named by codegen mechanism rather than jit/aot (both `cranelift` and `cc`
/// compile to native code at run time, so the meaningful axis is *which*
/// compiler, not jit-vs-aot).
#[derive(Clone, Copy, Debug, Default, ValueEnum)]
pub enum Backend {
    /// Walk the IR statement tree each cycle (no codegen).
    Interpret,
    /// Machine code generated in-process, by Cranelift where the built-in
    /// code generator does not cover the platform or the construct.
    #[default]
    Cranelift,
    /// Emit C and compile via an external C compiler (comb + event + async),
    /// falling back to Cranelift for uncovered stmts / when no `cc` is present.
    Cc,
}

#[derive(Clone, Copy, Debug, ValueEnum)]
pub enum SimType {
    /// Verilator
    Verilator,
    /// Synopsys VCS
    Vcs,
    /// Altair DSim
    Dsim,
    /// AMD Vivado Simulator
    Vivado,
}

impl From<SimType> for veryl_metadata::SimType {
    fn from(x: SimType) -> Self {
        match x {
            SimType::Dsim => veryl_metadata::SimType::Dsim,
            SimType::Verilator => veryl_metadata::SimType::Verilator,
            SimType::Vcs => veryl_metadata::SimType::Vcs,
            SimType::Vivado => veryl_metadata::SimType::Vivado,
        }
    }
}

#[derive(Clone, Copy, Default, Debug, ValueEnum)]
pub enum BumpKind {
    /// Increment majoir version
    Major,
    /// Increment minor version
    Minor,
    /// Increment patch version
    #[default]
    Patch,
}

impl From<BumpKind> for veryl_metadata::BumpKind {
    fn from(x: BumpKind) -> Self {
        match x {
            BumpKind::Major => veryl_metadata::BumpKind::Major,
            BumpKind::Minor => veryl_metadata::BumpKind::Minor,
            BumpKind::Patch => veryl_metadata::BumpKind::Patch,
        }
    }
}

/// Dump metadata of the current packege
#[derive(Args)]
pub struct OptMetadata {
    /// output format
    #[arg(long, value_enum, default_value_t)]
    pub format: Format,

    /// metadata output format version
    #[arg(long = "format-version")]
    pub format_version: Option<u32>,
}

#[derive(Clone, Copy, Default, Debug, ValueEnum)]
pub enum Format {
    #[default]
    Pretty,
    Json,
}

/// Mirrors `veryl metadata`'s `--format-version` so `synth`/`test` behave the
/// same. Only version 1 exists yet.
pub(crate) fn check_format_version(format: Format, version: Option<u32>) -> miette::Result<()> {
    if let Some(v) = version {
        if !matches!(format, Format::Json) {
            miette::bail!("--format-version is only supported with --format json");
        }
        if v != 1 {
            miette::bail!("unsupported --format-version {v}; supported versions: 1");
        }
    }
    Ok(())
}

/// Dump debug info
#[derive(Args)]
pub struct OptDump {
    /// Target files
    pub files: Vec<PathBuf>,

    /// output syntex tree
    #[arg(long)]
    pub syntax_tree: bool,

    /// output symbol table
    #[arg(long)]
    pub symbol_table: bool,

    /// output namespace table
    #[arg(long)]
    pub namespace_table: bool,

    /// output type dag
    #[arg(long)]
    pub type_dag: bool,

    /// output file dag
    #[arg(long)]
    pub file_dag: bool,

    /// output attribute table
    #[arg(long)]
    pub attribute_table: bool,

    /// output unsafe table
    #[arg(long)]
    pub unsafe_table: bool,

    /// output IR
    #[arg(long)]
    pub ir: bool,

    /// Define a name visible to `#[ifdef]`, optionally with a value read by
    /// `$define::NAME` (can be specified multiple times)
    #[arg(short = 'D', long = "define", value_name = "NAME[=VALUE]")]
    pub define: Vec<String>,
}

/// Synthesize to a simple gate-level netlist and report area / critical path.
///
/// Design-parameter knobs (`clock_freq`, `activity`) and the default `top` /
/// `timing_paths` live in the `[synth]` section of `Veryl.toml`. CLI
/// `--top` and `--timing-paths` override the toml setting when supplied.
#[derive(Args)]
pub struct OptSynth {
    /// Target files
    pub files: Vec<PathBuf>,

    /// Top module name (overrides `synth.top` in Veryl.toml; otherwise
    /// inferred from the first user module)
    #[arg(long)]
    pub top: Option<String>,

    /// Number of worst-delay endpoints to report when dumping timing
    /// (overrides `synth.timing_paths` in Veryl.toml)
    #[arg(long)]
    pub timing_paths: Option<usize>,

    /// Output format: `pretty` (human-readable summary, default) or `json`
    /// (machine-readable report on stdout)
    #[arg(long, value_enum, default_value_t)]
    pub format: Format,

    /// Report format version (only with `--format json`; currently only 1)
    #[arg(long = "format-version")]
    pub format_version: Option<u32>,

    /// Dump the gate-level IR (netlist of gates and flip-flops)
    #[arg(long)]
    pub dump_ir: bool,

    /// Dump the critical path trace
    #[arg(long)]
    pub dump_timing: bool,

    /// Dump the per-cell-kind area breakdown
    #[arg(long)]
    pub dump_area: bool,

    /// Dump the power estimate (leakage + dynamic breakdown)
    #[arg(long)]
    pub dump_power: bool,
}
