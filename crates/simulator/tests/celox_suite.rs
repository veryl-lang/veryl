//! The Veryl corpus of celox-test-suite on every simulator configuration.
//! Cases tagged with expectations beyond the SystemVerilog standard are left
//! out, so the rest hold this simulator to the standard alone. The cases it
//! does not pass are listed, with the reason, in `celox_suite_expected.txt`.

#![cfg(not(target_family = "wasm"))]

use celox_test_suite::{Backend, BigUint, CompilationRejected, Design, SignalPath, TestCase};
use std::collections::{BTreeMap, HashMap};
use std::str::FromStr;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, mpsc};
use std::time::Duration;
use veryl_analyzer::ir as air;
use veryl_analyzer::value::{ValueBigUint, ValueU64};
use veryl_analyzer::{Analyzer, Context};
use veryl_metadata::Metadata;
use veryl_parser::Parser;
use veryl_simulator::Simulator;
use veryl_simulator::ir::{
    Config, Ir, Value, VarPath, Variable, build_ir, read_native_value, write_native_value,
};
use veryl_simulator::testbench::{TestResult, run_native_testbench};

const EXPECTED: &str = include_str!("celox_suite_expected.txt");
const CASE_TIMEOUT: Duration = Duration::from_secs(120);

/// Cases whose `always_comb` reads a variable before a later statement of it
/// writes it, so another settle pass legitimately changes their values.
const READS_AHEAD: &[&str] = &["basic::test_always_comb_read_before_write_uses_previous_value"];

type Result<T> = celox_test_suite::Result<T>;

struct Adapter {
    ir: Option<Ir>,
    sim: Option<Simulator>,
    top: String,
}

/// The suite encodes X as payload 1 and Z as payload 0 under the mask; this
/// simulator the other way round.
fn flip_unknown(payload: BigUint, mask: &BigUint) -> BigUint {
    payload ^ mask
}

fn native_value(payload: BigUint, mask: BigUint, width: usize) -> Value {
    if width <= 64 {
        Value::U64(ValueU64 {
            payload: payload.iter_u64_digits().next().unwrap_or(0),
            mask_xz: mask.iter_u64_digits().next().unwrap_or(0),
            width: width as u32,
            signed: false,
        })
    } else {
        Value::BigUint(ValueBigUint {
            payload: Box::new(payload),
            mask_xz: Box::new(mask),
            width: width as u32,
            signed: false,
        })
    }
}

fn path_text(path: &SignalPath) -> String {
    let mut parts: Vec<String> = path
        .instances
        .iter()
        .map(|x| match x.index {
            Some(index) => format!("{}[{index}]", x.name),
            None => x.name.clone(),
        })
        .collect();
    parts.push(path.name.clone());
    parts.join(".")
}

impl Adapter {
    fn sim(&mut self) -> Result<&mut Simulator> {
        if self.sim.is_none() {
            let ir = self.ir.take().ok_or("the native testbench already ran")?;
            self.sim = Some(Simulator::new(ir, None));
        }
        Ok(self.sim.as_mut().unwrap())
    }

    fn variable(&mut self, path: &SignalPath) -> Result<Variable> {
        let text = path_text(path);
        let sim = self.sim()?;
        let var_path = VarPath::from_str(&text).unwrap();
        let found = if path.instances.is_empty() {
            sim.ir
                .ports
                .get(&var_path)
                .and_then(|id| sim.ir.variable(id))
                .cloned()
        } else {
            None
        };
        found
            .or_else(|| {
                let mut found = sim.ir.module_variables.find_variables(&var_path);
                (!found.is_empty()).then(|| found.swap_remove(0))
            })
            .ok_or_else(|| format!("signal not found: {text}").into())
    }

    fn take_fatal(&mut self) -> Result<()> {
        let status = &mut self.sim()?.status;
        let fatal = status.has_fatal();
        match status.take_failure() {
            Some(message) if fatal => Err(message.into()),
            _ => Ok(()),
        }
    }
}

impl Backend for Adapter {
    fn write(&mut self, path: &SignalPath, payload: BigUint, mask: BigUint) -> Result<()> {
        let var = self.variable(path)?;
        let sim = self.sim()?;
        let (payload, mask) = if sim.ir.use_4state {
            (flip_unknown(payload, &mask), mask)
        } else {
            (&payload ^ (&payload & &mask), BigUint::default())
        };
        let element = (BigUint::from(1u8) << var.width) - 1u8;
        for (i, &ptr) in var.current_values.iter().enumerate() {
            let offset = i * var.width;
            let value = native_value(
                (&payload >> offset) & &element,
                (&mask >> offset) & &element,
                var.width,
            );
            // SAFETY: the pointer is the element's storage in the live simulator.
            unsafe { write_native_value(ptr, var.native_bytes, sim.ir.use_4state, &value) };
        }
        sim.mark_ff_written();
        sim.mark_comb_dirty();
        Ok(())
    }

    fn read(&mut self, path: &SignalPath) -> Result<(BigUint, BigUint)> {
        self.sim()?.ensure_comb_updated();
        let var = self.variable(path)?;
        let use_4state = self.sim()?.ir.use_4state;
        let mut payload = BigUint::default();
        let mut mask = BigUint::default();
        for (i, &ptr) in var.current_values.iter().enumerate() {
            // SAFETY: the pointer is the element's storage in the live simulator.
            let value = unsafe {
                read_native_value(ptr, var.native_bytes, use_4state, var.width as u32, false)
            };
            payload |= value.payload().into_owned() << (i * var.width);
            mask |= value.mask_xz().into_owned() << (i * var.width);
        }
        Ok((flip_unknown(payload, &mask), mask))
    }

    fn eval_comb(&mut self) -> Result<()> {
        self.sim()?.ensure_comb_updated();
        self.take_fatal()
    }

    fn tick(&mut self, event: &str) -> Result<()> {
        let sim = self.sim()?;
        let event = sim
            .get_reset(event)
            .or_else(|| sim.get_clock(event))
            .ok_or_else(|| format!("event not found: {event}"))?;
        sim.step(&event);
        self.take_fatal()
    }

    fn run_testbench(&mut self) -> Result<()> {
        let ir = self.ir.take().ok_or("the design already ran")?;
        match run_native_testbench(ir, None, self.top.clone()) {
            Ok(TestResult::Pass) => Ok(()),
            Ok(TestResult::Fail(message)) => Err(message.into()),
            Err(error) => Err(format!("{error:?}").into()),
        }
    }
}

fn compile(name: &str, design: &Design, config: &Config) -> Result<Box<dyn Backend>> {
    if !design.parameters.is_empty() {
        return Err("top parameter overrides are not supported".into());
    }
    let metadata = Metadata::create_default("prj").unwrap();
    let analyzer = Analyzer::new(&metadata);
    let mut parsed = vec![];
    for source in &design.sources {
        match Parser::parse(&source.text, &source.path) {
            Ok(x) => parsed.push(x),
            Err(error) => return Err(Box::new(CompilationRejected(error.to_string()))),
        }
    }
    let mut errors = vec![];
    for x in &parsed {
        errors.append(&mut analyzer.analyze_pass1("prj", &x.veryl));
    }
    errors.append(&mut Analyzer::analyze_post_pass1());
    let mut context = Context::default();
    let mut ir = air::Ir::default();
    for x in &parsed {
        errors.append(&mut analyzer.analyze_pass2(&x.veryl, &mut context, Some(&mut ir)));
    }
    errors.append(&mut context.drain_errors());
    errors.append(&mut Analyzer::analyze_post_pass2(&ir));
    let errors: Vec<_> = errors
        .iter()
        .filter(|x| x.is_error())
        .map(|x| x.to_string())
        .collect();
    if !errors.is_empty() {
        return Err(Box::new(CompilationRejected(errors.join("; "))));
    }
    let config = Config {
        use_4state: design.four_state,
        ..config.clone()
    };
    let mut ir =
        build_ir(&ir, design.top.as_str().into(), &config).map_err(|x| format!("{x:?}"))?;
    if READS_AHEAD.contains(&name) {
        ir.skip_settle_converge_check();
    }
    Ok(Box::new(Adapter {
        ir: Some(ir),
        sim: None,
        top: design.top.clone(),
    }))
}

fn label(config: &Config) -> String {
    let mut label = String::from(if config.use_jit { "jit" } else { "interpret" });
    if config.aot_c {
        label.push_str("+cc");
    }
    if config.disable_ff_opt {
        label.push_str("-ffopt");
    }
    label
}

fn panic_message(payload: Box<dyn std::any::Any + Send>) -> String {
    let message = payload
        .downcast_ref::<String>()
        .cloned()
        .or_else(|| payload.downcast_ref::<&str>().map(|x| x.to_string()))
        .unwrap_or_default();
    let line = message.lines().next().unwrap_or_default();
    line.chars().take(300).collect()
}

/// Runs one case on its own thread, so that a case that hangs fails instead
/// of stalling the whole corpus.
fn run(case: &'static TestCase, config: Config) -> std::result::Result<(), String> {
    let (tx, rx) = mpsc::channel();
    std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(move || {
            let result = std::panic::catch_unwind(|| {
                case.run(&mut |design: &Design| compile(case.name, design, &config));
            });
            let _ = tx.send(result.map_err(panic_message));
        })
        .unwrap();
    rx.recv_timeout(CASE_TIMEOUT)
        .unwrap_or_else(|_| Err(format!("no result in {CASE_TIMEOUT:?}")))
}

/// The configurations a case passed on, and those it failed on with why.
#[derive(Default)]
struct Outcome {
    passed: Vec<String>,
    failed: Vec<(String, String)>,
}

/// Case names grouped under `## reason` headings, each failing on the
/// configurations after its `@`, or on every one without.
fn expected_failures() -> HashMap<&'static str, Option<Vec<&'static str>>> {
    let mut reason = "";
    let mut expected = HashMap::new();
    for line in EXPECTED.lines().map(str::trim) {
        if let Some(heading) = line.strip_prefix("## ") {
            reason = heading;
        } else if !line.is_empty() && !line.starts_with('#') {
            assert!(!reason.is_empty(), "{line} is listed before any reason");
            let (name, configs) = match line.split_once('@') {
                Some((name, configs)) => (
                    name.trim(),
                    Some(configs.split(',').map(str::trim).collect()),
                ),
                None => (line, None),
            };
            assert!(
                expected.insert(name, configs).is_none(),
                "{name} is listed twice"
            );
        }
    }
    expected
}

#[test]
fn veryl_corpus() {
    let expected = expected_failures();
    let cases: Vec<&'static TestCase> = celox_test_suite::veryl::cases()
        .filter(|case| !case.has_stronger_than_sv_expectations())
        .collect();
    let mut problems: Vec<String> = expected
        .keys()
        .chain(READS_AHEAD)
        .filter(|name| !cases.iter().any(|case| case.name == **name))
        .map(|name| format!("{name} is listed but not in the corpus"))
        .collect();

    // `VERYL_CELOX_CASES=group::name,...` narrows the run to those cases.
    let only = std::env::var("VERYL_CELOX_CASES").ok();
    let only: Option<Vec<&str>> = only.as_deref().map(|x| x.split(',').collect());
    let jobs: Vec<(&'static TestCase, Config)> = cases
        .iter()
        .filter(|case| only.as_ref().is_none_or(|x| x.contains(&case.name)))
        .flat_map(|case| {
            let four_state = case.script().four_state;
            Config::all()
                .into_iter()
                .filter(move |config| config.use_4state == four_state)
                .map(move |config| (*case, config))
        })
        .collect();

    // Expected failures panic by the hundred.
    let default_hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let next = Arc::new(AtomicUsize::new(0));
    let results = Arc::new(Mutex::new(vec![]));
    let jobs = Arc::new(jobs);
    let workers = std::thread::available_parallelism().map_or(1, |x| x.get());
    let handles: Vec<_> = (0..workers)
        .map(|_| {
            let (next, results, jobs) = (next.clone(), results.clone(), jobs.clone());
            std::thread::spawn(move || {
                while let Some((case, config)) = jobs.get(next.fetch_add(1, Ordering::Relaxed)) {
                    let result = run(case, config.clone());
                    results
                        .lock()
                        .unwrap()
                        .push((case.name, label(config), result));
                }
            })
        })
        .collect();
    let joined: Vec<_> = handles.into_iter().map(|x| x.join()).collect();
    std::panic::set_hook(default_hook);
    for result in joined {
        if let Err(payload) = result {
            std::panic::resume_unwind(payload);
        }
    }

    let mut by_case: BTreeMap<&str, Outcome> = BTreeMap::new();
    for (name, config, result) in results.lock().unwrap().drain(..) {
        let outcome = by_case.entry(name).or_default();
        match result {
            Ok(()) => outcome.passed.push(config),
            Err(message) => outcome.failed.push((config, message)),
        }
    }
    for (name, Outcome { passed, failed }) in &by_case {
        if only.is_some() {
            for (config, message) in failed {
                eprintln!("{name} on {config}: {message}");
            }
        }
        let unexpected = failed.iter().find(|(config, _)| match expected.get(name) {
            None => true,
            Some(None) => false,
            Some(Some(configs)) => !configs.contains(&config.as_str()),
        });
        let fixed: Vec<&str> = passed
            .iter()
            .map(String::as_str)
            .filter(|config| match expected.get(name) {
                None => false,
                Some(None) => true,
                Some(Some(configs)) => configs.contains(config),
            })
            .collect();
        if let Some((config, message)) = unexpected {
            problems.push(format!("{name} fails on {config}: {message}"));
        } else if !fixed.is_empty() {
            problems.push(format!(
                "{name} passes on {}: update the expected list",
                fixed.join(", ")
            ));
        }
    }
    assert!(problems.is_empty(), "\n{}", problems.join("\n"));
}
