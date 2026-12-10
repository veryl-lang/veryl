// Builds a fixed set of heliodor tests the way `veryl test` does, so the
// per-test build path (conversion, DUT reuse across tests, event gate planning)
// is measured on a real design. Skipped when the heliodor submodule
// (testcases/heliodor) isn't checked out.

#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

use criterion::{BatchSize, Criterion, criterion_group, criterion_main};
use std::path::{Path, PathBuf};
use veryl_analyzer::ir as air;
use veryl_analyzer::{Analyzer, AnalyzerError, Context};
use veryl_metadata::Metadata;
use veryl_parser::Parser;
use veryl_parser::resource_table::{self, StrId};
use veryl_simulator::ir::{
    BuildSession, Config, ProtoModuleCache, build_ir_cached, clear_dataflow_cache,
};

// The two SoC tests share their DUT, the case cross-test DUT reuse serves;
// the unit tests and the multi-instance one cover small tops and
// hierarchy templates. The Linux boot SoC is left out: it alone builds for
// several seconds, too long under the CodSpeed instruments.
const DEFAULT_TESTS: &[&str] = &[
    "test_arch_rv64ui_add",
    "test_arch_rv64ud_fadd",
    "test_alu",
    "test_dcache",
    "test_fp_adder",
    "test_multi_instance_amo",
];

fn tests() -> Vec<String> {
    match std::env::var("VERYL_HELIODOR_BENCH_TESTS") {
        Ok(list) => list.split(',').map(str::to_string).collect(),
        Err(_) => DEFAULT_TESTS.iter().map(|x| x.to_string()).collect(),
    }
}

// heliodor emits warnings (e.g. missing_reset_statement on memory arrays) that
// the real `veryl test` tolerates.
fn assert_no_errors(stage: &str, errors: Vec<AnalyzerError>) {
    let errors: Vec<_> = errors.into_iter().filter(AnalyzerError::is_error).collect();
    assert!(errors.is_empty(), "{stage}: {errors:?}");
}

fn analyze_heliodor(root: &Path) -> air::Ir {
    let metadata_path = Metadata::search_from(root).unwrap();
    let mut metadata = Metadata::load(&metadata_path).unwrap();
    let paths = metadata.paths::<PathBuf>(&[], false, true).unwrap();

    let mut contexts = Vec::new();
    for path in &paths {
        let input = std::fs::read_to_string(&path.src).unwrap();
        let parser = Parser::parse(&input, &path.src).unwrap();
        let analyzer = Analyzer::new(&metadata);
        assert_no_errors("pass1", analyzer.analyze_pass1(&path.prj, &parser.veryl));
        contexts.push((parser, analyzer));
    }

    assert_no_errors("post_pass1", Analyzer::analyze_post_pass1());

    let mut context = Context::default();
    let mut ir = air::Ir::default();
    for (parser, analyzer) in &contexts {
        let errors = analyzer.analyze_pass2(&parser.veryl, &mut context, Some(&mut ir));
        assert_no_errors("pass2", errors);
    }

    assert_no_errors("post_pass2", Analyzer::analyze_post_pass2(&ir));

    ir
}

fn criterion_benchmark(c: &mut Criterion) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../testcases/heliodor");
    let root = match root.canonicalize() {
        Ok(p) if p.join("Veryl.toml").exists() => p,
        _ => {
            eprintln!(
                "skipping heliodor benchmark: submodule not checked out at {}",
                root.display()
            );
            return;
        }
    };

    let air_ir = analyze_heliodor(&root);

    // `veryl test --backend cranelift` with heliodor's async-low reset. The cc
    // backend is left out: its C compiler runs in a child process, which the
    // CodSpeed instruments don't follow.
    let config = Config {
        use_jit: true,
        seed: 1,
        abstract_reset_active_high: false,
        abstract_reset_sync: false,
        ..Config::default()
    };

    let tops: Vec<StrId> = tests()
        .iter()
        .map(|name| resource_table::get_str_id(name.clone()).expect("test top not found"))
        .collect();

    c.bench_function("heliodor/build_tests", |b| {
        // The dataflow settles outlive a session; without the reset every
        // iteration after the first would reuse them.
        b.iter_batched(
            clear_dataflow_cache,
            |()| {
                let session = BuildSession::new(&air_ir, &config, &tops);
                let mut cache = ProtoModuleCache::new(&session);
                tops.iter()
                    .map(|&top| build_ir_cached(top, &mut cache).expect("build_ir failed"))
                    .collect::<Vec<_>>()
            },
            BatchSize::PerIteration,
        )
    });
}

criterion_group! {
    name = benches;
    config = Criterion::default().sample_size(10);
    targets = criterion_benchmark
}
criterion_main!(benches);
