#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

use criterion::{Criterion, Throughput, black_box, criterion_group, criterion_main};
use std::fs;
use std::path::{Path, PathBuf};
use veryl_analyzer::{Analyzer, Context};
use veryl_emitter::Emitter;
use veryl_formatter::Formatter;
use veryl_metadata::Metadata;
use veryl_parser::Parser;
use veryl_parser::veryl_grammar_trait::Veryl;
use veryl_path::PathSet;

#[cfg(target_os = "linux")]
mod perf;

const EXCLUDES: [&str; 10] = [
    r"25_dependency_1.veryl",
    r"25_dependency_2.veryl",
    r"52_include.veryl",
    r"67_cocotb.veryl",
    r"68_std_1.veryl",
    r"68_std_2.veryl",
    r"68_std_3.veryl",
    r"68_std_4.veryl",
    r"84_package_self_ref_1.veryl",
    r"84_package_self_ref_2.veryl",
];

fn criterion_benchmark(c: &mut Criterion) {
    let mut text = String::new();
    for testcase in TESTCASES {
        if EXCLUDES.iter().any(|x| testcase.contains(x)) {
            continue;
        }
        let input = fs::read_to_string(testcase).unwrap();
        text.push_str(&input);
    }

    let metadata_path = Metadata::search_from_current().unwrap();
    let metadata = Metadata::load(&metadata_path).unwrap();

    // Check no analyzer error
    if std::env::var("GITHUB_ACTIONS") != Ok("true".to_string()) {
        let parser = Parser::parse(&text, &"").unwrap();
        let prj = &metadata.project.name;
        let analyzer = Analyzer::new(&metadata);
        let mut context = Context::default();
        let mut ir = veryl_analyzer::ir::Ir::default();
        let mut errors = Vec::new();
        errors.append(&mut analyzer.analyze_pass1(prj, &parser.veryl));
        errors.append(&mut Analyzer::analyze_post_pass1());
        errors.append(&mut analyzer.analyze_pass2(&parser.veryl, &mut context, Some(&mut ir)));
        errors.append(&mut Analyzer::analyze_post_pass2(&ir));
        analyzer.clear();
        if !errors.is_empty() {
            dbg!(errors);
            panic!("analyzer reported errors");
        }
    }

    let mut group = c.benchmark_group("throughput");
    group.throughput(Throughput::Bytes(text.len() as u64));
    group.bench_function("parse", |b| {
        b.iter_with_large_drop(|| Parser::parse(black_box(&text), &""))
    });
    group.bench_function("format", |b| {
        b.iter_with_large_drop(|| {
            let parser = Parser::parse(black_box(&text), &"").unwrap();
            let mut formatter = Formatter::new(&metadata);
            formatter.format(&parser.veryl, &text);
        })
    });
    group.bench_function("analyze", |b| {
        b.iter_with_large_drop(|| {
            let parser = Parser::parse(black_box(&text), &"").unwrap();
            let prj = &metadata.project.name;
            let analyzer = Analyzer::new(black_box(&metadata));
            let mut context = Context::default();
            let mut ir = veryl_analyzer::ir::Ir::default();
            analyzer.analyze_pass1(prj, &parser.veryl);
            Analyzer::analyze_post_pass1();
            analyzer.analyze_pass2(&parser.veryl, &mut context, Some(&mut ir));
            Analyzer::analyze_post_pass2(&ir);
            analyzer.clear();
        })
    });
    group.finish();

    heliodor_benchmark(c);
}

struct Source {
    path: PathSet,
    input: String,
    veryl: Veryl,
}

fn analyze_project(metadata: &Metadata, sources: &[Source]) {
    let analyzers: Vec<_> = sources
        .iter()
        .map(|source| {
            let analyzer = Analyzer::new(metadata);
            analyzer.analyze_pass1(&source.path.prj, &source.veryl);
            analyzer
        })
        .collect();
    Analyzer::analyze_post_pass1();
    let mut context = Context::default();
    let mut ir = veryl_analyzer::ir::Ir::default();
    for (source, analyzer) in sources.iter().zip(&analyzers) {
        analyzer.analyze_pass2(&source.veryl, &mut context, Some(&mut ir));
    }
    Analyzer::analyze_post_pass2(&ir);
}

// A real multi-file project, which the concatenated testcases above can't
// stand in for: cross-file resolution, generic expansion at scale, $std.
// The testbenches are left out to keep the run short under the CodSpeed
// instruments; the design does not depend on them. Skipped when the heliodor
// submodule (testcases/heliodor) isn't checked out.
fn heliodor_benchmark(c: &mut Criterion) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../testcases/heliodor");
    let Some(root) = root
        .canonicalize()
        .ok()
        .filter(|p| p.join("Veryl.toml").exists())
    else {
        eprintln!("skipping heliodor benchmarks: submodule not checked out");
        return;
    };
    let metadata_path = Metadata::search_from(&root).unwrap();
    let mut metadata = Metadata::load(&metadata_path).unwrap();
    let paths = metadata.paths::<PathBuf>(&[], false, true).unwrap();
    let tb = root.join("tb");
    let sources: Vec<_> = paths
        .into_iter()
        .filter(|path| !path.src.starts_with(&tb))
        .map(|path| {
            let input = fs::read_to_string(&path.src).unwrap();
            let veryl = Parser::parse(&input, &path.src).unwrap().veryl;
            Source { path, input, veryl }
        })
        .collect();
    let analyzer = Analyzer::new(&metadata);
    analyzer.clear();

    let mut group = c.benchmark_group("heliodor");
    group.sample_size(10);
    group.bench_function("build", |b| {
        b.iter_with_large_drop(|| {
            analyze_project(black_box(&metadata), &sources);
            let emitted: Vec<_> = sources
                .iter()
                .map(|source| {
                    let path = &source.path;
                    let mut emitter =
                        Emitter::new(&metadata, &path.prj, &path.src, &path.dst, &path.map);
                    emitter.emit(&source.veryl, &source.input);
                    emitter
                })
                .collect();
            analyzer.clear();
            emitted
        })
    });
    group.finish();
}

include!(concat!(env!("OUT_DIR"), "/test.rs"));

#[cfg(target_os = "linux")]
criterion_group! {
    name = benches;
    config = Criterion::default().with_profiler(perf::FlamegraphProfiler::new(100));
    targets = criterion_benchmark
}

#[cfg(not(target_os = "linux"))]
criterion_group! {
    name = benches;
    config = Criterion::default();
    targets = criterion_benchmark
}

criterion_main!(benches);
