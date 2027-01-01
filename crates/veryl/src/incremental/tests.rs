use super::*;
use crate::pipeline::{self, AnalyzeOptions, Diag};
use miette::Diagnostic;
use veryl_analyzer::ir::{Component, Ir};

const SOURCE: &str =
    "module Top (data: input logic<8>, result: output logic<8>) { assign result = data >>> 1; }";

struct Project {
    _directory: tempfile::TempDir,
    metadata: Metadata,
    paths: Vec<PathSet>,
}

impl Project {
    fn new(source: &str) -> Self {
        Self::with_files(&[("top.veryl", source)], "")
    }

    fn with_manifest(source: &str, extra: &str) -> Self {
        Self::with_files(&[("top.veryl", source)], extra)
    }

    fn with_files(files: &[(&str, &str)], extra: &str) -> Self {
        let directory = tempfile::tempdir().unwrap();
        let manifest = directory.path().join("Veryl.toml");
        fs::write(&manifest, format!("[project]\nname = \"diagnostic_cache\"\nversion = \"0.1.0\"\n[build]\nexclude_std = true\nincremental = true\n{extra}")).unwrap();
        for (name, source) in files {
            fs::write(directory.path().join(name), source).unwrap();
        }
        let mut metadata = Metadata::load(&manifest).unwrap();
        let paths = metadata.paths::<&str>(&[], true, true).unwrap();
        assert_eq!(paths.len(), files.len());
        Self {
            _directory: directory,
            metadata,
            paths,
        }
    }

    fn analyze(&self) -> (usize, Vec<CachedDiagnostic>) {
        Analyzer::new(&self.metadata).clear();
        let options = AnalyzeOptions {
            defines: &[],
            output_intent: OutputIntent::Never,
            incremental: true,
            fail_fast: true,
            export: crate::pipeline::ExportStep::None,
        };
        let mut output =
            pipeline::analyze(&self.metadata, &self.paths, options, None, None).unwrap();
        let diagnostics = output
            .check_error
            .related
            .iter()
            .map(|diag| match diag {
                Diag::Analyzer(error) => CachedDiagnostic::from_error(error),
                Diag::Cached(diag) => diag.clone(),
                Diag::Parser(_) => unreachable!("analysis succeeded"),
            })
            .collect();
        let inc = output.incremental.as_mut().unwrap();
        let restored = inc.restored;
        inc.save(&pipeline::collect_diagnosed(&output.check_error));
        (restored, diagnostics)
    }

    /// Whether the analysis reports an error, which leaves the cache as it
    /// was.
    fn fails(&self) -> bool {
        Analyzer::new(&self.metadata).clear();
        let options = AnalyzeOptions {
            defines: &[],
            output_intent: OutputIntent::Never,
            incremental: true,
            fail_fast: true,
            export: crate::pipeline::ExportStep::None,
        };
        pipeline::analyze(&self.metadata, &self.paths, options, None, None).is_err()
    }

    /// The diagnostics of `veryl test`, and the modules it simulates
    /// as text.
    fn test(&self, filter: Option<&str>) -> (Vec<String>, String) {
        Analyzer::new(&self.metadata).clear();
        let options = AnalyzeOptions {
            defines: &[],
            output_intent: OutputIntent::SkipIfNativeOnly,
            incremental: true,
            fail_fast: true,
            export: crate::pipeline::ExportStep::None,
        };
        let mut ir = Ir::default();
        let mut output =
            pipeline::analyze(&self.metadata, &self.paths, options, Some(&mut ir), filter).unwrap();
        let diagnostics = output
            .check_error
            .related
            .iter()
            .map(|x| x.to_string())
            .collect();
        let inc = output.incremental.as_mut().unwrap();
        inc.save(&pipeline::collect_diagnosed(&output.check_error));

        // With everything instantiated below.
        let modules = ir
            .components
            .iter()
            .filter(|x| {
                matches!(x, Component::Module(x)
                    if ["t1", "t2", "Documented"].contains(&x.name.to_string().as_str()))
            })
            .map(|x| x.to_string())
            .collect();
        (diagnostics, modules)
    }

    fn write(&self, name: &str, source: &str) {
        fs::write(self._directory.path().join(name), source).unwrap();
    }

    fn store(&self) -> Store {
        Store::open(
            &self.metadata.project_dot_build_path().join("cache"),
            &global_key(&self.metadata, &[]).unwrap(),
        )
    }

    fn diagnostic_blob(&self) -> PathBuf {
        let store = self.store();
        let entry = store.entry(&self.paths[0].src.to_string_lossy()).unwrap();
        self.metadata
            .project_dot_build_path()
            .join("cache")
            .join(entry.diagnostics.as_ref().unwrap())
    }
}

fn check_recovery(damage: impl FnOnce(&Project)) {
    let project = Project::new(SOURCE);
    let (restored, expected) = project.analyze();
    assert_eq!(restored, 0);
    assert!(!expected.is_empty());
    assert_eq!(project.analyze(), (1, expected.clone()));
    damage(&project);
    assert_eq!(project.analyze(), (0, expected.clone()));
    assert_eq!(project.analyze(), (1, expected));
}

#[test]
fn corrupted_diagnostics_are_reanalyzed_and_repaired() {
    check_recovery(|project| {
        let path = project.diagnostic_blob();
        let mut bytes = fs::read(&path).unwrap();
        *bytes.last_mut().unwrap() ^= 1;
        fs::write(path, bytes).unwrap();
    });
}

#[test]
fn missing_diagnostics_are_reanalyzed_and_repaired() {
    check_recovery(|project| fs::remove_file(project.diagnostic_blob()).unwrap());
}

#[test]
fn undecodable_diagnostics_are_reanalyzed_and_repaired() {
    check_recovery(|project| {
        let mut store = project.store();
        let src = project.paths[0].src.to_string_lossy();
        store.keep(&src);
        store.set_diagnostics(&src, &[0xff]);
        store.save();
        let bytes = store.load_diagnostics(store.entry(&src).unwrap()).unwrap();
        assert!(fragment_cache::restore_diagnostics(&bytes).is_err());
    });
}

#[test]
fn files_without_diagnostics_still_restore() {
    let project = Project::new("module Top {}");
    assert_eq!(project.analyze(), (0, vec![]));
    assert_eq!(project.analyze(), (1, vec![]));
}

#[test]
fn files_with_pass1_warnings_still_restore() {
    let project = Project::with_manifest(
        "module BadName {}",
        "[lint.naming]\ncase_module = \"snake\"\n",
    );
    let (restored, expected) = project.analyze();
    assert_eq!(restored, 0);
    assert!(!expected.is_empty());
    assert_eq!(project.analyze(), (1, expected));
}

#[test]
fn components_of_restored_files_are_replayed() {
    const SUB: &str = "module Sub (i: input logic, o: output logic) { assign o = i; }\n";
    const LEAF: &str = "module Leaf (o: output logic) { inst u: Sub (o); }\n";
    const TOP: &str = "module Top (o: output logic) { inst u: Leaf (o); }\n";
    let files = [("sub.veryl", SUB), ("leaf.veryl", LEAF), ("top.veryl", TOP)];
    let edited = format!("{TOP}// edited\n");

    let project = Project::with_files(&files, "");
    project.analyze();
    project.write("top.veryl", &edited);
    let (restored, diagnostics) = project.analyze();
    assert_eq!(restored, 2);
    assert!(unit_cache::stub_count() > 0);

    let cold = Project::with_files(&[files[0], files[1], ("top.veryl", &edited)], "");
    let (_, expected) = cold.analyze();
    assert!(!expected.is_empty());
    // By the directory's own name: `Debug` escapes the separators of the
    // whole path on Windows.
    let directory = |x: &Project| {
        x._directory
            .path()
            .file_name()
            .unwrap()
            .to_string_lossy()
            .into_owned()
    };
    let paths = |diagnostics: Vec<CachedDiagnostic>| {
        diagnostics
            .iter()
            .map(|x| format!("{x:?}").replace(&directory(&project), &directory(&cold)))
            .collect::<Vec<_>>()
    };
    assert_eq!(paths(diagnostics), paths(expected));
}

#[test]
fn replay_follows_what_generic_arguments_name() {
    const SUB: &str = "module Sub (i: input logic, o: output logic) { assign o = i; }\n";
    const GEN: &str = "module Gen::<V: u32> (o: output logic) {\n    if V == 8 :g { inst u: Sub (o); } else { assign o = 0; }\n}\n";
    const TOP: &str = "module Top (o: output logic) { inst u: Gen::<PkgX::W> (o); }\n";
    let pkg = |w: u32| format!("package PkgX {{ const W: u32 = {w}; }}\n");
    let narrow = pkg(8);
    let files = [("sub.veryl", SUB), ("gen.veryl", GEN), ("top.veryl", TOP)];

    let project = Project::with_files(&[files[0], files[1], files[2], ("pkg.veryl", &pkg(16))], "");
    let (_, wide) = project.analyze();
    assert!(wide.is_empty());
    project.write("pkg.veryl", &narrow);
    let (_, diagnostics) = project.analyze();

    let cold = Project::with_files(&[files[0], files[1], files[2], ("pkg.veryl", &narrow)], "");
    let (_, expected) = cold.analyze();
    assert!(!expected.is_empty());
    assert_eq!(diagnostics.len(), expected.len());
}

#[test]
fn replay_keeps_conflicts_with_types_inferred_before() {
    // The library's own conversion enters `a` first; the replayed `M #(W: 1)`
    // only agrees with it, and that run of the library is not repeated.
    const LIB: &str = "module M #(param W: u32 = 1) (i: input logic<W>, o: output logic) {\n    var a;\n    assign a = i;\n    assign o = a[0];\n}\n";
    const TOP: &str = "module Top (i: input logic<4>, o: output logic<2>) {\n    inst u1: M #(W: 1) (i: i[0], o: o[0]);\n    assign o[1] = 0;\n}\n";
    let edited = TOP.replace(
        "assign o[1] = 0;",
        "inst u2: M #(W: 2) (i: i[1:0], o: o[1]);",
    );

    let project = Project::with_files(&[("lib.veryl", LIB), ("top.veryl", TOP)], "");
    assert_eq!(project.analyze(), (0, vec![]));
    project.write("top.veryl", &edited);
    assert!(project.fails());

    let cold = Project::with_files(&[("lib.veryl", LIB), ("top.veryl", &edited)], "");
    assert!(cold.fails());
}

/// Tests `files`, edits them to `edits` and tests again, which must find what
/// testing the edited files from nothing does. Returns how many components
/// the second run converted from the header alone.
#[track_caller]
fn check_edited_test(
    files: &[(&str, &str)],
    edits: &[(&str, &str)],
    filter: Option<&str>,
) -> usize {
    let project = Project::with_files(files, "");
    project.test(filter);
    for (name, source) in edits {
        project.write(name, source);
    }
    let edited = project.test(filter);
    let stubs = unit_cache::stub_count();

    let files: Vec<_> = files
        .iter()
        .map(|x| *edits.iter().find(|edit| edit.0 == x.0).unwrap_or(x))
        .collect();
    let (diagnostics, modules) = Project::with_files(&files, "").test(filter);
    assert!(modules.contains("comb"), "{modules}");
    assert_eq!(edited.0, diagnostics);
    assert_eq!(edited.1, modules);
    stubs
}

const LEAF: &str = "module Leaf (i: input logic, o: output logic) {\n    var unread: logic;\n    assign unread = i;\n    assign o = ~i;\n}\n";
const PAIR: &str = "module Pair (i: input logic, o: output logic) {\n    var x: logic;\n    inst u: Leaf (i, o: x);\n    inst v: Leaf (i: x, o);\n}\n";
const TEST: &str = "#[test(t1)]\nmodule t1 {\n    var i: logic;\n    var o: logic;\n    inst dut: Pair (i, o);\n    initial { i = 0; $finish(); }\n}\n";

#[test]
fn tests_read_whole_bodies_of_replayed_components() {
    const WRAP: &str = "module Wrap (i: input logic, o: output logic) { inst u: Pair (i, o); }\n";
    let test = TEST.replace("Pair", "Wrap");
    let files = [
        ("leaf.veryl", LEAF),
        ("pair.veryl", PAIR),
        ("test.veryl", &test),
        ("wrap.veryl", WRAP),
    ];
    // Unchanged below the edit, unchanged beside it, and all unchanged.
    let wrap = WRAP.replace("inst u: Pair (i, o);", "inst w: Pair (i, o);");
    check_edited_test(&files, &[("wrap.veryl", &wrap)], None);
    let leaf = LEAF.replace("~i", "i");
    check_edited_test(&files, &[("leaf.veryl", &leaf)], None);
    check_edited_test(&files, &[], None);
}

#[test]
fn tests_read_whole_bodies_converted_first_outside_them() {
    // `another` comes first and takes the header of `Pair`, whose body `t1`
    // then reads, also below `Another` itself.
    const ANOTHER: &str =
        "module Another (i: input logic, o: output logic) {\n    inst u: Pair (i, o);\n}\n";
    let files = [
        ("another.veryl", ANOTHER),
        ("leaf.veryl", LEAF),
        ("pair.veryl", PAIR),
        ("test.veryl", TEST),
    ];
    let edited = ANOTHER.replace("inst u", "inst w");
    let edits = [("another.veryl", edited.as_str())];
    assert!(check_edited_test(&files, &edits, None) > 0);

    let test = TEST.replace(
        "    initial",
        "    var p: logic;\n    inst more: Another (i, o: p);\n    initial",
    );
    let files = [files[0], files[1], files[2], ("test.veryl", &test)];
    assert!(check_edited_test(&files, &edits, None) > 0);
}

#[test]
fn unselected_tests_do_not_ask_for_bodies() {
    let other = TEST.replace("t1", "t2").replace("Pair", "Another");
    let another = PAIR.replace("Pair", "Another");
    let files = [
        ("another.veryl", another.as_str()),
        ("leaf.veryl", LEAF),
        ("pair.veryl", PAIR),
        ("test.veryl", TEST),
        ("test_other.veryl", &other),
    ];
    let edited = another.replace("inst v", "inst w");
    check_edited_test(&files, &[("another.veryl", &edited)], Some("t1"));
    check_edited_test(&files, &[("another.veryl", &edited)], Some("t2"));
    check_edited_test(&files, &[("another.veryl", &edited)], None);
}

#[test]
fn documented_waveforms_read_whole_bodies() {
    const DOCUMENTED: &str = "/// ```wavedrom,test\n/// {signal: [{name: 'i', wave: '01'}, {name: 'o', wave: '01'}]}\n/// ```\npub module Documented (i: input logic, o: output logic) {\n    inst u: Pair (i, o);\n}\n";
    let files = [
        ("doc.veryl", DOCUMENTED),
        ("leaf.veryl", LEAF),
        ("pair.veryl", PAIR),
        // Without a test the run emits, which restores nothing.
        (
            "test.veryl",
            "#[test(t2)]\nmodule t2 {\n    initial { $finish(); }\n}\n",
        ),
    ];
    let edited = DOCUMENTED.replace("inst u", "inst w");
    check_edited_test(&files, &[("doc.veryl", &edited)], None);
}

#[test]
fn tests_report_errors_and_loops_outside_them() {
    const OTHER: &str = "module Other (o: output logic) {\n    inst u: Pair (i: 1'b0, o);\n}\n";
    let files = [
        ("leaf.veryl", LEAF),
        ("other.veryl", OTHER),
        ("pair.veryl", PAIR),
        ("test.veryl", TEST),
    ];
    let project = Project::with_files(&files, "");
    project.test(None);
    // The loop runs through `Pair`, whose analysis is replayed.
    let edited = OTHER.replace("(i: 1'b0, o)", "(i: o, o)");
    project.write("other.veryl", &edited);
    let failure = |project: &Project| {
        Analyzer::new(&project.metadata).clear();
        let options = AnalyzeOptions {
            defines: &[],
            output_intent: OutputIntent::SkipIfNativeOnly,
            incremental: true,
            fail_fast: true,
            export: crate::pipeline::ExportStep::None,
        };
        let mut ir = Ir::default();
        let ir = Some(&mut ir);
        let result = pipeline::analyze(&project.metadata, &project.paths, options, ir, None);
        let error = result
            .err()
            .expect("a loop")
            .downcast::<pipeline::CheckError>();
        let error = error.expect("diagnostics");
        error
            .related
            .iter()
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
    };
    let found = failure(&project);
    let cold = Project::with_files(
        &[files[0], ("other.veryl", &edited), files[2], files[3]],
        "",
    );
    assert!(found.iter().any(|x| x.contains("loop")), "{found:?}");
    assert_eq!(found, failure(&cold));
}

#[test]
fn warnings_from_instances_follow_the_instances() {
    const LEAF: &str = "module Leaf #(param P: bit<1> = 0) (o: output logic) { assign o = P; }\n";
    const SUB: &str = "module Sub #(param W: u32 = 1) (o: output logic<2>) {\n    const L: logic<1> = 1;\n    if W == 2 :g { inst p: Leaf #(P: L) (o: o[0]); } else { assign o[0] = 0; }\n    if W == 3 :h { inst q: Leaf #(P: L) (o: o[1]); } else { assign o[1] = 0; }\n}\n";
    let user = |name: &str, w: u32| {
        format!("module {name} (o: output logic<2>) {{ inst u: Sub #(W: {w}) (o); }}\n")
    };
    let (a, b) = (user("A", 2), user("B", 3));
    let files = [("leaf.veryl", LEAF), ("sub.veryl", SUB), ("b.veryl", &b)];

    // An edit of one user keeps the warning only the other one causes.
    let project = Project::with_files(&[files[0], files[1], files[2], ("a.veryl", &a)], "");
    assert_eq!(project.analyze().1.len(), 2);
    for i in 0..3 {
        if i == 0 {
            project.write("b.veryl", &format!("{b}// edited\n"));
        }
        assert_eq!(project.analyze().1.len(), 2, "run {i}");
    }

    // Also when the other one is in the file of the component.
    let both = format!("{SUB}{a}");
    let project = Project::with_files(&[files[0], ("sub.veryl", &both), files[2]], "");
    assert_eq!(project.analyze().1.len(), 2);
    project.write("b.veryl", &format!("{b}// edited\n"));
    assert_eq!(project.analyze().1.len(), 2);
    assert_eq!(project.analyze().1.len(), 2);

    // Once its only user no longer causes it, the warning is gone.
    let project = Project::with_files(&files, "");
    assert_eq!(project.analyze().1.len(), 1);
    project.write("b.veryl", &user("B", 4));
    assert_eq!(project.analyze(), (1, vec![]));
    assert_eq!(project.analyze(), (3, vec![]));

    // As when that user is deleted.
    let project = Project::with_files(&files, "");
    project.analyze();
    fs::remove_file(project._directory.path().join("b.veryl")).unwrap();
    let mut project = project;
    project.paths = project.metadata.paths::<&str>(&[], true, true).unwrap();
    assert_eq!(project.analyze(), (1, vec![]));
}

#[test]
fn warnings_of_a_component_outlive_its_instances() {
    const LEAF: &str = "module Leaf #(param P: bit<1> = 0) (o: output logic) { assign o = P; }\n";
    const SUB: &str = "module Sub #(param W: u32 = 1) (o: output logic<W>) {\n    const L: logic<1> = 1;\n    inst p: Leaf #(P: L) (o: o[0]);\n}\n";
    const USER: &str = "module A (o: output logic<2>) { inst u: Sub #(W: 2) (o); }\n";
    let files = [("leaf.veryl", LEAF), ("sub.veryl", SUB), ("a.veryl", USER)];
    let project = Project::with_files(&files, "");
    let count = || {
        let (_, warnings) = project.analyze();
        let mismatch = |x: &&CachedDiagnostic| x.to_string().contains("can't be assigned");
        warnings.iter().filter(mismatch).count()
    };
    assert!(count() > 0);
    project.write("a.veryl", &format!("{USER}// edited\n"));
    assert!(count() > 0);
    project.write("a.veryl", "module A {}\n");
    assert_eq!(count(), 1);
    assert_eq!(count(), 1);
}

#[test]
fn warnings_from_an_instance_through_another_file_are_kept() {
    const LEAF: &str = "module Leaf #(param P: bit<1> = 0) (o: output logic) { assign o = P; }\n";
    const SUB: &str = "module Sub #(param W: u32 = 1) (o: output logic) {\n    const L: logic<1> = 1;\n    if W == 2 :g { inst p: Leaf #(P: L) (o); } else { assign o = 0; }\n}\nmodule Wrap (o: output logic) { inst u: Alias #(W: 2) (o); }\n";
    const ALIAS: &str = "alias module Alias = Sub;\n";
    let files = [
        ("leaf.veryl", LEAF),
        ("sub.veryl", SUB),
        ("alias.veryl", ALIAS),
    ];
    let project = Project::with_files(&files, "");
    assert_eq!(project.analyze().1.len(), 1);
    project.write("alias.veryl", &format!("{ALIAS}// edited\n"));
    assert_eq!(project.analyze().1.len(), 1);
    assert_eq!(project.analyze().1.len(), 1);
}

/// Runs `edits` one after another over `files` and compares what each run
/// reports, and one more without an edit, with a run from nothing.
fn check_against_cold(files: &[(&str, &str)], edits: &[&[(&str, Option<&str>)]]) {
    let report = |project: &Project| {
        // Users that cause the same warning report it once or each.
        let (_, diagnostics) = project.analyze();
        let mut ret: Vec<_> = diagnostics
            .iter()
            .map(|x| {
                let label = x.labels().and_then(|mut x| x.next());
                (label.map(|x| x.offset()), x.to_string())
            })
            .collect();
        ret.sort();
        ret.dedup();
        ret
    };
    let mut files: Vec<(String, String)> = files
        .iter()
        .map(|(name, source)| (name.to_string(), source.to_string()))
        .collect();
    let as_refs = |files: &[(String, String)]| -> Vec<(&'static str, &'static str)> {
        let leak = |x: &String| -> &'static str { String::leak(x.clone()) };
        files.iter().map(|(x, y)| (leak(x), leak(y))).collect()
    };
    let mut project = Project::with_files(&as_refs(&files), "");
    project.analyze();
    for (i, edit) in edits.iter().enumerate() {
        for (name, source) in edit.iter() {
            files.retain(|x| x.0 != *name);
            match source {
                Some(source) => {
                    project.write(name, source);
                    files.push((name.to_string(), source.to_string()));
                }
                None => fs::remove_file(project._directory.path().join(name)).unwrap(),
            }
        }
        project.paths = project.metadata.paths::<&str>(&[], true, true).unwrap();
        let cold = report(&Project::with_files(&as_refs(&files), ""));
        assert_eq!(report(&project), cold, "edit {i}");
        assert_eq!(report(&project), cold, "after edit {i}");
    }
}

#[test]
fn a_change_of_one_user_keeps_what_the_others_cause() {
    const LEAF: &str = "module Leaf #(param P: bit<1> = 0) (o: output logic) { assign o = P; }\n";
    const SUB: &str = "module Sub #(param W: u32 = 1) (o: output logic<2>, r: output logic) {\n    const L: logic<1> = 1;\n    inst own: Leaf #(P: L) (o: r);\n    if W == 2 :g { inst p: Leaf #(P: L) (o: o[0]); } else { assign o[0] = 0; }\n    if W == 3 :h { inst q: Leaf #(P: L) (o: o[1]); } else { assign o[1] = 0; }\n}\nmodule Other (o: output logic) {\n    const L: logic<1> = 1;\n    inst p: Leaf #(P: L) (o);\n}\n";
    const A2: &str =
        "module A (o: output logic<2>, r: output logic) { inst u: Sub #(W: 2) (o, r); }\n";
    const A3: &str =
        "module A (o: output logic<2>, r: output logic) { inst u: Sub #(W: 3) (o, r); }\n";
    const A9: &str =
        "module A (o: output logic<2>, r: output logic) { inst u: Sub #(W: 9) (o, r); }\n";
    const B2: &str =
        "module B (o: output logic<2>, r: output logic) { inst u: Sub #(W: 2) (o, r); }\n";
    const B3: &str =
        "module B (o: output logic<2>, r: output logic) { inst u: Sub #(W: 3) (o, r); }\n";
    const B9: &str =
        "module B (o: output logic<2>, r: output logic) { inst u: Sub #(W: 9) (o, r); }\n";
    let files = |a, b| {
        [
            ("leaf.veryl", LEAF),
            ("sub.veryl", SUB),
            ("a.veryl", a),
            ("b.veryl", b),
        ]
    };
    let a = |x| ("a.veryl", Some(x));
    let b = |x| ("b.veryl", Some(x));
    check_against_cold(&files(A2, B9), &[&[a(A3)], &[a(A9)]]);
    check_against_cold(&files(A2, B3), &[&[a(A9)], &[b(B9)]]);
    check_against_cold(&files(A2, B2), &[&[a(A9)], &[b(B9)]]);
    check_against_cold(&files(A9, B9), &[&[a(A2)], &[b(B3)], &[a(A9)]]);
    check_against_cold(&files(A2, B3), &[&[("b.veryl", None)], &[b(B2)]]);
    // A new user adds to what the component has.
    check_against_cold(&files(A2, "module B {}\n"), &[&[b(B3)], &[b(B9)]]);
}
