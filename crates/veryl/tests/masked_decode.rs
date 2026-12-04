use std::fs;
use std::process::Command;

const PATTERNS: &str = "
    8'b0000_xx00, 8'b0001_xx00, 8'b0010_xx00, 8'b0011_xx00,
    8'b0100_xx00, 8'b0101_xx00, 8'b0110_xx00, 8'b0111_xx00,
    8'b1000_xx00, 8'b1001_xx00, 8'b1010_xx00, 8'b1011_xx00";

const SOURCE: &str = r#"
module Decode (op: input logic<8>, hit: output logic) {
    DECODE
}

#[test(check_decode)]
module CheckDecode {
    inst clk: $tb::clock_gen;
    var op: logic<8>;
    var hit: logic;
    inst dut: Decode(op, hit);

    initial {
        for i in 0..256 {
            op = i as 8;
            clk.next();
            $assert(hit == ((i <= 191) && ((i & 3) == 0)));
        }
        $finish();
    }
}
"#;

#[test]
fn wildcard_case_arm_and_inside_emit_masked_tables() {
    if !veryl_simulator::backend::aot_c::cc_available() {
        return;
    }
    let case = format!("always_comb {{ case op {{ {PATTERNS}: hit = 1; default: hit = 0; }} }}");
    let inside = format!("assign hit = inside op {{ {PATTERNS} }};");
    for (decode, enabled) in [(&case, true), (&inside, true), (&inside, false)] {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        fs::write(
            root.join("Veryl.toml"),
            "[project]\nname = \"masked_decode\"\nversion = \"0.1.0\"\n[build]\nexclude_std = true\n",
        )
        .unwrap();
        fs::write(root.join("decode.veryl"), SOURCE.replace("DECODE", decode)).unwrap();
        let cache = root.join("aot");
        let mut cli = Command::new(env!("CARGO_BIN_EXE_veryl"));
        cli.current_dir(root)
            .args(["test", "--backend", "cc", "--format", "json"])
            .env("VERYL_AOT_CACHE_DIR", &cache)
            .env("VERYL_AOT_C_KEEP_SOURCE", "1")
            .env("VERYL_AOT_C_ASYNC", "0")
            .env_remove("VERYL_AOT_C_MASKED_DECODE");
        if !enabled {
            cli.env("VERYL_AOT_C_MASKED_DECODE", "0");
        }
        let output = cli.output().unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(report["passed"], 1);
        assert_eq!(report["failed"], 0);
        let sources: Vec<_> = fs::read_dir(cache)
            .unwrap()
            .map(|entry| entry.unwrap().path())
            .filter(|path| {
                path.extension().is_some_and(|ext| ext == "c")
                    && path.with_extension("so").is_file()
            })
            .collect();
        assert!(!sources.is_empty(), "expected retained AOT-C source");
        let has_table = sources
            .iter()
            .any(|path| fs::read_to_string(path).unwrap().contains("_md0_"));
        assert_eq!(has_table, enabled, "{decode}");
    }
}
