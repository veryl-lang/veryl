use super::*;

fn repeated_u32_hex(word: &str, count: usize) -> Value {
    let hex = word.repeat(count);
    Value::from_str(&format!("{}'h{hex}", count * 32)).unwrap()
}

fn configs_with_eager_aot() -> Vec<Config> {
    let mut configs = Config::all();
    #[cfg(not(target_family = "wasm"))]
    if crate::backend::aot_c::cc_available() {
        configs.push(Config {
            use_4state: false,
            use_jit: true,
            aot_c: true,
            aot_c_event: true,
            aot_c_async: false,
            aot_c_min_stmts: 0,
            ..Default::default()
        });
    }
    configs
}

#[test]
fn wide_initial_for_loop_preserves_all_words_across_backends() {
    let code = r#"
    module Top (
        clk : input  clock      ,
        en  : input  logic      ,
        swap: input  logic      ,
        o0  : output logic<1024>,
        o1  : output logic<1024>,
    ) {
        #[allow(initial_assign)]
        var r0: logic<1024>;
        #[allow(initial_assign)]
        var r1: logic<1024>;

        initial {
            for i in 0..32 {
                r0[i * 32 +: 32] = 32'hDEAD_BEEF;
                r1[i * 32 +: 32] = 32'hCAFE_BABE;
            }
        }

        always_ff (clk) {
            if en {
                if swap {
                    r0 = r1;
                    r1 = r0;
                } else {
                    r0 = r0 + 1024'd1;
                    r1 = r1 ^ 1024'd1;
                }
            }
        }

        assign o0 = r0;
        assign o1 = r1;
    }
    "#;

    let deadbeef = repeated_u32_hex("deadbeef", 32);
    let cafebabe = repeated_u32_hex("cafebabe", 32);
    let deadbeef_plus1 =
        Value::from_str(&format!("1024'h{}deadbef0", "deadbeef".repeat(31))).unwrap();
    let cafebabe_xor1 =
        Value::from_str(&format!("1024'h{}cafebabf", "cafebabe".repeat(31))).unwrap();

    for config in configs_with_eager_aot() {
        let ir = analyze(code, &config);
        assert!(
            !ir.whole_events.contains_key(&Event::Initial),
            "Event::Initial must not be compiled into whole_events, {config:?}"
        );
        let mut sim = Simulator::new(ir, None);
        let clock = sim.get_clock("clk").unwrap();

        sim.set("en", Value::new(0, 1, false));
        sim.set("swap", Value::new(0, 1, false));
        sim.step(&Event::Initial);
        assert_eq!(sim.get("o0"), Some(deadbeef.clone()), "init o0, {config:?}");
        assert_eq!(sim.get("o1"), Some(cafebabe.clone()), "init o1, {config:?}");

        // Hold cycle (en = 0)
        sim.step(&clock);
        assert_eq!(sim.get("o0"), Some(deadbeef.clone()), "hold o0, {config:?}");
        assert_eq!(sim.get("o1"), Some(cafebabe.clone()), "hold o1, {config:?}");

        // Swap cycle (en = 1, swap = 1)
        sim.set("en", Value::new(1, 1, false));
        sim.set("swap", Value::new(1, 1, false));
        sim.step(&clock);
        assert_eq!(sim.get("o0"), Some(cafebabe.clone()), "swap o0, {config:?}");
        assert_eq!(sim.get("o1"), Some(deadbeef.clone()), "swap o1, {config:?}");

        // Swap back
        sim.step(&clock);
        assert_eq!(
            sim.get("o0"),
            Some(deadbeef.clone()),
            "swap back o0, {config:?}"
        );
        assert_eq!(
            sim.get("o1"),
            Some(cafebabe.clone()),
            "swap back o1, {config:?}"
        );

        // Arithmetic/bitwise update (en = 1, swap = 0)
        sim.set("swap", Value::new(0, 1, false));
        sim.step(&clock);
        assert_eq!(
            sim.get("o0"),
            Some(deadbeef_plus1.clone()),
            "inc o0, {config:?}"
        );
        assert_eq!(
            sim.get("o1"),
            Some(cafebabe_xor1.clone()),
            "xor o1, {config:?}"
        );
    }
}

#[test]
fn wide_initial_blocking_read_after_write_sees_updated_ff() {
    let code = r#"
    module Top (
        clk: input  clock      ,
        en : input  logic      ,
        o0 : output logic<1024>,
        o1 : output logic<1024>,
    ) {
        #[allow(initial_assign)]
        var r0: logic<1024>;
        #[allow(initial_assign)]
        var r1: logic<1024>;

        initial {
            r0 = {32'hDEAD_BEEF repeat 32};
            r1 = r0 ^ {32'h1453_0451 repeat 32};
        }

        always_ff (clk) {
            if en {
                r0 = r1;
                r1 = r0;
            }
        }

        assign o0 = r0;
        assign o1 = r1;
    }
    "#;

    let deadbeef = repeated_u32_hex("deadbeef", 32);
    let cafebabe = repeated_u32_hex("cafebabe", 32);

    for config in configs_with_eager_aot() {
        let ir = analyze(code, &config);
        let mut sim = Simulator::new(ir, None);
        let clock = sim.get_clock("clk").unwrap();

        sim.set("en", Value::new(0, 1, false));
        sim.step(&Event::Initial);
        assert_eq!(sim.get("o0"), Some(deadbeef.clone()), "init o0, {config:?}");
        assert_eq!(sim.get("o1"), Some(cafebabe.clone()), "init o1, {config:?}");

        sim.set("en", Value::new(1, 1, false));
        sim.step(&clock);
        assert_eq!(sim.get("o0"), Some(cafebabe.clone()), "swap o0, {config:?}");
        assert_eq!(sim.get("o1"), Some(deadbeef.clone()), "swap o1, {config:?}");
    }
}

#[test]
fn wide_initial_child_dut_in_native_testbench() {
    let code = r#"
    module Dut (
        clk: input  clock      ,
        en : input  logic      ,
        o0 : output logic<1024>,
        o1 : output logic<1024>,
    ) {
        #[allow(initial_assign)]
        var r0: logic<1024>;
        #[allow(initial_assign)]
        var r1: logic<1024>;

        initial {
            for i in 0..32 {
                r0[i * 32 +: 32] = 32'hDEAD_BEEF;
                r1[i * 32 +: 32] = 32'hCAFE_BABE;
            }
        }

        always_ff (clk) {
            if en {
                r0 = r1;
                r1 = r0;
            }
        }

        assign o0 = r0;
        assign o1 = r1;
    }

    #[test(test_wide_init_child)]
    module test_wide_init_child {
        inst clk: $tb::clock_gen;
        var en: logic      ;
        var o0: logic<1024>;
        var o1: logic<1024>;

        inst dut: Dut (
            clk: clk,
            en : en ,
            o0 : o0 ,
            o1 : o1 ,
        );

        initial {
            en = 0;
            $assert(o0 == {32'hDEAD_BEEF repeat 32}, "pre-clock o0 mismatch");
            $assert(o1 == {32'hCAFE_BABE repeat 32}, "pre-clock o1 mismatch");
            clk.next(1);
            $assert(o0 == {32'hDEAD_BEEF repeat 32}, "hold o0 mismatch");
            $assert(o1 == {32'hCAFE_BABE repeat 32}, "hold o1 mismatch");
            en = 1;
            clk.next(1);
            $assert(o0 == {32'hCAFE_BABE repeat 32}, "swap o0 mismatch");
            $assert(o1 == {32'hDEAD_BEEF repeat 32}, "swap o1 mismatch");
            $finish();
        }
    }
    "#;

    for config in configs_with_eager_aot() {
        let ir = analyze_top(code, &config, "test_wide_init_child").unwrap();
        let module_name = ir.name.to_string();
        let result = run_native_testbench(ir, None, module_name);
        assert_eq!(result.unwrap(), TestResult::Pass, "{config:?}");
    }
}

// An initial write to a single-slot FF used to also write `current + width`,
// the next FF's slot or past the end of the buffer for the last one (#3929).
#[test]
fn wide_initial_write_stays_in_its_own_ff() {
    let code = r#"
    module Top (
        clk : input  clock      ,
        din : input  logic<1024>,
        oa  : output logic<1024>,
        ob  : output logic<1024>,
        oc  : output logic<1024>,
    ) {
        #[allow(initial_assign)]
        var a: logic<1024>;
        #[allow(initial_assign)]
        var b: logic<1024>;
        #[allow(initial_assign)]
        var c: logic<1024>;

        initial {
            c = {32'h0123_4567 repeat 32};
            b = {32'hCAFE_BABE repeat 32};
            a = {32'hDEAD_BEEF repeat 32};
        }

        always_ff (clk) {
            a = din;
            b = a;
            c = b;
        }

        assign oa = a;
        assign ob = b;
        assign oc = c;
    }
    "#;

    let deadbeef = repeated_u32_hex("DEADBEEF", 32);
    let cafebabe = repeated_u32_hex("CAFEBABE", 32);
    let pattern = repeated_u32_hex("01234567", 32);
    let din = Value::new(0x1234, 1024, false);

    for config in configs_with_eager_aot() {
        let mut sim = Simulator::new(analyze(code, &config), None);
        let clock = sim.get_clock("clk").unwrap();
        sim.set("din", din.clone());

        sim.step(&Event::Initial);
        assert_eq!(sim.get("oa"), Some(deadbeef.clone()), "init a, {config:?}");
        assert_eq!(sim.get("ob"), Some(cafebabe.clone()), "init b, {config:?}");
        assert_eq!(sim.get("oc"), Some(pattern.clone()), "init c, {config:?}");

        sim.step(&clock);
        assert_eq!(sim.get("oa"), Some(din.clone()), "clock a, {config:?}");
        assert_eq!(sim.get("ob"), Some(deadbeef.clone()), "clock b, {config:?}");
        assert_eq!(sim.get("oc"), Some(cafebabe.clone()), "clock c, {config:?}");
    }
}
