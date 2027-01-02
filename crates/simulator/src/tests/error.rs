use super::*;

#[test]
fn top_module_not_found() {
    let code = r#"
    module Top (
        a: input  logic<32>,
        b: input  logic<32>,
        c: output logic<32>,
    ) {
        assign c = a + b;
    }
    "#;

    let result = analyze_top(code, &Config::default(), "NonExistent");
    assert!(matches!(
        result,
        Err(SimulatorError::TopModuleNotFound { .. })
    ));
}

#[test]
fn combinational_loop() {
    let code = r#"
    module Top (
        a: input  logic<32>,
        b: output logic<32>,
    ) {
        var x: logic<32>;
        assign x = b + a;
        assign b = x;
    }
    "#;

    // The analyzer rejects this too; this test is about the simulator's own
    // detector, which is the safety net for a loop the analyzer misses.
    let result = analyze_top_allowing_comb_loop(code, &Config::default(), "Top");
    assert!(matches!(
        result,
        Err(SimulatorError::CombinationalLoop { .. })
    ));
}

#[test]
fn combinational_loop_through_one_struct_member() {
    // Both ends of the ring are `busy`: keying by bits must not lose a loop
    // that closes inside one struct member.
    let code = r#"
    package pkg {
        struct cfg_t {
            incr: logic,
            strb: logic,
        }

        struct sts_t {
            busy    : logic,
            overflow: logic,
        }
    }

    #[allow(unassign_variable)]
    module Reg (
        cfg: input  pkg::cfg_t,
        sts: output pkg::sts_t,
        req: input  logic     ,
    ) {
        assign sts.busy = cfg.incr & req;
    }

    #[allow(unassign_variable)]
    module Top (
        a  : input  logic,
        req: input  logic,
        o  : output logic,
    ) {
        var cfg: pkg::cfg_t;
        var sts: pkg::sts_t;

        inst u: Reg (
            cfg: cfg,
            sts: sts,
            req     ,
        );

        assign cfg.incr = !(a & sts.busy);
        assign o        = sts.busy;
    }
    "#;

    let result = analyze_top_allowing_comb_loop(code, &Config::default(), "Top");
    assert!(matches!(
        result,
        Err(SimulatorError::CombinationalLoop { .. })
    ));
}

#[test]
fn combinational_loop_through_a_dynamic_bit_write() {
    // `v[i]` names its destination bit at runtime, so the write reports no
    // range at all.  The bit-keyed check has to read that as "every bit" --
    // narrowing it to nothing would drop the edge and lose the loop.
    let code = r#"
    #[allow(unassign_variable)]
    module Top (
        a: input  logic   ,
        i: input  logic<3>,
        o: output logic<8>,
    ) {
        var v: logic<8>;
        var u: logic   ;

        assign v[i] = u & a;
        assign u    = v[3];
        assign o    = v;
    }
    "#;

    let result = analyze_top_allowing_comb_loop(code, &Config::default(), "Top");
    assert!(matches!(
        result,
        Err(SimulatorError::CombinationalLoop { .. })
    ));
}

#[test]
fn combinational_loop_closed_by_a_later_writer_of_the_bits_read() {
    // The writer producing the bits `z` reads comes AFTER it, so a read must
    // reach back for its writer even when that writer sits later.
    let code = r#"
    module Top (
        o: output logic<8>,
    ) {
        var v: logic<8>;
        var z: logic<4>;

        assign v[3:0] = z;
        assign z      = v[7:4];
        assign v[7:4] = v[3:0];
        assign o      = v;
    }
    "#;

    let result = analyze_top_allowing_comb_loop(code, &Config::default(), "Top");
    assert!(matches!(
        result,
        Err(SimulatorError::CombinationalLoop { .. })
    ));
}

#[test]
fn combinational_loop_through_one_element_of_a_concat() {
    // The ring runs through the element `x` alone, and each spelling must
    // keep it once the concatenation is scheduled per element, in either
    // order and whether the read takes that element alone or others too.
    let writes = [
        "assign v[3:0] = {x, a};",
        "assign v = {x, a};",
        "assign v[3] = x; assign v[2:0] = a;",
    ];
    let reads = [
        "assign x = v[3] ^ a[0];",
        "assign x = v[3] ^ v[0];",
        "assign x = ^v;",
    ];
    for (write, read) in writes
        .iter()
        .flat_map(|w| reads.iter().map(move |r| (*w, *r)))
    {
        for read_first in [true, false] {
            let (first, second) = if read_first {
                (read, write)
            } else {
                (write, read)
            };
            let code = format!(
                r#"
    module Top (
        a: input  logic<3>,
        o: output logic<4>,
    ) {{
        var v: logic<4>;
        var x: logic;

        {first}
        {second}
        assign o = v;
    }}
    "#
            );

            let result = analyze_top_allowing_comb_loop(&code, &Config::default(), "Top");
            assert!(
                matches!(result, Err(SimulatorError::CombinationalLoop { .. })),
                "{first} {second}",
            );
        }
    }
}

#[test]
fn combinational_loop_closed_inside_one_arm_of_a_case() {
    // The ring runs through `2'd0` alone.  Per-arm keying makes `a` several
    // writers where it was one, so WHICH writer binds must stay the
    // statement's answer.
    let code = r#"
    module Top (
        s: input  logic<2>,
        c: input  logic   ,
        o: output logic   ,
    ) {
        var a: logic;
        var b: logic;

        always_comb {
            case s {
                2'd0: {
                    a = b;
                }
                2'd1: {
                    a = c;
                }
                default: {
                    a = 1'b0;
                }
            }
        }

        assign b = a;
        assign o = b;
    }
    "#;

    let result = analyze_top_allowing_comb_loop(code, &Config::default(), "Top");
    assert!(matches!(
        result,
        Err(SimulatorError::CombinationalLoop { .. })
    ));
}

#[test]
fn no_combinational_loop_through_a_parameter_gated_arm() {
    // A synchronous FIFO gates its pass-through arm with a parameter, and
    // such cells ring each other.
    // At `Pass = 0` the cell's outputs come from flops alone, so keeping the
    // gated-off operand as a read reports a loop the design does not have.
    //
    // Both values are checked from one shape: dropping the phantom edge must
    // not cost the analysis the real edge at `Pass = 1`.
    let code = |pass: u32| {
        format!(
            r#"
    module Cell #(
        param Pass: bit = 1,
    ) (
        clk_i   : input  clock   ,
        wvalid_i: input  logic   ,
        wdata_i : input  logic<8>,
        rvalid_o: output logic   ,
        rdata_o : output logic<8>,
    ) {{
        var storage: logic<8>;
        var full_q : logic   ;
        always_ff (clk_i) {{
            storage = wdata_i;
            full_q  = 1'b1;
        }}
        assign rvalid_o = full_q || (Pass && wvalid_i);
        assign rdata_o  = if (full_q || Pass == 1'b0) ? storage : wdata_i;
    }}

    module Top (
        clk_i: input  clock   ,
        seed : input  logic<8>,
        o    : output logic<8>,
    ) {{
        var a: logic<8>;
        var b: logic<8>;
        var v: logic   ;
        inst u: Cell #(
            Pass: {pass},
        ) (
            clk_i             ,
            wvalid_i: 1'b1    ,
            wdata_i : a       ,
            rvalid_o: v       ,
            rdata_o : b       ,
        );
        assign a = b + seed;
        assign o = if v ? b : 8'd0;
    }}
    "#
        )
    };

    assert!(analyze_top(&code(0), &Config::default(), "Top").is_ok());
    assert!(matches!(
        analyze_top_allowing_comb_loop(&code(1), &Config::default(), "Top"),
        Err(SimulatorError::CombinationalLoop { .. })
    ));
}

#[test]
fn no_combinational_loop_through_a_parameter_gated_non_integral_arm() {
    // An argument and an assignment choose the arm's type differently.
    let code = |ty: &str, rhs: &str, pass: u32| {
        format!(
            r#"
    module Cell #(
        param Pass: bit = 1,
    ) (
        clk_i  : input  clock,
        wdata_i: input  {ty} ,
        rdata_o: output {ty} ,
    ) {{
        var storage: {ty} ;
        var full_q : logic;
        always_ff (clk_i) {{
            storage = wdata_i;
            full_q  = 1'b1;
        }}
        function id(n: input {ty}) -> {ty} {{ return n; }}
        assign rdata_o = {rhs};
    }}

    module Top (
        clk_i: input  clock,
        sel  : input  logic,
        seed : input  {ty} ,
        o    : output {ty} ,
    ) {{
        var a: {ty};
        var b: {ty};
        inst u: Cell #(
            Pass: {pass},
        ) (
            clk_i     ,
            wdata_i: a,
            rdata_o: b,
        );
        assign a = if sel ? b : seed;
        assign o = b;
    }}
    "#
        )
    };

    let arm = "if (full_q || Pass == 1'b0) ? storage : wdata_i";
    for config in Config::all() {
        for ty in ["f64", "string"] {
            for rhs in [arm.to_string(), format!("id({arm})")] {
                let result = analyze_top(&code(ty, &rhs, 0), &config, "Top");
                assert!(result.is_ok(), "{ty} {rhs} {config:?}");
                let result = analyze_top_allowing_comb_loop(&code(ty, &rhs, 1), &config, "Top");
                assert!(
                    matches!(result, Err(SimulatorError::CombinationalLoop { .. })),
                    "{ty} {rhs} {config:?}"
                );
            }
        }
    }
}

#[test]
fn undetermined_width() {
    // An unevaluatable width used to panic during IR construction.
    let code = r#"
    module Top (
        a: input  logic,
        c: output logic,
    ) {
        var d: logic<$sv::some_pkg::WIDTH>;
        assign d = a;
        assign c = d[0];
    }
    "#;

    let result = analyze_top(code, &Config::default(), "Top");
    assert!(matches!(
        result,
        Err(SimulatorError::UndeterminedWidth { .. })
    ));

    // A package const gets a synthesized path that must not reach the message.
    let code = r#"
    package P {
        const X: logic<$sv::some_pkg::WIDTH> = 0;
    }
    module Top (
        c: output logic,
    ) {
        assign c = P::X[0];
    }
    "#;

    match analyze_top(code, &Config::default(), "Top") {
        Err(SimulatorError::UndeterminedWidth { subject, .. }) => {
            assert!(
                !subject.contains("__const_"),
                "internal name leaked: {subject}"
            );
        }
        Err(x) => panic!("unexpected error: {x:?}"),
        Ok(_) => panic!("expected UndeterminedWidth"),
    }

    // The same width reached through a module const.
    let code = r#"
    module Top (
        c: output logic,
    ) {
        const W: u32    = $sv::some_pkg::WIDTH;
        const X: bit<W> = 1;
        assign c = X[0];
    }
    "#;

    assert!(matches!(
        analyze_top(code, &Config::default(), "Top"),
        Err(SimulatorError::UndeterminedWidth { .. })
    ));
}

#[test]
fn no_initial_block() {
    let code = r#"
    module Top (
        a: input  logic<32>,
        b: input  logic<32>,
        c: output logic<32>,
    ) {
        assign c = a + b;
    }
    "#;

    let ir = analyze(code, &Config::default());
    let module_name = ir.name.to_string();
    let result = run_native_testbench(ir, None, module_name);
    assert!(matches!(result, Err(SimulatorError::NoInitialBlock { .. })));
}

#[test]
fn recursive_function_unresolved() {
    // Direct recursion: analyzer converts the recursive call to Factor::Unknown
    // because the function body is not yet registered in context.functions
    // when processing its own body. The simulator detects this as
    // UnsupportedDescription during IR conversion.
    let code = r#"
    module Top (
        a: input  logic<32>,
        c: output logic<32>,
    ) {
        function recurse(x: input logic<32>) -> logic<32> {
            return recurse(x);
        }

        always_comb {
            c = recurse(a);
        }
    }
    "#;

    let result = analyze_top(code, &Config::default(), "Top");
    assert!(matches!(
        result,
        Err(SimulatorError::UnsupportedDescription { .. })
    ));
}

#[test]
fn unsupported_statement() {
    // SystemVerilog function call produces Statement::Unsupported
    let code = r#"
    module Top (
        a: input  logic<32>,
        c: output logic<32>,
    ) {
        always_comb {
            c = a;
            $sv::sv_func();
        }
    }
    "#;

    let result = analyze_top(code, &Config::default(), "Top");
    assert!(matches!(
        result,
        Err(SimulatorError::UnsupportedDescription { .. })
    ));
}

#[test]
fn unsupported_sv_module_instance() {
    // Instantiating a SystemVerilog blackbox (`$sv::SvMod`) must surface as
    // UnsupportedDescription rather than panic during IR build.
    let code = r#"
    module Top (
        a: input  logic<32>,
        c: output logic<32>,
    ) {
        inst u: $sv::SvMod (
            a,
            c,
        );
    }
    "#;

    let result = analyze_top(code, &Config::default(), "Top");
    assert!(matches!(
        result,
        Err(SimulatorError::UnsupportedDescription { .. })
    ));
}

#[test]
fn unsupported_constant_without_value() {
    // The value lives in SystemVerilog, so the simulator has none to read.
    let reads = [
        r#"
        module Top (
            c: output logic<32>,
        ) {
            const A: u32 = $define::WIDTH;
            assign c = A;
        }
        "#,
        r#"
        module Top (
            c: output logic<32>,
        ) {
            const A: u32 = $sv::pkg::WIDTH;
            assign c = A;
        }
        "#,
        r#"
        module Sub #(
            param P: u32 = 1,
        ) (
            o: output logic<32>,
        ) {
            assign o = P;
        }
        module Top (
            c: output logic<32>,
        ) {
            inst u: Sub #(
                P: $define::WIDTH,
            ) (
                o: c,
            );
        }
        "#,
    ];
    for read in reads {
        for defines in [&[][..], &["WIDTH"][..], &["WIDTH=FOO"][..]] {
            let result =
                analyze_top_inner(read, &Config::default(), "Top", Allowed::Nothing, defines);
            assert!(
                matches!(result, Err(SimulatorError::UnsupportedDescription { .. })),
                "defines={defines:?} code={read}"
            );
        }
    }

    let unread = r#"
    module Top (
        c: output logic<32>,
    ) {
        const A: u32 = $define::WIDTH;
        assign c = 1;
    }
    "#;
    assert!(analyze_top(unread, &Config::default(), "Top").is_ok());
}

#[test]
fn dynamic_index_leaving_a_sub_array() {
    // These used to hit a `build_linear_index_expr` assertion instead of
    // reporting.
    let bodies = [
        "x = 8'd0; s[i] = t;",
        "x = 8'd0; s[i] = f();",
        "x = 8'd0; s[i] = u[j];",
        "{s[i], x} = 16'h1234;",
    ];

    for body in bodies {
        let code = format!(
            r#"
    package pk {{
        type sub = logic<8> [3];
        const TBL: sub = '{{8'd1, 8'd2, 8'd3}};
    }}
    module Top (
        i: input  logic<1>,
        j: input  logic<1>,
        x: output logic<8>,
        o: output logic<8>,
    ) {{
        function f () -> pk::sub {{
            return '{{8'd1, 8'd2, 8'd3}};
        }}
        var t: logic<8> [3];
        var u: logic<8> [2, 3];
        var s: logic<8> [2, 3];
        assign t = '{{8'd1, 8'd2, 8'd3}};
        assign u = '{{'{{8'd1, 8'd2, 8'd3}}, '{{8'd4, 8'd5, 8'd6}}}};
        always_comb {{
            s = '{{'{{8'd0, 8'd0, 8'd0}}, '{{8'd0, 8'd0, 8'd0}}}};
            {body}
        }}
        assign o = s[1][2];
    }}
    "#
        );

        let result = analyze_top(&code, &Config::default(), "Top");
        assert!(
            matches!(result, Err(SimulatorError::UnsupportedDescription { .. })),
            "{body}"
        );
    }
}

/// A port connection whose unpacked dimensions disagree with the port's is
/// illegal SystemVerilog (IEEE 1800-2023 7.6) and the analyzer reports it at
/// Warning severity, so `build` and `test` still reach the simulator. The two
/// directions fail differently, so they are checked apart: one is caught by
/// the assertion, the other only by the value it never computes.
#[track_caller]
fn port_dimension_mismatch(child_port: &str, child_drive: &str, parent_var: &str) {
    let code = format!(
        r#"
    package pk {{
        enum e3_t: logic<3> {{
            HIGH = 3'b011,
            LOW  = 3'b100,
        }}
    }}
    module Child (
        o: output {child_port},
    ) {{
        always_comb {{
            {child_drive}
        }}
    }}
    module Top (
        y: output logic<3>,
    ) {{
        var r: {parent_var};
        inst u: Child (
            o: r,
        );
        assign y = r[0];
    }}
    "#
    );

    let result = analyze_top_allowing_mismatch_assignment(&code, &Config::default(), "Top");
    assert!(
        matches!(result, Err(SimulatorError::UnsupportedDescription { .. })),
        "{child_port} <- {parent_var}"
    );
}

#[test]
fn parent_array_longer_than_the_port_it_is_wired_to() {
    // Used to index off the end of the child's elements and abort.
    port_dimension_mismatch("pk::e3_t<4>", "o = 12'b011_100_100_011;", "pk::e3_t [4]");
}

#[test]
fn parent_array_shorter_than_the_port_it_is_wired_to() {
    // Used to wire the leading elements and drop the rest in silence.
    // The elements are driven one by one: a whole-array assignment is
    // declined earlier, which would make this test pass without the fix.
    port_dimension_mismatch(
        "pk::e3_t [4]",
        "o[0] = pk::e3_t::HIGH; o[1] = pk::e3_t::LOW; \
         o[2] = pk::e3_t::HIGH; o[3] = pk::e3_t::LOW;",
        "pk::e3_t [2]",
    );
}

#[test]
fn a_loop_diagnostic_carries_its_file_once() {
    // Every label points into one file; the report must not copy it per label.
    let code = r#"
    module Top (
        a: input  logic<32>,
        b: output logic<32>,
    ) {
        var x: logic<32>;
        assign x = b + a;
        assign b = x;
    }
    "#;

    let result = analyze_top_allowing_comb_loop(code, &Config::default(), "Top");
    let Err(SimulatorError::CombinationalLoop {
        input,
        loop_participants,
        ..
    }) = result
    else {
        panic!("a combinational loop is reported");
    };
    assert!(!loop_participants.is_empty());
    assert_eq!(input.sources.len(), 1);
}

#[test]
fn comb_logic_without_a_one_pass_order_is_rejected() {
    // The arm writing the selector keeps the `case` whole, and the whole case
    // both reads `valid` and writes what `valid` reads.  No bit feeds itself,
    // but no granularity orders it either.
    let code = r#"
    module Top (
        st   : input  logic<2>,
        hold : input  logic   ,
        ready: input  logic   ,
        valid: output logic   ,
        en   : output logic   ,
        sel  : output logic<2>,
    ) {
        var valid_pre: logic   ;
        var en_i     : logic   ;
        var s        : logic<2>;

        assign valid = valid_pre;
        assign en    = en_i;
        assign sel   = s;

        always_comb {
            s         = st;
            en_i      = 1'b0;
            valid_pre = 1'b0;
            case s {
                2'd0: {
                    s = 2'd1;
                }
                2'd1: {
                    en_i      = hold;
                    valid_pre = en_i;
                }
                2'd2: {
                    en_i      = valid & ready;
                    valid_pre = 1'b1;
                }
                default: {
                    en_i = 1'b1;
                }
            }
        }
    }
    "#;

    for config in Config::all() {
        match analyze_top(code, &config, "Top") {
            Err(SimulatorError::UnorderedCombinationalLogic { participants, .. }) => {
                assert!(!participants.is_empty(), "{config:?}");
            }
            Err(other) => panic!("{config:?}: {other:?}"),
            Ok(_) => panic!("{config:?}: accepted"),
        }
        let allowed = Config {
            allow_multi_pass: true,
            ..config.clone()
        };
        assert!(analyze_top(code, &allowed, "Top").is_ok(), "{config:?}");
    }
}

#[test]
fn string_operation_the_simulator_cannot_perform() {
    // A `string` stores a handle of its text, read as bits at the width of
    // its longest text. That width is not known for a text from outside the
    // module (a port, a function argument, a hierarchical reference, a
    // runtime argument) or from a concatenation of strings or `$sformatf`,
    // and a concatenation destination has no window for a text.
    let cases = [
        (
            "concatenation destination",
            r#"
            #[test(Top)]
            module Top {
                var s: string;
                var x: logic<8>;
                initial {
                    {s, x} = {"hi", 8'h01};
                }
            }
            "#,
            true,
        ),
        (
            "bits of an input port",
            r#"
            module Sub (s: input string) {
                var x: logic<8>;
                initial {
                    x = s[7:0];
                    $display("%h", x);
                }
            }
            #[test(Top)]
            module Top {
                inst u: Sub (s: "hello");
            }
            "#,
            false,
        ),
        (
            "bits of a concatenation of strings",
            r#"
            #[test(Top)]
            module Top {
                var s: string;
                var t: string;
                var x: logic<8>;
                initial {
                    t = "a";
                    s = {t, "b"};
                    x = s[7:0];
                    $display("%h", x);
                }
            }
            "#,
            false,
        ),
        (
            "bits of a formatted text",
            r#"
            #[test(Top)]
            module Top {
                var s: string;
                var x: logic<8>;
                initial {
                    s = $sformatf("%0d", 8'd1);
                    x = s[7:0];
                    $display("%h", x);
                }
            }
            "#,
            false,
        ),
        (
            "formatted text read as bits",
            r#"
            #[test(Top)]
            module Top {
                var x: logic<8>;
                initial {
                    x = $sformatf("%0d", 8'd1);
                    $display("%h", x);
                }
            }
            "#,
            false,
        ),
        (
            "bits of a runtime argument",
            r#"
            #[test(Top)]
            module Top {
                var args: $tb::runtime_args;
                var s: string;
                var x: logic<8>;
                initial {
                    s = args.get_string("NAME", "a");
                    x = s[7:0];
                    $display("%h", x);
                }
            }
            "#,
            false,
        ),
        (
            "bits of a hierarchical reference",
            r#"
            module Sub {
                var m: string;
                initial {
                    m = "hello";
                }
            }
            #[test(Top)]
            module Top {
                inst u: Sub;
                var x: logic<8>;
                initial {
                    x = u.m[7:0];
                    $display("%h", x);
                }
            }
            "#,
            false,
        ),
    ];

    for (name, code, storage) in cases {
        let result = analyze_top(code, &Config::default(), "Top");
        if storage {
            assert!(
                matches!(result, Err(SimulatorError::UnsupportedString { .. })),
                "{name}: expected UnsupportedString, got {:?}",
                result.err()
            );
        } else {
            assert!(
                matches!(
                    result,
                    Err(SimulatorError::UnsupportedStringOperation { .. })
                ),
                "{name}: expected UnsupportedStringOperation, got {:?}",
                result.err()
            );
        }
    }
}

#[test]
fn unsupported_input_is_an_error_not_a_panic() {
    // The array literals are valid Veryl the simulator cannot shape yet; the
    // rest leave a value the simulator needs unknown.
    let cases = [
        (
            "array literal in a ternary arm",
            "Top",
            r#"
            module Top (
                s: input  logic,
                a: input  logic<2>,
                o: output logic<4>,
            ) {
                var t: logic<2, 2>;
                assign t = if s ? '{a, 2'd1} : '{2'd1, a};
                assign o = t;
            }
            "#,
        ),
        (
            "array literal on an instance port",
            "Top",
            r#"
            module Sub (
                p: input  logic<2, 4>,
                o: output logic<8>,
            ) {
                assign o = p;
            }
            module Top (
                a: input  logic<4>,
                o: output logic<8>,
            ) {
                inst u: Sub (
                    p: '{a, 4'h2},
                    o   ,
                );
            }
            "#,
        ),
        (
            "instance array indexed by a SystemVerilog constant",
            "Top",
            r#"
            package Pkg {
                const N: u32 = $sv::pkg::N;
            }
            interface Bus {
                var d: logic;
                modport mp {
                    d: output,
                }
            }
            module Leaf (
                b: modport Bus::mp,
            ) {
                assign b.d = 1;
            }
            module Top {
                inst buses: Bus [Pkg::N + 1];
                inst u: Leaf (
                    b: buses[Pkg::N].mp,
                );
            }
            "#,
        ),
        (
            "generic module as the top",
            "Generic",
            r#"
            proto package Proto {
                const N: u32;
            }
            package Impl for Proto {
                const N: u32 = 2;
            }
            module Generic::<P: Proto> (
                i: input  logic [P::N],
                o: output logic [P::N],
            ) {
                assign o = i;
            }
            module Top (
                i: input  logic [2],
                o: output logic [2],
            ) {
                inst u: Generic::<Impl> (i, o);
            }
            "#,
        ),
        (
            "dynamic select on a string parameter",
            "Top",
            r#"
            module Top #(
                param S: string = "ab",
            ) (
                i: input  logic<3>,
                o: output logic   ,
            ) {
                assign o = S[i];
            }
            "#,
        ),
        (
            "array dimension from a SystemVerilog constant",
            "Top",
            r#"
            package Pkg {
                const N: u32 = $sv::pkg::N;
            }
            module Top (
                o: output logic<4>,
            ) {
                var t: logic<4> [Pkg::N + 1];
                always_comb {
                    t[Pkg::N] = 1;
                }
                assign o = t[0];
            }
            "#,
        ),
        (
            "function of a generic package parameter at the top",
            "Generic",
            r#"
            proto package Proto {
                function f (
                    x: input logic,
                ) -> logic ;
            }
            module Generic::<P: Proto> (
                i: input  logic,
                o: output logic,
            ) {
                assign o = P::f(i);
            }
            "#,
        ),
    ];

    for (name, top, code) in cases {
        for config in [
            Config::default(),
            Config {
                use_jit: true,
                use_4state: true,
                ..Default::default()
            },
        ] {
            let result = analyze_top(code, &config, top);
            assert!(
                matches!(result, Err(SimulatorError::UnsupportedDescription { .. })),
                "{name}: expected UnsupportedDescription, got {:?}",
                result.err()
            );
        }
    }
}
