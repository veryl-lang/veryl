use super::*;
use miette::{Diagnostic, Severity};

fn assert_incompatible(code: &str) {
    let errors = analyze(code);
    assert_eq!(errors.len(), 1, "{code}\n{errors:#?}");
    assert!(matches!(
        errors[0],
        AnalyzerError::IncompatibleAssignment { .. }
    ));
    assert_eq!(errors[0].severity(), Some(Severity::Error));
}

#[test]
fn incompatible_array_ports_are_errors() {
    // Equal element/bit counts do not make packed and unpacked arrays
    // assignment compatible (IEEE 1800-2023 7.6, 23.3.3).
    for (formal, actual, drive) in [
        ("logic<4, 8>", "logic<8>[4]", "assign p = '0;"),
        (
            "logic<8>[4]",
            "logic<4, 8>",
            "for i in 0..4 :g { assign p[i] = '0; }",
        ),
        ("logic<8>", "logic<8>[1]", "assign p = '0;"),
        // Equal total size, but the individual dimensions disagree (23.3.3.5).
        (
            "logic<8>[2, 3]",
            "logic<8>[3, 2]",
            "for i in 0..2 :g { for j in 0..3 :h { assign p[i][j] = '0; } }",
        ),
    ] {
        for direction in ["input", "output"] {
            for connection in ["p: p", "p"] {
                let body = if direction == "output" { drive } else { "" };
                assert_incompatible(&format!(
                    "module Leaf(p: {direction} {formal}) {{ {body} }}
                     module Top(p: {direction} {actual}) {{ inst u: Leaf({connection}); }}"
                ));
            }
        }
    }
}

#[test]
fn instance_arrays_distribute_matching_unpacked_dimensions() {
    // IEEE 1800-2023 23.3.3.5. The leading dimensions select an instance.
    for direction in ["input", "output"] {
        for connection in ["p", "p: p"] {
            let drive = if direction == "output" {
                "assign p = '0;"
            } else {
                ""
            };
            for (instances, actual, valid) in [
                ("[2]", "[2]", true),
                ("[2, 3]", "[2, 3]", true),
                ("[2]", "[3]", false),
                ("[2, 3]", "[3, 2]", false),
                ("[2]", "[2, 1]", false),
                ("", "[2]", false),
            ] {
                let code = format!(
                    "module Leaf(p: {direction} logic<8>) {{ {drive} }}
                     module Top(p: {direction} logic<8>{actual}) {{
                         inst u: Leaf {instances} ({connection});
                     }}"
                );
                if valid {
                    let errors = analyze(&code);
                    assert!(errors.is_empty(), "{code}\n{errors:#?}");
                } else {
                    assert_incompatible(&code);
                }
            }
        }
    }

    // A scalar conversion applies to each instance independently.
    assert_conversion_warning(
        "module Leaf(p: input bit<8>) {}
         module Top(p: input logic<8>[2]) { inst u: Leaf [2] (p: p); }",
    );

    // The port's own dimensions remain after selecting an instance. An
    // actual matching the port alone is broadcast to all instances.
    for actual in ["[3]", "[2, 3]", "[2, 4]"] {
        let code = format!(
            "module Leaf(p: input logic<8>[3]) {{}}
             module Top(p: input logic<8>{actual}) {{ inst u: Leaf [2] (p); }}"
        );
        if actual == "[2, 4]" {
            assert_incompatible(&code);
        } else {
            let errors = analyze(&code);
            assert!(errors.is_empty(), "{code}\n{errors:#?}");
        }
    }
}

#[test]
fn output_connections_check_the_actual_destination_type() {
    for connection in ["y: y", "y"] {
        for (source_type, drive) in [("p::E", "p::E::A"), ("bit<8>", "'0")] {
            let errors = analyze(&format!(
                "package p {{ enum E: bit<8> {{ A = 8'd0, }} }}
                 module Leaf(y: output {source_type}) {{ assign y = {drive}; }}
                 module Top(y: output logic<8>) {{ inst u: Leaf({connection}); }}"
            ));
            assert!(errors.is_empty(), "{errors:#?}");
        }

        // Enum -> integral is legal, while the opposite direction needs a
        // cast (IEEE 1800-2023 6.19.3, 6.22.3, 23.3.3).
        let errors = analyze(&format!(
            "package p {{ enum E: bit<8> {{ A = 8'd0, }} }}
             module Leaf(y: output logic<8>) {{ assign y = '0; }}
             module Top(y: output p::E) {{ inst u: Leaf({connection}); }}"
        ));

        assert_eq!(errors.len(), 1, "{errors:#?}");
        assert!(matches!(
            errors[0],
            AnalyzerError::MismatchType {
                kind: crate::analyzer_error::MismatchTypeKind::Assignment { to_enum: true, .. },
                ..
            }
        ));
        assert_eq!(errors[0].severity(), Some(Severity::Error));

        let errors = analyze(&format!(
            "module Leaf(y: output logic<8>) {{ assign y = '0; }}
             module Top(y: output bit<8>) {{ inst u: Leaf({connection}); }}"
        ));
        assert_eq!(errors.len(), 1, "{errors:#?}");
        assert!(matches!(
            &errors[0],
            AnalyzerError::MismatchAssignment { src, dst, .. }
                if src == "logic<8>" && dst == "bit<8>"
        ));
    }
}

#[test]
fn output_width_conversion_uses_the_port_as_source() {
    for connection in ["y: y", "y"] {
        let errors = analyze(&format!(
            "module Leaf(y: output bit<8>) {{ assign y = '0; }}
             module Top(y: output logic<4>) {{ inst u: Leaf({connection}); }}"
        ));
        assert_eq!(errors.len(), 1, "{errors:#?}");
        assert!(matches!(
            &errors[0],
            AnalyzerError::MismatchAssignment {
                src, dst,
                kind: crate::analyzer_error::MismatchAssignmentKind::PortWidth {
                    port: 8, connection: 4, truncated: true,
                },
                ..
            } if src == "bit<8>" && dst == "logic<4>"
        ));
        assert_eq!(errors[0].severity(), Some(Severity::Warning));
    }
}

#[test]
fn language_type_violations_are_errors() {
    for code in [
        "module Top(a: input logic<8>[4], y: output logic<4, 8>) { assign y = a; }",
        // Same shape, but element types are not equivalent (7.6, 6.22.2).
        "module Top(a: input logic<8>[2], y: output bit<8>[2]) { assign y = a; }",
        "module Top { const T: type = 0; }",
        "module Top::<T: type = 0> {}",
        // X/Z enumerators require an explicit 4-state base (6.19).
        "module Top { enum E: bit<1> { A = 1'bx, } }",
        // String objects differ from string literals (6.16).
        "module Top { const S: string = \"A\"; let _a: bit<8> = S; }",
        // A named interface port requires that interface type (23.3.3.4).
        "interface A { var a: logic; modport mp { a: input, } }
         interface B { var a: logic; modport mp { a: input, } }
         module Leaf(p: modport A::mp) {}
         module Top { inst b: B; assign b.a = '0; inst u: Leaf(p: b); }",
        // Two explicitly selected modports must match (25.5).
        "interface A { var a: logic; modport mp { a: input, } modport other { a: input, } }
         module Leaf(p: modport A::mp) {}
         module Top(p: modport A::other) { inst u: Leaf(p: p); }",
    ] {
        assert_incompatible(code);
    }
}

#[test]
fn legal_scalar_conversions_remain_warnings() {
    // Integral and real scalar conversions are defined by SV; losing X/Z or
    // narrowing a clock binding is a code smell, not an incompatible type.
    for code in [
        "module Top(a: input logic<8>, y: output bit<8>) { assign y = a; }",
        // A packed array of enums is a vector (7.6), unlike a scalar enum.
        "package p { enum E: bit<2> { A, B } }
         module Top(a: input logic<4>, y: output p::E<2>) { assign y = a; }",
        "module Top { let _a: u32 = 'x; }",
        "module Top(a: input logic<32>, y: output f64) { assign y = a; }",
        "module Top(a: input logic<32>) { let _c: clock = a; }",
        "module Top { let _a: bit<8> = \"A\"; }",
        "module Top { let _a: bit<8> = (\"A\"); }",
    ] {
        assert_conversion_warning(code);
    }
}

fn assert_conversion_warning(code: &str) {
    let errors = analyze(code);
    assert_eq!(errors.len(), 1, "{code}\n{errors:#?}");
    assert!(
        matches!(errors[0], AnalyzerError::MismatchAssignment { .. }),
        "{code}\n{errors:#?}"
    );
    assert_eq!(errors[0].severity(), Some(Severity::Warning));
}

#[test]
fn compatible_or_unknown_types_are_not_rejected() {
    for (formal, actual, expr) in [
        ("logic<8>[4]", "logic<8>[4]", "a"),
        ("logic<4, 8>", "logic<32>", "a"),
        ("logic<8>", "logic<8>[4]", "a[0]"),
        ("logic<8>[2]", "logic<8>[4]", "a[0+:2]"),
        ("logic<4, 8>", "logic<8>[4]", "{a[3], a[2], a[1], a[0]}"),
        ("logic<4, 8>", "logic<8>[4]", "'{a[3], a[2], a[1], a[0]}"),
        ("logic<8>[4]", "logic<8>[$sv::N]", "a"),
    ] {
        let errors = analyze(&format!(
            "module Leaf(p: input {formal}) {{}}
             module Top(a: input {actual}) {{ inst u: Leaf(p: {expr}); }}"
        ));
        assert!(errors.is_empty(), "{errors:#?}");
    }
}

#[test]
fn string_literal_expressions_keep_integral_conversions() {
    // IEEE 1800-2023 6.16 and 11.4.12.2. A string object in a result
    // operand changes the type, even when the object is constant.
    for (expr, warning) in [
        (r#"{"A", "B"}"#, true),
        (r#"{"A" repeat 2}"#, true),
        (r#"if c ? ("A") : {"B", "C"}"#, true),
        (r#"case c { 1'b0: "A", default: "B", }"#, true),
        (r#"switch { c: "A", default: "B", }"#, true),
        (r#"{"A", S}"#, false),
        (r#"if c ? "A" : S"#, false),
        (r#"if 1'b1 ? "A" : S"#, false),
    ] {
        let code = format!(
            r#"module Top(c: input logic, y: output bit<16>) {{
                const S: string = "S";
                assign y = {expr};
            }}"#
        );
        if warning {
            assert_conversion_warning(&code);
        } else {
            assert_incompatible(&code);
        }
    }
}

#[test]
fn unpacked_concatenation_uses_the_destination_shape() {
    // IEEE 1800-2023 10.10. The same braces can form a packed vector or
    // supply individual elements of an unpacked array.
    for expr in [
        "{a, b}",
        "({a, b})",
        "{8'd1, 8'd2}",
        "if c ? {a, b} : {b, a}",
        "if c ? {a, b} : '{b, a}",
        "if c ? '{a, b} : {b, a}",
        "if c ? {a, b} : '{default: a}",
        "if c ? {a, b} : '{a repeat 2}",
        "case c { 1'b0: {a, b}, default: '{b, a}, }",
        "switch { c: {a, b}, default: '{b, a}, }",
    ] {
        for body in [
            format!("assign y = {expr};"),
            format!("inst u: Leaf(p: {expr}, y);"),
        ] {
            let code = format!(
                "module Leaf(p: input logic<8>[2], y: output logic<8>[2]) {{ assign y = p; }}
                 module Top(a: input logic<8>, b: input logic<8>, c: input logic, y: output logic<8>[2]) {{
                    {body}
                 }}"
            );
            assert_conversion_warning(&code);
        }
    }
    assert_incompatible(
        "module Top(a: input logic<8>, y: output logic<8>[3]) { assign y = {a, a}; }",
    );
    assert_incompatible("module Top(a: input logic<16>, y: output logic<8>[2]) { assign y = a; }");
    for other in ["'{a}", "'{a, b, a}", "'{a repeat 3}", "{a, b, a}", "a"] {
        assert_incompatible(&format!(
            "module Top(c: input logic, a: input logic<8>, b: input logic<8>, y: output logic<8>[2]) {{
                assign y = if c ? {{a, b}} : {other};
            }}"
        ));
    }
}

#[test]
fn clock_bundle_arrays_require_equivalent_elements() {
    // Packed integral element types can be equivalent despite the clock
    // annotation in Veryl (IEEE 1800-2023 6.22.2 and 7.6).
    for (src, equivalent) in [
        ("logic<2>", true),
        ("p::Other", true),
        ("bit<2>", false),
        ("signed logic<2>", false),
        ("logic<3>", false),
    ] {
        let code = format!(
            "package p {{
                struct Clocks {{ a: clock, b: clock, }}
                struct Other {{ x: clock, y: clock, }}
             }}
             module Top(a: input {src}[2], y: output p::Clocks[2]) {{ assign y = a; }}"
        );
        if equivalent {
            assert_conversion_warning(&code);
        } else {
            assert_incompatible(&code);
        }
    }
}

#[test]
fn packed_and_real_conversions_do_not_block_builds() {
    // The types deliberately differ in width, signedness and state count.
    // A packed struct or union participates as an integral value (6.22.3).
    let types = [
        "bit<8>",
        "signed bit<16>",
        "logic<16>",
        "signed logic<8>",
        "logic<2, 4>",
        "p::S",
        "p::U",
        "f32",
        "f64",
    ];
    for src in types {
        for dst in types {
            let code = format!(
                "package p {{
                    struct S {{ lo: bit<4>, hi: bit<4>, }}
                    union U {{ x: logic<8>, y: logic<2, 4>, }}
                 }}
                 module Top(a: input {src}, y: output {dst}) {{ assign y = a; }}"
            );
            let errors = analyze(&code);
            assert!(
                errors
                    .iter()
                    .all(|e| matches!(e, AnalyzerError::MismatchAssignment { .. })
                        && e.severity() == Some(Severity::Warning)),
                "{src} -> {dst}: {errors:#?}"
            );
        }
    }
}

#[test]
fn interface_connections_check_instance_dimensions_and_interface_type() {
    let interfaces = "interface A {var d: logic; modport mp {d: input,}}
                      interface B {var d: logic; modport mp {d: input,}}
                      module Leaf(p: modport A::mp) {}";
    for connection in ["p", "p: p", "p: p.mp"] {
        for (shape, valid) in [("[2]", true), ("[3]", false), ("", false)] {
            let code = format!(
                "{interfaces}
                module Top {{
                    inst p: A [2];
                    assign p[0].d = 1'b0;
                    assign p[1].d = 1'b1;
                    inst u: Leaf {shape} ({connection});
                }}"
            );
            if valid {
                let errors = analyze(&code);
                assert!(errors.is_empty(), "{code}\n{errors:#?}");
            } else {
                assert_incompatible(&code);
            }
        }
    }
    for connection in ["p", "p: p"] {
        // An unspecialized interface can be forwarded to a typed port.
        let code = format!(
            "{interfaces}
            module Forward(p: interface) {{ inst u: Leaf({connection}); }}"
        );
        let errors = analyze(&code);
        assert!(errors.is_empty(), "{code}\n{errors:#?}");
        // Once instantiated, the concrete interface must match Leaf.
        assert_incompatible(&format!(
            "{code}
            module Top {{ inst p: B; assign p.d = 1'b1; inst u: Forward(p); }}"
        ));
        assert_incompatible(&format!(
            "{interfaces}
            module Top {{ inst p: B; assign p.d = 1'b1; inst u: Leaf({connection}); }}"
        ));
        let code = format!(
            "{interfaces}
            module Top(p: modport A::mp [2]) {{ inst u: Leaf [2] ({connection}); }}"
        );
        let errors = analyze(&code);
        assert!(errors.is_empty(), "{code}\n{errors:#?}");
    }
}

#[test]
fn unpacked_port_elements_require_equivalence_in_both_directions() {
    for direction in ["input", "output"] {
        let drive = if direction == "output" {
            "assign p = '{default: '0};"
        } else {
            ""
        };
        for connection in ["p", "p: p"] {
            for (formal, actual) in [
                ("bit", "logic"),
                ("logic", "bit"),
                ("logic<4>", "logic<8>"),
                ("signed logic<4>", "logic<4>"),
            ] {
                assert_incompatible(&format!(
                    "module Leaf(p: {direction} {formal}[2]) {{ {drive} }}
                     module Top(p: {direction} {actual}[2]) {{ inst u: Leaf({connection}); }}"
                ));
            }
        }
    }
}

#[test]
fn packed_instance_connections_broadcast_or_split_exactly() {
    for direction in ["input", "output"] {
        let drive = if direction == "output" {
            "assign p = '0;"
        } else {
            ""
        };
        for connection in ["p", "p: p"] {
            for (instances, width, valid) in [
                ("[2]", 8, true),
                ("[2]", 16, true),
                ("[2, 3]", 48, true),
                ("[2]", 4, false),
                ("[2]", 12, false),
                ("[2]", 20, false),
                ("[2, 3]", 16, false),
            ] {
                let code = format!(
                    "module Leaf(p: {direction} logic<8>) {{ {drive} }}
                     module Top(p: {direction} logic<{width}>) {{
                         inst u: Leaf {instances} ({connection});
                     }}"
                );
                if valid {
                    let errors = analyze(&code);
                    assert!(errors.is_empty(), "{code}\n{errors:#?}");
                } else {
                    assert_incompatible(&code);
                }
            }
        }
    }
}

#[test]
fn conditional_array_pattern_rejects_duplicate_defaults() {
    let errors = analyze(
        "module Top(c: input logic, a: input logic<8>, b: input logic<8>, y: output logic<8>[2]) {
        assign y = if c ? {a, b} : '{default: a, default: b};
    }",
    );
    assert_eq!(errors.len(), 1, "{errors:#?}");
    assert!(
        matches!(errors[0], AnalyzerError::MultipleDefault { .. }),
        "{errors:#?}"
    );
}

#[test]
fn real_array_ports_require_equivalent_elements() {
    for direction in ["input", "output"] {
        let drive = if direction == "output" {
            "assign p = '{default: 0.0};"
        } else {
            ""
        };
        for connection in ["p", "p: p"] {
            for actual in ["logic<64>", "bit<64>", "f32", "f64"] {
                let code = format!(
                    "module Leaf(p: {direction} f64[2]) {{ {drive} }}
                     module Top(p: {direction} {actual}[2]) {{ inst u: Leaf({connection}); }}"
                );
                if actual == "f64" {
                    let errors = analyze(&code);
                    assert!(errors.is_empty(), "{code}\n{errors:#?}");
                } else {
                    assert_incompatible(&code);
                }
            }
        }
    }
}

#[test]
fn whole_array_assignments_require_equivalent_elements() {
    for (src, dst) in [
        ("bit<8>", "logic<8>"),
        ("logic<4>", "logic<8>"),
        ("signed logic<8>", "logic<8>"),
        ("f64", "f32"),
        ("f64", "bit<64>"),
    ] {
        for body in ["assign y = a;", "always_comb { y = a; }"] {
            assert_incompatible(&format!(
                "module Top(a: input {src}[2], y: output {dst}[2]) {{ {body} }}"
            ));
        }
    }
    let errors =
        analyze("module Top(a: input logic<2, 4>[2], y: output logic<8>[2]) { assign y = a; }");
    assert!(errors.is_empty(), "{errors:#?}");
}

#[test]
fn clock_reset_inputs_check_unpacked_dimensions() {
    for kind in ["clock", "reset"] {
        for connection in ["p", "p: p"] {
            for (formal, actual) in [("", "[2]"), ("[2]", ""), ("[3]", "[2]")] {
                assert_incompatible(&format!(
                    "module Leaf(p: input {kind}{formal}) {{}}
                     module Top(p: input {kind}{actual}) {{ inst u: Leaf({connection}); }}"
                ));
            }
            let code = format!(
                "module Leaf(p: input {kind}) {{}}
                 module Top(p: input {kind}[2]) {{ inst u: Leaf [2]({connection}); }}"
            );
            let errors = analyze(&code);
            assert!(errors.is_empty(), "{code}\n{errors:#?}");
        }
    }
}

#[test]
fn instance_array_checks_unbased_unsized_literals_at_one_bit() {
    for expr in ["'0", "'1", "'x", "'z", "('0)", "if c ? '0 : '1"] {
        let errors = analyze(&format!(
            "module Leaf(p: input logic<8>) {{}}
             module Top(c: input logic) {{ inst u: Leaf [2] (p: {expr}); }}"
        ));
        assert!(
            matches!(errors.as_slice(), [AnalyzerError::IncompatibleAssignment {
                src,
                kind: crate::analyzer_error::IncompatibleAssignmentKind::InstanceWidth {
                    width: 8, total: 16,
                },
                ..
            }] if src == "fill literal"),
            "{expr}: {errors:#?}"
        );
    }
    for (port, instances, expr) in [
        ("logic<8>", "", "'0"),
        ("logic", "[2]", "'1"),
        ("logic<8>", "[2]", "8'b0"),
        ("logic<8>", "[2]", "16'b0"),
        ("logic<8>", "[2]", "'{default: '0}"),
        ("bit<8>[2]", "", "'{default: '0}"),
    ] {
        let code = format!(
            "module Leaf(p: input {port}) {{}}
             module Top {{ inst u: Leaf {instances} (p: {expr}); }}"
        );
        let errors = analyze(&code);
        assert!(errors.is_empty(), "{code}\n{errors:#?}");
    }
    assert_incompatible("module Leaf(p: input bit<8>[2]) {} module Top { inst u: Leaf(p: '0); }");
}

#[test]
fn invalid_port_width_does_not_trigger_a_fill_literal_error() {
    // Constant folding can leave a zero-width result even when only one arm is a fill.
    for expr in ["if 1'b1 ? a : '0", "if 1'b1 ? '0 : a"] {
        let errors = analyze(&format!(
            "module Leaf(p: input logic<8>) {{}}
             module Top(a: input logic<0>) {{ inst u: Leaf [2] (p: {expr}); }}"
        ));
        assert!(
            matches!(errors.as_slice(), [AnalyzerError::ZeroSize { .. }]),
            "{expr}: {errors:#?}"
        );
    }
}

#[test]
fn clock_reset_array_connections_check_the_elements() {
    for kind in ["clock", "reset", "pkg::C"] {
        for expr in [
            "{a[0], a[1]}",
            "'{a[0], a[1]}",
            "if c ? {a[0], a[1]} : '{default: a[0]}",
        ] {
            let code = format!(
                "package pkg {{ struct C {{ clk: clock, }} }}
                 module Leaf(p: input {kind}[2]) {{}}
                 module Top(a: input logic[2], c: input logic) {{ inst u: Leaf(p: {expr}); }}"
            );
            let errors = analyze(&code);
            assert!(
                matches!(
                    errors.as_slice(),
                    [AnalyzerError::ImplicitClockConversion { .. }]
                ),
                "{code}\n{errors:#?}"
            );
            let typed = code.replace("a: input logic[2]", &format!("a: input {kind}[2]"));
            let errors = analyze(&typed);
            assert!(errors.is_empty(), "{typed}\n{errors:#?}");
        }
    }
}

#[test]
fn array_parameter_overrides_require_equivalent_elements() {
    for (src, dst) in [
        ("i8", "i32"),
        ("logic<8>", "logic<16>"),
        ("bit<8>", "bit<4>"),
    ] {
        for (dim, init, param) in [
            ("[2]", "'{1,2}", "P"),
            ("[2]", "'{1,2}", "P: P"),
            ("[2,2]", "'{'{1,2},'{3,4}}", "P: P[1]"),
        ] {
            assert_incompatible(&format!(
                "module Leaf #(param P: {dst}[2] = '{{0,0}},) {{}}
                 module Top #(param P: {src}{dim} = {init},) {{ inst u: Leaf #({param},) (); }}"
            ));
        }
    }
}

#[test]
fn instance_array_checks_width_of_operations_on_fills() {
    for expr in [
        "~'0",
        "-'1",
        "+'0",
        "'0 | '1",
        "'1 << 2",
        "'0 + '1",
        "if c ? ~'0 : '1",
    ] {
        assert_incompatible(&format!(
            "module Leaf(p: input logic<8>) {{}}
             module Top(c: input logic) {{ inst u: Leaf [2] (p: {expr}); }}"
        ));
    }
    for expr in ["~8'b0", "'1 as u8", "if c ? '0 : 8'd0", "'0 | 16'h1234"] {
        let code = format!(
            "module Leaf(p: input logic<8>) {{}}
             module Top(c: input logic) {{ inst u: Leaf [2] (p: {expr}); }}"
        );
        let errors = analyze(&code);
        assert!(errors.is_empty(), "{code}\n{errors:#?}");
    }
}

#[test]
fn array_pattern_sizes_are_checked_before_folding() {
    for expr in [
        "if c ? '{a,b} : '{a}",
        "if c ? '{a,b,b} : '{a,b}",
        "if 1'b1 ? '{a,b} : '{a repeat 3}",
        "case c {1'b0: '{a,b}, default: '{a},}",
        "switch {c: '{a}, default: '{a,b},}",
    ] {
        for body in [
            format!("assign y = {expr};"),
            format!("inst u: Leaf(p: {expr},y);"),
        ] {
            let code = format!(
                "module Leaf(p: input logic<8>[2], y: output logic<8>[2]) {{assign y = p;}}
                 module Top(a: input logic<8>, b: input logic<8>, c: input logic, y: output logic<8>[2]) {{ {body} }}"
            );
            let errors = analyze(&code);
            assert!(
                matches!(
                    errors.as_slice(),
                    [AnalyzerError::MismatchType {
                        kind: crate::analyzer_error::MismatchTypeKind::ArrayDimension {
                            expected: 2,
                            ..
                        },
                        ..
                    }]
                ),
                "{code}\n{errors:#?}"
            );
        }
    }
    let errors = analyze(
        "module Top(c: input logic, a: input logic<8>, y: output logic<8>[2]) {
            assign y = if c ? '{a repeat 2} : '{default: a};
         }",
    );
    assert!(errors.is_empty(), "{errors:#?}");
    for dim in ["", "[2]"] {
        let code = format!(
            "module Leaf(p: input logic<8>) {{}}
             module Top {{inst u: Leaf {dim} (p: '{{1'b0, 1'b1}});}}"
        );
        let errors = analyze(&code);
        assert!(
            matches!(
                errors.as_slice(),
                [AnalyzerError::MismatchType {
                    kind: crate::analyzer_error::MismatchTypeKind::ArrayDimension {
                        expected: 8,
                        actual: 2
                    },
                    ..
                }]
            ),
            "{code}\n{errors:#?}"
        );
    }
}

#[test]
fn packed_patterns_in_mixed_conditionals_use_the_assignment_context() {
    for expr in [
        "if c ? '{a,b} : v",
        "if c ? v : '{a,b}",
        "if 1'b1 ? 8'd0 : '{1'b0,1'b1}",
        "if c ? '{a repeat 9} : v",
    ] {
        for body in [
            format!("assign y = {expr};"),
            format!("inst u: Leaf(p: {expr}, y);"),
        ] {
            let code = format!(
                "module Leaf(p: input logic<8>, y: output logic<8>) {{ assign y = p; }}
                 module Top(a: input logic,b: input logic,c: input logic,v: input logic<8>,y: output logic<8>) {{ {body} }}"
            );
            let errors = analyze(&code);
            assert!(
                matches!(
                    errors.as_slice(),
                    [AnalyzerError::MismatchType {
                        kind: crate::analyzer_error::MismatchTypeKind::ArrayDimension {
                            expected: 8,
                            ..
                        },
                        ..
                    }]
                ),
                "{code}\n{errors:#?}"
            );
        }
    }
    for expr in ["if c ? '{a repeat 8} : v", "if c ? v : '{default:a}"] {
        let code = format!(
            "module Top(c: input logic, a: input logic, v: input logic<16>, y: output logic<8>) {{ assign y = {expr}; }}"
        );
        let errors = analyze(&code);
        assert!(errors.is_empty(), "{code}\n{errors:#?}");
    }
}

#[test]
fn function_arguments_check_patterns_before_folding() {
    for expr in [
        "if c ? '{a,b} : '{a}",
        "if c ? '{a,b,b} : '{a,b}",
        "if 1'b1 ? 2'b11 : '{a}",
        "if 1'b0 ? '{a repeat 3} : 2'b00",
        "case c {1'b0: '{a}, default: '{a,b},}",
    ] {
        let code = format!(
            "module Top(a: input logic, b: input logic, c: input logic, y: output logic<2>) {{
                function pass(x: input logic<2>) -> logic<2> {{ return x; }}
                assign y = pass({expr});
            }}"
        );
        let errors = analyze(&code);
        assert!(
            matches!(
                errors.as_slice(),
                [AnalyzerError::MismatchType {
                    kind: crate::analyzer_error::MismatchTypeKind::ArrayDimension {
                        expected: 2,
                        ..
                    },
                    ..
                }]
            ),
            "{code}\n{errors:#?}"
        );
    }
}

#[test]
fn instance_array_conditional_patterns_contribute_the_port_width() {
    for expr in [
        "if c ? '{default:1'b1} : a",
        "if c ? a : '{1'b1 repeat 4}",
        "if 1'b1 ? a : '{1'b0,1'b1,1'b0,1'b1}",
    ] {
        for width in [2, 4, 5, 8, 9] {
            let code = format!(
                "module Leaf(p: input logic<4>) {{}}
                 module Top(a: input logic<{width}>, c: input logic) {{
                    inst u: Leaf [2] (p: {expr});
                 }}"
            );
            if matches!(width, 5 | 9) {
                assert_incompatible(&code);
            } else {
                let errors = analyze(&code);
                assert!(errors.is_empty(), "{code}\n{errors:#?}");
            }
        }
    }
}

#[test]
fn struct_default_patterns_must_fit_each_member() {
    for (width, expr, valid) in [
        (2, "'{a,b}", true),
        (2, "'{a}", false),
        (2, "'{a,b,b}", false),
        (3, "'{a,b}", false),
        (2, "if 1'b1 ? '{a,b} : '{a}", false),
        (2, "row", false),
    ] {
        let code = format!(
            "module Top(a: input logic, b: input logic, row: input logic[2]) {{
                struct S {{ x: logic<2>, y: logic<{width}>, }}
                var v: S;
                assign v = '{{default: {expr}}};
             }}"
        );
        let errors = analyze(&code);
        if valid {
            assert!(errors.is_empty(), "{code}\n{errors:#?}");
        } else {
            assert!(
                matches!(
                    errors.as_slice(),
                    [AnalyzerError::MismatchType { .. }
                        | AnalyzerError::IncompatibleAssignment { .. }]
                ),
                "{code}\n{errors:#?}"
            );
        }
    }
}

#[test]
fn patterns_check_subarrays_and_struct_members() {
    for (ty, expr, valid) in [
        ("logic<2>", "'{'{a,b},'{a,b}}", false),
        ("logic[2,2]", "if a ? '{default:'{a}} : '{default:b}", false),
        ("logic[2,2]", "'{a,b}", false),
        ("logic[2,2]", "'{row,a}", false),
        ("logic[2,2]", "'{a & b,row}", false),
        ("logic[2,2]", "'{if a ? b : a,row}", false),
        ("logic[2,2]", "'{{a,b},row}", true),
        ("logic[2,2]", "'{row,short}", false),
        ("logic[2,2]", "'{a repeat 2}", false),
        ("logic[2,2]", "'{row,row}", true),
        ("logic[2,2]", "'{'{a,b},row}", true),
        ("logic[2,2]", "'{default:a}", true),
        ("pkg::S", "'{a}", false),
        ("pkg::S", "'{a,b,b}", false),
        ("pkg::S", "'{a,b}", true),
        ("pkg::S", "'{default:a}", true),
        ("pkg::S[2]", "'{'{a,b},'{a}}", false),
        ("pkg::S[2]", "'{'{a,b},'{b,a}}", true),
    ] {
        let code = format!(
            "package pkg {{ struct S {{ x: logic, y: logic, }} }}
             module Leaf(p: input {ty}) {{}}
             module Top(a: input logic, b: input logic, row: input logic[2], short: input logic[1]) {{ inst u: Leaf(p: {expr}); }}"
        );
        let errors = analyze(&code);
        if valid {
            assert!(errors.is_empty(), "{code}\n{errors:#?}");
        } else {
            assert!(
                matches!(
                    errors.as_slice(),
                    [AnalyzerError::MismatchType { .. }
                        | AnalyzerError::IncompatibleAssignment { .. }]
                ),
                "{code}\n{errors:#?}"
            );
        }
    }
}

#[test]
fn conditional_patterns_preserve_packed_slice_dimensions() {
    for (row, valid) in [("'{a,b}", true), ("'{a}", false)] {
        let code = format!(
            "module Top(a: input logic, b: input logic, c: input logic, y: output logic<8,2>) {{
                always_comb {{
                    y = '0;
                    y[1:0] = if c ? '{{{row}, {row}}} : '{{default: '0}};
                }}
            }}"
        );
        let errors = analyze(&code);
        if valid {
            assert!(errors.is_empty(), "{code}\n{errors:#?}");
        } else {
            assert!(
                matches!(errors.as_slice(), [AnalyzerError::MismatchType { .. }]),
                "{code}\n{errors:#?}"
            );
        }
    }
}

#[test]
fn multidimensional_clock_patterns_check_each_binding() {
    for kind in ["clock", "reset"] {
        for expr in [
            "'{'{a,a},'{a,b}}",
            "'{default:b}",
            "'{row,other}",
            "if c ? '{default:a} : '{default:b}",
        ] {
            let code = format!(
                "module Leaf(p: input '_d {kind}[2,2]) {{}}
                 module Top(a: input '_d {kind}, b: input '_d logic, row: input '_d {kind}[2], other: input '_d logic[2], c: input '_d logic) {{ inst u: Leaf(p: {expr}); }}"
            );
            let errors = analyze(&code);
            assert!(
                matches!(
                    errors.as_slice(),
                    [AnalyzerError::ImplicitClockConversion { .. }]
                ),
                "{code}\n{errors:#?}"
            );
            let typed = code
                .replace("b: input '_d logic", &format!("b: input '_d {kind}"))
                .replace(
                    "other: input '_d logic",
                    &format!("other: input '_d {kind}"),
                );
            let errors = analyze(&typed);
            assert!(errors.is_empty(), "{typed}\n{errors:#?}");
        }
    }
}

#[test]
fn selected_patterns_use_the_member_or_element_type() {
    for (ty, target, pattern, valid) in [
        ("pkg::S", "y.data", "'{a,b,c,d}", true),
        ("pkg::S", "y.data", "'{a,b}", false),
        ("pkg::S<2>", "y[0].data", "'{a,b,c,d}", true),
        ("pkg::S<2>", "y[0].data", "'{a,b}", false),
        ("pkg::T<2>", "y[0]", "'{a,b,c}", true),
        ("pkg::T<2>", "y[0]", "'{a,b}", false),
        ("logic<8,2>", "y[1]", "'{a,b}", true),
        ("logic<8,2>", "y[1]", "'{'{a,b}}", false),
        ("logic<8,2>", "y[1:1]", "'{'{a,b}}", true),
        ("logic<8,2>", "y[1:1]", "'{a,b}", false),
        ("logic<8,2>", "y[1+:1]", "'{'{a,b}}", true),
        ("logic<8,2>", "y[1-:1]", "'{a,b}", false),
    ] {
        for rhs in [pattern.to_owned(), format!("if c ? {pattern} : '0")] {
            let code = format!(
                "package pkg {{
                    struct S {{ data: logic<4>, flag: logic, }}
                    struct T {{ x: logic, y: logic, z: logic, }}
                 }}
                 module Top(a: input logic, b: input logic, c: input logic, d: input logic, y: output {ty}) {{
                     always_comb {{ y = '0; {target} = {rhs}; }}
                 }}"
            );
            let errors = analyze(&code);
            if valid {
                assert!(errors.is_empty(), "{code}\n{errors:#?}");
            } else {
                assert!(
                    matches!(errors.as_slice(), [AnalyzerError::MismatchType { .. }]),
                    "{code}\n{errors:#?}"
                );
            }
        }
    }
}

#[test]
fn continuous_member_pattern_preserves_the_neighboring_field() {
    for rhs in ["'{a,b,c,d}", "if c ? '{a,b,c,d} : v"] {
        let code = format!(
            "package pkg {{ struct S {{ data: logic<4>, flag: logic, }} }}
             module Top(a: input logic, b: input logic, c: input logic, d: input logic,
                        v: input logic<4>, y: output pkg::S) {{
                assign y.data = {rhs};
                assign y.flag = a;
             }}"
        );
        let errors = analyze(&code);
        assert!(errors.is_empty(), "{code}\n{errors:#?}");
    }
}

#[test]
fn unpacked_rows_cannot_initialize_scalar_pattern_items() {
    for ty in ["logic[2]", "logic<2>", "logic<2>[2]"] {
        for pattern in ["'{row,row}", "'{row repeat 2}", "'{default:row}"] {
            for body in [
                format!("assign y = {pattern};"),
                format!("inst u: Leaf(p: {pattern}, y);"),
            ] {
                assert_incompatible(&format!(
                    "module Leaf(p: input {ty}, y: output {ty}) {{ assign y = p; }}
                     module Top(row: input logic[2], y: output {ty}) {{ {body} }}"
                ));
            }
        }
    }
}

#[test]
fn array_default_matches_an_inner_row() {
    for (ty, valid) in [
        ("logic[2,2,2]", true),
        ("logic[3,4,2]", true),
        ("logic[3,2,4]", false),
        ("logic<2>[3,4,2]", false),
        ("logic[2]", false),
    ] {
        for body in [
            "assign y = '{default:row};",
            "inst u: Leaf(p: '{default:row}, y);",
        ] {
            let code = format!(
                "module Leaf(p: input {ty}, y: output {ty}) {{ assign y = p; }}
                 module Top(row: input logic[2], y: output {ty}) {{ {body} }}"
            );
            if valid {
                let errors = analyze(&code);
                assert!(errors.is_empty(), "{code}\n{errors:#?}");
            } else {
                assert_incompatible(&code);
            }
        }
    }
}

#[test]
fn array_pattern_element_width_determines_constant_dimension() {
    // IEEE 1800-2023 10.9.1: the addition is evaluated at the element width.
    let code = r#"
        module Top(y: output logic<8>) {
            function first(x: input logic<8>[2]) -> logic<8> { return x[0]; }
            const N: u32 = if first('{4'hf + 4'h1, 8'h0}) == 8'h10 ? 2 : 3;
            var a: logic<8>[N];
            let b: logic<8>[2] = '{default:'0};
            assign a = b;
            assign y = a[0];
        }
    "#;
    let errors = analyze(code);
    assert!(errors.is_empty(), "{errors:#?}");
    assert_incompatible(&code.replace("b: logic<8>[2]", "b: logic<8>[3]"));
}

#[test]
fn array_pattern_constant_dimensions_follow_element_order() {
    for (decl, first) in [
        ("const x: logic<8>[2] = {8'h3c, 8'h96};", "x[0]"),
        (
            "const x: logic<8>[2] = if 1'b1 ? {8'h3c, 8'h96} : '{default: '0};",
            "x[0]",
        ),
        (
            "function f(c: input logic) -> logic<8> {
            var x: logic<8>[2];
            x = if c ? '{8'h3c, 8'h96} : '{default: '0};
            return x[0];
        }",
            "f(1'b1)",
        ),
        (
            "function f(x: input logic<4>[2,2]) -> logic<8> {
            return {x[0][0], x[0][1]};
        }",
            "f('{if 1'b1 ? '{4'h3,4'hc} : '{default:'0}, '{4'h9,4'h6}})",
        ),
    ] {
        let code = format!(
            "module Top(y: output logic<8>) {{
            {decl}
            const N: u32 = if {first} == 8'h3c ? 2 : 3;
            var a: logic<8>[N];
            let b: logic<8>[2] = '{{default:'0}};
            assign a = b;
            assign y = a[0];
        }}"
        );
        if decl.starts_with("const") {
            assert_conversion_warning(&code);
        } else {
            let errors = analyze(&code);
            assert!(errors.is_empty(), "{code}\n{errors:#?}");
        }
        let errors = analyze(&code.replace("b: logic<8>[2]", "b: logic<8>[3]"));
        assert!(
            errors
                .iter()
                .any(|e| matches!(e, AnalyzerError::IncompatibleAssignment { .. })),
            "{code}\n{errors:#?}"
        );
    }
}

#[test]
fn array_pattern_self_assignment_samples_before_writing() {
    let code = r#"
        module Top(y: output logic<8>) {
            function next_len() -> logic<8> {
                var x: logic<8>[2];
                x = '{8'd1, 8'd2};
                x = {x[1], x[0] + 8'd1};
                return x[1];
            }
            const N: logic<8> = next_len();
            var a: logic<8>[N];
            let b: logic<8>[2] = '{default: '0};
            assign a = b;
            assign y = a[0];
        }
    "#;
    for code in [
        code.to_string(),
        code.replace("x = {x[1]", "x[0+:2] = {x[1]"),
    ] {
        assert_conversion_warning(&code);
        let errors = analyze(&code.replace("b: logic<8>[2]", "b: logic<8>[3]"));
        assert!(
            errors
                .iter()
                .any(|e| matches!(e, AnalyzerError::IncompatibleAssignment { .. })),
            "{errors:#?}"
        );
    }
}

#[test]
fn function_array_inputs_require_equivalent_elements() {
    for (actual, formal) in [
        ("logic<4>[2]", "logic<8>[2]"),
        ("bit<8>[2]", "logic<8>[2]"),
        ("signed logic<8>[2]", "logic<8>[2]"),
        ("i8[2]", "i16[2]"),
        ("logic<8>[2]", "logic<16>"),
        ("f32[2]", "f64[2]"),
    ] {
        assert_incompatible(&format!(
            "module Top(a: input {actual}, y: output logic) {{
                function f(x: input {formal}) -> logic {{ return 1'b0; }}
                assign y = f(a);
            }}"
        ));
    }
}

#[test]
fn clock_reset_array_function_inputs_check_elements() {
    for kind in ["clock", "reset"] {
        for expr in [
            "{a[0],a[1]}",
            "'{a[0],a[1]}",
            "'{default:a[0]}",
            "if c ? {a[0],a[1]} : '{default:a[1]}",
        ] {
            let code = format!(
                "module Top(a:input {kind}[2], c:input logic, y:output logic) {{
                    function f(x:input {kind}[2])->logic {{return x[1];}}
                    assign y=f({expr});
                }}"
            );
            let errors = analyze(&code);
            assert!(errors.is_empty(), "{code}\n{errors:#?}");
            let errors = analyze(&code.replace(&format!("a:input {kind}"), "a:input logic"));
            assert!(
                matches!(
                    errors.as_slice(),
                    [AnalyzerError::ImplicitClockConversion { .. }]
                ),
                "{code}\n{errors:#?}"
            );
        }
    }
}

#[test]
fn unpacked_function_argument_requires_the_formal_shape() {
    for expr in [
        "{8'h3c}",
        "{8'h3c,8'h96,8'h7f}",
        "16'h3c96",
        "{8'h3c repeat 2}",
        "other",
    ] {
        assert_incompatible(&format!(
            "module Top(other: input logic<8>[3], y: output logic<16>) {{
                function f(x: input logic<8>[2]) -> logic<16> {{ return {{x[0], x[1]}}; }}
                assign y = f({expr});
            }}"
        ));
    }
}

#[test]
fn enum_array_expressions_check_each_branch_and_element() {
    for (expr, valid) in [
        ("{E::A,E::B}", true),
        ("if c ? {E::A,E::B} : '{E::B,E::A}", true),
        ("if c ? '{E::A,E::B} : '{2'b00,2'b01}", false),
        ("if 1'b1 ? '{E::A,E::B} : '{default:2'b00}", false),
        ("{E::A,2'b01}", false),
        ("{E::A repeat 2,E::B}", false),
        ("'{if c ? E::A : E::B,E::A}", true),
    ] {
        for body in [
            format!("let x:E[2] = {expr}; assign y = {{x[0],x[1]}};"),
            format!(
                "function f(x:input E[2])->logic<4>{{return {{x[0],x[1]}};}} assign y=f({expr});"
            ),
        ] {
            let code = format!(
                "module Top(c: input logic, y: output logic<4>) {{
                enum E: bit<2> {{ A = 2'd0, B = 2'd1, }}
                {body}
            }}"
            );
            let errors = analyze(&code);
            if valid {
                assert!(errors.is_empty(), "{code}\n{errors:#?}");
            } else {
                assert!(
                    errors
                        .iter()
                        .any(|e| matches!(e, AnalyzerError::MismatchType { .. })),
                    "{code}\n{errors:#?}"
                );
            }
        }
    }
}
