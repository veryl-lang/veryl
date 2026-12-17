interface veryl_testcase_Interface100;
    logic [8-1:0] data;
endinterface

module veryl_testcase_Module100A (
    input  var logic [8-1:0] i,
    output var logic [8-1:0] o
);
    always_comb o = i;
endmodule

module veryl_testcase_Module100 (
    input  var logic [8-1:0] i,
    output var logic [8-1:0] o
);

    logic [8-1:0] a;

    logic [8-1:0] b; always_comb b = a + 1;

    veryl_testcase_Interface100 u_if ();

    veryl_testcase_Module100A u_a (
        .i (b        ),
        .o (u_if.data)
    );

    always_comb a = i;
    always_comb o = u_if.data;
endmodule
//# sourceMappingURL=../map/100_nodump.sv.map
