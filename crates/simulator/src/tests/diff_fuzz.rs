//! Generated designs with flip-flops, arrays, loops, functions and several
//! instances of one child module, run under every configuration and checked
//! against a reference model after each input change (one settle) and after
//! each clock edge.
//!
//! `VERYL_DIFF_FUZZ_SEEDS=a..b` runs `diff_fuzz_seeds_from_env` over that
//! range, for a hunt longer than the suite can afford.

use super::*;

/// Scalar widths: around the 64-bit word boundary, and odd ones.
const WIDTHS: [usize; 9] = [1, 3, 8, 13, 32, 63, 64, 65, 100];
/// Array element widths, small enough that a whole array fits one output.
const ARRAY_WIDTHS: [usize; 5] = [1, 3, 8, 13, 32];
const ARRAY_LEN: usize = 4;
const TOP_INPUTS: usize = 2;
const TOP_INPUT_WIDTH: usize = 128;

fn mask(w: usize) -> u128 {
    if w >= 128 {
        u128::MAX
    } else {
        (1u128 << w) - 1
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Comb,
    Ff,
}

struct Sig {
    width: usize,
    kind: Kind,
    /// 0 for a scalar, else the array length.
    len: usize,
    /// A scalar written as two halves by separate statements.
    split: bool,
}

impl Sig {
    fn half(&self) -> usize {
        self.width / 2
    }

    fn parts(&self) -> usize {
        if self.len > 0 {
            self.len
        } else if self.split {
            2
        } else {
            1
        }
    }

    /// `(element, low bit, width)` of part `p`.
    fn part_range(&self, p: usize) -> (usize, usize, usize) {
        if self.len > 0 {
            (p, 0, self.width)
        } else if self.split {
            match p {
                0 => (0, 0, self.half()),
                _ => (0, self.half(), self.width - self.half()),
            }
        } else {
            (0, 0, self.width)
        }
    }
}

#[derive(Clone, Copy)]
enum Src {
    Input(usize),
    /// A scalar signal.
    Sig(usize),
    /// A constant element of an array signal.
    Elem(usize, usize),
    Param(usize),
}

#[derive(Clone, Copy)]
enum Op {
    And,
    Or,
    Xor,
    Add,
    Sub,
}

const OPS: [Op; 5] = [Op::And, Op::Or, Op::Xor, Op::Add, Op::Sub];

#[derive(Clone, Copy)]
enum CmpOp {
    Eq,
    Ne,
    Lt,
}

/// An expression of the width its context gives.
enum Expr {
    Const(u128),
    /// `len` bits of `src` from `lo`, zero-extended to the context width.
    Ref {
        src: Src,
        lo: usize,
        len: usize,
    },
    /// `array[idx]`, the array's element width being the context width.
    Dyn {
        sig: usize,
        idx: Box<Expr>,
    },
    Bin(Op, Box<Expr>, Box<Expr>),
    Not(Box<Expr>),
    Shl(Box<Expr>, usize),
    Shr(Box<Expr>, usize),
    Mux(Box<Cond>, Box<Expr>, Box<Expr>),
    Call(usize, Vec<Expr>),
}

enum Cond {
    /// A 1-bit expression.
    Bit(Expr),
    Cmp(CmpOp, usize, Expr, Expr),
}

struct Func {
    width: usize,
    params: usize,
    body: Expr,
}

enum CombBody {
    Plain(Expr),
    If(Cond, Expr, Expr),
    /// `t = init; for i in 0..n { t = t op (e >> i); }`
    Fold(Expr, Op, Expr, usize),
    /// `t = init; for i in 0..LEN { t = t + array[i]; }`
    ArraySum(Expr, usize),
}

struct CombNode {
    sig: usize,
    part: usize,
    body: CombBody,
}

enum FfWrite {
    /// `target = e;`, or `if c { target = e; }` with a condition.
    Part {
        part: usize,
        cond: Option<Cond>,
        e: Expr,
    },
    /// `if c { array[idx] = e; }`
    Dyn { cond: Cond, idx: Expr, e: Expr },
}

struct FfBlock {
    sigs: Vec<usize>,
    writes: Vec<(usize, FfWrite)>,
}

struct Leaf {
    inputs: Vec<usize>,
    sigs: Vec<Sig>,
    funcs: Vec<Func>,
    /// In evaluation order.
    nodes: Vec<CombNode>,
    /// Statements as node indices, in source order.
    stmts: Vec<Vec<usize>>,
    resets: Vec<u128>,
    ff_blocks: Vec<FfBlock>,
}

struct Design {
    leaf: Leaf,
    /// Per instance, per leaf input: a reference into the top inputs or an
    /// earlier instance's outputs.
    conns: Vec<Vec<TopRef>>,
}

#[derive(Clone, Copy)]
enum TopSrc {
    Input(usize),
    Output(usize, usize),
}

#[derive(Clone, Copy)]
struct TopRef {
    src: TopSrc,
    lo: usize,
    len: usize,
}

/// What an expression may read: contiguous ranges of ready bits.
struct Scope {
    ranges: Vec<(Src, usize, usize)>,
    /// Arrays whose every element is ready.
    arrays: Vec<usize>,
    /// Whether functions may be called.
    calls: bool,
}

struct Gen<'a> {
    rng: Rng,
    sigs: &'a [Sig],
    funcs: &'a [Func],
}

impl Gen<'_> {
    fn reference(&mut self, w: usize, scope: &Scope) -> Expr {
        if scope.ranges.is_empty() || self.rng.chance(8) {
            return Expr::Const(self.rng.next() as u128 | (self.rng.next() as u128) << 64);
        }
        let (src, rlo, rhi) = scope.ranges[self.rng.below(scope.ranges.len())];
        let len = w.min(rhi - rlo);
        let lo = rlo + self.rng.below(rhi - rlo - len + 1);
        Expr::Ref { src, lo, len }
    }

    fn expr(&mut self, w: usize, depth: usize, scope: &Scope) -> Expr {
        if depth == 0 {
            return self.reference(w, scope);
        }
        let roll = self.rng.below(100);
        let arrays: Vec<usize> = scope
            .arrays
            .iter()
            .copied()
            .filter(|&s| self.sigs[s].width == w)
            .collect();
        let funcs: Vec<usize> = (0..self.funcs.len())
            .filter(|&f| scope.calls && self.funcs[f].width == w)
            .collect();
        match roll {
            0..35 => {
                let op = OPS[self.rng.below(OPS.len())];
                let a = self.expr(w, depth - 1, scope);
                let b = self.expr(w, depth - 1, scope);
                Expr::Bin(op, Box::new(a), Box::new(b))
            }
            35..40 => Expr::Not(Box::new(self.expr(w, depth - 1, scope))),
            40..50 if w > 1 => {
                let k = 1 + self.rng.below(w - 1);
                let e = Box::new(self.expr(w, depth - 1, scope));
                if self.rng.chance(50) {
                    Expr::Shl(e, k)
                } else {
                    Expr::Shr(e, k)
                }
            }
            50..65 => {
                let c = self.cond(depth - 1, scope);
                let a = self.expr(w, depth - 1, scope);
                let b = self.expr(w, depth - 1, scope);
                Expr::Mux(Box::new(c), Box::new(a), Box::new(b))
            }
            65..75 if !arrays.is_empty() => {
                let sig = arrays[self.rng.below(arrays.len())];
                let idx = Box::new(self.reference(2, scope));
                Expr::Dyn { sig, idx }
            }
            75..85 if !funcs.is_empty() => {
                let f = funcs[self.rng.below(funcs.len())];
                let args = (0..self.funcs[f].params)
                    .map(|_| self.expr(w, depth - 1, scope))
                    .collect();
                Expr::Call(f, args)
            }
            _ => self.reference(w, scope),
        }
    }

    fn cond(&mut self, depth: usize, scope: &Scope) -> Cond {
        if self.rng.chance(50) {
            Cond::Bit(self.reference(1, scope))
        } else {
            let op = [CmpOp::Eq, CmpOp::Ne, CmpOp::Lt][self.rng.below(3)];
            let w = WIDTHS[self.rng.below(WIDTHS.len())];
            let a = self.expr(w, depth.min(1), scope);
            let b = self.expr(w, depth.min(1), scope);
            Cond::Cmp(op, w, a, b)
        }
    }
}

/// The ranges readable once the comb parts in `ready` are, plus every input
/// and flip-flop.
fn scope_of(sigs: &[Sig], inputs: &[usize], ready: &[Vec<bool>], calls: bool) -> Scope {
    let mut ranges: Vec<(Src, usize, usize)> = (0..inputs.len())
        .map(|k| (Src::Input(k), 0, inputs[k]))
        .collect();
    let mut arrays = Vec::new();
    for (s, sig) in sigs.iter().enumerate() {
        let ready_part = |p: usize| sig.kind == Kind::Ff || ready[s][p];
        if sig.len > 0 {
            for e in 0..sig.len {
                if ready_part(e) {
                    ranges.push((Src::Elem(s, e), 0, sig.width));
                }
            }
            if (0..sig.len).all(ready_part) {
                arrays.push(s);
            }
        } else {
            for p in 0..sig.parts() {
                if ready_part(p) {
                    let (_, lo, w) = sig.part_range(p);
                    ranges.push((Src::Sig(s), lo, lo + w));
                }
            }
            if sig.parts() > 1 && (0..sig.parts()).all(ready_part) {
                ranges.push((Src::Sig(s), 0, sig.width));
            }
        }
    }
    Scope {
        ranges,
        arrays,
        calls,
    }
}

fn generate(seed: u64) -> Design {
    let mut rng = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let inputs: Vec<usize> = (0..2 + rng.below(2))
        .map(|_| WIDTHS[rng.below(WIDTHS.len())])
        .collect();

    let mut funcs = Vec::new();
    for _ in 0..rng.below(3) {
        let width = WIDTHS[rng.below(WIDTHS.len())];
        let params = 1 + rng.below(2);
        let scope = Scope {
            ranges: (0..params).map(|k| (Src::Param(k), 0, width)).collect(),
            arrays: Vec::new(),
            calls: false,
        };
        let mut g = Gen {
            rng: Rng(rng.next() | 1),
            sigs: &[],
            funcs: &[],
        };
        let mut body = g.expr(width, 2, &scope);
        // Every parameter is read, so none is reported unused.
        for k in 0..params {
            let p = Expr::Ref {
                src: Src::Param(k),
                lo: 0,
                len: width,
            };
            body = Expr::Bin(OPS[rng.below(OPS.len())], Box::new(body), Box::new(p));
        }
        funcs.push(Func {
            width,
            params,
            body,
        });
    }

    let mut sigs = Vec::new();
    // One signal per function, so that every function has a caller.
    for f in &funcs {
        sigs.push(Sig {
            width: f.width,
            kind: Kind::Comb,
            len: 0,
            split: false,
        });
    }
    let n = 4 + rng.below(6);
    for i in 0..n {
        let kind = if i == 0 || rng.chance(35) {
            Kind::Ff
        } else {
            Kind::Comb
        };
        let sig = if rng.chance(20) {
            Sig {
                width: ARRAY_WIDTHS[rng.below(ARRAY_WIDTHS.len())],
                kind,
                len: ARRAY_LEN,
                split: false,
            }
        } else {
            let width = WIDTHS[rng.below(WIDTHS.len())];
            Sig {
                width,
                kind,
                len: 0,
                split: width >= 2 && rng.chance(40),
            }
        };
        sigs.push(sig);
    }

    // Comb parts in a random evaluation order: interleaving the parts of
    // different signals is what makes whole signals look cyclic.
    let mut parts: Vec<(usize, usize)> = Vec::new();
    for (s, sig) in sigs.iter().enumerate() {
        if sig.kind == Kind::Comb {
            parts.extend((0..sig.parts()).map(|p| (s, p)));
        }
    }
    rng.shuffle(&mut parts);
    let mut ready: Vec<Vec<bool>> = sigs.iter().map(|s| vec![false; s.parts()]).collect();
    let mut nodes = Vec::new();
    for &(s, p) in &parts {
        let scope = scope_of(&sigs, &inputs, &ready, true);
        let mut g = Gen {
            rng: Rng(rng.next() | 1),
            sigs: &sigs,
            funcs: &funcs,
        };
        let (_, _, w) = sigs[s].part_range(p);
        let body = if s < funcs.len() {
            let args = (0..funcs[s].params).map(|_| g.expr(w, 1, &scope)).collect();
            CombBody::Plain(Expr::Call(s, args))
        } else {
            let summable: Vec<usize> = scope
                .arrays
                .iter()
                .copied()
                .filter(|&a| sigs[a].width == w)
                .collect();
            match g.rng.below(100) {
                0..20 => {
                    let c = g.cond(1, &scope);
                    CombBody::If(c, g.expr(w, 2, &scope), g.expr(w, 2, &scope))
                }
                20..30 => {
                    let op = [Op::Xor, Op::Add, Op::Or][g.rng.below(3)];
                    let n = 2 + g.rng.below(3);
                    CombBody::Fold(g.expr(w, 1, &scope), op, g.expr(w, 1, &scope), n)
                }
                30..38 if !summable.is_empty() => {
                    let a = summable[g.rng.below(summable.len())];
                    CombBody::ArraySum(g.expr(w, 1, &scope), a)
                }
                _ => CombBody::Plain(g.expr(w, 3, &scope)),
            }
        };
        nodes.push(CombNode {
            sig: s,
            part: p,
            body,
        });
        ready[s][p] = true;
    }

    // Runs of nodes form blocks, which keep their nodes in evaluation order
    // but span the nodes other statements sit between.
    let mut order: Vec<usize> = (0..nodes.len()).collect();
    rng.shuffle(&mut order);
    let mut stmts: Vec<Vec<usize>> = Vec::new();
    let mut i = 0;
    while i < order.len() {
        let len = if rng.chance(40) { 2 + rng.below(3) } else { 1 };
        let mut group = order[i..(i + len).min(order.len())].to_vec();
        group.sort_unstable();
        stmts.push(group);
        i += len;
    }

    let resets: Vec<u128> = sigs
        .iter()
        .map(|s| (rng.next() as u128 | (rng.next() as u128) << 64) & mask(s.width))
        .collect();
    let mut ffs: Vec<usize> = (0..sigs.len())
        .filter(|&s| sigs[s].kind == Kind::Ff)
        .collect();
    rng.shuffle(&mut ffs);
    let all_ready: Vec<Vec<bool>> = sigs.iter().map(|s| vec![true; s.parts()]).collect();
    let scope = scope_of(&sigs, &inputs, &all_ready, true);
    let mut ff_blocks: Vec<FfBlock> = Vec::new();
    for chunk in ffs.chunks(1 + rng.below(3)) {
        let mut writes = Vec::new();
        for &s in chunk {
            let mut g = Gen {
                rng: Rng(rng.next() | 1),
                sigs: &sigs,
                funcs: &funcs,
            };
            let sig = &sigs[s];
            if sig.len > 0 {
                let cond = g.cond(1, &scope);
                let idx = g.reference(2, &scope);
                let e = g.expr(sig.width, 2, &scope);
                writes.push((s, FfWrite::Dyn { cond, idx, e }));
            } else {
                for p in 0..sig.parts() {
                    let (_, _, w) = sig.part_range(p);
                    let cond = g.rng.chance(40).then(|| g.cond(1, &scope));
                    let e = g.expr(w, 3, &scope);
                    writes.push((s, FfWrite::Part { part: p, cond, e }));
                }
            }
        }
        ff_blocks.push(FfBlock {
            sigs: chunk.to_vec(),
            writes,
        });
    }

    let leaf = Leaf {
        inputs,
        sigs,
        funcs,
        nodes,
        stmts,
        resets,
        ff_blocks,
    };

    let instances = 1 + rng.below(3);
    let mut conns = Vec::new();
    for j in 0..instances {
        let mut row = Vec::new();
        for (k, &w) in leaf.inputs.iter().enumerate() {
            let earlier = j > 0 && rng.chance(40);
            let r = if earlier {
                let i = rng.below(j);
                let o = rng.below(leaf.sigs.len());
                let ow = leaf.output_width(o);
                let len = w.min(ow);
                TopRef {
                    src: TopSrc::Output(i, o),
                    lo: rng.below(ow - len + 1),
                    len,
                }
            } else {
                // The first instance reads each top input at least once.
                let x = if j == 0 && k < TOP_INPUTS {
                    k
                } else {
                    rng.below(TOP_INPUTS)
                };
                TopRef {
                    src: TopSrc::Input(x),
                    lo: rng.below(TOP_INPUT_WIDTH - w + 1),
                    len: w,
                }
            };
            row.push(r);
        }
        conns.push(row);
    }
    Design { leaf, conns }
}

impl Leaf {
    fn output_width(&self, s: usize) -> usize {
        let sig = &self.sigs[s];
        if sig.len > 0 {
            sig.width * sig.len
        } else {
            sig.width
        }
    }
}

// ---- Text ----

fn literal(v: u128, w: usize) -> String {
    format!("{w}'h{:x}", v & mask(w))
}

fn slice_text(name: &str, lo: usize, len: usize, full: usize) -> String {
    if lo == 0 && len == full {
        name.to_string()
    } else if len == 1 {
        format!("{name}[{lo}]")
    } else {
        format!("{name}[{}:{lo}]", lo + len - 1)
    }
}

fn pad_text(inner: String, len: usize, w: usize) -> String {
    if len < w {
        format!("{{{}, {inner}}}", literal(0, w - len))
    } else {
        inner
    }
}

fn op_text(op: Op) -> &'static str {
    match op {
        Op::And => "&",
        Op::Or => "|",
        Op::Xor => "^",
        Op::Add => "+",
        Op::Sub => "-",
    }
}

impl Leaf {
    fn src_name(&self, src: Src, params: &[usize]) -> (String, usize) {
        match src {
            Src::Input(k) => (format!("in{k}"), self.inputs[k]),
            Src::Sig(s) => (format!("v{s}"), self.sigs[s].width),
            Src::Elem(s, e) => (format!("v{s}[{e}]"), self.sigs[s].width),
            Src::Param(k) => (format!("p{k}"), params[k]),
        }
    }

    fn expr_text(&self, e: &Expr, w: usize, params: &[usize]) -> String {
        match e {
            Expr::Const(v) => literal(*v, w),
            Expr::Ref { src, lo, len } => {
                let (name, full) = self.src_name(*src, params);
                let inner = slice_text(&name, *lo, *len, full);
                pad_text(inner, *len, w)
            }
            Expr::Dyn { sig, idx } => format!("v{sig}[{}]", self.expr_text(idx, 2, params)),
            Expr::Bin(op, a, b) => format!(
                "({} {} {})",
                self.expr_text(a, w, params),
                op_text(*op),
                self.expr_text(b, w, params)
            ),
            Expr::Not(a) => format!("(~{})", self.expr_text(a, w, params)),
            Expr::Shl(a, k) => format!("({} << {k})", self.expr_text(a, w, params)),
            Expr::Shr(a, k) => format!("({} >> {k})", self.expr_text(a, w, params)),
            Expr::Mux(c, a, b) => format!(
                "(if {} ? {} : {})",
                self.cond_text(c, params),
                self.expr_text(a, w, params),
                self.expr_text(b, w, params)
            ),
            Expr::Call(f, args) => {
                let fw = self.funcs[*f].width;
                let args: Vec<String> =
                    args.iter().map(|a| self.expr_text(a, fw, params)).collect();
                format!("f{f}({})", args.join(", "))
            }
        }
    }

    fn cond_text(&self, c: &Cond, params: &[usize]) -> String {
        match c {
            Cond::Bit(e) => self.expr_text(e, 1, params),
            Cond::Cmp(op, w, a, b) => {
                let op = match op {
                    CmpOp::Eq => "==",
                    CmpOp::Ne => "!=",
                    CmpOp::Lt => "<:",
                };
                format!(
                    "({} {op} {})",
                    self.expr_text(a, *w, params),
                    self.expr_text(b, *w, params)
                )
            }
        }
    }

    fn target_text(&self, s: usize, p: usize) -> String {
        let sig = &self.sigs[s];
        if sig.len > 0 {
            format!("v{s}[{p}]")
        } else {
            let (_, lo, w) = sig.part_range(p);
            slice_text(&format!("v{s}"), lo, w, sig.width)
        }
    }

    fn node_text(&self, n: &CombNode, ind: &str) -> String {
        let t = self.target_text(n.sig, n.part);
        let (_, _, w) = self.sigs[n.sig].part_range(n.part);
        let e = |x: &Expr| self.expr_text(x, w, &[]);
        match &n.body {
            CombBody::Plain(x) => format!("{ind}{t} = {};\n", e(x)),
            CombBody::If(c, a, b) => format!(
                "{ind}if {} {{\n{ind}    {t} = {};\n{ind}}} else {{\n{ind}    {t} = {};\n{ind}}}\n",
                self.cond_text(c, &[]),
                e(a),
                e(b)
            ),
            CombBody::Fold(init, op, x, n) => format!(
                "{ind}{t} = {};\n{ind}for i in 0..{n} {{\n{ind}    {t} = {t} {} ({} >> i);\n{ind}}}\n",
                e(init),
                op_text(*op),
                e(x)
            ),
            CombBody::ArraySum(init, a) => format!(
                "{ind}{t} = {};\n{ind}for i in 0..{ARRAY_LEN} {{\n{ind}    {t} = {t} + v{a}[i];\n{ind}}}\n",
                e(init)
            ),
        }
    }

    fn text(&self) -> String {
        let mut c = String::from("module Leaf (\n    clk: input clock,\n    rst: input reset,\n");
        for (k, w) in self.inputs.iter().enumerate() {
            c.push_str(&format!("    in{k}: input logic<{w}>,\n"));
        }
        for s in 0..self.sigs.len() {
            c.push_str(&format!(
                "    o{s}: output logic<{}>,\n",
                self.output_width(s)
            ));
        }
        c.push_str(") {\n");
        for (f, func) in self.funcs.iter().enumerate() {
            let params: Vec<String> = (0..func.params)
                .map(|k| format!("p{k}: input logic<{}>", func.width))
                .collect();
            let pw = vec![func.width; func.params];
            c.push_str(&format!(
                "    function f{f} ({}) -> logic<{}> {{\n        return {};\n    }}\n",
                params.join(", "),
                func.width,
                self.expr_text(&func.body, func.width, &pw)
            ));
        }
        for (s, sig) in self.sigs.iter().enumerate() {
            if sig.len > 0 {
                c.push_str(&format!(
                    "    var v{s}: logic<{}> [{}];\n",
                    sig.width, sig.len
                ));
                let elems: Vec<String> = (0..sig.len).rev().map(|e| format!("v{s}[{e}]")).collect();
                c.push_str(&format!("    assign o{s} = {{{}}};\n", elems.join(", ")));
            } else {
                c.push_str(&format!("    var v{s}: logic<{}>;\n", sig.width));
                c.push_str(&format!("    assign o{s} = v{s};\n"));
            }
        }
        for group in &self.stmts {
            let first = &self.nodes[group[0]];
            if group.len() == 1 && matches!(first.body, CombBody::Plain(_)) {
                c.push_str(&format!(
                    "    assign {}",
                    self.node_text(first, "").trim_start()
                ));
            } else {
                c.push_str("    always_comb {\n");
                for &n in group {
                    c.push_str(&self.node_text(&self.nodes[n], "        "));
                }
                c.push_str("    }\n");
            }
        }
        for b in &self.ff_blocks {
            c.push_str("    always_ff (clk, rst) {\n        if_reset {\n");
            for &s in &b.sigs {
                let sig = &self.sigs[s];
                let r = literal(self.resets[s], sig.width);
                if sig.len > 0 {
                    c.push_str(&format!(
                        "            for i in 0..{} {{\n                v{s}[i] = {r};\n            }}\n",
                        sig.len
                    ));
                } else {
                    c.push_str(&format!("            v{s} = {r};\n"));
                }
            }
            c.push_str("        } else {\n");
            for (s, w) in &b.writes {
                let sig = &self.sigs[*s];
                match w {
                    FfWrite::Part { part, cond, e } => {
                        let (_, _, pw) = sig.part_range(*part);
                        let line = format!(
                            "{} = {};",
                            self.target_text(*s, *part),
                            self.expr_text(e, pw, &[])
                        );
                        match cond {
                            None => c.push_str(&format!("            {line}\n")),
                            Some(cd) => c.push_str(&format!(
                                "            if {} {{\n                {line}\n            }}\n",
                                self.cond_text(cd, &[])
                            )),
                        }
                    }
                    FfWrite::Dyn { cond, idx, e } => c.push_str(&format!(
                        "            if {} {{\n                v{s}[{}] = {};\n            }}\n",
                        self.cond_text(cond, &[]),
                        self.expr_text(idx, 2, &[]),
                        self.expr_text(e, sig.width, &[])
                    )),
                }
            }
            c.push_str("        }\n    }\n");
        }
        c.push_str("}\n");
        c
    }
}

impl Design {
    fn text(&self) -> String {
        let leaf = &self.leaf;
        let mut c = leaf.text();
        c.push_str("module Top (\n    clk: input clock,\n    rst: input reset,\n");
        for x in 0..TOP_INPUTS {
            c.push_str(&format!("    x{x}: input logic<{TOP_INPUT_WIDTH}>,\n"));
        }
        for j in 0..self.conns.len() {
            for s in 0..leaf.sigs.len() {
                c.push_str(&format!(
                    "    u{j}_o{s}: output logic<{}>,\n",
                    leaf.output_width(s)
                ));
            }
        }
        c.push_str(") {\n");
        for (j, row) in self.conns.iter().enumerate() {
            for s in 0..leaf.sigs.len() {
                c.push_str(&format!(
                    "    var w{j}_{s}: logic<{}>;\n    assign u{j}_o{s} = w{j}_{s};\n",
                    leaf.output_width(s)
                ));
            }
            let mut ports = vec!["clk".to_string(), "rst".to_string()];
            for (k, r) in row.iter().enumerate() {
                let (name, full) = match r.src {
                    TopSrc::Input(x) => (format!("x{x}"), TOP_INPUT_WIDTH),
                    TopSrc::Output(i, o) => (format!("w{i}_{o}"), leaf.output_width(o)),
                };
                let inner = slice_text(&name, r.lo, r.len, full);
                ports.push(format!("in{k}: {}", pad_text(inner, r.len, leaf.inputs[k])));
            }
            for s in 0..leaf.sigs.len() {
                ports.push(format!("o{s}: w{j}_{s}"));
            }
            c.push_str(&format!("    inst u{j}: Leaf ({});\n", ports.join(", ")));
        }
        c.push_str("}\n");
        c
    }
}

// ---- Model ----

struct Env<'a> {
    inputs: &'a [u128],
    vals: &'a [Vec<u128>],
    params: &'a [u128],
}

impl Leaf {
    fn read(&self, src: Src, env: &Env) -> u128 {
        match src {
            Src::Input(k) => env.inputs[k],
            Src::Sig(s) => env.vals[s][0],
            Src::Elem(s, e) => env.vals[s][e],
            Src::Param(k) => env.params[k],
        }
    }

    fn eval(&self, e: &Expr, w: usize, env: &Env) -> u128 {
        let m = mask(w);
        match e {
            Expr::Const(v) => v & m,
            Expr::Ref { src, lo, len } => (self.read(*src, env) >> lo) & mask(*len),
            Expr::Dyn { sig, idx } => env.vals[*sig][self.eval(idx, 2, env) as usize],
            Expr::Bin(op, a, b) => {
                let (a, b) = (self.eval(a, w, env), self.eval(b, w, env));
                (match op {
                    Op::And => a & b,
                    Op::Or => a | b,
                    Op::Xor => a ^ b,
                    Op::Add => a.wrapping_add(b),
                    Op::Sub => a.wrapping_sub(b),
                }) & m
            }
            Expr::Not(a) => !self.eval(a, w, env) & m,
            Expr::Shl(a, k) => (self.eval(a, w, env) << k) & m,
            Expr::Shr(a, k) => self.eval(a, w, env) >> k,
            Expr::Mux(c, a, b) => {
                if self.test(c, env) {
                    self.eval(a, w, env)
                } else {
                    self.eval(b, w, env)
                }
            }
            Expr::Call(f, args) => {
                let func = &self.funcs[*f];
                let params: Vec<u128> =
                    args.iter().map(|a| self.eval(a, func.width, env)).collect();
                let inner = Env {
                    inputs: env.inputs,
                    vals: env.vals,
                    params: &params,
                };
                self.eval(&func.body, func.width, &inner)
            }
        }
    }

    fn test(&self, c: &Cond, env: &Env) -> bool {
        match c {
            Cond::Bit(e) => self.eval(e, 1, env) == 1,
            Cond::Cmp(op, w, a, b) => {
                let (a, b) = (self.eval(a, *w, env), self.eval(b, *w, env));
                match op {
                    CmpOp::Eq => a == b,
                    CmpOp::Ne => a != b,
                    CmpOp::Lt => a < b,
                }
            }
        }
    }

    fn store(&self, vals: &mut [Vec<u128>], s: usize, p: usize, v: u128) {
        let (el, lo, w) = self.sigs[s].part_range(p);
        let slot = &mut vals[s][el];
        *slot = (*slot & !(mask(w) << lo)) | ((v & mask(w)) << lo);
    }

    fn reset_values(&self) -> Vec<Vec<u128>> {
        self.sigs
            .iter()
            .enumerate()
            .map(|(s, sig)| vec![self.resets[s]; sig.len.max(1)])
            .collect()
    }

    /// Flip-flops from `state`, comb settled from `inputs`.
    fn settle(&self, inputs: &[u128], state: &[Vec<u128>]) -> Vec<Vec<u128>> {
        let mut vals = state.to_vec();
        for n in &self.nodes {
            let (_, _, w) = self.sigs[n.sig].part_range(n.part);
            let env = Env {
                inputs,
                vals: &vals,
                params: &[],
            };
            let v = match &n.body {
                CombBody::Plain(e) => self.eval(e, w, &env),
                CombBody::If(c, a, b) => {
                    if self.test(c, &env) {
                        self.eval(a, w, &env)
                    } else {
                        self.eval(b, w, &env)
                    }
                }
                CombBody::Fold(init, op, x, k) => {
                    let mut t = self.eval(init, w, &env);
                    let x = self.eval(x, w, &env);
                    for i in 0..*k {
                        let y = x >> i;
                        t = match op {
                            Op::Xor => t ^ y,
                            Op::Add => t.wrapping_add(y),
                            _ => t | y,
                        } & mask(w);
                    }
                    t
                }
                CombBody::ArraySum(init, a) => {
                    let mut t = self.eval(init, w, &env);
                    for e in &vals[*a] {
                        t = t.wrapping_add(*e) & mask(w);
                    }
                    t
                }
            };
            self.store(&mut vals, n.sig, n.part, v);
        }
        vals
    }

    /// The flip-flops after a clock edge taken with `vals` settled.
    fn next(&self, inputs: &[u128], vals: &[Vec<u128>]) -> Vec<Vec<u128>> {
        let env = Env {
            inputs,
            vals,
            params: &[],
        };
        let mut out = vals.to_vec();
        for b in &self.ff_blocks {
            for (s, w) in &b.writes {
                match w {
                    FfWrite::Part { part, cond, e } => {
                        if cond.as_ref().is_none_or(|c| self.test(c, &env)) {
                            let (_, _, pw) = self.sigs[*s].part_range(*part);
                            let v = self.eval(e, pw, &env);
                            self.store(&mut out, *s, *part, v);
                        }
                    }
                    FfWrite::Dyn { cond, idx, e } => {
                        if self.test(cond, &env) {
                            let i = self.eval(idx, 2, &env) as usize;
                            out[*s][i] = self.eval(e, self.sigs[*s].width, &env);
                        }
                    }
                }
            }
        }
        out
    }

    fn output(&self, vals: &[Vec<u128>], s: usize) -> u128 {
        let sig = &self.sigs[s];
        if sig.len > 0 {
            (0..sig.len).fold(0, |acc, e| acc | (vals[s][e] << (e * sig.width)))
        } else {
            vals[s][0]
        }
    }
}

struct Model<'a> {
    design: &'a Design,
    state: Vec<Vec<Vec<u128>>>,
}

impl Model<'_> {
    /// Per instance: its inputs and its settled values.
    fn settle(&self, x: &[u128]) -> Vec<(Vec<u128>, Vec<Vec<u128>>)> {
        let leaf = &self.design.leaf;
        let mut out: Vec<(Vec<u128>, Vec<Vec<u128>>)> = Vec::new();
        for (j, row) in self.design.conns.iter().enumerate() {
            let ins: Vec<u128> = row
                .iter()
                .map(|r| {
                    let v = match r.src {
                        TopSrc::Input(k) => x[k],
                        TopSrc::Output(i, o) => leaf.output(&out[i].1, o),
                    };
                    (v >> r.lo) & mask(r.len)
                })
                .collect();
            let vals = leaf.settle(&ins, &self.state[j]);
            out.push((ins, vals));
        }
        out
    }

    fn clock(&mut self, x: &[u128]) {
        let settled = self.settle(x);
        let leaf = &self.design.leaf;
        self.state = settled
            .iter()
            .map(|(ins, vals)| leaf.next(ins, vals))
            .collect();
    }
}

fn check(sim: &mut Simulator, model: &Model, x: &[u128], what: &str, ctx: &dyn Fn() -> String) {
    let leaf = &model.design.leaf;
    let settled = model.settle(x);
    for (j, (_, vals)) in settled.iter().enumerate() {
        for s in 0..leaf.sigs.len() {
            let w = leaf.output_width(s);
            let want = Value::from_u128(leaf.output(vals, s), 0, w, false);
            let got = sim.get(&format!("u{j}_o{s}")).unwrap();
            assert_eq!(got, want, "u{j}_o{s} {what}\n{}", ctx());
        }
    }
}

fn random_input(rng: &mut Rng) -> u128 {
    rng.next() as u128 | (rng.next() as u128) << 64
}

fn run_seed(seed: u64, configs: &[Config]) {
    let design = generate(seed);
    let code = design.text();
    for config in configs {
        let ctx = || format!("seed {seed} {config:?}\n{code}");
        let ir = match analyze_top(&code, config, "Top") {
            Ok(ir) => ir,
            Err(e) => panic!("{e:?}\n{}", ctx()),
        };
        let mut sim = Simulator::new(ir, None);
        let clk = sim.get_clock("clk").unwrap();
        let rst = sim.get_reset("rst").unwrap();
        let mut rng = Rng(seed.wrapping_add(0x5555) | 1);
        let mut x: Vec<u128> = (0..TOP_INPUTS).map(|_| random_input(&mut rng)).collect();
        let set = |sim: &mut Simulator, x: &[u128]| {
            for (k, &v) in x.iter().enumerate() {
                sim.set(
                    &format!("x{k}"),
                    Value::from_u128(v, 0, TOP_INPUT_WIDTH, false),
                );
            }
        };
        set(&mut sim, &x);
        sim.step_reset(&clk, &rst);
        let mut model = Model {
            design: &design,
            state: vec![design.leaf.reset_values(); design.conns.len()],
        };
        check(&mut sim, &model, &x, "after reset", &ctx);
        for cycle in 0..16 {
            // Held inputs leave subtrees idle, which is what gates skip.
            if rng.chance(60) {
                let k = rng.below(TOP_INPUTS);
                if rng.chance(50) {
                    x[k] = random_input(&mut rng);
                } else {
                    x[k] ^= 1u128 << rng.below(TOP_INPUT_WIDTH);
                }
                set(&mut sim, &x);
                check(
                    &mut sim,
                    &model,
                    &x,
                    &format!("cycle {cycle} after set"),
                    &ctx,
                );
            }
            model.clock(&x);
            sim.step(&clk);
            check(
                &mut sim,
                &model,
                &x,
                &format!("cycle {cycle} after clock"),
                &ctx,
            );
        }
    }
}

fn run_seeds(seeds: std::ops::Range<u64>) {
    let configs = Config::all();
    for seed in seeds {
        run_seed(seed, &configs);
    }
}

// Split so the harness runs the ranges in parallel.
#[test]
fn diff_fuzz_0() {
    run_seeds(0..8);
}

#[test]
fn diff_fuzz_1() {
    run_seeds(8..16);
}

#[test]
fn diff_fuzz_2() {
    run_seeds(16..24);
}

#[test]
fn diff_fuzz_3() {
    run_seeds(24..32);
}

#[test]
#[ignore]
fn diff_fuzz_seeds_from_env() {
    let range = std::env::var("VERYL_DIFF_FUZZ_SEEDS").unwrap_or_else(|_| "0..1000".into());
    let (a, b) = range.split_once("..").expect("VERYL_DIFF_FUZZ_SEEDS=a..b");
    let configs = Config::all();
    let mut failed = Vec::new();
    for seed in a.parse().unwrap()..b.parse().unwrap() {
        for (c, config) in configs.iter().enumerate() {
            let run = std::panic::AssertUnwindSafe(|| run_seed(seed, std::slice::from_ref(config)));
            if std::panic::catch_unwind(run).is_err() {
                eprintln!("DIFF_FUZZ FAIL seed {seed} config {c} {config:?}");
                failed.push((seed, c));
            }
        }
    }
    assert!(failed.is_empty(), "failing (seed, config): {failed:?}");
}
