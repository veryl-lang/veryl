use crate::backend::cranelift::runtime::{build_binary_marked, place_words, word_event};
use crate::backend::lir::{Step, convert, convert_code, event};
use crate::ir::opt::dataflow::{EventMarks, StoreMarks};
use crate::ir::variable::native_bytes;
use crate::ir::write_log::{
    WriteLogBuffer, clear_event_write_log, ff_commit_from_log, set_event_write_log,
    write_log_reserve,
};
use crate::ir::{
    Config, ExpressionContext, Op, ProtoAssignDynamicStatement, ProtoAssignStatement, ProtoCaseArm,
    ProtoCaseStatement, ProtoDynamicBitSelect, ProtoExpression, ProtoForBound, ProtoForRange,
    ProtoForStatement, ProtoIfStatement, ProtoStatement, ProtoSystemFunctionCall, Value, VarOffset,
};
use crate::output_buffer;
use std::sync::Arc;
use veryl_parser::token_range::TokenRange;

/// An event without gates, in its place.
fn build_word_event(
    proto: &[ProtoStatement],
    marks: Option<crate::ir::opt::dataflow::StoreMarks>,
    four: bool,
    movable: bool,
) -> Option<(crate::FuncPtr, Option<memmap2::Mmap>)> {
    place_words(&word_event(proto, &[], marks, four, movable)?, &[], proto)
}

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 8) as usize % n
    }
}

/// Widths of the variables, laid out one after another in each buffer.
const WIDTHS: [usize; 24] = [
    1, 1, 4, 8, 13, 32, 64, 64, 100, 200, 530, // on their own
    13, 13, 13, 13, 100, 100, 100, 200, 200, 200, // elements of ARRAYS
    1100, 8, 8, // the last two count loops
];
/// How many of the variables random assignments write one by one.
const PLAIN: usize = 11;
/// Runs of equal variables that are also elements of an array, by first
/// variable and length. The registers of the last have no next slot.
const ARRAYS: [(usize, usize); 3] = [(11, 4), (15, 3), (18, 3)];
const HUGE: usize = 21;
const COUNTERS: usize = 22;

fn has_next(k: usize) -> bool {
    match k {
        11..18 => true,
        18..21 => false,
        _ => k.is_multiple_of(2),
    }
}

/// Bytes of a value of `w` bits, with its x and z bits where it has them.
fn stored(w: usize, four: bool) -> usize {
    native_bytes(w) * (1 + four as usize)
}

fn offsets(four: bool) -> (Vec<isize>, usize) {
    let mut at = 0;
    let offs = WIDTHS
        .iter()
        .map(|&w| {
            let o = at as isize;
            at += stored(w, four);
            o
        })
        .collect();
    (offs, at)
}

fn ctx(width: usize) -> ExpressionContext {
    ExpressionContext {
        width,
        signed: false,
    }
}

struct Gen {
    r: Rng,
    offs: Vec<isize>,
    /// Bytes of one copy of the variables.
    size: usize,
    /// Whether values have x and z bits.
    four: bool,
    /// The registers without a next slot written already: one written twice
    /// in an event always has the slot.
    written: u32,
    loops: usize,
    /// Whether to leave loops early and print, which the path without the LIR
    /// does not take.
    more: bool,
    /// A variable and an array most of the code touches, so that accesses
    /// meet.
    hot: (usize, usize),
}

impl Gen {
    fn ctx(&mut self, width: usize) -> ExpressionContext {
        ExpressionContext {
            width,
            signed: self.r.below(3) == 0,
        }
    }

    fn read(&mut self, k: usize, select: Option<(usize, usize)>) -> ProtoExpression {
        let ff = self.r.below(3) == 0;
        let width = select.map_or(WIDTHS[k], |(b, e)| b - e + 1);
        ProtoExpression::Variable {
            var_offset: VarOffset::new(ff, self.offs[k]),
            select,
            dynamic_select: None,
            width,
            var_full_width: WIDTHS[k],
            expr_context: self.ctx(width),
        }
    }

    fn field(&mut self, w: usize, of: usize) -> (usize, usize) {
        let end = self.r.below(of - w + 1);
        (end + w - 1, end)
    }

    fn expr(&mut self, w: usize, depth: usize) -> ProtoExpression {
        match self.r.below(if depth == 0 { 3 } else { 6 }) {
            0 => {
                let expr_context = self.ctx(w);
                let bits = self.r.below(1 << w.min(16)) as u64;
                let mut value = Value::new(bits, w, expr_context.signed);
                if self.four && self.r.below(4) == 0 {
                    let part = Value::new_x(1 + self.r.below(w), false);
                    let top = part.width() - 1;
                    value.assign(part, top, 0);
                }
                ProtoExpression::Value {
                    value,
                    width: w,
                    expr_context,
                }
            }
            1 | 2 => {
                let fits: Vec<usize> = (0..WIDTHS.len()).filter(|&k| WIDTHS[k] >= w).collect();
                let k = match self.r.below(4) {
                    0 if WIDTHS[self.hot.0] >= w => self.hot.0,
                    1 if WIDTHS[ARRAYS[self.hot.1].0] >= w => {
                        ARRAYS[self.hot.1].0 + self.r.below(3)
                    }
                    _ => fits[self.r.below(fits.len())],
                };
                if WIDTHS[k] == w {
                    self.read(k, None)
                } else {
                    let s = self.field(w, WIDTHS[k]);
                    self.read(k, Some(s))
                }
            }
            3 => self.special(w, depth),
            _ => ProtoExpression::Binary {
                x: Box::new(self.expr(w, depth - 1)),
                op: [Op::BitAnd, Op::BitOr, Op::BitXor, Op::Add, Op::Sub][self.r.below(5)],
                y: Box::new(self.filled(w, depth - 1)),
                width: w,
                expr_context: self.ctx(w),
            },
        }
    }

    /// A small index, at times past what it indexes.
    fn index(&mut self) -> ProtoExpression {
        let k = [2, 2, 3, COUNTERS][self.r.below(4)];
        let mut e = self.read(k, None);
        if let ProtoExpression::Variable { var_offset, .. } = &mut e
            && k == COUNTERS
        {
            *var_offset = VarOffset::Comb(self.offs[k]);
        }
        e
    }

    /// A runtime window into `full` bits: elements in rows or not, and a
    /// lowest index above zero or not.
    fn window(&mut self, full: usize) -> ProtoDynamicBitSelect {
        let elem_width = [1, 3, 4, 8, 13, 32, 64, 128][self.r.below(8)].min(full);
        let total = full / elem_width;
        let window = elem_width * (1 + self.r.below(total.min(3)));
        let low_adjust = self.r.below(2) * self.r.below(3);
        let row = 1 + self.r.below(total.min(5));
        let rows = self.r.below(3) == 0;
        let stride = (row + low_adjust).next_power_of_two();
        ProtoDynamicBitSelect {
            low_adjust,
            row_elements: rows.then_some(row),
            index_expr: Box::new(self.index()),
            elem_width,
            window: if rows { elem_width } else { window },
            num_elements: if rows { total / row * stride } else { total },
        }
    }

    /// An operand sized by its context, at times a literal of one bit
    /// repeated.
    fn filled(&mut self, w: usize, depth: usize) -> ProtoExpression {
        let bit = self.r.below(2) as u64;
        let value = match self.r.below(12) {
            0 => Value::new(bit, 0, false),
            1 if self.four => Value::U64(veryl_analyzer::value::ValueU64 {
                payload: bit,
                mask_xz: 1,
                width: 0,
                signed: false,
            }),
            _ => return self.expr(w, depth),
        };
        ProtoExpression::Value {
            value,
            width: w,
            expr_context: ctx(w),
        }
    }

    /// Operators whose result x and z bits settle in ways of their own.
    fn unsure(&mut self, w: usize, depth: usize) -> ProtoExpression {
        let of = [1, 4, 13, 64, 100][self.r.below(5)];
        let x = Box::new(self.expr(of, depth - 1));
        let unary = [
            Op::BitAnd,
            Op::BitNand,
            Op::BitOr,
            Op::BitNor,
            Op::BitXor,
            Op::BitXnor,
            Op::LogicNot,
        ];
        let binary = [
            Op::Eq,
            Op::Ne,
            Op::EqWildcard,
            Op::NeWildcard,
            Op::Less,
            Op::LessEq,
            Op::Greater,
            Op::GreaterEq,
            Op::LogicAnd,
            Op::LogicOr,
        ];
        match self.r.below(5) {
            0 | 1 => ProtoExpression::Unary {
                op: unary[self.r.below(unary.len())],
                x,
                width: w,
                expr_context: self.ctx(w),
            },
            2 | 3 => ProtoExpression::Binary {
                x,
                op: binary[self.r.below(binary.len())],
                y: Box::new(self.expr(of, depth - 1)),
                width: w,
                expr_context: self.ctx(w),
            },
            _ if self.r.below(2) == 0 => ProtoExpression::Unary {
                op: [Op::Sub, Op::BitNot][self.r.below(2)],
                x: Box::new(self.expr(w, depth - 1)),
                width: w,
                expr_context: self.ctx(w),
            },
            _ => ProtoExpression::Ternary {
                cond: x,
                true_expr: Box::new(self.expr(w, depth - 1)),
                false_expr: Box::new(self.filled(w, depth - 1)),
                width: w,
                expr_context: self.ctx(w),
            },
        }
    }

    fn special(&mut self, w: usize, depth: usize) -> ProtoExpression {
        if self.four && self.r.below(3) == 0 {
            return self.unsure(w, depth);
        }
        let pick = self.r.below(6);
        match pick {
            0 => {
                let (first, n) = ARRAYS[self.r.below(3)];
                let full = WIDTHS[first];
                if w > full {
                    return self.expr(w, depth - 1);
                }
                ProtoExpression::DynamicVariable {
                    base_offset: VarOffset::new(self.r.below(2) == 0, self.offs[first]),
                    stride: stored(full, self.four) as isize,
                    element_native_bytes: native_bytes(full),
                    index_expr: Box::new(self.index()),
                    num_elements: n,
                    select: (w < full).then(|| self.field(w, full)),
                    dynamic_select: None,
                    width: w,
                    expr_context: self.ctx(w),
                }
            }
            1 => {
                let k = [8, 9, 10, HUGE][self.r.below(4)];
                let d = self.window(WIDTHS[k]);
                if d.window != w {
                    return self.expr(w, depth - 1);
                }
                ProtoExpression::Variable {
                    var_offset: VarOffset::new(self.r.below(3) == 0, self.offs[k]),
                    select: None,
                    dynamic_select: Some(Box::new(d)),
                    width: w,
                    var_full_width: WIDTHS[k],
                    expr_context: self.ctx(w),
                }
            }
            2 => {
                // A cast to fewer bits keeps its operand as wide as it was.
                let ops = [
                    Op::BitOr,
                    Op::BitXor,
                    Op::BitXnor,
                    Op::LogicShiftL,
                    Op::LogicShiftR,
                ];
                // The interpreter takes no shift there by an amount with x or z bits.
                let k = self.r.below(if self.four { 3 } else { 5 });
                let op = ops[k];
                // The interpreter does not take the others from over 64 bits
                // to fewer.
                let any = k > 2 || w > 64;
                let wide = [32, 64, 100, 200, 530][self.r.below(if any { 5 } else { 2 })].max(w);
                let y = match op {
                    Op::LogicShiftL | Op::LogicShiftR => self.index(),
                    _ => self.expr(wide, depth - 1),
                };
                ProtoExpression::Binary {
                    x: Box::new(ProtoExpression::Binary {
                        x: Box::new(self.expr(wide, depth - 1)),
                        op,
                        y: Box::new(y),
                        width: w,
                        expr_context: self.ctx(w),
                    }),
                    op: Op::BitAnd,
                    y: Box::new(self.expr(w, 0)),
                    width: w,
                    expr_context: self.ctx(w),
                }
            }
            _ => {
                let shift = [Op::LogicShiftL, Op::LogicShiftR][self.r.below(2)];
                let (op, y) = match pick {
                    3 => (shift, self.index()),
                    4 if w <= 64 => {
                        let op = [Op::Div, Op::Rem][self.r.below(2)];
                        let least = !(self.four && self.r.below(2) == 0);
                        // The interpreter makes x of a division by zero.
                        let y = ProtoExpression::Binary {
                            x: Box::new(self.expr(w, depth - 1)),
                            op: Op::BitOr,
                            y: Box::new(ProtoExpression::Value {
                                value: Value::new(least as u64, w, false),
                                width: w,
                                expr_context: self.ctx(w),
                            }),
                            width: w,
                            expr_context: self.ctx(w),
                        };
                        (op, y)
                    }
                    5 if w <= 64 && self.r.below(3) == 0 => {
                        let mut y = self.index();
                        // Nor may zero have a negative power.
                        if let ProtoExpression::Variable { expr_context, .. } = &mut y {
                            expr_context.signed &= self.four;
                        }
                        (Op::Pow, y)
                    }
                    _ => (Op::Mul, self.expr(w, depth - 1)),
                };
                ProtoExpression::Binary {
                    x: Box::new(self.expr(w, depth - 1)),
                    op,
                    y: Box::new(y),
                    width: w,
                    expr_context: self.ctx(w),
                }
            }
        }
    }

    /// A store to an element picked at run time, whole or in part.
    fn assign_element(&mut self) -> ProtoStatement {
        let a = match self.r.below(2) {
            0 => self.hot.1,
            _ => self.r.below(3),
        };
        let (first, n) = ARRAYS[a];
        let ff = self.r.below(2) == 0 && self.may_write(first);
        let full = WIDTHS[first];
        let at = self.offs[first];
        let next = if has_next(first) {
            self.size as isize
        } else {
            0
        };
        let mut select = None;
        let mut dynamic_select = None;
        let mut w = full;
        match self.r.below(3) {
            0 => {
                w = 1 + self.r.below(full.min(80));
                select = Some(self.field(w, full));
            }
            1 => {
                let d = self.window(full);
                w = d.window;
                dynamic_select = Some(Box::new(d));
            }
            _ => {}
        }
        ProtoStatement::AssignDynamic(Box::new(ProtoAssignDynamicStatement {
            dst_base: VarOffset::new(ff, if ff { at + next } else { at }),
            dst_stride: stored(full, self.four) as isize,
            dst_num_elements: n,
            dst_index_expr: self.index(),
            dst_width: full,
            select,
            dynamic_select,
            rhs_select: None,
            expr: self.expr(w, 1),
            dst_ff_current_base_offset: at,
            comb_direct: false,
        }))
    }

    fn assign_huge(&mut self) -> ProtoStatement {
        let full = WIDTHS[HUGE];
        let d = self.window(full);
        ProtoStatement::Assign(ProtoAssignStatement {
            dst: VarOffset::Comb(self.offs[HUGE]),
            dst_width: full,
            select: None,
            expr: self.expr(d.window, 1),
            dynamic_select: Some(Box::new(d)),
            rhs_select: None,
            dst_ff_current_offset: self.offs[HUGE],
            comb_direct: false,
            token: TokenRange::default(),
        })
    }

    fn count(&mut self, depth: usize) -> ProtoStatement {
        let k = COUNTERS + self.loops;
        self.loops += 1;
        let c = |x: usize| ProtoForBound::Const(x as u64, true);
        let start = c(self.r.below(3));
        let end = if self.r.below(2) == 0 {
            ProtoForBound::Dynamic(self.read(2, None))
        } else {
            c(self.r.below(7))
        };
        let inclusive = self.r.below(2) == 0;
        let step = 1 + self.r.below(2) as u64;
        let range = match self.r.below(3) {
            0 => ProtoForRange::Forward {
                start,
                end,
                inclusive,
                step,
            },
            1 => ProtoForRange::Reverse {
                start,
                end,
                inclusive,
                step,
            },
            _ => ProtoForRange::Stepped {
                start: c(1),
                end: c(9),
                inclusive,
                step: 2,
                op: Op::Mul,
            },
        };
        let body = self.body(depth - 1);
        self.loops -= 1;
        ProtoStatement::For(Box::new(ProtoForStatement {
            var_offset: VarOffset::Comb(self.offs[k]),
            var_width: 8,
            var_native_bytes: 1,
            // A down count ends below zero.
            var_signed: true,
            range,
            body,
            token: TokenRange::default(),
        }))
    }

    fn cond(&mut self) -> ProtoExpression {
        let k = self.r.below(2);
        let x = ProtoExpression::Variable {
            var_offset: VarOffset::Comb(self.offs[k]),
            select: None,
            dynamic_select: None,
            width: 1,
            var_full_width: 1,
            expr_context: ctx(1),
        };
        if self.r.below(3) == 0 {
            ProtoExpression::Unary {
                op: Op::LogicNot,
                x: Box::new(x),
                width: 1,
                expr_context: ctx(1),
            }
        } else {
            x
        }
    }

    fn may_write(&mut self, k: usize) -> bool {
        if has_next(k) {
            return true;
        }
        let first = self.loops == 0 && self.written >> k & 1 == 0;
        self.written |= 1 << k;
        first
    }

    fn assign(&mut self) -> ProtoStatement {
        let k = match self.r.below(2) {
            0 => self.hot.0,
            _ => self.r.below(PLAIN),
        };
        let ff = self.r.below(3) == 0 && self.may_write(k);
        let full = WIDTHS[k];
        // A register with its own next slot, or one only the log writes.
        let next = has_next(k);
        let dst = if ff && next {
            VarOffset::Ff(self.offs[k] + self.size as isize)
        } else {
            VarOffset::new(ff, self.offs[k])
        };
        let mut select = None;
        let mut dynamic_select = None;
        let mut w = full;
        match self.r.below(4) {
            0 | 1 if full > 1 => {
                w = 1 + self.r.below(full.min(20));
                select = Some(self.field(w, full));
            }
            2 if full == 64 || full == 32 => {
                w = 4;
                dynamic_select = Some(Box::new(ProtoDynamicBitSelect {
                    low_adjust: 0,
                    row_elements: None,
                    index_expr: Box::new(self.read(2, None)),
                    elem_width: 4,
                    window: 4,
                    num_elements: full / 4,
                }));
            }
            _ => {}
        }
        ProtoStatement::Assign(ProtoAssignStatement {
            dst,
            dst_width: full,
            select,
            dynamic_select,
            rhs_select: None,
            expr: self.expr(w, 2),
            dst_ff_current_offset: self.offs[k],
            comb_direct: false,
            token: TokenRange::default(),
        })
    }

    fn body(&mut self, depth: usize) -> Vec<ProtoStatement> {
        (0..self.r.below(5)).map(|_| self.stmt(depth)).collect()
    }

    fn stmt(&mut self, depth: usize) -> ProtoStatement {
        match self.r.below(16) {
            0..=3 if depth > 0 => ProtoStatement::If(ProtoIfStatement {
                cond: Some(self.cond()),
                true_side: self.body(depth - 1),
                false_side: self.body(depth - 1),
            }),
            4 if depth > 0 => {
                let sel = self.read(2, None);
                let n = 1 + self.r.below(8);
                ProtoStatement::Case(ProtoCaseStatement {
                    arms: (0..n)
                        .map(|i| ProtoCaseArm {
                            cond: ProtoExpression::Binary {
                                x: Box::new(sel.clone()),
                                op: Op::Eq,
                                y: Box::new(ProtoExpression::Value {
                                    value: Value::new(i as u64, 4, false),
                                    width: 4,
                                    expr_context: ctx(4),
                                }),
                                width: 1,
                                expr_context: ctx(1),
                            },
                            body: self.body(depth - 1),
                        })
                        .collect(),
                    default: self.body(depth - 1),
                })
            }
            5 if depth > 0 => ProtoStatement::SequentialBlock(self.body(depth - 1)),
            // The two one-bit variables as an array.
            6 => ProtoStatement::AssignDynamic(Box::new(ProtoAssignDynamicStatement {
                dst_base: VarOffset::Comb(0),
                dst_stride: 1,
                dst_num_elements: 2,
                dst_index_expr: self.read(1, None),
                dst_width: 1,
                select: None,
                dynamic_select: None,
                rhs_select: None,
                expr: self.expr(1, 1),
                dst_ff_current_base_offset: 0,
                comb_direct: false,
            })),
            7 if depth > 0 && self.loops < 2 => self.count(depth),
            // Of known bits, which is all the LIR takes.
            12 if !self.four && self.more => {
                let args: Vec<_> = (0..self.r.below(4))
                    .map(|_| {
                        // The interpreter tells the sign of others from their operands.
                        let k = self.r.below(PLAIN);
                        self.read(k, None)
                    })
                    .collect();
                let format_str = ["", "%d;", "%x %d", "%b-%h-%d"][self.r.below(4)].to_string();
                ProtoStatement::SystemFunctionCall(match self.r.below(2) {
                    0 => ProtoSystemFunctionCall::Display { format_str, args },
                    _ => ProtoSystemFunctionCall::Write { format_str, args },
                })
            }
            11 if self.loops > 0 && self.more => ProtoStatement::Break,
            8 | 9 => self.assign_element(),
            10 => self.assign_huge(),
            _ => self.assign(),
        }
    }
}

struct Outcome {
    ff: Vec<u8>,
    comb: Vec<u8>,
    dirty: Vec<u64>,
    /// Entries in the two logs.
    logged: [u32; 2],
    printed: String,
}

struct Event {
    f: crate::FuncPtr,
    _keep: Option<memmap2::Mmap>,
}

thread_local! {
    /// The entries the running event asked room for.
    static ASKED: std::cell::Cell<Option<[u32; 2]>> = const { std::cell::Cell::new(None) };
}

unsafe extern "C" fn reserve(log: *mut WriteLogBuffer, narrow: u32, wide: u32) {
    ASKED.set(Some([narrow, wide]));
    // SAFETY: as the caller's.
    unsafe { write_log_reserve(log, narrow, wide) }
}

impl Event {
    fn build(
        stmts: &[ProtoStatement],
        lir: bool,
        marks: &StoreMarks,
        use_4state: bool,
    ) -> Option<Self> {
        let marks = Some(marks.clone());
        let built = if lir {
            build_word_event(stmts, marks, use_4state, false)
        } else {
            let config = Config {
                use_4state,
                ..Config::default()
            };
            build_binary_marked(&config, stmts.to_vec(), false, marks)
        };
        built.map(|(f, _keep)| Event { f, _keep })
    }

    fn run(&self, ff: &[u8], comb: &[u8]) -> Outcome {
        self.run_with(WriteLogBuffer::with_capacity(2, 2), ff, comb)
    }

    fn run_with(&self, mut log: WriteLogBuffer, ff: &[u8], comb: &[u8]) -> Outcome {
        let mut dirty = vec![0u64; 2];
        log.df_dirty = dirty.as_mut_ptr();
        log.reserve = reserve;
        ASKED.set(None);
        let (mut ff, mut comb) = (ff.to_vec(), comb.to_vec());
        output_buffer::enable();
        // SAFETY: the statements address only the two buffers.
        unsafe {
            (self.f)(
                ff.as_ptr(),
                comb.as_mut_ptr(),
                &mut log as *mut _ as *mut u8,
                0,
            )
        };
        ff_commit_from_log(&mut ff, &log);
        let logged = [log.narrow_count, log.wide_count];
        Outcome {
            ff,
            comb,
            dirty,
            logged,
            printed: output_buffer::take(),
        }
    }
}

/// The storage after the interpreter ran the statements.
fn interpret(
    stmts: &[ProtoStatement],
    ff: &[u8],
    comb: &[u8],
    four: bool,
) -> (Vec<u8>, Vec<u8>, String) {
    output_buffer::enable();
    let mut log = WriteLogBuffer::with_capacity(1 << 12, 1 << 12);
    let (mut ff, mut comb) = (ff.to_vec(), comb.to_vec());
    let mut masks = Default::default();
    let mut status = Default::default();
    // SAFETY: the statements address only the two buffers, and the log
    // outlives its use.
    unsafe {
        set_event_write_log(&mut log);
        for s in stmts {
            let (f, c) = (ff.as_mut_ptr(), comb.as_mut_ptr());
            let s = s.apply_values_ptr(f, ff.len(), c, comb.len(), four);
            let _ = s.eval_step(&mut masks, &mut status);
        }
    }
    clear_event_write_log();
    ff_commit_from_log(&mut ff, &log);
    (ff, comb, output_buffer::take())
}

/// Random events leave the same storage and log as the interpreter, and mark
/// the readers of what changed, and of nothing the path without the LIR sees
/// no change of.
#[test]
fn events_keep_their_meaning() {
    check_seeds(false);
}

#[test]
fn events_keep_their_meaning_with_unknown_bits() {
    check_seeds(true);
}

fn check_seeds(four: bool) {
    let first: u64 = std::env::var("VERYL_TEST_SEED").map_or(1, |s| s.parse().unwrap());
    let marks = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|s| {
        for part in 0..8 {
            let (marks, first) = (&marks, first + part * 20);
            s.spawn(move || {
                let n = check_events(first..first + 20, four);
                marks.fetch_add(n, std::sync::atomic::Ordering::Relaxed);
            });
        }
    });
    // The path without the LIR does not take every shape.
    let marks = marks.into_inner();
    assert!(four || marks > 20, "marks of only {marks} events compared");
}

/// `stmts` with one statement less, or one compound statement replaced by
/// its parts or made smaller.
fn smaller(stmts: &[ProtoStatement]) -> Vec<Vec<ProtoStatement>> {
    let mut out = Vec::new();
    for (i, s) in stmts.iter().enumerate() {
        let mut with = |new: Vec<ProtoStatement>| {
            let mut v = stmts[..i].to_vec();
            v.extend(new);
            v.extend_from_slice(&stmts[i + 1..]);
            out.push(v);
        };
        with(Vec::new());
        match s {
            ProtoStatement::SequentialBlock(b) => with(b.clone()),
            ProtoStatement::If(x) => {
                with(x.true_side.clone());
                with(x.false_side.clone());
                for t in smaller(&x.true_side) {
                    let true_side = t;
                    with(vec![ProtoStatement::If(ProtoIfStatement {
                        true_side,
                        ..x.clone()
                    })]);
                }
                for false_side in smaller(&x.false_side) {
                    with(vec![ProtoStatement::If(ProtoIfStatement {
                        false_side,
                        ..x.clone()
                    })]);
                }
            }
            ProtoStatement::Case(x) => {
                with(x.default.clone());
                for (k, a) in x.arms.iter().enumerate() {
                    with(a.body.clone());
                    let mut y = x.clone();
                    y.arms.remove(k);
                    with(vec![ProtoStatement::Case(y)]);
                    for body in smaller(&a.body) {
                        let mut y = x.clone();
                        y.arms[k].body = body;
                        with(vec![ProtoStatement::Case(y)]);
                    }
                }
            }
            ProtoStatement::For(x) => {
                for body in smaller(&x.body) {
                    let mut y = x.clone();
                    y.body = body;
                    with(vec![ProtoStatement::For(y)]);
                }
            }
            _ => {}
        }
    }
    out
}

/// Returns how many of the events had their marks compared too.
fn check_events(seeds: std::ops::Range<u64>, four: bool) -> usize {
    let (offs, size) = offsets(four);
    let mut marks = 0;
    for seed in seeds {
        let mut g = Gen {
            r: Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15)),
            offs: offs.clone(),
            size,
            four,
            written: 0,
            loops: 0,
            more: seed % 2 == 0,
            hot: (seed as usize % PLAIN, seed as usize % 3),
        };
        let mut stmts: Vec<ProtoStatement> = (0..14).map(|_| g.stmt(3)).collect();
        let inputs: Vec<(Vec<u8>, Vec<u8>)> = (0..3)
            .map(|_| {
                let mut fill = |copies: usize| {
                    let mut one = vec![0u8; size];
                    for (&w, &o) in WIDTHS.iter().zip(&offs) {
                        for i in 0..w {
                            one[o as usize + i / 8] |= (g.r.below(2) as u8) << (i % 8);
                        }
                        // Most values are known, and most others in part.
                        let share = [0, 0, 0, 1, 4, 16][g.r.below(6)];
                        for i in (0..w).filter(|_| four) {
                            let x = (g.r.below(16) < share) as u8;
                            let at = o as usize + native_bytes(w);
                            one[at + i / 8] |= x << (i % 8);
                        }
                    }
                    one.repeat(copies)
                };
                (fill(2), fill(1))
            })
            .collect();
        match check_event(&stmts, &inputs, four) {
            Ok(compared) => marks += usize::from(compared),
            Err(mut why) => {
                while let Some((s, w)) = smaller(&stmts)
                    .into_iter()
                    .find_map(|s| check_event(&s, &inputs, four).err().map(|w| (s, w)))
                {
                    (stmts, why) = (s, w);
                }
                panic!("seed {seed}: {why}: {stmts:#?}");
            }
        }
    }
    marks
}

/// Whether the marks were compared too, or what went wrong.
fn check_event(
    stmts: &[ProtoStatement],
    inputs: &[(Vec<u8>, Vec<u8>)],
    four: bool,
) -> Result<bool, String> {
    let (offs, _) = offsets(four);
    let spans = |base: usize| {
        WIDTHS
            .iter()
            .zip(&offs)
            .enumerate()
            // One variable nobody reads.
            .filter(|(k, _)| *k != 5)
            .map(|(k, (&w, &o))| {
                let (a, b) = (o as u32, o as u32 + stored(w, four) as u32);
                (a, b, vec![(0, 1u64 << (base + k))])
            })
            .collect::<Vec<_>>()
    };
    let marks: StoreMarks = Arc::new(EventMarks {
        comb: spans(0),
        ff: spans(32),
    });
    let build = |lir| {
        let run = std::panic::AssertUnwindSafe(|| Event::build(stmts, lir, &marks, four));
        std::panic::catch_unwind(run).map_err(|_| format!("panic, lir {lir}"))
    };
    super::convert_event(stmts, four, true).map_err(|e| format!("not converted: {e}"))?;
    let lir = build(true)?.ok_or("not compiled")?;
    // The other path does not take every shape.
    // One that panics counts as not taken.
    // It marks nothing for a register's x and z bits.
    let elsewhere = build_word_event(stmts, None, four, true).ok_or("not movable")?;
    let plain = (!four).then(|| build(false).unwrap_or(None)).flatten();
    for (ff, comb) in inputs {
        let (want_ff, want_comb, printed) = interpret(stmts, ff, comb, four);
        let got = lir.run(ff, comb);
        if got.printed != printed {
            return Err(format!("printed {:?}, not {printed:?}", got.printed));
        }
        const AWAY: usize = 48;
        let mut there = [&[0; AWAY], &ff[..]].concat();
        let mut log = WriteLogBuffer::with_capacity(2, 2);
        log.reserve = reserve;
        let mut comb_there = comb.clone();
        // SAFETY: the statements address only the two buffers.
        unsafe {
            output_buffer::enable();
            let to = &mut log as *mut _ as *mut u8;
            let ff = there.as_ptr().add(AWAY);
            (elsewhere.0)(ff, comb_there.as_mut_ptr(), to, AWAY as isize);
        }
        ff_commit_from_log(&mut there, &log);
        if output_buffer::take() != printed {
            return Err("prints otherwise where its registers moved".into());
        }
        if there[AWAY..] != got.ff[..] || comb_there != got.comb {
            return Err("differs where its registers moved".into());
        }
        if got.dirty[1] != 0 {
            return Err("marks outside".into());
        }
        // Its marks say nothing where its values are wrong.
        let marked = plain
            .as_ref()
            .map(|p| p.run(ff, comb))
            .filter(|p| p.ff == want_ff && p.comb == want_comb)
            .map(|p| p.dirty[0]);
        for (k, (&w, &o)) in WIDTHS.iter().zip(&offs).enumerate() {
            let r = o as usize..o as usize + stored(w, four);
            let size = comb.len();
            let next = r.start + size..r.end + size;
            for (name, got, want) in [
                ("comb", &got.comb[r.clone()], &want_comb[r.clone()]),
                ("ff", &got.ff[r.clone()], &want_ff[r.clone()]),
                ("next", &got.ff[next.clone()], &want_ff[next.clone()]),
            ] {
                if got != want {
                    return Err(format!("{name} {k}: {got:x?}, not {want:x?}"));
                }
            }
            if k == 5 {
                continue;
            }
            let is = |bit: usize| got.dirty[0] >> bit & 1 == 1;
            if comb[r.clone()] != got.comb[r.clone()] && !is(k) {
                return Err(format!("comb {k} unmarked"));
            }
            if ff[r.clone()] != got.ff[r] && !is(32 + k) {
                return Err(format!("ff {k} unmarked"));
            }
        }
        // A counter changes on the way even where it ends as it was, and an
        // element is compared with what a dropped store would have replaced.
        let loose = 3 << COUNTERS | 0x3ff << PLAIN | 3;
        if let Some(m) = marked
            && got.dirty[0] & !m & !loose != 0
        {
            return Err(format!("marks {:x}, not {m:x}", got.dirty[0]));
        }
    }
    Ok(plain.is_some())
}

/// A value whose own store is dropped is still the one read before a branch
/// changed its source.
#[test]
fn a_value_used_after_a_branch_is_read_before_it() {
    let (offs, size) = offsets(false);
    let (a, b) = (offs[6], offs[7]);
    let var = |o: isize, width: usize| ProtoExpression::Variable {
        var_offset: VarOffset::Comb(o),
        select: None,
        dynamic_select: None,
        width,
        var_full_width: width,
        expr_context: ctx(width),
    };
    let set = |dst: VarOffset, expr: ProtoExpression| {
        ProtoStatement::Assign(ProtoAssignStatement {
            dst,
            dst_width: 64,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr,
            dst_ff_current_offset: dst.raw(),
            comb_direct: false,
            token: TokenRange::default(),
        })
    };
    let k = |x: u64| ProtoExpression::Value {
        value: Value::new(x, 64, false),
        width: 64,
        expr_context: ctx(64),
    };
    let stmts = [
        set(VarOffset::Comb(a), var(b, 64)),
        ProtoStatement::If(ProtoIfStatement {
            cond: Some(var(offs[0], 1)),
            true_side: vec![set(VarOffset::Comb(b), k(5))],
            false_side: vec![],
        }),
        set(VarOffset::Ff(a), var(a, 64)),
        set(VarOffset::Comb(a), k(9)),
    ];
    let marks: StoreMarks = Arc::new(EventMarks {
        comb: vec![],
        ff: vec![],
    });
    let mut comb = vec![0u8; size];
    comb[offs[0] as usize] = 1;
    comb[b as usize] = 7;
    let got = Event::build(&stmts, true, &marks, false)
        .unwrap()
        .run(&vec![0; 2 * size], &comb);
    assert_eq!(got.ff[a as usize], 7);
    assert_eq!((got.comb[a as usize], got.comb[b as usize]), (9, 5));
}

/// The costly side of a conditional expression runs only when it is taken.
#[test]
fn a_conditional_expression_branches_around_its_costly_side() {
    let (offs, size) = offsets(false);
    let (a, b) = (offs[6], offs[7]);
    let var = |o: isize, width: usize| ProtoExpression::Variable {
        var_offset: VarOffset::Comb(o),
        select: None,
        dynamic_select: None,
        width,
        var_full_width: width,
        expr_context: ctx(width),
    };
    let binary = |x, op, y| ProtoExpression::Binary {
        x: Box::new(x),
        op,
        y: Box::new(y),
        width: 64,
        expr_context: ctx(64),
    };
    let costly = (0..40).fold(var(a, 64), |x, i| {
        let op = if i % 2 == 0 { Op::Mul } else { Op::Add };
        binary(x, op, var(b, 64))
    });
    let want = (0..40).fold(3u64, |x, i| {
        if i % 2 == 0 {
            x.wrapping_mul(7)
        } else {
            x.wrapping_add(7)
        }
    });
    for inverted in [false, true] {
        let cond = match inverted {
            true => ProtoExpression::Unary {
                op: Op::LogicNot,
                x: Box::new(var(offs[0], 1)),
                width: 1,
                expr_context: ctx(1),
            },
            false => var(offs[0], 1),
        };
        let stmts = [ProtoStatement::Assign(ProtoAssignStatement {
            dst: VarOffset::Comb(a),
            dst_width: 64,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: ProtoExpression::Ternary {
                cond: Box::new(cond),
                true_expr: Box::new(costly.clone()),
                false_expr: Box::new(var(b, 64)),
                width: 64,
                expr_context: ctx(64),
            },
            dst_ff_current_offset: a,
            comb_direct: false,
            token: TokenRange::default(),
        })];
        assert_eq!(convert(&stmts, false).unwrap().groups.len(), 1);
        let steps = convert_code(&stmts, &[], false).unwrap();
        let steps: Vec<Step> = steps.into_iter().map(|f| Step::Code(Box::new(f))).collect();
        let code = event(&steps, None, false).unwrap().to_string();
        assert!(code.contains("  Br("), "{code}");
        let marks: StoreMarks = Arc::new(EventMarks {
            comb: vec![],
            ff: vec![],
        });
        for c in [false, true] {
            let mut comb = vec![0u8; size];
            comb[offs[0] as usize] = c as u8;
            comb[a as usize] = 3;
            comb[b as usize] = 7;
            let got = Event::build(&stmts, true, &marks, false)
                .unwrap()
                .run(&vec![0; 2 * size], &comb);
            let at = a as usize;
            let got = u64::from_le_bytes(got.comb[at..at + 8].try_into().unwrap());
            assert_eq!(got, if c != inverted { want } else { 7 });
        }
    }
}

/// A store to an element picked at run time may change what was read or
/// written before it.
#[test]
fn an_element_store_changes_what_is_known() {
    let (offs, size) = offsets(false);
    let byte = |off: isize| ProtoExpression::Variable {
        var_offset: VarOffset::Comb(off),
        select: None,
        dynamic_select: None,
        width: 13,
        var_full_width: 13,
        expr_context: ctx(13),
    };
    let set = |off: isize, expr: ProtoExpression| {
        ProtoStatement::Assign(ProtoAssignStatement {
            dst: VarOffset::Comb(off),
            dst_width: 13,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr,
            dst_ff_current_offset: off,
            comb_direct: false,
            token: TokenRange::default(),
        })
    };
    let k = |x: u64| ProtoExpression::Value {
        value: Value::new(x, 13, false),
        width: 13,
        expr_context: ctx(13),
    };
    let i = || ProtoExpression::Variable {
        var_offset: VarOffset::Comb(offs[2]),
        // Never past the array, so that no test guards the store.
        select: Some((1, 0)),
        dynamic_select: None,
        width: 2,
        var_full_width: 4,
        expr_context: ctx(2),
    };
    let (first, n) = ARRAYS[0];
    let a = offs[first];
    let x = offs[4];
    let nb = native_bytes(13);
    let set_at = |expr: ProtoExpression| {
        ProtoStatement::AssignDynamic(Box::new(ProtoAssignDynamicStatement {
            dst_base: VarOffset::Comb(a),
            dst_stride: nb as isize,
            dst_num_elements: n,
            dst_index_expr: i(),
            dst_width: 13,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr,
            dst_ff_current_base_offset: a,
            comb_direct: false,
        }))
    };
    let at = || ProtoExpression::DynamicVariable {
        base_offset: VarOffset::Comb(a),
        stride: nb as isize,
        element_native_bytes: nb,
        index_expr: Box::new(i()),
        num_elements: n,
        select: None,
        dynamic_select: None,
        width: 13,
        expr_context: ctx(13),
    };
    let add = |p: ProtoExpression, q: ProtoExpression| ProtoExpression::Binary {
        x: Box::new(p),
        op: Op::Add,
        y: Box::new(q),
        width: 13,
        expr_context: ctx(13),
    };
    let twice = |body: Vec<ProtoStatement>| {
        ProtoStatement::For(Box::new(ProtoForStatement {
            var_offset: VarOffset::Comb(offs[COUNTERS]),
            var_width: 8,
            var_native_bytes: 1,
            var_signed: true,
            range: ProtoForRange::Forward {
                start: ProtoForBound::Const(0, true),
                end: ProtoForBound::Const(2, true),
                inclusive: false,
                step: 1,
            },
            body,
            token: TokenRange::default(),
        }))
    };
    let events = [
        // Read before the store, needed after it.
        vec![
            set(x, byte(a)),
            set_at(k(5)),
            set(a, add(byte(x), k(1))),
            set(x, k(9)),
        ],
        // The value from before the store, again.
        vec![set(a, k(3)), set_at(k(5)), set(x, at()), set(a, k(3))],
        // The value from before the loop, again in its second run.
        vec![
            set(a, k(3)),
            set(x, k(0)),
            twice(vec![set(a, k(3)), set(x, add(byte(x), at())), set(a, k(4))]),
        ],
    ];
    let mut comb = vec![0u8; size];
    comb[a as usize] = 7;
    for (n, stmts) in events.iter().enumerate() {
        let done = check_event(stmts, &[(vec![0; 2 * size], comb.clone())], false);
        assert!(done.is_ok(), "event {n}: {done:?}");
    }
}

/// The log grows by more than it is asked to, so asking for too little shows
/// in nothing else.
#[test]
fn an_event_asks_room_for_every_push() {
    let (offs, size) = offsets(false);
    let marks: StoreMarks = Arc::new(EventMarks {
        comb: Vec::new(),
        ff: Vec::new(),
    });
    let mut all = Vec::new();
    let check = |stmts: &[ProtoStatement]| {
        let event = Event::build(stmts, true, &marks, false).expect("compiles");
        let log = WriteLogBuffer::with_capacity(0, 0);
        let got = event.run_with(log, &vec![0; 2 * size], &vec![1; size]);
        // Neighbouring registers may share an entry.
        let asked = ASKED.get().expect("asks");
        assert!(asked[0] >= got.logged[0] && asked[1] == got.logged[1]);
        asked
    };
    for (k, &w) in WIDTHS.iter().enumerate() {
        let read = ProtoExpression::Variable {
            var_offset: VarOffset::Comb(offs[k]),
            select: None,
            dynamic_select: None,
            width: w,
            var_full_width: w,
            expr_context: ctx(w),
        };
        all.push(ProtoStatement::Assign(ProtoAssignStatement {
            dst: VarOffset::Ff(offs[k]),
            dst_width: w,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: read,
            dst_ff_current_offset: offs[k],
            comb_direct: false,
            token: TokenRange::default(),
        }));
        check(&all[k..]);
    }
    let [narrow, wide] = check(&all);
    assert!(narrow as usize + wide as usize > WIDTHS.len());
}

/// Registers side by side share their entries, whether they take the values
/// of others laid out alike or not.
#[test]
fn neighbouring_registers_share_log_entries() {
    let (offs, size) = offsets(false);
    let set = |to: usize, from: usize| {
        ProtoStatement::Assign(ProtoAssignStatement {
            dst: VarOffset::Ff(offs[to]),
            dst_width: WIDTHS[to],
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: ProtoExpression::Variable {
                var_offset: VarOffset::Ff(offs[from]),
                select: None,
                dynamic_select: None,
                width: WIDTHS[from],
                var_full_width: WIDTHS[from],
                expr_context: ctx(WIDTHS[to]),
            },
            dst_ff_current_offset: offs[to],
            comb_direct: false,
            token: TokenRange::default(),
        })
    };
    let marks: StoreMarks = Arc::new(EventMarks {
        comb: vec![],
        ff: vec![],
    });
    // One bit in each byte: every variable here has it.
    let ff: Vec<u8> = (0..2 * size).map(|i| (i % 3 == 0) as u8).collect();
    let comb = vec![0; size];
    let shift = |n: usize| (1..=n).rev().map(|k| set(k, k - 1)).collect::<Vec<_>>();
    let apart = vec![
        set(0, 3),
        set(1, 4),
        set(2, 0),
        set(3, 1),
        set(5, 5),
        set(6, 7),
    ];
    let cases = [
        (shift(1), 1),
        (shift(2), 1),
        (shift(3), 2),
        (shift(4), 2),
        (apart, 3),
    ];
    for (n, (stmts, entries)) in cases.iter().enumerate() {
        let input = [(ff.clone(), comb.clone())];
        assert!(check_event(stmts, &input, false).is_ok(), "case {n}");
        let event = Event::build(stmts, true, &marks, false).unwrap();
        assert_eq!(event.run(&ff, &comb).logged, [*entries, 0], "case {n}");
    }
}

/// Field after field of one register: the log takes the bytes once per
/// plane, and nothing else is lost.
#[test]
fn neighbouring_fields_log_once_with_unknown_bits() {
    let (offs, size) = offsets(true);
    let (from, to) = (offs[9], offs[10]);
    let field = |n: usize| {
        let select = Some((8 * n + 7, 8 * n));
        ProtoStatement::Assign(ProtoAssignStatement {
            dst: VarOffset::Ff(to + size as isize),
            dst_width: WIDTHS[10],
            select,
            dynamic_select: None,
            rhs_select: None,
            expr: ProtoExpression::Variable {
                var_offset: VarOffset::Comb(from),
                select,
                dynamic_select: None,
                width: 8,
                var_full_width: WIDTHS[9],
                expr_context: ctx(8),
            },
            dst_ff_current_offset: to,
            comb_direct: false,
            token: TokenRange::default(),
        })
    };
    let stmts: Vec<_> = (0..8).map(field).collect();
    let comb: Vec<u8> = (0..size).map(|i| (i % 251) as u8).collect();
    let ff = vec![0; 2 * size];
    check_event(&stmts, &[(ff.clone(), comb.clone())], true).unwrap();
    let marks: StoreMarks = Arc::new(EventMarks {
        comb: vec![],
        ff: vec![],
    });
    let got = Event::build(&stmts, true, &marks, true)
        .unwrap()
        .run(&ff, &comb);
    assert_eq!(got.logged, [0, 2]);
}
