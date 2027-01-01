use crate::backend::lir::{Instance, Loc, Shared, Step, convert, convert_code, event, input_at};
use crate::backend::native::runs::Runs;
use crate::backend::runtime::{
    compile_event, event_words, hold_dirty_sink, place_words, word_shared_event,
};
use crate::ir::sir;
use crate::ir::variable::native_bytes;
use crate::ir::{Op, Value, VarOffset};
use crate::marks::{EventMarks, StoreMarks};
use crate::output_buffer;
use crate::write_log::{
    WriteLogBuffer, clear_event_write_log, ff_commit_from_log, set_event_write_log,
    write_log_reserve,
};
use std::sync::Arc;
use veryl_parser::token_range::TokenRange;

/// An event without gates.
fn build_word_event(
    stmts: &[sir::Statement],
    marks: Option<crate::marks::StoreMarks>,
    four: bool,
) -> Option<(crate::backend::FuncPtr, Option<memmap2::Mmap>)> {
    let words = event_words(stmts, &[], marks, four)?;
    place_words(&compile_event(words, Runs::Unknown)?, &[], stmts)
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
/// The single bits, also written as elements.
const BITS: (usize, usize) = (0, 2);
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

fn ctx(width: usize) -> sir::ExpressionContext {
    sir::ExpressionContext {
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
    /// Whether to leave loops early and print.
    more: bool,
    /// A variable and an array most of the code touches, so that accesses
    /// meet.
    hot: (usize, usize),
}

impl Gen {
    fn ctx(&mut self, width: usize) -> sir::ExpressionContext {
        sir::ExpressionContext {
            width,
            signed: self.r.below(3) == 0,
        }
    }

    fn read(&mut self, k: usize, select: Option<(usize, usize)>) -> sir::Expression {
        let ff = self.r.below(3) == 0;
        let width = select.map_or(WIDTHS[k], |(b, e)| b - e + 1);
        sir::Expression::Variable {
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

    fn expr(&mut self, w: usize, depth: usize) -> sir::Expression {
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
                sir::Expression::Value {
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
            _ => sir::Expression::Binary {
                x: Box::new(self.expr(w, depth - 1)),
                op: [Op::BitAnd, Op::BitOr, Op::BitXor, Op::Add, Op::Sub][self.r.below(5)],
                y: Box::new(self.filled(w, depth - 1)),
                width: w,
                expr_context: self.ctx(w),
            },
        }
    }

    /// A small index, at times past what it indexes.
    fn index(&mut self) -> sir::Expression {
        let k = [2, 2, 3, COUNTERS][self.r.below(4)];
        let mut e = self.read(k, None);
        if let sir::Expression::Variable { var_offset, .. } = &mut e
            && k == COUNTERS
        {
            *var_offset = VarOffset::Comb(self.offs[k]);
        }
        e
    }

    /// A runtime window into `full` bits: elements in rows or not, and a
    /// lowest index above zero or not.
    fn window(&mut self, full: usize) -> sir::DynamicBitSelect {
        let elem_width = [1, 3, 4, 8, 13, 32, 64, 128][self.r.below(8)].min(full);
        let total = full / elem_width;
        let window = elem_width * (1 + self.r.below(total.min(3)));
        let low_adjust = self.r.below(2) * self.r.below(3);
        let row = 1 + self.r.below(total.min(5));
        let rows = self.r.below(3) == 0;
        let stride = (row + low_adjust).next_power_of_two();
        sir::DynamicBitSelect {
            low_adjust,
            row_elements: rows.then_some(row),
            index_expr: Box::new(self.index()),
            elem_width,
            window: if rows { elem_width } else { window },
            num_elements: if rows { total / row * stride } else { total },
            limit: (!rows && self.r.below(3) == 0).then(|| 1 + self.r.below(full) as u32),
        }
    }

    /// An operand sized by its context, at times a literal of one bit
    /// repeated.
    fn filled(&mut self, w: usize, depth: usize) -> sir::Expression {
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
        sir::Expression::Value {
            value,
            width: w,
            expr_context: ctx(w),
        }
    }

    /// Operators whose result x and z bits settle in ways of their own.
    fn unsure(&mut self, w: usize, depth: usize) -> sir::Expression {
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
            0 | 1 => sir::Expression::Unary {
                op: unary[self.r.below(unary.len())],
                x,
                width: w,
                expr_context: self.ctx(w),
            },
            2 | 3 => sir::Expression::Binary {
                x,
                op: binary[self.r.below(binary.len())],
                y: Box::new(self.expr(of, depth - 1)),
                width: w,
                expr_context: self.ctx(w),
            },
            _ if self.r.below(2) == 0 => sir::Expression::Unary {
                op: [Op::Sub, Op::BitNot][self.r.below(2)],
                x: Box::new(self.expr(w, depth - 1)),
                width: w,
                expr_context: self.ctx(w),
            },
            _ => sir::Expression::Ternary {
                cond: x,
                true_expr: Box::new(self.expr(w, depth - 1)),
                false_expr: Box::new(self.filled(w, depth - 1)),
                width: w,
                expr_context: self.ctx(w),
            },
        }
    }

    fn special(&mut self, w: usize, depth: usize) -> sir::Expression {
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
                sir::Expression::DynamicVariable {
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
                sir::Expression::Variable {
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
                sir::Expression::Binary {
                    x: Box::new(sir::Expression::Binary {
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
                        let y = sir::Expression::Binary {
                            x: Box::new(self.expr(w, depth - 1)),
                            op: Op::BitOr,
                            y: Box::new(sir::Expression::Value {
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
                        if let sir::Expression::Variable { expr_context, .. } = &mut y {
                            expr_context.signed &= self.four;
                        }
                        (Op::Pow, y)
                    }
                    _ => (Op::Mul, self.expr(w, depth - 1)),
                };
                sir::Expression::Binary {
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
    fn assign_element(&mut self) -> sir::Statement {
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
        sir::Statement::AssignDynamic(Box::new(sir::AssignDynamicStatement {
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

    fn assign_huge(&mut self) -> sir::Statement {
        let full = WIDTHS[HUGE];
        let d = self.window(full);
        sir::Statement::Assign(sir::AssignStatement {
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

    fn count(&mut self, depth: usize) -> sir::Statement {
        let k = COUNTERS + self.loops;
        self.loops += 1;
        let c = |x: usize| sir::ForBound::Const(x as u64, true);
        let start = c(self.r.below(3));
        let end = if self.r.below(2) == 0 {
            sir::ForBound::Dynamic(self.read(2, None))
        } else {
            c(self.r.below(7))
        };
        let inclusive = self.r.below(2) == 0;
        let step = 1 + self.r.below(2) as u64;
        let range = match self.r.below(3) {
            0 => sir::ForRange::Forward {
                start,
                end,
                inclusive,
                step,
            },
            1 => sir::ForRange::Reverse {
                start,
                end,
                inclusive,
                step,
            },
            _ => sir::ForRange::Stepped {
                start: c(1),
                end: c(9),
                inclusive,
                step: 2,
                op: Op::Mul,
            },
        };
        let body = self.body(depth - 1);
        self.loops -= 1;
        sir::Statement::For(Box::new(sir::ForStatement {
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

    fn cond(&mut self) -> sir::Expression {
        let k = self.r.below(2);
        let x = sir::Expression::Variable {
            var_offset: VarOffset::Comb(self.offs[k]),
            select: None,
            dynamic_select: None,
            width: 1,
            var_full_width: 1,
            expr_context: ctx(1),
        };
        if self.r.below(3) == 0 {
            sir::Expression::Unary {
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

    fn assign(&mut self) -> sir::Statement {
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
                dynamic_select = Some(Box::new(sir::DynamicBitSelect {
                    low_adjust: 0,
                    row_elements: None,
                    index_expr: Box::new(self.read(2, None)),
                    elem_width: 4,
                    window: 4,
                    num_elements: full / 4,
                    limit: None,
                }));
            }
            _ => {}
        }
        sir::Statement::Assign(sir::AssignStatement {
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

    /// Values for `copies` of the variables.
    fn fill(&mut self, copies: usize) -> Vec<u8> {
        let mut one = vec![0u8; self.size];
        for (&w, &o) in WIDTHS.iter().zip(&self.offs) {
            for i in 0..w {
                one[o as usize + i / 8] |= (self.r.below(2) as u8) << (i % 8);
            }
            // Most values are known, and most others in part.
            let share = [0, 0, 0, 1, 4, 16][self.r.below(6)];
            for i in (0..w).filter(|_| self.four) {
                let x = (self.r.below(16) < share) as u8;
                let at = o as usize + native_bytes(w);
                one[at + i / 8] |= x << (i % 8);
            }
        }
        one.repeat(copies)
    }

    fn body(&mut self, depth: usize) -> Vec<sir::Statement> {
        (0..self.r.below(5)).map(|_| self.stmt(depth)).collect()
    }

    fn stmt(&mut self, depth: usize) -> sir::Statement {
        match self.r.below(16) {
            0..=3 if depth > 0 => sir::Statement::If(sir::IfStatement {
                cond: Some(self.cond()),
                true_side: self.body(depth - 1),
                false_side: self.body(depth - 1),
            }),
            4 if depth > 0 => {
                let sel = self.read(2, None);
                let n = 1 + self.r.below(8);
                sir::Statement::Case(sir::CaseStatement {
                    arms: (0..n)
                        .map(|i| sir::CaseArm {
                            cond: sir::Expression::Binary {
                                x: Box::new(sel.clone()),
                                op: Op::Eq,
                                y: Box::new(sir::Expression::Value {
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
            5 if depth > 0 => sir::Statement::SequentialBlock(self.body(depth - 1)),
            6 => sir::Statement::AssignDynamic(Box::new(sir::AssignDynamicStatement {
                dst_base: VarOffset::Comb(0),
                dst_stride: 1,
                dst_num_elements: BITS.1,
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
                sir::Statement::SystemFunctionCall(match self.r.below(2) {
                    0 => sir::SystemFunctionCall::Display { format_str, args },
                    _ => sir::SystemFunctionCall::Write { format_str, args },
                })
            }
            11 if self.loops > 0 && self.more => sir::Statement::Break,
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
    f: crate::backend::FuncPtr,
    _keep: Option<memmap2::Mmap>,
}

thread_local! {
    /// The entries the running event asked room for.
    static ASKED: std::cell::Cell<Option<[u32; 2]>> = const { std::cell::Cell::new(None) };
}

crate::helper::helper_fn! {
unsafe fn reserve(log: *mut WriteLogBuffer, narrow: u32, wide: u32) {
    ASKED.set(Some([narrow, wide]));
    // SAFETY: as the caller's.
    unsafe { write_log_reserve(log, narrow, wide) }
}
}

impl Event {
    fn build(stmts: &[sir::Statement], marks: &StoreMarks, four: bool) -> Option<Self> {
        let spans = marks.comb.iter().chain(&marks.ff);
        let last = spans.flat_map(|s| &s.2).map(|w| w.0 as usize).max();
        let words = last.map_or(1, |w| w + 1);
        hold_dirty_sink(words);
        build_word_event(stmts, Some(marks.clone()), four).map(|(f, _keep)| Event { f, _keep })
    }

    fn run(&self, ff: &[u8], comb: &[u8]) -> Outcome {
        self.run_with(WriteLogBuffer::with_capacity(2, 2), ff, comb)
    }

    fn run_with(&self, mut log: WriteLogBuffer, ff: &[u8], comb: &[u8]) -> Outcome {
        let mut dirty = vec![0u64; 2];
        log.df_dirty = dirty.as_mut_ptr();
        log.reserve = reserve as *const ();
        ASKED.set(None);
        let (mut ff, mut comb) = (ff.to_vec(), comb.to_vec());
        output_buffer::enable();
        // SAFETY: the statements address only the two buffers.
        unsafe {
            self.f.call(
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
    stmts: &[sir::Statement],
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
            let s = s.bind(&crate::ir::interp::Storage {
                ff: f,
                ff_len: ff.len(),
                comb: c,
                comb_len: comb.len(),
                use_4state: four,
            });
            let _ = s.eval_step(&mut masks, &mut status);
        }
    }
    clear_event_write_log();
    ff_commit_from_log(&mut ff, &log);
    (ff, comb, output_buffer::take())
}

/// Random events leave the same storage and log as the interpreter, and mark
/// the readers of what changed, and of nothing else that is written once.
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
    let quiet = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|s| {
        for part in 0..8 {
            let (quiet, first) = (&quiet, first + part * 20);
            s.spawn(move || {
                let n = check_events(first..first + 20, four);
                quiet.fetch_add(n, std::sync::atomic::Ordering::Relaxed);
            });
        }
    });
    let quiet = quiet.into_inner();
    assert!(quiet > 200, "only {quiet} writes changed nothing");
}

/// `stmts` with one statement less, or one compound statement replaced by
/// its parts or made smaller.
fn smaller(stmts: &[sir::Statement]) -> Vec<Vec<sir::Statement>> {
    let mut out = Vec::new();
    for (i, s) in stmts.iter().enumerate() {
        let mut with = |new: Vec<sir::Statement>| {
            let mut v = stmts[..i].to_vec();
            v.extend(new);
            v.extend_from_slice(&stmts[i + 1..]);
            out.push(v);
        };
        with(Vec::new());
        match s {
            sir::Statement::SequentialBlock(b) | sir::Statement::Gated(_, b) => with(b.clone()),
            sir::Statement::If(x) => {
                with(x.true_side.clone());
                with(x.false_side.clone());
                for t in smaller(&x.true_side) {
                    let true_side = t;
                    with(vec![sir::Statement::If(sir::IfStatement {
                        true_side,
                        ..x.clone()
                    })]);
                }
                for false_side in smaller(&x.false_side) {
                    with(vec![sir::Statement::If(sir::IfStatement {
                        false_side,
                        ..x.clone()
                    })]);
                }
            }
            sir::Statement::Case(x) => {
                with(x.default.clone());
                for (k, a) in x.arms.iter().enumerate() {
                    with(a.body.clone());
                    let mut y = x.clone();
                    y.arms.remove(k);
                    with(vec![sir::Statement::Case(y)]);
                    for body in smaller(&a.body) {
                        let mut y = x.clone();
                        y.arms[k].body = body;
                        with(vec![sir::Statement::Case(y)]);
                    }
                }
            }
            sir::Statement::For(x) => {
                for body in smaller(&x.body) {
                    let mut y = x.clone();
                    y.body = body;
                    with(vec![sir::Statement::For(y)]);
                }
            }
            _ => {}
        }
    }
    out
}

/// How often `stmts` write each variable at most, in the comb and in the FFs.
/// What a loop writes counts as written more than once.
fn writes(stmts: &[sir::Statement], offs: &[isize], size: usize) -> [[usize; WIDTHS.len()]; 2] {
    type Counts = [[usize; WIDTHS.len()]; 2];
    let mut n: Counts = Default::default();
    let join = |a: Counts, b: Counts, f: fn(usize, usize) -> usize| {
        [0, 1].map(|i| std::array::from_fn(|k| f(a[i][k], b[i][k])))
    };
    let sum: fn(usize, usize) -> usize = |a, b| a + b;
    let var = |o: VarOffset| {
        let at = o.raw() % size as isize;
        let k = offs.iter().position(|&x| x == at).expect("a variable");
        (o.is_ff() as usize, k)
    };
    for s in stmts {
        let inside = |b: &[sir::Statement]| writes(b, offs, size);
        match s {
            sir::Statement::Assign(a) => {
                let (i, k) = var(a.dst);
                n[i][k] += 1;
            }
            sir::Statement::AssignDynamic(a) => {
                let (i, k) = var(a.dst_base);
                n[i][k..k + a.dst_num_elements]
                    .iter_mut()
                    .for_each(|c| *c += 1);
            }
            sir::Statement::SequentialBlock(b) | sir::Statement::Gated(_, b) => {
                n = join(n, inside(b), sum)
            }
            sir::Statement::If(x) => {
                let one = join(inside(&x.true_side), inside(&x.false_side), usize::max);
                n = join(n, one, sum);
            }
            sir::Statement::Case(x) => {
                let arms = x.arms.iter().map(|a| inside(&a.body));
                let one = arms.fold(inside(&x.default), |a, b| join(a, b, usize::max));
                n = join(n, one, sum);
            }
            sir::Statement::For(x) => {
                let (i, k) = var(x.var_offset);
                n[i][k] += 2;
                let body = inside(&x.body);
                n = join(join(n, body, sum), body, sum);
            }
            _ => {}
        }
    }
    n
}

/// Returns how many of the variables written once stayed as they were.
fn check_events(seeds: std::ops::Range<u64>, four: bool) -> usize {
    let (offs, size) = offsets(four);
    let mut quiet = 0;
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
        let mut stmts: Vec<sir::Statement> = (0..14).map(|_| g.stmt(3)).collect();
        let inputs: Vec<(Vec<u8>, Vec<u8>)> = (0..3).map(|_| (g.fill(2), g.fill(1))).collect();
        match check_event(&stmts, &inputs, four) {
            Ok(n) => quiet += n,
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
    quiet
}

/// How many variables written once stayed as they were, or what went wrong.
fn check_event(
    stmts: &[sir::Statement],
    inputs: &[(Vec<u8>, Vec<u8>)],
    four: bool,
) -> Result<usize, String> {
    let (offs, size) = offsets(four);
    let written = writes(stmts, &offs, size);
    let mut quiet = 0;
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
        gates: Default::default(),
    });
    super::convert_event(stmts, four, true).map_err(|e| format!("not converted: {e}"))?;
    let run = std::panic::AssertUnwindSafe(|| Event::build(stmts, &marks, four));
    let event = std::panic::catch_unwind(run).map_err(|_| "panic")?;
    let event = event.ok_or("not compiled")?;
    let unmarked = build_word_event(stmts, None, four).ok_or("not without marks")?;
    for (ff, comb) in inputs {
        let (want_ff, want_comb, printed) = interpret(stmts, ff, comb, four);
        let got = event.run(ff, comb);
        if got.printed != printed {
            return Err(format!("printed {:?}, not {printed:?}", got.printed));
        }
        let mut there = ff.clone();
        let mut log = WriteLogBuffer::with_capacity(2, 2);
        log.reserve = reserve as *const ();
        let mut comb_there = comb.clone();
        // SAFETY: the statements address only the two buffers.
        unsafe {
            output_buffer::enable();
            let to = &mut log as *mut _ as *mut u8;
            let comb = comb_there.as_mut_ptr();
            unmarked.0.call(there.as_ptr(), comb, to, 0);
        }
        ff_commit_from_log(&mut there, &log);
        if output_buffer::take() != printed {
            return Err("prints otherwise without marks".into());
        }
        if there != got.ff || comb_there != got.comb {
            return Err("differs without marks".into());
        }
        if got.dirty[1] != 0 {
            return Err("marks outside".into());
        }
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
            // Writes to an element picked at run time mark for the array.
            let mut arrays = ARRAYS.into_iter().chain([BITS]);
            let array = arrays.find(|a| (a.0..a.0 + a.1).contains(&k));
            let (from, n) = array.unwrap_or((k, 1));
            let end = offs[from + n - 1] as usize + stored(WIDTHS[from + n - 1], four);
            let all = offs[from] as usize..end;
            let bytes = [
                ("comb", &comb[..], &got.comb[..]),
                ("ff", &ff[..], &got.ff[..]),
            ];
            for (i, (name, old, new)) in bytes.into_iter().enumerate() {
                let marked = got.dirty[0] >> (32 * i + k) & 1 == 1;
                if old[r.clone()] != new[r.clone()] && !marked {
                    return Err(format!("{name} {k} unmarked"));
                }
                // One written again may have changed on the way.
                let once = written[i][from..from + n].iter().all(|&c| c == 1);
                if written[i][k] == 0 && marked {
                    return Err(format!("{name} {k} marked, not written"));
                }
                if once && old[all.clone()] == new[all.clone()] {
                    if marked {
                        return Err(format!("{name} {k} marked, not changed"));
                    }
                    quiet += 1;
                }
            }
        }
    }
    Ok(quiet)
}

/// One function for the instances of a template does in each what the
/// instance's own statements do.
#[test]
fn a_shared_body_does_what_each_instance_does() {
    let mut taken = [0; 2];
    for four in [false, true] {
        for seed in 0..150 {
            taken[four as usize] += check_shared(seed, four) as usize;
        }
    }
    assert!(taken.iter().all(|&n| n > 60), "{taken:?}");
}

/// Whether the body took an input from outside too.
fn check_shared(seed: u64, four: bool) -> bool {
    const PLACES: usize = 3;
    let (offs, size) = offsets(four);
    let mut g = Gen {
        r: Rng((seed + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15)),
        offs: offs.clone(),
        size,
        four,
        written: 0,
        loops: 0,
        more: seed.is_multiple_of(2),
        hot: (seed as usize % PLAIN, seed as usize % 3),
    };
    let mut stmts: Vec<sir::Statement> = (0..6).map(|_| g.stmt(2)).collect();
    let (mut ins, mut outs) = (Vec::new(), Vec::new());
    for s in &stmts {
        s.gather_variable_offsets(&mut ins, &mut outs);
    }
    // The statements name the middle place, so that one instance is before it.
    let (ff_step, comb_step) = (2 * size as isize, size as isize);
    for s in &mut stmts {
        s.adjust_offsets(ff_step, comb_step);
    }
    let back = !seed.is_multiple_of(3);
    let moves: Vec<isize> = if back { vec![-1, 0, 1] } else { vec![0, 1] };
    let from_ff = g.r.below(2) == 0;
    let input = (2..PLAIN).find(|&k| {
        let own = VarOffset::Comb(offs[k]);
        stored(WIDTHS[k], four) <= 64 && ins.contains(&own) && !outs.contains(&own)
    });
    let own = input.map(|k| VarOffset::Comb(offs[k] + comb_step));
    // Past the places there is room for what the instances take from outside.
    let outside = |m: isize| {
        let step = if from_ff { ff_step } else { comb_step };
        PLACES as isize * step + 64 * (m + 1)
    };
    let of = Shared {
        inputs: own.iter().map(|&o| (o, from_ff)).collect(),
        instances: moves
            .iter()
            .map(|&m| Instance {
                first_gate: 0,
                ff: m * ff_step,
                comb: m * comb_step,
                inputs: own.iter().map(|_| outside(m)).collect(),
            })
            .collect(),
    };
    let mut body = stmts.clone();
    let map = own.iter().map(|&o| (o, input_at(0))).collect();
    body.iter_mut().for_each(|s| s.remap_offsets(&map));

    // Readers at the same distance everywhere, others that are not, and some
    // that only one place has.
    let mut spans = |step: isize, bit: usize| {
        let mut all = Vec::new();
        for place in 0..PLACES {
            for (k, (&w, &o)) in WIDTHS.iter().zip(&offs).enumerate() {
                let at = (place as isize * step + o) as u32;
                let mut words = Vec::new();
                if g.r.below(8) == 0 {
                    words.push((g.r.below(2) as u32, 1 << g.r.below(64)));
                }
                if (k + place) % 7 != 0 {
                    words.push((4 + 3 * place as u32, 1u64 << (bit + k)));
                }
                if k % 3 == 0 {
                    words.push((6 + 3 * place as u32, 1u64 << (bit + k + place)));
                }
                if !words.is_empty() {
                    all.push((at, at + stored(w, four) as u32, words));
                }
            }
        }
        all
    };
    let marks: StoreMarks = Arc::new(EventMarks {
        comb: spans(comb_step, 0),
        ff: spans(ff_step, 32),
        gates: Default::default(),
    });
    const WORDS: usize = 16;
    hold_dirty_sink(WORDS);
    let shared = |marks| {
        let code = word_shared_event(&body, &of, marks, four)?;
        place_words(&code, &[], &body)
    };
    let quiet = shared(None);
    let Some(shared) = shared(Some(marks.clone())) else {
        // An array over the input's own storage keeps it there.
        assert!(input.is_some(), "seed {seed}: not compiled");
        return false;
    };
    let mut fill = |n: usize| -> Vec<u8> {
        let mut all = vec![0u8; n];
        for (&w, &o) in WIDTHS.iter().zip(&offs) {
            for at in (o as usize..n).step_by(size) {
                // Unknown bits stay clear.
                for i in (0..w).filter(|i| at + i / 8 < n) {
                    all[at + i / 8] |= (g.r.below(2) as u8) << (i % 8);
                }
            }
        }
        all
    };
    let room = 64 * PLACES;
    let mut ff = fill(PLACES * 2 * size);
    let mut comb = fill(PLACES * size);
    ff.resize(ff.len() + room, 0);
    comb.resize(comb.len() + room, 0);
    if let Some(k) = input {
        for &m in &moves {
            let to = outside(m) as usize;
            let w = WIDTHS[k];
            let buffer = if from_ff { &mut ff } else { &mut comb };
            for i in 0..w {
                buffer[to + i / 8] |= (g.r.below(2) as u8) << (i % 8);
            }
        }
    }
    let run = |f: crate::backend::FuncPtr, by: isize, marked: bool| {
        let (mut ff, mut comb, mut dirty) = (ff.clone(), comb.clone(), vec![0u64; WORDS]);
        let mut log = WriteLogBuffer::with_capacity(2, 2);
        log.reserve = reserve as *const ();
        if marked {
            log.df_dirty = dirty.as_mut_ptr();
        }
        output_buffer::enable();
        let to = &mut log as *mut _ as *mut u8;
        // SAFETY: the statements address only the two buffers.
        unsafe { f.call(ff.as_ptr(), comb.as_mut_ptr(), to, by) };
        ff_commit_from_log(&mut ff, &log);
        (ff, comb, dirty, output_buffer::take())
    };
    for (i, &m) in moves.iter().enumerate() {
        let mut own_stmts = stmts.clone();
        for s in &mut own_stmts {
            s.adjust_offsets(m * ff_step, m * comb_step);
            if let Some(k) = input {
                let here = VarOffset::Comb(offs[k] + (m + 1) * comb_step);
                let there = VarOffset::new(from_ff, outside(m));
                s.remap_offsets(&[(here, there)].into_iter().collect());
            }
        }
        for (f, marks) in [(Some(&shared), Some(marks.clone())), (quiet.as_ref(), None)] {
            let marked = marks.is_some();
            let alone = build_word_event(&own_stmts, marks, four).expect("compiles");
            let want = run(alone.0, 0, marked);
            let got = run(f.expect("compiles").0, i as isize, marked);
            assert!(
                got == want,
                "seed {seed} instance {i} marked {marked}: {:x?}, not {:x?}: {stmts:#?}",
                got.2,
                want.2
            );
        }
    }
    input.is_some()
}

/// A value whose own store is dropped is still the one read before a branch
/// changed its source.
#[test]
fn a_value_used_after_a_branch_is_read_before_it() {
    let (offs, size) = offsets(false);
    let (a, b) = (offs[6], offs[7]);
    let var = |o: isize, width: usize| sir::Expression::Variable {
        var_offset: VarOffset::Comb(o),
        select: None,
        dynamic_select: None,
        width,
        var_full_width: width,
        expr_context: ctx(width),
    };
    let set = |dst: VarOffset, expr: sir::Expression| {
        sir::Statement::Assign(sir::AssignStatement {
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
    let k = |x: u64| sir::Expression::Value {
        value: Value::new(x, 64, false),
        width: 64,
        expr_context: ctx(64),
    };
    let stmts = [
        set(VarOffset::Comb(a), var(b, 64)),
        sir::Statement::If(sir::IfStatement {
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
        gates: Default::default(),
    });
    let mut comb = vec![0u8; size];
    comb[offs[0] as usize] = 1;
    comb[b as usize] = 7;
    let got = Event::build(&stmts, &marks, false)
        .unwrap()
        .run(&vec![0; 2 * size], &comb);
    assert_eq!(got.ff[a as usize], 7);
    assert_eq!((got.comb[a as usize], got.comb[b as usize]), (9, 5));
}

/// A design of many cells has its readers far into the dirty buffer.
#[test]
fn an_event_marks_far_words() {
    let (offs, size) = offsets(false);
    let a = offs[6];
    let far = (1 << 17) - 1;
    let marks: StoreMarks = Arc::new(EventMarks {
        comb: vec![(a as u32, a as u32 + 8, vec![(far, 4)])],
        ff: vec![],
        gates: Default::default(),
    });
    let stmts = [sir::Statement::Assign(sir::AssignStatement {
        dst: VarOffset::Comb(a),
        dst_width: 64,
        select: None,
        dynamic_select: None,
        rhs_select: None,
        expr: sir::Expression::Value {
            value: Value::new(9, 64, false),
            width: 64,
            expr_context: ctx(64),
        },
        dst_ff_current_offset: a,
        comb_direct: false,
        token: TokenRange::default(),
    })];
    let event = Event::build(&stmts, &marks, false).unwrap();
    let mut dirty = vec![0u64; far as usize + 1];
    // The second time there is no settle to mark for.
    for to in [dirty.as_mut_ptr(), std::ptr::null_mut()] {
        let mut comb = vec![0u8; size];
        let mut log = WriteLogBuffer::with_capacity(2, 2);
        log.df_dirty = to;
        let log = &mut log as *mut _ as *mut u8;
        // SAFETY: the statement addresses only the buffer.
        unsafe { event.f.call(comb.as_ptr(), comb.as_mut_ptr(), log, 0) };
        assert_eq!(comb[a as usize], 9);
    }
    assert_eq!(dirty.pop(), Some(4));
    assert!(dirty.iter().all(|&w| w == 0));
}

/// The costly side of a conditional expression runs only when it is taken.
#[test]
fn a_conditional_expression_branches_around_its_costly_side() {
    let (offs, size) = offsets(false);
    let (a, b) = (offs[6], offs[7]);
    let var = |o: isize, width: usize| sir::Expression::Variable {
        var_offset: VarOffset::Comb(o),
        select: None,
        dynamic_select: None,
        width,
        var_full_width: width,
        expr_context: ctx(width),
    };
    let binary = |x, op, y| sir::Expression::Binary {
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
            true => sir::Expression::Unary {
                op: Op::LogicNot,
                x: Box::new(var(offs[0], 1)),
                width: 1,
                expr_context: ctx(1),
            },
            false => var(offs[0], 1),
        };
        let stmts = [sir::Statement::Assign(sir::AssignStatement {
            dst: VarOffset::Comb(a),
            dst_width: 64,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: sir::Expression::Ternary {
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
        let code = event(&steps, None).unwrap().to_string();
        assert!(code.contains("  Br("), "{code}");
        let marks: StoreMarks = Arc::new(EventMarks {
            comb: vec![],
            ff: vec![],
            gates: Default::default(),
        });
        for c in [false, true] {
            let mut comb = vec![0u8; size];
            comb[offs[0] as usize] = c as u8;
            comb[a as usize] = 3;
            comb[b as usize] = 7;
            let got = Event::build(&stmts, &marks, false)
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
    let byte = |off: isize| sir::Expression::Variable {
        var_offset: VarOffset::Comb(off),
        select: None,
        dynamic_select: None,
        width: 13,
        var_full_width: 13,
        expr_context: ctx(13),
    };
    let set = |off: isize, expr: sir::Expression| {
        sir::Statement::Assign(sir::AssignStatement {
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
    let k = |x: u64| sir::Expression::Value {
        value: Value::new(x, 13, false),
        width: 13,
        expr_context: ctx(13),
    };
    let i = || sir::Expression::Variable {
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
    let set_at = |expr: sir::Expression| {
        sir::Statement::AssignDynamic(Box::new(sir::AssignDynamicStatement {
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
    let at = || sir::Expression::DynamicVariable {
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
    let add = |p: sir::Expression, q: sir::Expression| sir::Expression::Binary {
        x: Box::new(p),
        op: Op::Add,
        y: Box::new(q),
        width: 13,
        expr_context: ctx(13),
    };
    let twice = |body: Vec<sir::Statement>| {
        sir::Statement::For(Box::new(sir::ForStatement {
            var_offset: VarOffset::Comb(offs[COUNTERS]),
            var_width: 8,
            var_native_bytes: 1,
            var_signed: true,
            range: sir::ForRange::Forward {
                start: sir::ForBound::Const(0, true),
                end: sir::ForBound::Const(2, true),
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
        gates: Default::default(),
    });
    let mut all = Vec::new();
    let check = |stmts: &[sir::Statement]| {
        let event = Event::build(stmts, &marks, false).expect("compiles");
        let log = WriteLogBuffer::with_capacity(0, 0);
        let got = event.run_with(log, &vec![0; 2 * size], &vec![1; size]);
        // Neighbouring registers may share an entry.
        let asked = ASKED.get().expect("asks");
        assert!(asked[0] >= got.logged[0] && asked[1] == got.logged[1]);
        asked
    };
    for (k, &w) in WIDTHS.iter().enumerate() {
        let read = sir::Expression::Variable {
            var_offset: VarOffset::Comb(offs[k]),
            select: None,
            dynamic_select: None,
            width: w,
            var_full_width: w,
            expr_context: ctx(w),
        };
        all.push(sir::Statement::Assign(sir::AssignStatement {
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
        sir::Statement::Assign(sir::AssignStatement {
            dst: VarOffset::Ff(offs[to]),
            dst_width: WIDTHS[to],
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: sir::Expression::Variable {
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
        gates: Default::default(),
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
        let event = Event::build(stmts, &marks, false).unwrap();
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
        sir::Statement::Assign(sir::AssignStatement {
            dst: VarOffset::Ff(to + size as isize),
            dst_width: WIDTHS[10],
            select,
            dynamic_select: None,
            rhs_select: None,
            expr: sir::Expression::Variable {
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
        gates: Default::default(),
    });
    let got = Event::build(&stmts, &marks, true).unwrap().run(&ff, &comb);
    assert_eq!(got.logged, [0, 2]);
}

fn comb_var(off: usize, width: usize) -> sir::Expression {
    sir::Expression::Variable {
        var_offset: VarOffset::Comb(off as isize),
        select: None,
        dynamic_select: None,
        width,
        var_full_width: width,
        expr_context: ctx(width),
    }
}

/// `dst` or the bits `select` of it, from `expr` or the bits `rhs_select`.
fn store(
    dst: VarOffset,
    dst_width: usize,
    select: Option<(usize, usize)>,
    expr: sir::Expression,
    rhs_select: Option<(usize, usize)>,
) -> sir::Statement {
    sir::Statement::Assign(sir::AssignStatement {
        dst,
        dst_width,
        select,
        dynamic_select: None,
        rhs_select,
        expr,
        dst_ff_current_offset: dst.raw(),
        comb_direct: false,
        token: TokenRange::default(),
    })
}

/// Of a store reaching past the bytes read, only a change of those marks.
#[test]
fn a_store_marks_only_for_the_bytes_read() {
    for nb in [1usize, 2, 4, 8, 16, 24] {
        let stmt = [store(
            VarOffset::Comb(32),
            nb * 8,
            None,
            comb_var(0, nb * 8),
            None,
        )];
        for read in 1..=nb {
            let marks: StoreMarks = Arc::new(EventMarks {
                comb: vec![(32, 32 + read as u32, vec![(0, 1)])],
                ff: vec![],
                gates: Default::default(),
            });
            let event = Event::build(&stmt, &marks, false).unwrap();
            for changed in 0..nb {
                let mut comb: Vec<u8> = (0..64).map(|x| x % 32 + 1).collect();
                comb[32 + changed] ^= 0x90;
                let got = event.run(&[0; 8], &comb);
                assert_eq!(got.comb[..nb], got.comb[32..32 + nb]);
                let want = [(changed < read) as u64, 0];
                assert_eq!(
                    got.dirty, want,
                    "{nb} bytes, {read} read, {changed} changed"
                );
            }
        }
    }
}

/// A register's push is logged whether or not it changes the register, and
/// marks only when it does.
#[test]
fn a_push_of_the_same_value_marks_nothing() {
    let marks: StoreMarks = Arc::new(EventMarks {
        comb: vec![],
        ff: vec![(0, 1, vec![(0, 0b1000)])],
        gates: Default::default(),
    });
    let stmt = [store(VarOffset::Ff(0), 8, None, comb_var(0, 8), None)];
    let event = Event::build(&stmt, &marks, false).unwrap();
    for (new, mark) in [(4, 0b1000), (3, 0)] {
        let got = event.run(&[3; 8], &[new; 16]);
        assert_eq!((got.ff[0], got.logged), (new, [1, 0]));
        assert_eq!(got.dirty, [mark, 0]);
    }
}

/// `width` bits from bit 22 of one of four elements of `source` bits at 64,
/// picked by the three bits at 0.
fn picked(source: usize, width: usize, stride: usize) -> sir::Expression {
    sir::Expression::DynamicVariable {
        base_offset: VarOffset::Comb(64),
        stride: stride as isize,
        element_native_bytes: native_bytes(source),
        index_expr: Box::new(comb_var(0, 3)),
        num_elements: 4,
        select: Some((width + 21, 22)),
        dynamic_select: None,
        width,
        expr_context: ctx(width),
    }
}

/// A slice of an element picked at run time is the element's own bits, or
/// zeros (unknown in four states) where there is no such element.
#[test]
fn a_slice_of_a_picked_wide_element_is_its_bits() {
    for four in [false, true] {
        for width in [1, 64, 65, 128, 129, 189, 256] {
            for source in [320, 4096, 65536] {
                let (nb, out) = (native_bytes(source), native_bytes(width));
                let (stride, base) = (stored(source, four), 64);
                let dst = base + 4 * stride;
                let element = picked(source, width, stride);
                let stmt = [store(
                    VarOffset::Comb(dst as isize),
                    width,
                    None,
                    element,
                    None,
                )];
                let event = build_word_event(&stmt, None, four).expect("compiles");
                let mut comb: Vec<u8> = (0..dst + 2 * out)
                    .map(|i| (i as u8).wrapping_mul(37).wrapping_add(0x5a))
                    .collect();
                for (index, unknown) in [(0, 0), (4, 0), (3, 0), (7, 0), (1, 4)] {
                    comb[..2].copy_from_slice(&[index, if four { unknown } else { 0 }]);
                    let ff = [0u64; 1];
                    let mut log = WriteLogBuffer::with_capacity(2, 2);
                    let log = &mut log as *mut _ as *mut u8;
                    // SAFETY: the statement addresses only the buffer.
                    unsafe { event.0.call(ff.as_ptr().cast(), comb.as_mut_ptr(), log, 0) };
                    let valid = index < 4 && comb[1] == 0;
                    for plane in 0..1 + four as usize {
                        let from = base + index as usize * stride + plane * nb;
                        for bit in 0..out * 8 {
                            let is = |at: usize, bit: usize| comb[at + bit / 8] >> (bit % 8) & 1;
                            let want = match (bit < width, valid) {
                                (false, _) => 0,
                                (_, true) => is(from, bit + 22),
                                _ => plane as u8,
                            };
                            let got = is(dst + plane * out, bit);
                            let at = (source, width, four, index, unknown, plane, bit);
                            assert_eq!(got, want, "{at:?}");
                        }
                    }
                }
            }
        }
    }
}

/// A comparison evaluated in a wide context is still one bit where it is an
/// element of a concatenation.
#[test]
fn a_concatenation_takes_one_bit_of_a_comparison_in_a_wide_context() {
    let binary = |x, op, y, width, wide| sir::Expression::Binary {
        x: Box::new(x),
        op,
        y: Box::new(y),
        width,
        expr_context: ctx(wide),
    };
    let one = |width| sir::Expression::Value {
        value: Value::new(1, width, false),
        width,
        expr_context: ctx(width),
    };
    let equal = binary(comb_var(0, 2), Op::Eq, one(2), 110, 110);
    let masked = binary(equal, Op::BitAnd, one(1), 1, 1);
    let concat = sir::Expression::Concatenation {
        elements: vec![
            (Box::new(comb_var(8, 1)), 1, 1),
            (Box::new(masked), 1, 1),
            (Box::new(comb_var(8, 1)), 1, 1),
        ],
        width: 3,
        expr_context: ctx(3),
    };
    let stmt = [store(VarOffset::Comb(16), 3, None, concat, None)];
    let event = Event::build(&stmt, &no_marks(), false).unwrap();
    for a in 0..4 {
        for b in 0..2 {
            let mut comb = [0; 24];
            (comb[0], comb[8]) = (a, b);
            let want = b << 2 | ((a == 1) as u8) << 1 | b;
            assert_eq!(event.run(&[0; 8], &comb).comb[16], want, "{a} {b}");
        }
    }
}

fn no_marks() -> StoreMarks {
    Arc::new(EventMarks {
        comb: vec![],
        ff: vec![],
        gates: Default::default(),
    })
}

/// The stack memory `stmts` compile to use.
fn scratch(stmts: &[sir::Statement]) -> u32 {
    let steps = super::convert_event(stmts, false, true).unwrap();
    let steps: Vec<Step> = steps.into_iter().map(|f| Step::Code(Box::new(f))).collect();
    let words = event(&steps, None).unwrap();
    words.slots.iter().map(|s| s.0).sum()
}

/// A function has a bounded frame, so wide values must not each take some.
#[test]
fn wide_values_do_not_add_up_on_the_stack() {
    let xor = |i: usize| {
        let expr = sir::Expression::Binary {
            x: Box::new(comb_var(0, 256)),
            op: Op::BitXor,
            y: Box::new(comb_var(32, 256)),
            width: 256,
            expr_context: ctx(256),
        };
        let dst = VarOffset::Comb(64 + 32 * i as isize);
        store(dst, 256, None, expr, None)
    };
    let of = |n: usize| scratch(&(0..n).map(xor).collect::<Vec<_>>());
    assert_eq!(of(4), of(256));
    for (width, to, from) in [(1024, (70, 0), None), (73600, (1471, 736), Some((735, 0)))] {
        let source = comb_var(native_bytes(width), width);
        let stmt = store(VarOffset::Comb(0), width, Some(to), source, from);
        assert_eq!(scratch(&[stmt]), 0, "{width}");
    }
    for source in [4096, 65536] {
        let element = picked(source, 189, native_bytes(source));
        let stmt = store(VarOffset::Comb(0), 189, None, element, None);
        let used = scratch(&[stmt]);
        assert!(used <= 64, "{used} bytes for a slice of {source} bits");
    }
}

/// A field of a wide variable is written from another's, at any alignment,
/// from the variable itself, or from less than fills it.
#[test]
fn a_wide_field_store_changes_the_field_alone() {
    type Field = (usize, usize);
    let cases: [(usize, Field, Option<Field>, usize, usize); 9] = [
        (600, (306, 107), None, 128, 600),
        (600, (319, 192), None, 128, 600),
        (500, (499, 400), None, 128, 500),
        (500, (199, 100), None, 128, 500),
        (600, (399, 200), Some((149, 0)), 128, 600),
        (600, (199, 60), Some((379, 240)), 128, 600),
        (600, (399, 200), Some((199, 0)), 0, 600),
        (600, (399, 200), None, 128, 160),
        (600, (399, 200), Some((159, 40)), 128, 160),
    ];
    for case in cases {
        let (width, (beg, end), rhs, src, src_width) = case;
        let source = comb_var(src, src_width);
        let stmt = [store(
            VarOffset::Comb(0),
            width,
            Some((beg, end)),
            source,
            rhs,
        )];
        let mut comb: Vec<u8> = (0..128u64)
            .flat_map(|i| (0x0123_4567_89ab_cdefu64.wrapping_mul(i + 1) ^ i << 40).to_le_bytes())
            .collect();
        for (at, w) in [(0, width), (src, src_width)] {
            for bit in w..native_bytes(w) * 8 {
                comb[at + bit / 8] &= !(1 << (bit % 8));
            }
        }
        let bit = |from: usize, i: usize| comb[from + i / 8] >> (i % 8) & 1;
        let (low, taken) = rhs.map_or((0, src_width), |(b, e)| (e, b - e + 1));
        let mut want = comb.clone();
        for i in end..=beg {
            let o = i - end;
            let new = o < taken && bit(src, low + o) == 1;
            want[i / 8] = want[i / 8] & !(1 << (i % 8)) | (new as u8) << (i % 8);
        }
        let got = Event::build(&stmt, &no_marks(), false)
            .unwrap()
            .run(&[0; 8], &comb);
        assert_eq!(got.comb, want, "{case:?}");
    }
}

/// Shapes the random events do not make do what the interpreter does.
#[test]
fn shapes_beyond_the_random_ones_keep_their_meaning() {
    type Parts = Vec<(Box<sir::Expression>, usize, usize)>;
    let concat = |elements: Parts, width| sir::Expression::Concatenation {
        elements,
        width,
        expr_context: ctx(width),
    };
    let part = |e: sir::Expression, n: usize, w: usize| (Box::new(e), n, w);
    let value = |x: u64, width: usize| sir::Expression::Value {
        value: Value::new(x, width, false),
        width,
        expr_context: ctx(width),
    };
    let binary = |x, op, y, width| sir::Expression::Binary {
        x: Box::new(x),
        op,
        y: Box::new(y),
        width,
        expr_context: ctx(width),
    };
    let put = |to: usize, w: usize, e: sir::Expression| {
        store(VarOffset::Comb(to as isize), w, None, e, None)
    };
    let bit = |off: usize, b: usize, w: usize| {
        let mut e = comb_var(off, w);
        if let sir::Expression::Variable { select, width, .. } = &mut e {
            (*select, *width) = (Some((b, b)), 1);
        }
        e
    };

    let none = concat(vec![part(comb_var(8, 1), 0, 1)], 0);
    let no_bits = vec![
        part(comb_var(0, 8), 1, 8),
        part(none, 1, 0),
        part(comb_var(16, 8), 1, 8),
    ];
    let sign = vec![part(comb_var(0, 1), 62, 1), part(comb_var(8, 66), 1, 66)];

    // The element read may be the one written.
    let own = sir::Expression::DynamicVariable {
        base_offset: VarOffset::Comb(64),
        stride: 24,
        element_native_bytes: 24,
        index_expr: Box::new(comb_var(0, 2)),
        num_elements: 4,
        select: Some((63, 0)),
        dynamic_select: None,
        width: 64,
        expr_context: ctx(64),
    };
    let own = vec![part(own, 1, 64), part(comb_var(8, 128), 1, 128)];

    let either = || binary(comb_var(0, 192), Op::BitOr, comb_var(24, 192), 192);
    let taken = |to: usize, w: usize, select, from| {
        let to = VarOffset::Comb(to as isize);
        store(to, w, select, either(), Some(from))
    };

    // Each row reads the bits the row before may have written.
    let tag = |off: usize, k: usize| binary(comb_var(off, 8), Op::Eq, value(k as u64, 8), 1);
    let rows = |first: usize| {
        let row = |i: usize| {
            let to = 8 + 2 * i;
            let set = |b: usize, e| {
                let dst = VarOffset::Comb(to as isize);
                store(dst, 5, Some((b, b)), e, None)
            };
            let both = binary(bit(to, 1, 5), Op::LogicAnd, bit(2, 0, 8), 1);
            [
                set(1, tag(first, i & 3)),
                set(3, tag(1, i & 3)),
                put(to + 1, 1, both),
            ]
        };
        (0..8).flat_map(row).collect::<Vec<_>>()
    };

    let mut decode = value(0, 1);
    for i in 0..80 {
        let mask = if i % 2 == 0 { 0x17f } else { 0x2ff };
        let some = binary(comb_var(0, 10), Op::BitAnd, value(mask, 10), 10);
        let hit = binary(some, Op::Eq, value((i * 13) & mask, 10), 1);
        decode = binary(decode, Op::LogicOr, hit, 1);
    }

    let shapes = [
        ("zero repeat", vec![put(64, 16, concat(no_bits, 16))]),
        ("sign repeat", vec![put(64, 128, concat(sign, 128))]),
        ("own element", vec![put(88, 192, concat(own, 192))]),
        ("narrow part", vec![taken(64, 26, None, (150, 125))]),
        ("wide part", vec![taken(64, 160, None, (170, 11))]),
        (
            "part of a part",
            vec![taken(64, 64, Some((40, 9)), (95, 64))],
        ),
        ("rows", rows(0)),
        ("rows over their tag", rows(22)),
        ("masked decode", vec![put(64, 1, decode)]),
    ];
    let mut r = Rng(0x9e37_79b9_7f4a_7c15);
    for (name, stmts) in shapes {
        let event = Event::build(&stmts, &no_marks(), false).expect(name);
        for round in 0..200 {
            let mut comb: Vec<u8> = (0..192).map(|_| r.below(256) as u8).collect();
            match name {
                // What a variable stores past its width is zero.
                "sign repeat" => {
                    comb[0] &= 1;
                    comb[16] &= 3;
                    comb[17..24].fill(0);
                }
                "own element" => comb[0] &= 3,
                "zero repeat" => comb[8] &= 1,
                "masked decode" => comb[1] &= 3,
                "rows" | "rows over their tag" => {
                    comb[0] &= 7;
                    comb[1] &= 7;
                    (8..24).step_by(2).for_each(|i| comb[i] &= 0x1f);
                }
                _ => {}
            }
            let want = interpret(&stmts, &[0; 8], &comb, false).1;
            let got = event.run(&[0; 8], &comb).comb;
            assert_eq!(got, want, "{name}, round {round}");
        }
    }
}

/// The value of a conditional expression may follow a loop's counter while
/// its unknown bits do not, though both are made in one branch.
#[test]
fn a_loop_makes_a_choice_of_its_counter_each_time() {
    // Bytes, each with its unknown bits after it: the counter, the
    // condition, the other value, and the results.
    let (counter, cond, other, out) = (0, 2, 4, 6);
    let choice = sir::Expression::Ternary {
        cond: Box::new(comb_var(cond, 8)),
        true_expr: Box::new(comb_var(counter, 8)),
        false_expr: Box::new(comb_var(other, 8)),
        width: 8,
        expr_context: ctx(8),
    };
    let to = sir::AssignDynamicStatement {
        dst_base: VarOffset::Comb(out as isize),
        dst_stride: 2,
        dst_num_elements: 4,
        dst_index_expr: comb_var(counter, 8),
        dst_width: 8,
        select: None,
        dynamic_select: None,
        rhs_select: None,
        expr: choice,
        dst_ff_current_base_offset: out as isize,
        comb_direct: false,
    };
    let stmts = [sir::Statement::For(Box::new(sir::ForStatement {
        var_offset: VarOffset::Comb(counter as isize),
        var_width: 8,
        var_native_bytes: 1,
        var_signed: false,
        range: sir::ForRange::Forward {
            start: sir::ForBound::Const(0, false),
            end: sir::ForBound::Const(4, false),
            inclusive: false,
            step: 1,
        },
        body: vec![sir::Statement::AssignDynamic(Box::new(to))],
        token: TokenRange::default(),
    }))];
    let event = Event::build(&stmts, &no_marks(), true).unwrap();
    for (c, x) in [(0, 0), (1, 0), (0, 1), (1, 6)] {
        let mut comb = vec![0u8; 16];
        comb[cond..out].copy_from_slice(&[c, x, 0x5a, 0x0f]);
        let want = interpret(&stmts, &[0; 8], &comb, true).1;
        assert_eq!(event.run(&[0; 8], &comb).comb, want, "{c} {x}");
    }
}

/// Random straight-line comb statements, merged into one list of values and
/// stores, leave the storage as the interpreter does.
#[test]
fn merged_code_keeps_its_meaning() {
    let first: u64 = std::env::var("VERYL_TEST_SEED").map_or(1, |s| s.parse().unwrap());
    std::thread::scope(|s| {
        for part in 0..8 {
            let seeds = first + part * 60..first + (part + 1) * 60;
            s.spawn(move || {
                for seed in seeds {
                    check_merged(seed, false);
                    check_merged(seed, true);
                }
            });
        }
    });
}

/// `stmts` writing comb storage alone, most of the branches under one of
/// `conds`, without what merged code never has.
fn comb_only(
    stmts: Vec<sir::Statement>,
    size: usize,
    conds: &[sir::Expression],
    r: &mut Rng,
) -> Vec<sir::Statement> {
    let mut out = Vec::new();
    for s in stmts {
        let mut inner = |b| comb_only(b, size, conds, r);
        out.push(match s {
            sir::Statement::Assign(a) => {
                let dst = VarOffset::Comb(a.dst.raw() % size as isize);
                sir::Statement::Assign(sir::AssignStatement { dst, ..a })
            }
            sir::Statement::If(x) => {
                let (true_side, false_side) = (inner(x.true_side), inner(x.false_side));
                let cond = conds.get(r.below(conds.len() + 1)).cloned().or(x.cond);
                sir::Statement::If(sir::IfStatement {
                    cond,
                    true_side,
                    false_side,
                })
            }
            sir::Statement::Case(mut x) => {
                for a in &mut x.arms {
                    a.body = inner(std::mem::take(&mut a.body));
                }
                x.default = inner(x.default);
                sir::Statement::Case(x)
            }
            sir::Statement::SequentialBlock(b) | sir::Statement::Gated(_, b) => {
                sir::Statement::SequentialBlock(inner(b))
            }
            _ => continue,
        });
    }
    out
}

fn check_merged(seed: u64, four: bool) {
    let (offs, size) = offsets(four);
    let mut g = Gen {
        r: Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15)),
        offs,
        size,
        four,
        written: 0,
        loops: 0,
        more: false,
        hot: (seed as usize % PLAIN, seed as usize % 3),
    };
    let conds = [g.cond(), g.cond()];
    let stmts = (0..14).map(|_| g.stmt(3)).collect();
    let mut stmts = comb_only(stmts, size, &conds, &mut g.r);
    stmts.retain(|s| convert(std::slice::from_ref(s), four).is_ok());
    let Ok(mut f) = convert(&stmts, four) else {
        return;
    };
    // Variables nothing reads after the statements.
    let dead: Vec<Loc> = (0..PLAIN)
        .filter(|_| g.r.below(4) == 0)
        .map(|k| Loc {
            ff: false,
            off: g.offs[k] as u32,
            nb: native_bytes(WIDTHS[k]) as u32,
        })
        .collect();
    f.finish(&dead);
    for _ in 0..3 {
        let (mut ff, mut comb) = (g.fill(2), g.fill(1));
        let mut want = interpret(&stmts, &ff, &comb, four).1;
        if !super::tests::run_native(&f, &mut ff, &mut comb) {
            return;
        }
        for d in &dead {
            let d = d.off as usize..(d.off + d.nb) as usize;
            want[d.clone()].fill(0);
            comb[d].fill(0);
        }
        assert!(comb == want, "seed {seed}: {stmts:#?}");
    }
}

/// What a merge computes under its condition may equal a value made before
/// it, and a store after it may take a value the merge made.
#[test]
fn merges_use_values_made_elsewhere() {
    let value = |x: u64, width: usize| sir::Expression::Value {
        value: Value::new(x, width, false),
        width,
        expr_context: ctx(width),
    };
    let element = |base: usize, index: usize| sir::Expression::DynamicVariable {
        base_offset: VarOffset::Comb(base as isize),
        stride: 8,
        element_native_bytes: 8,
        index_expr: Box::new(comb_var(index, 32)),
        num_elements: 5,
        select: None,
        dynamic_select: None,
        width: 64,
        expr_context: ctx(64),
    };
    let put = |to: usize, e| store(VarOffset::Comb(to as isize), 64, None, e, None);
    // Two indices, scalars, and two arrays of five words.
    let (i, j, p, q, d, y, z, a, b) = (0, 8, 16, 24, 32, 40, 48, 64, 104);
    let within = |true_side, false_side| {
        sir::Statement::If(sir::IfStatement {
            cond: Some(sir::Expression::Binary {
                x: Box::new(comb_var(i, 32)),
                op: Op::Less,
                y: Box::new(value(5, 32)),
                width: 1,
                expr_context: ctx(1),
            }),
            true_side,
            false_side,
        })
    };
    // An index out of range reads through zero, as `p` is set here.
    let bounded = |from: sir::Expression| {
        within(
            vec![put(p, comb_var(i, 32)), put(q, from)],
            vec![put(p, value(0, 64)), put(q, comb_var(d, 64))],
        )
    };
    let shapes = [
        ("a checked index", vec![bounded(element(a, i))], None),
        (
            "a load after a store",
            vec![
                put(y, element(a, i)),
                put(b, comb_var(z, 64)),
                bounded(element(b, j)),
            ],
            None,
        ),
        (
            "a later store",
            vec![
                put(a, comb_var(d, 64)),
                put(p, comb_var(d, 64)),
                within(vec![put(p, value(1, 64)), put(q, value(2, 64))], vec![]),
                put(y, element(a, j)),
                put(a, comb_var(p, 64)),
            ],
            Some(p),
        ),
    ];
    for (name, stmts, local) in shapes {
        let mut f = convert(&stmts, false).unwrap();
        let local = local.map(|off| Loc {
            ff: false,
            off: off as u32,
            nb: 8,
        });
        f.finish(local.as_slice());
        for (iv, jv) in [(3u8, 0u8), (7, 0), (0, 4), (9, 2)] {
            let mut comb: Vec<u8> = (0..144).collect();
            comb[..16].fill(0);
            (comb[i], comb[j]) = (iv, jv);
            let mut want = interpret(&stmts, &[0; 8], &comb, false).1;
            if !super::tests::run_native(&f, &mut [0; 8], &mut comb) {
                return;
            }
            if let Some(l) = local {
                want[l.off as usize..][..8].fill(0);
                comb[l.off as usize..][..8].fill(0);
            }
            assert_eq!(comb, want, "{name}, {iv} {jv}");
        }
    }
}

/// A window past the end of a register is not read, in a loop either, whose
/// code may be made ahead of it.
#[test]
fn a_loop_reads_no_window_out_of_range() {
    let (index, value, counter) = (0, 8, 16);
    let set = sir::Statement::Assign(sir::AssignStatement {
        dst: VarOffset::Ff(0),
        dst_width: 256,
        select: None,
        dynamic_select: Some(Box::new(sir::DynamicBitSelect {
            low_adjust: 0,
            row_elements: None,
            index_expr: Box::new(comb_var(index, 32)),
            elem_width: 4,
            window: 4,
            num_elements: 64,
            limit: None,
        })),
        rhs_select: None,
        expr: comb_var(value, 4),
        dst_ff_current_offset: 0,
        comb_direct: false,
        token: TokenRange::default(),
    });
    let stmts = [sir::Statement::For(Box::new(sir::ForStatement {
        var_offset: VarOffset::Comb(counter),
        var_width: 32,
        var_native_bytes: 4,
        var_signed: true,
        range: sir::ForRange::Forward {
            start: sir::ForBound::Const(0, true),
            end: sir::ForBound::Const(2, true),
            inclusive: false,
            step: 1,
        },
        body: vec![set],
        token: TokenRange::default(),
    }))];
    let event = Event::build(&stmts, &no_marks(), false).unwrap();
    for i in [3u32, 63, 64, 0xffff_fff0] {
        let mut comb = vec![0u8; 24];
        comb[..4].copy_from_slice(&i.to_le_bytes());
        comb[value] = 5;
        let ff = [0x77; 32];
        let want = interpret(&stmts, &ff, &comb, false).0;
        assert_eq!(event.run(&ff, &comb).ff, want, "{i:x}");
    }
}

/// A register copying an input, unknown bits and all, takes it from where
/// each instance does.
#[test]
fn a_shared_body_copies_an_input_with_unknown_bits() {
    let own = VarOffset::Comb(8);
    let of = Shared {
        inputs: vec![(own, false)],
        instances: [100, 200]
            .into_iter()
            .map(|i| Instance {
                first_gate: 0,
                ff: 0,
                comb: 0,
                inputs: vec![i],
            })
            .collect(),
    };
    let input = sir::Expression::Variable {
        var_offset: input_at(0),
        select: None,
        dynamic_select: None,
        width: 8,
        var_full_width: 8,
        expr_context: ctx(8),
    };
    let body = [store(VarOffset::Ff(0), 8, None, input, None)];
    let code = word_shared_event(&body, &of, None, true).unwrap();
    let (f, _keep) = place_words(&code, &[], &body).unwrap();
    for (k, at) in [100u8, 200].into_iter().enumerate() {
        let mut ff = vec![0u8; 8];
        let mut comb: Vec<u8> = (0..=255).collect();
        let mut log = WriteLogBuffer::with_capacity(4, 4);
        // SAFETY: the body addresses only the two buffers.
        unsafe {
            let to = &mut log as *mut _ as *mut u8;
            f.call(ff.as_ptr(), comb.as_mut_ptr(), to, k as isize);
        }
        ff_commit_from_log(&mut ff, &log);
        assert_eq!(ff[..2], [at, at + 1]);
    }
}

/// An operator's result extends as signed as its context says, on a side of
/// a condition and off it.
#[test]
fn a_result_keeps_the_sign_of_its_context() {
    let s = |width| sir::ExpressionContext {
        width,
        signed: true,
    };
    let var = |off: usize, w: usize| {
        let mut e = comb_var(off, w);
        if let sir::Expression::Variable { expr_context, .. } = &mut e {
            *expr_context = s(w);
        }
        e
    };
    let binary = |x, op, y, w| sir::Expression::Binary {
        x: Box::new(x),
        op,
        y: Box::new(y),
        width: w,
        expr_context: s(w),
    };
    // Unknown bits follow each value.
    let (cond, a, b, wide, out) = (0, 2, 4, 6, 10);
    for op in [
        Op::BitAnd,
        Op::BitXnor,
        Op::LogicShiftR,
        Op::Eq,
        Op::Less,
        Op::Mul,
    ] {
        let one = matches!(op, Op::Eq | Op::Less);
        let w = if one { 1 } else { 8 };
        let made = binary(var(a, 8), op, var(b, 8), w);
        let pick = sir::Expression::Ternary {
            cond: Box::new(comb_var(cond, 1)),
            true_expr: Box::new(made.clone()),
            false_expr: Box::new(var(b, 8)),
            width: 8,
            expr_context: s(8),
        };
        for e in [made, pick] {
            let sum = binary(e, Op::Add, var(wide, 16), 16);
            let stmts = [store(VarOffset::Comb(out), 16, None, sum, None)];
            for four in [false, true] {
                let event = Event::build(&stmts, &no_marks(), four).unwrap();
                for (c, x, y) in [(1u8, 0xfe, 0xfe), (0, 1, 0xfe), (1, 0xff, 0), (1, 0x80, 1)] {
                    let mut comb = vec![0u8; 16];
                    (comb[cond], comb[a], comb[b]) = (c, x, y);
                    let want = interpret(&stmts, &[0; 8], &comb, four).1;
                    let got = event.run(&[0; 8], &comb).comb;
                    assert_eq!(got, want, "{op:?} {c} {x:x} {y:x} {four}");
                }
            }
        }
    }
}

/// A runtime index within a runtime index is converted once at each level.
#[test]
fn nested_runtime_indices_do_not_double_the_code() {
    let size = |depth: usize| {
        let mut e = comb_var(0, 8);
        for _ in 0..depth {
            e = sir::Expression::Variable {
                var_offset: VarOffset::Comb(8),
                select: None,
                dynamic_select: Some(Box::new(sir::DynamicBitSelect {
                    low_adjust: 0,
                    row_elements: None,
                    index_expr: Box::new(e),
                    elem_width: 10,
                    window: 10,
                    num_elements: 53,
                    limit: None,
                })),
                width: 10,
                var_full_width: 530,
                expr_context: ctx(10),
            };
        }
        let stmts = [store(VarOffset::Comb(80), 10, None, e, None)];
        convert(&stmts, false).unwrap().vals.len()
    };
    let (few, many) = (size(4), size(12));
    assert!(many < 4 * few, "{few} values, then {many}");
}
