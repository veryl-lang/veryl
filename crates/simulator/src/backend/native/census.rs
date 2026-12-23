//! Diagnostic census of the statement and expression kinds a cell or event
//! is made of (`VERYL_LIR_CENSUS=<file>`), to size what a lowering must
//! cover.

use crate::ir::{ProtoExpression, ProtoStatement};
use std::collections::BTreeMap;

pub type Census = BTreeMap<String, usize>;

fn add(c: &mut Census, k: impl Into<String>) {
    *c.entry(k.into()).or_default() += 1;
}

fn wide(w: usize) -> &'static str {
    if w <= 64 {
        "n"
    } else if w <= 128 {
        "w128"
    } else {
        "wide"
    }
}

pub fn expr(c: &mut Census, e: &ProtoExpression) {
    match e {
        ProtoExpression::Resize { x, width, .. } => {
            add(c, format!("e.resize.{}", wide(*width)));
            expr(c, x);
        }
        ProtoExpression::Variable {
            select,
            dynamic_select,
            width,
            var_full_width,
            ..
        } => {
            let s = if dynamic_select.is_some() {
                "dynsel"
            } else if select.is_some() {
                "sel"
            } else {
                "full"
            };
            add(
                c,
                format!("e.var.{s}.{}.of.{}", wide(*width), wide(*var_full_width)),
            );
            if let Some(d) = dynamic_select {
                expr(c, &d.index_expr);
            }
        }
        ProtoExpression::Value { width, .. } => add(c, format!("e.const.{}", wide(*width))),
        ProtoExpression::Unary { op, x, width, .. } => {
            add(c, format!("e.un.{op:?}.{}", wide(*width)));
            expr(c, x);
        }
        ProtoExpression::Binary {
            x, op, y, width, ..
        } => {
            add(c, format!("e.bin.{op:?}.{}", wide(*width)));
            expr(c, x);
            expr(c, y);
        }
        ProtoExpression::Concatenation {
            elements, width, ..
        } => {
            add(c, format!("e.concat.{}", wide(*width)));
            for (x, _, _) in elements {
                expr(c, x);
            }
        }
        ProtoExpression::Ternary {
            cond,
            true_expr,
            false_expr,
            width,
            ..
        } => {
            add(c, format!("e.ternary.{}", wide(*width)));
            expr(c, cond);
            expr(c, true_expr);
            expr(c, false_expr);
        }
        ProtoExpression::DynamicVariable {
            index_expr, width, ..
        } => {
            add(c, format!("e.dynvar.{}", wide(*width)));
            expr(c, index_expr);
        }
        ProtoExpression::StringBytes { .. } | ProtoExpression::String { .. } => add(c, "e.string"),
        ProtoExpression::HierVariable(_) => add(c, "e.hier"),
    }
}

pub fn stmt(c: &mut Census, s: &ProtoStatement) {
    match s {
        ProtoStatement::Assign(a) => {
            let sel = if a.dynamic_select.is_some() {
                "dynsel"
            } else if a.select.is_some() {
                "sel"
            } else {
                "full"
            };
            let kind = if a.dst.is_ff() && !a.comb_direct {
                "ff"
            } else {
                "comb"
            };
            add(c, format!("s.assign.{kind}.{sel}.{}", wide(a.dst_width)));
            expr(c, &a.expr);
        }
        ProtoStatement::AssignDynamic(a) => {
            add(c, format!("s.assigndyn.{}", wide(a.dst_width)));
            expr(c, &a.dst_index_expr);
            expr(c, &a.expr);
        }
        ProtoStatement::If(x) => {
            add(c, "s.if");
            if let Some(e) = &x.cond {
                expr(c, e);
            }
            x.true_side
                .iter()
                .chain(&x.false_side)
                .for_each(|s| stmt(c, s));
        }
        ProtoStatement::Case(x) => {
            add(c, format!("s.case.arms{}", x.arms.len().min(16)));
            for a in &x.arms {
                expr(c, &a.cond);
                a.body.iter().for_each(|s| stmt(c, s));
            }
            x.default.iter().for_each(|s| stmt(c, s));
        }
        ProtoStatement::For(x) => {
            add(c, "s.for");
            x.body.iter().for_each(|s| stmt(c, s));
        }
        ProtoStatement::Break => add(c, "s.break"),
        ProtoStatement::SystemFunctionCall(_) => add(c, "s.sysfn"),
        ProtoStatement::CompiledBlock(_) => add(c, "s.compiledblock"),
        ProtoStatement::SequentialBlock(b) => {
            add(c, "s.seq");
            b.iter().for_each(|s| stmt(c, s));
        }
        ProtoStatement::TbMethodCall { .. } => add(c, "s.tb"),
        ProtoStatement::HierAssign(_) => add(c, "s.hierassign"),
        ProtoStatement::HierEvents(h) => {
            add(c, "s.hierevents");
            h.stmts.iter().for_each(|s| stmt(c, s));
        }
    }
}

/// Appends `tag` and the census of `stmts` as one line to the census file.
pub fn record(tag: &str, stmts: &[ProtoStatement]) {
    let Ok(path) = std::env::var("VERYL_LIR_CENSUS") else {
        return;
    };
    let mut c = Census::new();
    stmts.iter().for_each(|s| stmt(&mut c, s));
    let body: Vec<String> = c.iter().map(|(k, v)| format!("{k}={v}")).collect();
    let line = format!("{tag} {}\n", body.join(" "));
    use std::io::Write;
    if let Ok(mut f) = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)
    {
        let _ = f.write_all(line.as_bytes());
    }
}
