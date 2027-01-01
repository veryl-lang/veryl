//! If-conversion of branch diamonds and switches whose arms only compute
//! and store to fixed state locations: every arm runs, `select`s pick the
//! values, and one store per location follows.

use super::runs;
use super::wir::{Bin, Block, Cfg, Cond, Def, Edge, Func, Inst, Op, Ty, Value};
use crate::HashSet;

const MAX_ARMS: usize = 8;
const MAX_INSTS: usize = 48;
const MAX_LOCS: usize = 4;
/// What a mispredicted branch costs, in instructions.
const MISPREDICT: f64 = 50.0;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct LocKey {
    base: Value,
    off: i32,
    bytes: u8,
}

impl LocKey {
    fn overlaps(&self, o: &LocKey) -> bool {
        self.base == o.base
            && self.off < o.off + o.bytes as i32
            && o.off < self.off + self.bytes as i32
    }
}

struct Arm {
    block: Option<Block>,
    /// Instructions moved into the head (all but stores and the jump).
    body: Vec<Inst>,
    stores: Vec<(LocKey, Value)>,
    args: Vec<Value>,
}

/// Converts what it can, leaving the branches that `runs` shows to be worth
/// it.
pub fn run(func: &mut Func, runs: Option<&[u64]>) {
    for _ in 0..4 {
        let cfg = Cfg::new(func);
        let mut touched: HashSet<Block> = HashSet::default();
        let mut gone: HashSet<Block> = HashSet::default();
        for h in func.blocks().to_vec() {
            // A block taken out is touched as well.
            if touched.contains(&h) {
                continue;
            }
            if let Some((join, arms)) = convert(func, &cfg, h, &touched, runs) {
                touched.extend([h, join]);
                touched.extend(&arms);
                gone.extend(arms);
            }
        }
        // All at once: each removal goes over every block.
        func.remove(&gone);
        if touched.is_empty() {
            break;
        }
    }
}

fn safe_base(func: &Func, v: Value) -> bool {
    matches!(func.def(v), Def::Param(b, _) if b == func.entry())
}

/// An arm block's contents, if it can run unconditionally.
fn scan_arm(func: &Func, cfg: &Cfg, head: Block, x: Block) -> Option<(Arm, Block)> {
    if x == head || !func.params(x).is_empty() || cfg.preds(x).iter().any(|&p| p != head) {
        return None;
    }
    let (&term, insts) = func.insts(x).split_last()?;
    let Op::Jump(Edge { to: join, args }) = func.op(term) else {
        return None;
    };
    let mut body = Vec::new();
    let mut stores: Vec<(LocKey, Value)> = Vec::new();
    for &i in insts {
        match *func.op(i) {
            Op::Store {
                bytes,
                val,
                base,
                off,
            } => {
                let key = LocKey { base, off, bytes };
                if !safe_base(func, base) || stores.iter().any(|s| s.0 == key) {
                    return None;
                }
                stores.push((key, val));
            }
            Op::Load {
                bytes, base, off, ..
            } => {
                let key = LocKey { base, off, bytes };
                // A load after a store to the same bytes would see the arm's
                // own write, which hoisting the stores past it would lose.
                if !safe_base(func, base)
                    || stores
                        .iter()
                        .any(|(k, _)| k.base != base || k.overlaps(&key))
                {
                    return None;
                }
                body.push(i);
            }
            // Slower than the branch it would save.
            Op::Bin(Bin::Udiv, ..) => return None,
            Op::Const(_) | Op::Bin(..) | Op::Cmp(..) | Op::Select(..) => body.push(i),
            Op::Un(op, _) if !matches!(op, super::Un::Popcnt | super::Un::Ctz) => body.push(i),
            _ => return None,
        }
    }
    Some((
        Arm {
            block: Some(x),
            body,
            stores,
            args: args.clone(),
        },
        *join,
    ))
}

/// Whether the branch ending `head` goes one way often enough that running
/// every arm would cost more than guessing.
fn predicted<'a>(runs: &[u64], head: Block, arms: impl Iterator<Item = &'a Arm>) -> bool {
    let all = runs::of(runs, head) as f64;
    if all == 0.0 {
        return false;
    }
    let (mut wasted, mut most, mut seen) = (0.0, 0.0f64, 0.0);
    for arm in arms {
        let Some(b) = arm.block else { continue };
        let part = (runs::of(runs, b) as f64 / all).min(1.0);
        wasted += (1.0 - part) * (arm.body.len() + arm.stores.len() + arm.args.len()) as f64;
        most = most.max(part);
        seen += part;
    }
    // The rest went straight to the join.
    let most = most.max(1.0 - seen);
    wasted > 1.0 + MISPREDICT * (1.0 - most)
}

/// Converts the branch ending `head`; returns the join, and the arm blocks for
/// the caller to take out.
fn convert(
    func: &mut Func,
    cfg: &Cfg,
    head: Block,
    touched: &HashSet<Block>,
    runs: Option<&[u64]>,
) -> Option<(Block, Vec<Block>)> {
    let term = *func.insts(head).last()?;
    // (target, equality indices selecting it; None = the fallback arm)
    let mut edges: Vec<(Edge, Option<Vec<u64>>)> = Vec::new();
    let (cond, is_table) = match func.op(term) {
        Op::Br(c, es) => {
            edges.push((es[1].clone(), None));
            edges.push((es[0].clone(), Some(vec![])));
            (*c, false)
        }
        Op::Table(idx, es) => {
            if es.iter().any(|e| !e.args.is_empty()) {
                return None;
            }
            let (default, es) = es.split_first()?;
            edges.push((default.clone(), None));
            let mut by: Vec<(&Edge, Vec<u64>)> = Vec::new();
            for (k, e) in (0..).zip(es) {
                if e.to == default.to {
                    continue;
                }
                match by.iter_mut().find(|b| b.0.to == e.to) {
                    Some(b) => b.1.push(k),
                    None => by.push((e, vec![k])),
                }
            }
            edges.extend(by.into_iter().map(|(e, ks)| (e.clone(), Some(ks))));
            (*idx, true)
        }
        _ => return None,
    };
    if edges.len() < 2 || edges.len() > MAX_ARMS {
        return None;
    }
    // Each edge either enters an arm block or goes straight to the join.
    let mut arms: Vec<(Arm, Option<Vec<u64>>)> = Vec::new();
    let mut join: Option<Block> = None;
    let mut direct: Vec<(Edge, Option<Vec<u64>>)> = Vec::new();
    for (e, sel) in edges {
        if touched.contains(&e.to) {
            return None;
        }
        match scan_arm(func, cfg, head, e.to) {
            Some((arm, j)) if e.args.is_empty() => {
                if join.is_some_and(|k| k != j) {
                    return None;
                }
                join = Some(j);
                arms.push((arm, sel));
            }
            _ => direct.push((e, sel)),
        }
    }
    let join = join?;
    if join == head || touched.contains(&join) {
        return None;
    }
    for (e, sel) in direct {
        if e.to != join {
            return None;
        }
        arms.push((
            Arm {
                block: None,
                body: vec![],
                stores: vec![],
                args: e.args,
            },
            sel,
        ));
    }
    // Keep the fallback arm first.
    arms.sort_by_key(|(_, s)| s.is_some());
    if arms[0].1.is_some() || arms.iter().filter(|a| a.1.is_none()).count() != 1 {
        return None;
    }
    if arms.iter().map(|a| a.0.body.len()).sum::<usize>() > MAX_INSTS {
        return None;
    }
    let nparams = func.params(join).len();
    if arms.iter().any(|a| a.0.args.len() != nparams) {
        return None;
    }
    let mut locs: Vec<(LocKey, Ty)> = Vec::new();
    for (arm, _) in &arms {
        for &(k, v) in &arm.stores {
            let t = func.ty(v);
            match locs.iter().find(|l| l.0.base == k.base && l.0.off == k.off) {
                Some(l) if *l != (k, t) => return None,
                Some(_) => {}
                None => locs.push((k, t)),
            }
        }
    }
    if locs.len() > MAX_LOCS {
        return None;
    }
    // The fourth argument leads to the marks of what changed.  A cell
    // writes them only when its outputs changed, which most runs do not, so
    // that branch stays a branch.
    let marks = func.params(func.entry()).get(3).copied();
    if locs.iter().any(|l| Some(l.0.base) == marks) {
        return None;
    }
    for i in 0..locs.len() {
        if locs[..i].iter().any(|l| l.0.overlaps(&locs[i].0)) {
            return None;
        }
    }

    if runs.is_some_and(|n| predicted(n, head, arms.iter().map(|a| &a.0))) {
        return None;
    }

    // Rewrite: hoist every arm, then select and store.
    func.pop(head);
    for (arm, _) in &arms {
        for &i in &arm.body {
            func.move_to(i, head);
        }
    }
    let make = |func: &mut Func, op: Op, ty: Ty| {
        let i = func.push(head, op, Some(ty));
        func.result(i)
    };
    let cond_ty = func.ty(cond);
    let mut conds: Vec<Option<Value>> = Vec::new();
    for (_, sel) in &arms {
        conds.push(match sel {
            None => None,
            Some(_) if !is_table => Some(cond),
            Some(ks) => {
                let mut c: Option<Value> = None;
                for &k in ks {
                    let kv = make(func, Op::Const(k), cond_ty);
                    let e = make(func, Op::Cmp(Cond::Eq, cond, kv), Ty::I8);
                    c = Some(match c {
                        None => e,
                        Some(p) => make(func, Op::Bin(Bin::Or, p, e), Ty::I8),
                    });
                }
                c
            }
        });
    }
    let pick = |func: &mut Func, vals: &[Value]| -> Value {
        let mut v = vals[0];
        for k in 1..vals.len() {
            if vals[k] != v {
                let t = func.ty(v);
                v = make(func, Op::Select(conds[k].unwrap(), vals[k], v), t);
            }
        }
        v
    };
    // Every old-value load comes before every store.
    let mut picked: Vec<Value> = Vec::new();
    for &(k, t) in &locs {
        let mut old: Option<Value> = None;
        let mut vals = Vec::new();
        for (arm, _) in &arms {
            vals.push(match arm.stores.iter().find(|s| s.0 == k) {
                Some(s) => s.1,
                None => *old.get_or_insert_with(|| {
                    let load = Op::Load {
                        bytes: k.bytes,
                        signed: false,
                        base: k.base,
                        off: k.off,
                    };
                    make(func, load, t)
                }),
            });
        }
        picked.push(pick(func, &vals));
    }
    let mut args: Vec<Value> = Vec::new();
    for p in 0..nparams {
        let vals: Vec<Value> = arms.iter().map(|(a, _)| a.args[p]).collect();
        args.push(pick(func, &vals));
    }
    for (&(k, _), &val) in locs.iter().zip(&picked) {
        let store = Op::Store {
            bytes: k.bytes,
            val,
            base: k.base,
            off: k.off,
        };
        func.push(head, store, None);
    }
    func.push(head, Op::Jump(Edge { to: join, args }), None);
    Some((join, arms.iter().filter_map(|(arm, _)| arm.block).collect()))
}
