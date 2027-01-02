//! Work on consecutive words done in vector registers.
//!
//! Two things start a pack: a run of eight-byte stores to consecutive
//! places, and a branch on whether any of several words is nonzero. Their
//! operands are followed lane by lane while the lanes agree on what they
//! are: words lying side by side in memory, constants, one scalar, or the
//! same operation on lanes that agree in turn. Whatever does not agree is
//! gathered from integer registers. What only packs used then falls away.
//!
//! Vector registers hold nothing the integer allocator knows of. They are a
//! cache of lane tuples, emptied where a loop may make the values anew, and a
//! tuple that falls out is made again: `Places` knows which words of memory
//! still hold it.

use super::*;

#[cfg(test)]
thread_local! {
    static MADE: std::cell::Cell<[usize; 2]> = const { std::cell::Cell::new([0; 2]) };
}

/// Vector stores and tests made by this thread so far.
#[cfg(test)]
pub fn made() -> [usize; 2] {
    MADE.with(std::cell::Cell::get)
}

/// Lanes are gathered where an expression reaches this many operations.
const MAX_NODES: usize = 48;
/// Vector registers a tree may take at once, which leaves some of the
/// sixteen to what goes on around it.
const MAX_REGS: usize = 12;

#[derive(Debug)]
pub(super) enum Node {
    /// The lanes from `base + disp` on.
    Load(Value, i32),
    Const(Vec<u64>),
    Splat(Value),
    /// The lanes, from integer registers.
    Gather,
    Bit(Bin, Box<Tree>, Box<Tree>),
    /// By a constant, left or logically right.
    Shift(Bin, Box<Tree>, u8),
    /// The first where the scalar is nonzero, else the second.
    Select(Value, Box<Tree>, Box<Tree>),
}

/// An expression and the values its lanes are.
#[derive(Debug)]
pub(super) struct Tree {
    pub(super) lanes: Vec<Value>,
    pub(super) node: Node,
}

pub struct Pack {
    /// One for a store; for a test, all it reads as vectors.
    pub(super) trees: Vec<Tree>,
    /// Words a test reads from integer registers.
    pub(super) rest: Vec<Value>,
    is_test: bool,
    /// Everything read from integer registers.
    pub uses: Vec<Value>,
}

impl Pack {
    /// The words a store writes.
    pub fn lanes(&self) -> usize {
        self.trees[0].lanes.len()
    }
}

/// Which value each word at a fixed offset from an entry parameter holds,
/// and which store put it there, zero for what was found there.
#[derive(Default)]
struct Places {
    of: HashMap<Value, Words>,
    /// What each change since the start replaced, to go back to what a block
    /// left once the blocks it dominates are done.
    log: Vec<Was>,
}

type Words = HashMap<i32, (Value, u32)>;

enum Was {
    Word(Value, i32, Option<(Value, u32)>),
    Base(Value, Words),
    All(HashMap<Value, Words>),
}

impl Places {
    fn set(&mut self, base: Value, disp: i32, to: Option<(Value, u32)>) {
        let words = self.of.entry(base).or_default();
        let was = match to {
            Some(x) => words.insert(disp, x),
            None => words.remove(&disp),
        };
        if was != to {
            self.log.push(Was::Word(base, disp, was));
        }
    }

    fn forget_base(&mut self, base: Value) {
        if let Some(words) = self.of.remove(&base) {
            self.log.push(Was::Base(base, words));
        }
    }

    fn forget_all(&mut self) {
        self.log.push(Was::All(std::mem::take(&mut self.of)));
    }

    /// Takes back every change after the first `n`.
    fn back_to(&mut self, n: usize) {
        for was in self.log.drain(n..).rev() {
            match was {
                Was::Word(base, disp, x) => {
                    let words = self.of.entry(base).or_default();
                    match x {
                        Some(x) => words.insert(disp, x),
                        None => words.remove(&disp),
                    };
                }
                Was::Base(base, words) => {
                    self.of.insert(base, words);
                }
                Was::All(of) => self.of = of,
            }
        }
    }

    /// Whether `lanes` lie from `base + disp` on, by one store: a load of
    /// what several stores wrote waits for all of them to leave the core.
    fn hold(&self, base: Value, disp: i32, lanes: &[Value]) -> bool {
        let Some(first) = self.at(base, disp) else {
            return false;
        };
        (0..).zip(lanes).all(|(j, &v)| {
            disp.checked_add(8 * j)
                .is_some_and(|d| self.at(base, d) == Some((v, first.1)))
        })
    }

    fn at(&self, base: Value, disp: i32) -> Option<(Value, u32)> {
        self.of.get(&base)?.get(&disp).copied()
    }

    /// Forgets what a write may reach.
    fn hit(&mut self, region: Region, at: Option<(Value, i32, i32)>) {
        match (at, region) {
            (Some((base, o, w)), _) => {
                if self.of.contains_key(&base) {
                    for d in o - 7..o + w {
                        self.set(base, d, None);
                    }
                }
            }
            (None, Region::Param(p)) => self.forget_base(p),
            (None, Region::Other) => {}
            _ => self.forget_all(),
        }
    }
}

struct Run {
    base: Value,
    start: i32,
    stores: Vec<(Inst, Value)>,
}

impl Run {
    fn end(&self) -> i64 {
        self.start as i64 + 8 * self.stores.len() as i64
    }
}

/// What a pack stands for.
struct Made {
    root: Inst,
    /// The stores it does besides its own.
    others: Vec<Inst>,
    disp: i32,
    pack: Pack,
}

/// Walking the function: the packs found, and where values were ever seen.
#[derive(Default)]
struct Finder {
    made: Vec<Made>,
    seen: HashMap<Value, Vec<(Value, i32)>>,
    stores: u32,
    uses: IdMap<Value, u32>,
}

impl Compiler<'_, Machine> {
    pub(super) fn pack(&mut self) {
        let f = self.f;
        let mut fd = Finder {
            uses: self.use_counts(),
            ..Default::default()
        };
        let cfg = Cfg::new(f);
        let mut at = Places::default();
        let mut stack: Vec<(Block, Option<usize>)> = vec![(f.entry(), None)];
        while let Some((b, before)) = stack.pop() {
            if let Some(n) = before {
                at.back_to(n);
                continue;
            }
            stack.push((b, Some(at.log.len())));
            stack.extend(cfg.children(b).iter().map(|&k| (k, None)));
            if let Some(d) = cfg.idom(b) {
                self.between(&cfg, d, b, &mut at);
            }
            self.pack_block(b, &mut at, &mut fd);
        }
        self.choose(&mut fd);
        for m in fd.made {
            #[cfg(test)]
            MADE.with(|n| {
                let mut k = n.get();
                k[self.addr.contains_key(&m.root) as usize ^ 1] += 1;
                n.set(k);
            });
            if let Some(a) = self.addr.get_mut(&m.root) {
                a.2 = m.disp;
            }
            self.absorbed.extend(m.others);
            self.own.packs.insert(m.root, m.pack);
        }
    }

    /// Forgets of `t`, as of the end of `d`, what does not hold on entry to
    /// `b`, whose immediate dominator is `d`.
    fn between(&self, cfg: &Cfg, d: Block, b: Block, t: &mut Places) {
        let mut seen: HashSet<Block> = HashSet::default();
        let mut stack: Vec<Block> = cfg.preds(b).to_vec();
        while let Some(x) = stack.pop() {
            if x == d || !seen.insert(x) {
                continue;
            }
            if seen.len() > 256 {
                return t.forget_all();
            }
            for &i in self.live.get(&x).into_iter().flatten() {
                self.forget(t, i);
            }
            stack.extend(cfg.preds(x));
        }
    }

    fn forget(&self, t: &mut Places, i: Inst) {
        match *self.f.op(i) {
            Op::Store { bytes, .. } => {
                let (r, at) = self.target(i, bytes as i32);
                t.hit(r, at);
            }
            Op::Call(_, Changes::Param(n)) => {
                t.forget_base(self.f.params(self.blocks[0])[n]);
            }
            Op::Call(_, Changes::Any) => t.forget_all(),
            _ => {}
        }
    }

    fn pack_block(&self, b: Block, at: &mut Places, fd: &mut Finder) {
        let f = self.f;
        let mut run: Option<Run> = None;
        for &i in self.live.get(&b).into_iter().flatten() {
            let word = self.word(i);
            let store = word.filter(|_| f.op(i).is_store());
            let grows = match (&run, store) {
                (None, _) => true,
                (Some(r), Some((base, disp, _))) => base == r.base && disp as i64 == r.end(),
                // The run's stores sink past what lies between them.
                (Some(r), None) => match *f.op(i) {
                    Op::Load { bytes, .. } => match self.target(i, bytes as i32) {
                        (_, Some((base, o, w))) => {
                            base != r.base
                                || o as i64 >= r.end()
                                || o as i64 + w as i64 <= r.start as i64
                        }
                        (Region::Param(p), None) => p != r.base,
                        (Region::Other, None) => true,
                        _ => false,
                    },
                    Op::Store { .. } | Op::Call(..) | Op::Br(..) => false,
                    _ => true,
                },
            };
            if !grows && let Some(r) = run.take() {
                self.pack_stores(r, at, fd);
            }
            match (store, word) {
                (Some((base, disp, v)), _) => {
                    run.get_or_insert(Run {
                        base,
                        start: disp,
                        stores: Vec::new(),
                    })
                    .stores
                    .push((i, v));
                }
                (None, Some((base, disp, v))) => Self::note(at, fd, base, disp, v, 0),
                _ => self.forget(at, i),
            }
            if let Op::Br(v, _) = *f.op(i) {
                self.pack_test(i, self.rv(v), at, fd);
            }
        }
        if let Some(r) = run {
            self.pack_stores(r, at, fd);
        }
    }

    fn note(at: &mut Places, fd: &mut Finder, base: Value, disp: i32, v: Value, by: u32) {
        // A load does not change who wrote what it reads.
        if by != 0 || at.at(base, disp).is_none_or(|e| e.0 != v) {
            at.set(base, disp, Some((v, by)));
        }
        let s = fd.seen.entry(v).or_default();
        if !s.contains(&(base, disp)) {
            s.push((base, disp));
        }
    }

    /// The word a load or store moves at a fixed offset from a parameter.
    fn word(&self, i: Inst) -> Option<(Value, i32, Value)> {
        let f = self.f;
        let v = match *f.op(i) {
            Op::Store { bytes: 8, val, .. } if !self.own.rmw.contains_key(&i) => val,
            Op::Load { bytes: 8, .. } => f.result(i),
            _ => return None,
        };
        let &(base, None, disp) = self.addr.get(&i)? else {
            return None;
        };
        self.is_param(base).then(|| (base, disp, self.rv(v)))
    }

    fn pack_stores(&self, r: Run, at: &mut Places, fd: &mut Finder) {
        let mut j = 0;
        while j < r.stores.len() {
            let left = &r.stores[j..];
            let tree = self.widest(left.len(), |k| left[k].1, at, fd);
            let n = tree.as_ref().map_or(1, |t| t.lanes.len());
            fd.stores += 1;
            for (k, &(i, v)) in left[..n].iter().enumerate() {
                let disp = r.start + 8 * (j + k) as i32;
                self.forget(at, i);
                Self::note(at, fd, r.base, disp, v, fd.stores);
            }
            if let Some(tree) = tree {
                fd.made.push(Made {
                    root: left[n - 1].0,
                    others: left[..n - 1].iter().map(|s| s.0).collect(),
                    disp: r.start + 8 * j as i32,
                    pack: Pack::new(vec![tree], vec![], Some(r.base)),
                });
            }
            j += n;
        }
    }

    /// A branch on `v`, the `or` of words, being nonzero.
    fn pack_test(&self, i: Inst, v: Value, at: &Places, fd: &mut Finder) {
        let f = self.f;
        let mut words = Vec::new();
        let mut stack = vec![v];
        while let Some(v) = stack.pop() {
            if fd.uses.get(&v) == Some(&1)
                && !self.consts.contains_key(&v)
                && let Some(d) = self.def_of(v)
                && let Op::Bin(Bin::Or, x, y) = *f.op(d)
                && f.ty(v) == Ty::I64
            {
                stack.extend([self.rv(y), self.rv(x)]);
            } else {
                words.push(v);
            }
        }
        let (mut trees, mut rest) = (Vec::new(), Vec::new());
        let mut j = 0;
        while words.len() > 1 && j < words.len() {
            match self.widest(words.len() - j, |k| words[j + k], at, fd) {
                Some(t) => {
                    j += t.lanes.len();
                    trees.push(t);
                }
                None => {
                    rest.push(words[j]);
                    j += 1;
                }
            }
        }
        if !trees.is_empty() {
            fd.made.push(Made {
                root: i,
                others: vec![],
                disp: 0,
                pack: Pack::new(trees, rest, None),
            });
        }
    }

    /// The next four lanes of `left`, or two, whichever agree throughout;
    /// failing both, four that agree in part.
    fn widest(
        &self,
        left: usize,
        lane: impl Fn(usize) -> Value,
        at: &Places,
        fd: &Finder,
    ) -> Option<Tree> {
        let mut partly = None;
        for n in [4, 2] {
            if left < n {
                continue;
            }
            let mut nodes = 0;
            let t = self.tree((0..n).map(&lane).collect(), at, fd, &mut nodes);
            if !t.gathers() {
                return Some(t);
            }
            if !matches!(t.node, Node::Gather) {
                partly.get_or_insert(t);
            }
        }
        partly
    }

    fn tree(&self, lanes: Vec<Value>, at: &Places, fd: &Finder, nodes: &mut usize) -> Tree {
        *nodes += 1;
        let node = if *nodes > MAX_NODES {
            None
        } else {
            self.node(&lanes, at, fd, nodes)
        };
        Tree {
            node: node.unwrap_or(Node::Gather),
            lanes,
        }
    }

    fn node(&self, lanes: &[Value], at: &Places, fd: &Finder, nodes: &mut usize) -> Option<Node> {
        let f = self.f;
        let consts: Vec<Option<u64>> = lanes.iter().map(|v| self.consts.get(v).copied()).collect();
        if consts.iter().all(Option::is_some) {
            return Some(Node::Const(consts.into_iter().flatten().collect()));
        }
        if lanes.iter().all(|v| *v == lanes[0]) {
            return Some(Node::Splat(lanes[0]));
        }
        for &(base, disp) in fd.seen.get(&lanes[0]).into_iter().flatten() {
            if at.hold(base, disp, lanes) {
                return Some(Node::Load(base, disp));
            }
        }
        let data: Vec<Option<&Op>> = lanes
            .iter()
            .zip(&consts)
            .map(|(&v, k)| {
                let d = self.def_of(v).filter(|_| k.is_none())?;
                Some(f.op(d))
            })
            .collect();
        // With a constant, a lane without the operation is one that it
        // leaves alone.
        for (op, none) in [(Bin::And, !0u64), (Bin::Or, 0), (Bin::Xor, 0)] {
            let ks: Vec<Option<(Value, u64)>> = data
                .iter()
                .map(|d| match d {
                    Some(Op::Bin(o, a, b)) if *o == op => {
                        let (a, b) = (self.rv(*a), self.rv(*b));
                        match (self.consts.get(&a), self.consts.get(&b)) {
                            (_, Some(&k)) => Some((a, k)),
                            (Some(&k), _) => Some((b, k)),
                            _ => None,
                        }
                    }
                    _ => None,
                })
                .collect();
            if ks.iter().any(Option::is_some) {
                let (xs, ks): (Vec<Value>, Vec<u64>) = ks
                    .iter()
                    .zip(lanes)
                    .map(|(k, &v)| k.unwrap_or((v, none)))
                    .unzip();
                let x = self.tree(xs, at, fd, nodes);
                // The lanes of a constant have no value of their own.
                let k = Tree {
                    lanes: vec![],
                    node: Node::Const(ks),
                };
                return Some(Node::Bit(op, Box::new(x), Box::new(k)));
            }
        }
        match *data[0]? {
            Op::Bin(op, ..) => {
                let (xs, ys): (Vec<Value>, Vec<Value>) = data
                    .iter()
                    .map(|d| match d {
                        Some(Op::Bin(o, a, b)) if *o == op => Some((self.rv(*a), self.rv(*b))),
                        _ => None,
                    })
                    .collect::<Option<Vec<_>>>()?
                    .into_iter()
                    .unzip();
                match op {
                    Bin::And | Bin::Or | Bin::Xor => {}
                    Bin::Shl | Bin::Shr if lanes.iter().all(|&v| f.ty(v) == Ty::I64) => {
                        let k = *self.consts.get(&ys[0])?;
                        if k > 63 || ys.iter().any(|y| self.consts.get(y) != Some(&k)) {
                            return None;
                        }
                        let x = self.tree(xs, at, fd, nodes);
                        return Some(Node::Shift(op, Box::new(x), k as u8));
                    }
                    _ => return None,
                }
                let x = self.tree(xs, at, fd, nodes);
                let y = self.tree(ys, at, fd, nodes);
                // The operand memory can supply goes second.
                let (x, y) = match (&x.node, &y.node) {
                    (Node::Load(..), n) if !matches!(n, Node::Load(..)) => (y, x),
                    _ => (x, y),
                };
                Some(Node::Bit(op, Box::new(x), Box::new(y)))
            }
            Op::Select(c, ..) => {
                let c = self.rv(c);
                if self.consts.contains_key(&c) {
                    return None;
                }
                let (xs, ys): (Vec<Value>, Vec<Value>) = data
                    .iter()
                    .map(|d| match d {
                        Some(Op::Select(o, a, b)) if self.rv(*o) == c => {
                            Some((self.rv(*a), self.rv(*b)))
                        }
                        _ => None,
                    })
                    .collect::<Option<Vec<_>>>()?
                    .into_iter()
                    .unzip();
                let x = self.tree(xs, at, fd, nodes);
                let y = self.tree(ys, at, fd, nodes);
                Some(Node::Select(c, Box::new(x), Box::new(y)))
            }
            _ => None,
        }
    }

    /// Keeps the packs that pay. Those sharing a value decide together, for
    /// whichever pays best: all of them, those that gather nothing, or
    /// those worth it for their stores alone.
    fn choose(&self, fd: &mut Finder) {
        let mut made = std::mem::take(&mut fd.made);
        made.retain(|m| m.pack.trees.iter().all(|t| t.registers() <= MAX_REGS));
        let mut group: Vec<usize> = (0..made.len()).collect();
        fn find(g: &mut [usize], mut k: usize) -> usize {
            while g[k] != k {
                g[k] = g[g[k]];
                k = g[k];
            }
            k
        }
        let mut owner: HashMap<Value, usize> = HashMap::default();
        for (k, m) in made.iter().enumerate() {
            for t in &m.pack.trees {
                t.visit(&mut |t| {
                    for &v in &t.lanes {
                        let o = *owner.entry(v).or_insert(k);
                        let (a, b) = (find(&mut group, o), find(&mut group, k));
                        group[a] = b;
                    }
                });
            }
        }
        let group: Vec<usize> = (0..made.len()).map(|k| find(&mut group, k)).collect();
        let ways: [Vec<bool>; 3] = [
            vec![true; made.len()],
            made.iter()
                .map(|m| !m.pack.trees.iter().any(Tree::gathers))
                .collect(),
            made.iter()
                .map(|m| m.pack.cost(&mut Vec::new()) < m.others.len())
                .collect(),
        ];
        let gains = ways
            .each_ref()
            .map(|w| self.gains(&made, &group, w, &fd.uses));
        fd.made = made
            .into_iter()
            .enumerate()
            .filter(|&(k, _)| {
                let g = group[k];
                let best = (0..ways.len())
                    .rev()
                    .max_by_key(|&w| gains[w][g])
                    .expect("there are ways");
                gains[best][g] > 0 && ways[best][k]
            })
            .map(|e| e.1)
            .collect();
    }

    /// For each group, the scalar instructions its packs in `taken` leave
    /// unused, less those they take.
    fn gains(
        &self,
        made: &[Made],
        group: &[usize],
        taken: &[bool],
        uses: &IdMap<Value, u32>,
    ) -> Vec<i64> {
        let packs = || {
            made.iter()
                .zip(group)
                .zip(taken)
                .filter(|e| *e.1)
                .map(|e| e.0)
        };
        // Counted down as scalar instructions go.
        let mut uses = uses.clone();
        for (m, _) in packs() {
            for &v in &m.pack.uses {
                *uses.at(v) += 1;
            }
        }
        let mut gain = vec![0i64; made.len()];
        let mut have: HashMap<usize, Vec<Held>> = HashMap::default();
        for (m, &g) in packs() {
            gain[g] += m.others.len() as i64;
            gain[g] -= m.pack.cost(have.entry(g).or_default()) as i64;
            let mut work = Vec::new();
            for &i in m.others.iter().chain([&m.root]) {
                work.extend(self.uses(i));
            }
            while let Some(v) = work.pop() {
                let n = uses.or_insert_with(v, || 1);
                *n -= 1;
                if *n == 0
                    && !self.consts.contains_key(&v)
                    && let Some(d) = self.def_of(v)
                    && !self.f.op(d).is_call()
                {
                    gain[g] += 1;
                    work.extend(self.uses(d));
                }
            }
        }
        gain
    }
}

impl Pack {
    fn new(trees: Vec<Tree>, rest: Vec<Value>, base: Option<Value>) -> Pack {
        let mut uses: Vec<Value> = rest.iter().copied().chain(base).collect();
        for t in &trees {
            t.visit(&mut |t| match &t.node {
                Node::Load(v, _) | Node::Splat(v) | Node::Select(v, ..) => uses.push(*v),
                Node::Gather => uses.extend(&t.lanes),
                _ => {}
            });
        }
        uses.sort_unstable();
        uses.dedup();
        Pack {
            trees,
            rest,
            is_test: base.is_none(),
            uses,
        }
    }

    /// Micro-operations it takes besides its store or test.
    fn cost(&self, have: &mut Vec<Held>) -> usize {
        // A test of a vector takes one more than that of a word.
        self.is_test as usize
            + self.trees.iter().map(|t| t.cost(have)).sum::<usize>()
            + self.trees.len()
            - 1
            + 2 * self.rest.len()
    }
}

impl Tree {
    fn visit<'t>(&'t self, see: &mut impl FnMut(&'t Tree)) {
        see(self);
        match &self.node {
            Node::Bit(_, a, b) | Node::Select(_, a, b) => {
                a.visit(see);
                b.visit(see);
            }
            Node::Shift(_, a, _) => a.visit(see),
            _ => {}
        }
    }

    fn gathers(&self) -> bool {
        let mut any = false;
        self.visit(&mut |t| any |= matches!(t.node, Node::Gather));
        any
    }

    pub(super) fn is_zero(&self) -> bool {
        matches!(&self.node, Node::Const(k) if k.iter().all(|&k| k == 0))
    }

    /// The most registers its evaluation holds at once, the first operand's
    /// while the second is made.
    fn registers(&self) -> usize {
        match &self.node {
            Node::Load(..) | Node::Const(_) | Node::Splat(_) => 1,
            Node::Gather => 2,
            Node::Shift(_, a, _) => a.registers().max(2),
            Node::Bit(_, a, b) => a.registers().max(1 + b.registers()).max(3),
            Node::Select(_, a, b) => a.registers().max(1 + b.registers()).max(5),
        }
    }

    pub(super) fn held(&self) -> Held {
        match &self.node {
            Node::Const(k) => Held::Const(k.clone()),
            _ => Held::Lanes(self.lanes.clone()),
        }
    }

    /// Micro-operations it takes, given what is in registers already.
    fn cost(&self, have: &mut Vec<Held>) -> usize {
        let held = self.held();
        if have.contains(&held) {
            return 0;
        }
        let folds = |t: &Tree, have: &[Held]| {
            matches!(t.node, Node::Load(..) | Node::Const(_)) && !have.contains(&t.held())
        };
        let n = match &self.node {
            Node::Load(..) | Node::Const(_) => 1,
            Node::Splat(_) => 2,
            Node::Gather if self.lanes.len() == 2 => 3,
            Node::Gather => 7,
            Node::Shift(_, a, _) => 1 + a.cost(have),
            Node::Bit(_, a, b) if folds(b, have) => 1 + a.cost(have),
            Node::Bit(_, a, b) => 1 + a.cost(have) + b.cost(have),
            Node::Select(c, a, b) => {
                let n = match (a.is_zero(), b.is_zero()) {
                    (true, _) => 1 + b.cost(have),
                    (_, true) => 1 + a.cost(have),
                    _ => 2 + a.cost(have) + b.cost(have),
                };
                let mask = Held::IsZero(*c);
                if have.contains(&mask) {
                    n
                } else {
                    have.push(mask);
                    n + 3
                }
            }
        };
        have.push(held);
        n
    }
}

/// What a vector register holds.
#[derive(Clone, PartialEq, Debug)]
pub(super) enum Held {
    Lanes(Vec<Value>),
    Const(Vec<u64>),
    /// All ones in every lane where the scalar is zero.
    IsZero(Value),
}

/// The vector registers, most recently used last.
#[derive(Clone, Default)]
pub struct Cache {
    pub(super) regs: Vec<(X, Held)>,
}

impl Cache {
    /// What the registers hold however a block is reached.
    pub fn meet<'c>(mut from: impl Iterator<Item = Option<&'c Cache>>) -> Cache {
        let Some(Some(first)) = from.next() else {
            return Cache::default();
        };
        let mut c = first.clone();
        for o in from {
            c.regs.retain(|e| o.is_some_and(|o| o.regs.contains(e)));
        }
        c
    }

    pub(super) fn find(&mut self, h: &Held) -> Option<X> {
        let k = self.regs.iter().position(|e| e.1 == *h)?;
        let e = self.regs.remove(k);
        self.regs.push(e);
        Some(self.regs.last().unwrap().0)
    }

    /// A register outside `busy`: a free one, or the least recently used.
    pub(super) fn take(&mut self, busy: &[X]) -> X {
        if let Some(x) = (0..16)
            .map(X)
            .find(|x| !busy.contains(x) && !self.regs.iter().any(|e| e.0 == *x))
        {
            return x;
        }
        let k = self
            .regs
            .iter()
            .position(|e| !busy.contains(&e.0))
            .expect("fewer operands than registers");
        self.regs.remove(k).0
    }
}
