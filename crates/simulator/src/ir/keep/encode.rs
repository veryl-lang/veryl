//! The file form of statements and what holds them.

#[cfg(not(target_family = "wasm"))]
use veryl_parser::fragment_codec as codec;

/// The kept form of a plan: its strings and paths, then what names them by
/// number.
#[cfg(not(target_family = "wasm"))]
#[derive(serde::Serialize, serde::Deserialize)]
pub(crate) struct File {
    pub(crate) strings: Vec<String>,
    pub(crate) paths: Vec<std::path::PathBuf>,
    /// The texts of the string constants, whose handles are in the statements.
    texts: Vec<(u64, Vec<u8>)>,
    /// See `grouping`.
    pub(crate) grouping: Option<[u8; 16]>,
    plan: Vec<u8>,
}

/// `x` as a file. `None` when a statement in it has no file form.
#[cfg(not(target_family = "wasm"))]
pub(crate) fn write(x: &impl serde::Serialize, grouping: Option<[u8; 16]>) -> Option<Vec<u8>> {
    let all = codec::IdWindow {
        start: 0,
        end: usize::MAX,
    };
    codec::begin_encode(codec::EncodeSession::new(all, all));
    let bytes = postcard::to_allocvec(x);
    let dicts = codec::end_encode()?;
    let file = File {
        strings: dicts.strings,
        paths: dicts.paths,
        texts: crate::string_pool::constants(),
        grouping,
        plan: bytes.ok()?,
    };
    postcard::to_allocvec(&file).ok()
}

/// What `write` was given.
#[cfg(not(target_family = "wasm"))]
pub(crate) fn value<T: serde::de::DeserializeOwned>(file: &File) -> Option<T> {
    if !crate::string_pool::put_back(&file.texts) {
        return None;
    }
    token::forget_texts();
    let none = codec::IdRebase::default();
    codec::begin_decode(codec::DecodeSession::new(
        &file.strings,
        &file.paths,
        none,
        none,
    ));
    let x = postcard::from_bytes(&file.plan);
    codec::end_decode();
    x.ok()
}

/// `x`, which names the calls of templates it holds by their number.
#[cfg(not(target_family = "wasm"))]
pub(crate) fn write_around_calls(x: &impl serde::Serialize) -> Option<Vec<u8>> {
    shared::begin(None);
    shared::set_calls(Default::default());
    let file = write(x, None);
    shared::end();
    file
}

/// What `write_around_calls` was given, with `calls` in it, each of which
/// has its place.
#[cfg(not(target_family = "wasm"))]
pub(crate) fn read_around_calls<T: serde::de::DeserializeOwned>(
    file: &[u8],
    calls: shared::Calls,
) -> Option<T> {
    shared::begin(None);
    shared::set_calls(calls);
    let x = read(file).and_then(|file| value(&file));
    let whole = shared::all_calls_taken();
    shared::end();
    x.filter(|_| whole)
}

#[cfg(not(target_family = "wasm"))]
pub(crate) fn read(file: &[u8]) -> Option<File> {
    postcard::from_bytes(file).ok()
}

/// `VERYL_TEST_KEPT_PLANS=1` has every test finish the plan a file would
/// give back.
#[cfg(all(test, not(target_family = "wasm")))]
pub(crate) fn tests_round_trip() -> bool {
    static ON: std::sync::LazyLock<bool> =
        std::sync::LazyLock::new(|| std::env::var("VERYL_TEST_KEPT_PLANS").is_ok());
    *ON
}

/// What several places share, written where it is first met and shared again
/// when read.
pub(crate) mod shared {
    use crate::HashMap;
    use crate::ir::{Config, sir};
    use serde::de::Error;
    use serde::{Deserialize, Deserializer, Serialize, Serializer};
    use std::any::Any;
    use std::cell::RefCell;
    use std::sync::Arc;

    type Read = Option<Arc<dyn Any + Send + Sync>>;

    /// The calls of templates by `HierRef::run`.
    pub type Calls = HashMap<u32, sir::TemplateCall>;

    #[derive(Default)]
    struct Session {
        written: HashMap<usize, u32>,
        read: Vec<Read>,
        config: Option<Config>,
        regrouped: bool,
        /// Set where a call is written as its number.
        calls: Option<Calls>,
    }

    thread_local! {
        static SESSION: RefCell<Session> = Default::default();
    }

    /// `config` is what the code of a plan being read is made for.
    pub fn begin(config: Option<&Config>) {
        SESSION.set(Session {
            config: config.cloned(),
            ..Default::default()
        });
    }

    /// Whether something read is not as it was written.
    pub fn end() -> bool {
        SESSION.take().regrouped
    }

    pub fn set_calls(calls: Calls) {
        SESSION.with_borrow_mut(|s| s.calls = Some(calls));
    }

    pub fn by_number() -> bool {
        SESSION.with_borrow(|s| s.calls.is_some())
    }

    pub fn all_calls_taken() -> bool {
        SESSION.with_borrow(|s| s.calls.as_ref().is_some_and(HashMap::is_empty))
    }

    /// Each call is there once.
    pub fn take_call(run: u32) -> Option<sir::TemplateCall> {
        SESSION.with_borrow_mut(|s| s.calls.as_mut()?.remove(&run))
    }

    pub fn set_regrouped() {
        SESSION.with_borrow_mut(|s| s.regrouped = true);
    }

    pub fn config() -> Option<Config> {
        SESSION.with_borrow(|s| s.config.clone())
    }

    pub fn serialize<S: Serializer, T: Serialize>(x: &Arc<T>, s: S) -> Result<S::Ok, S::Error> {
        let (id, first) = SESSION.with_borrow_mut(|s| {
            let next = s.written.len() as u32;
            let id = *s.written.entry(Arc::as_ptr(x) as usize).or_insert(next);
            (id, id == next)
        });
        (id, first.then_some(&**x)).serialize(s)
    }

    pub fn deserialize<'de, D, T>(d: D) -> Result<Arc<T>, D::Error>
    where
        D: Deserializer<'de>,
        T: Deserialize<'de> + Send + Sync + 'static,
    {
        let (id, first) = <(u32, Option<T>)>::deserialize(d)?;
        let id = id as usize;
        if let Some(x) = first {
            let x = Arc::new(x);
            SESSION.with_borrow_mut(|s| {
                if s.read.len() <= id {
                    s.read.resize(id + 1, None);
                }
                s.read[id] = Some(x.clone());
            });
            return Ok(x);
        }
        let x = SESSION.with_borrow(|s| s.read.get(id).cloned().flatten());
        x.and_then(|x| x.downcast().ok())
            .ok_or_else(|| D::Error::custom("shared before it is met"))
    }
}

/// In the text form of `PortDesc::encode`.
pub(crate) mod port_desc {
    use serde::de::Error;
    use serde::{Deserialize, Deserializer, Serialize, Serializer};
    use veryl_component_sys::PortDesc;

    pub fn serialize<S: Serializer>(x: &Option<Box<PortDesc>>, s: S) -> Result<S::Ok, S::Error> {
        x.as_ref().map(|x| x.encode()).serialize(s)
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Option<Box<PortDesc>>, D::Error> {
        let text = Option::<String>::deserialize(d)?;
        let read = |x: String| PortDesc::decode(&x).map(Box::new);
        let read = |x| read(x).ok_or_else(|| D::Error::custom("not a port"));
        text.map(read).transpose()
    }
}

/// One class of a template instance; the template's cells are made again from
/// what they were built from.
mod template {
    use super::shared;
    use crate::ir::hier::cells::{HierCells, HierSource, build};
    use crate::ir::sir;
    use crate::ir::variable::VarOffset;
    use serde::{Deserialize, Deserializer, Serialize, Serializer, de};
    use std::sync::Arc;

    impl Serialize for HierCells {
        fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
            (self.source.saved_as(), &self.source).serialize(s)
        }
    }

    impl<'de> Deserialize<'de> for HierCells {
        fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
            let (from, mut source) = <(Option<[u8; 16]>, HierSource)>::deserialize(d)?;
            if source.saved_as() != from {
                let done = source.plan_again();
                done.ok_or_else(|| de::Error::custom("no plan"))?;
                shared::set_regrouped();
            }
            let config = shared::config().ok_or_else(|| de::Error::custom("no session"))?;
            build(config.use_4state, source).ok_or_else(|| de::Error::custom("no cells"))
        }
    }

    #[derive(Serialize, Deserialize)]
    struct Call {
        #[serde(with = "shared")]
        cells: Arc<HierCells>,
        class: u32,
        run: u32,
        region: (isize, isize),
        ff_delta: isize,
        comb_delta: isize,
        inputs: Vec<VarOffset>,
        outputs: Vec<VarOffset>,
    }

    impl Serialize for sir::TemplateCall {
        fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
            let h = &self.hier;
            if shared::by_number() {
                return h.run.serialize(s);
            }
            let call = Call {
                cells: Arc::clone(&h.cells),
                class: h.class,
                run: h.run,
                region: h.region,
                ff_delta: self.ff_delta_bytes,
                comb_delta: self.comb_delta_bytes,
                inputs: self.input_offsets.clone(),
                outputs: self.output_offsets.clone(),
            };
            call.serialize(s)
        }
    }

    impl<'de> Deserialize<'de> for sir::TemplateCall {
        fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
            if shared::by_number() {
                let call = shared::take_call(u32::deserialize(d)?);
                return call.ok_or_else(|| de::Error::custom("no such call"));
            }
            let c = Call::deserialize(d)?;
            let (class_stmts, summary) = c.cells.class_view(c.class).clone();
            Ok(sir::TemplateCall {
                ff_delta_bytes: c.ff_delta,
                comb_delta_bytes: c.comb_delta,
                input_offsets: c.inputs,
                output_offsets: c.outputs,
                hier: sir::HierRef {
                    cells: c.cells,
                    class: c.class,
                    partition: u32::MAX,
                    run: c.run,
                    summary,
                    region: c.region,
                    class_stmts,
                },
            })
        }
    }
}

/// A source position without the numbers a run gives its tokens and texts.
pub(crate) mod token {
    use serde::{Deserialize, Deserializer, Serialize, Serializer};
    use veryl_parser::resource_table::PathId;
    use veryl_parser::text_table::{self, TextId};
    use veryl_parser::token_range::TokenRange;
    use veryl_parser::veryl_token::{Token, TokenSource};

    type Position = (PathId, [u32; 4]);

    thread_local! {
        /// The texts found for the plan being read.
        static TEXTS: std::cell::RefCell<crate::HashMap<PathId, TextId>> = Default::default();
    }

    pub fn forget_texts() {
        TEXTS.take();
    }

    fn position(t: &Token) -> Option<Position> {
        let TokenSource::File { path, .. } = t.source else {
            return None;
        };
        Some((path, [t.line, t.column, t.length, t.pos]))
    }

    fn token(at: Position) -> Token {
        let (path, [line, column, length, pos]) = at;
        let find = || text_table::find(path).unwrap_or_default();
        let text = TEXTS.with_borrow_mut(|x| *x.entry(path).or_insert_with(find));
        Token {
            id: Default::default(),
            text: Default::default(),
            line,
            column,
            length,
            pos,
            source: TokenSource::File { path, text },
        }
    }

    pub fn serialize<S: Serializer>(x: &TokenRange, s: S) -> Result<S::Ok, S::Error> {
        position(&x.beg).zip(position(&x.end)).serialize(s)
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<TokenRange, D::Error> {
        let at = Option::<(Position, Position)>::deserialize(d)?;
        Ok(
            at.map_or_else(TokenRange::default, |(beg, end)| TokenRange {
                beg: token(beg),
                end: token(end),
            }),
        )
    }
}

/// What a simulation reads of a variable's type: a clock, a reset and its
/// polarity, a string, or bits, and the sign.
pub(crate) mod storage_type {
    use serde::{Deserialize, Deserializer, Serialize, Serializer};
    use veryl_analyzer::ir::{Type, TypeKind};

    const KINDS: [TypeKind; 11] = [
        TypeKind::Bit,
        TypeKind::Clock,
        TypeKind::ClockPosedge,
        TypeKind::ClockNegedge,
        TypeKind::Reset,
        TypeKind::ResetAsyncHigh,
        TypeKind::ResetAsyncLow,
        TypeKind::ResetSyncHigh,
        TypeKind::ResetSyncLow,
        TypeKind::String,
        TypeKind::Logic,
    ];

    pub fn serialize<S: Serializer>(x: &Type, s: S) -> Result<S::Ok, S::Error> {
        let kind = KINDS.iter().position(|k| *k == x.kind).unwrap_or(0);
        (kind as u8, x.signed).serialize(s)
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Type, D::Error> {
        let (kind, signed) = <(u8, bool)>::deserialize(d)?;
        let kind = KINDS.get(kind as usize);
        let kind = kind.ok_or_else(|| serde::de::Error::custom("unknown kind"))?;
        let mut out = Type::new(kind.clone());
        out.signed = signed;
        Ok(out)
    }
}

/// The places of an array's elements, which mostly are one distance apart.
pub(crate) mod runs {
    use serde::{Deserialize, Deserializer, Serialize, Serializer};

    /// An element as numbers that may grow evenly along an array, and what
    /// has to be the same.
    pub trait Element: Sized {
        type Same: PartialEq + Copy + Serialize + for<'de> Deserialize<'de>;
        fn split(&self) -> ([i64; 2], Self::Same);
        fn join(at: [i64; 2], same: Self::Same) -> Self;
    }

    #[derive(Serialize, Deserialize)]
    struct Run<T> {
        count: u64,
        at: [i64; 2],
        step: [i64; 2],
        same: T,
    }

    fn step(a: [i64; 2], b: [i64; 2]) -> [i64; 2] {
        [b[0].wrapping_sub(a[0]), b[1].wrapping_sub(a[1])]
    }

    pub fn serialize<S: Serializer, T: Element>(x: &[T], s: S) -> Result<S::Ok, S::Error> {
        let mut out: Vec<Run<T::Same>> = Vec::new();
        let mut last = [0; 2];
        for (at, same) in x.iter().map(T::split) {
            match out.last_mut() {
                Some(r) if r.same == same && (r.count == 1 || r.step == step(last, at)) => {
                    r.step = step(last, at);
                    r.count += 1;
                }
                _ => out.push(Run {
                    count: 1,
                    at,
                    step: [0; 2],
                    same,
                }),
            }
            last = at;
        }
        out.serialize(s)
    }

    pub fn deserialize<'de, D: Deserializer<'de>, T: Element>(d: D) -> Result<Vec<T>, D::Error> {
        let runs = Vec::<Run<T::Same>>::deserialize(d)?;
        let mut out = Vec::with_capacity(runs.iter().map(|r| r.count as usize).sum());
        for r in runs {
            let mut at = r.at;
            for _ in 0..r.count {
                out.push(T::join(at, r.same));
                at = [at[0].wrapping_add(r.step[0]), at[1].wrapping_add(r.step[1])];
            }
        }
        Ok(out)
    }

    use crate::ir::sir;
    use crate::ir::variable::{VarOffset, VariableElement};

    fn place(is_ff: bool, at: i64) -> VarOffset {
        if is_ff {
            VarOffset::Ff(at as isize)
        } else {
            VarOffset::Comb(at as isize)
        }
    }

    impl Element for VariableElement {
        type Same = (bool, u64);
        fn split(&self) -> ([i64; 2], Self::Same) {
            let at = [self.current.raw() as i64, self.next_offset as i64];
            (at, (self.is_ff(), self.native_bytes as u64))
        }
        fn join(at: [i64; 2], (is_ff, bytes): Self::Same) -> Self {
            VariableElement {
                native_bytes: bytes as usize,
                current: place(is_ff, at[0]),
                next_offset: at[1] as isize,
            }
        }
    }

    impl Element for sir::ReadmemhElement {
        type Same = (bool, bool);
        fn split(&self) -> ([i64; 2], Self::Same) {
            let next = self.next_offset;
            let at = [self.current.raw() as i64, next.unwrap_or(0) as i64];
            (at, (self.current.is_ff(), next.is_some()))
        }
        fn join(at: [i64; 2], (is_ff, has_next): Self::Same) -> Self {
            sir::ReadmemhElement {
                current: place(is_ff, at[0]),
                next_offset: has_next.then_some(at[1] as isize),
            }
        }
    }
}
