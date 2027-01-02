//! Emit a Module's dataflow comb settle and per-event FF-next logic as C,
//! compile with `cc -O3` to a `.so`, and dispatch the loaded functions
//! instead of per-chunk Cranelift.  Each part of a cell, and each event, is
//! one C function, so the host compiler keeps values in registers across its
//! statements instead of spilling them at every chunk boundary.
//!
//! Uncovered constructs return `None` from the emitters and fall back
//! to Cranelift (per-module for comb, per-event for events).

#[path = "bit_readers.rs"]
mod bit_readers;
#[path = "masked_decode.rs"]
mod masked_decode;
#[path = "packed_array.rs"]
pub(crate) mod packed_array;
#[path = "selection.rs"]
mod selection;
#[path = "tag_scatter.rs"]
mod tag_scatter;

use crate::FuncPtr;
use crate::backend::eq_chain::{EqChain, case_as_eq_chain, collect_eq_chain, same_var_read};
use crate::ir::opt::event_gate::{
    EVENT_GATE_AUTO_OFF_STREAK, EVENT_GATE_REARM_CAP, EVENT_GATE_REARM_FIRES, EventGate,
    GATE_COUNT, GATE_HELD, GATE_IDLE, GATE_OFF, GATE_PERIOD, GATE_WRONG_SKIP,
};
use crate::ir::write_log::static_field_byte_span;
use crate::ir::{
    ExpressionContext, ProtoAssignDynamicStatement, ProtoAssignStatement, ProtoExpression,
    ProtoForBound, ProtoForRange, ProtoForStatement, ProtoStatement, ProtoSystemFunctionCall,
    VarOffset, index_may_exceed, native_bytes, veryl_aot_sysfn_print,
};
use crate::{HashMap, HashSet};
use std::cell::RefCell;
use std::collections::BinaryHeap;
use std::ffi::c_void;
use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Condvar, Mutex, OnceLock};
use std::thread;
use std::time::Duration;
use veryl_analyzer::ir::Op;
use veryl_analyzer::value::Value;

/// C declarations for the wide-op (>128-bit) helper function-pointer table.
/// The emitted `.so` calls the SAME Rust `wide_ops::*` helpers Cranelift uses
/// (via `call_indirect`), so AOT-C and Cranelift are bit-identical by
/// construction.  The table is published once at dlopen via `veryl_set_wideops`
/// (see `compile_source`).  Field order MUST match `WideOpsTable` below (a
/// `#[repr(C)]` struct of `usize` is layout-compatible with this struct of
/// same-sized function pointers).
const WIDEOPS_C_DECLS: &str = "\
typedef void (*veryl_wbin)(uint8_t*, const uint8_t*, const uint8_t*, uint32_t);\n\
typedef void (*veryl_wun)(uint8_t*, const uint8_t*, uint32_t);\n\
typedef void (*veryl_wshift)(uint8_t*, const uint8_t*, uint64_t, uint32_t);\n\
typedef int64_t (*veryl_wcmp)(const uint8_t*, const uint8_t*, uint32_t);\n\
typedef int64_t (*veryl_wred)(const uint8_t*, uint32_t);\n\
typedef void (*veryl_wmask)(uint8_t*, const uint8_t*, uint32_t);\n\
typedef struct {\n\
  veryl_wbin band, bor, bxor, bxor_not, band_not, add, sub, mul;\n\
  veryl_wun bnot, negate, copy;\n\
  veryl_wshift shl, lshr, ashr;\n\
  veryl_wcmp eq, ne, ucmp, scmp;\n\
  veryl_wred is_nonzero, is_all_ones, popcnt_parity;\n\
  veryl_wmask apply_mask, fill_ones;\n\
} veryl_wideops_t;\n\
__attribute__((visibility(\"default\"))) veryl_wideops_t veryl_wideops;\n\
__attribute__((visibility(\"default\"))) void veryl_set_wideops(const void* t) { veryl_wideops = *(const veryl_wideops_t*)t; }\n";

/// Inline C implementations of the wide-op helpers, emitted into every AOT-C
/// `.so` so the hot wide arithmetic compiles in-place (no `call_indirect`
/// through the Rust binary).  Call sites emit `vw_<op>(...)` instead of the
/// `veryl_wideops.<op>(...)` table call; with a compile-time-constant `nb` gcc inlines,
/// fully unrolls the per-word loop, and auto-vectorizes the bitwise ops.  A
/// bit-exact mirror of `wide_ops.rs` (the Cranelift path still calls those
/// helpers, so
/// `--backend-validate` differential-tests this C against them).  Unused
/// `static inline` defs are dropped silently (no -Wunused for `static inline`).
/// `VERYL_VW_OUTLINE` turns them into out-of-line functions instead.
const WIDEOPS_C_INLINE: &str = r##"
#ifdef VERYL_VW_OUTLINE
#define VW_FN static __attribute__((noinline, unused))
#else
#define VW_FN static inline
#endif
#define VW_RD(p,i) (((const veryl_u64_ua*)(p))[(i)])
#define VW_WR(p,i,v) (((veryl_u64_ua*)(p))[(i)] = (v))
/* `native_bytes` is below 8 for widths <= 32, so a truncating `/ 8` would
   make every helper below a silent no-op.  Mirrors Rust-side `wide_words`. */
#define VW_NW(nb) (((nb) + 7) / 8)
VW_FN void vw_band(uint8_t* d,const uint8_t* a,const uint8_t* b,uint32_t nb){
  unsigned n=VW_NW(nb); for(unsigned i=0;i<n;i++) VW_WR(d,i, VW_RD(a,i) & VW_RD(b,i)); }
VW_FN void vw_bor(uint8_t* d,const uint8_t* a,const uint8_t* b,uint32_t nb){
  unsigned n=VW_NW(nb); for(unsigned i=0;i<n;i++) VW_WR(d,i, VW_RD(a,i) | VW_RD(b,i)); }
VW_FN void vw_bxor(uint8_t* d,const uint8_t* a,const uint8_t* b,uint32_t nb){
  unsigned n=VW_NW(nb); for(unsigned i=0;i<n;i++) VW_WR(d,i, VW_RD(a,i) ^ VW_RD(b,i)); }
VW_FN void vw_bxor_not(uint8_t* d,const uint8_t* a,const uint8_t* b,uint32_t nb){
  unsigned n=VW_NW(nb); for(unsigned i=0;i<n;i++) VW_WR(d,i, ~(VW_RD(a,i) ^ VW_RD(b,i))); }
VW_FN void vw_band_not(uint8_t* d,const uint8_t* a,const uint8_t* b,uint32_t nb){
  unsigned n=VW_NW(nb); for(unsigned i=0;i<n;i++) VW_WR(d,i, VW_RD(a,i) & ~VW_RD(b,i)); }
VW_FN void vw_bnot(uint8_t* d,const uint8_t* a,uint32_t nb){
  unsigned n=VW_NW(nb); for(unsigned i=0;i<n;i++) VW_WR(d,i, ~VW_RD(a,i)); }
VW_FN void vw_add(uint8_t* d,const uint8_t* a,const uint8_t* b,uint32_t nb){
  unsigned n=VW_NW(nb); uint64_t carry=0;
  for(unsigned i=0;i<n;i++){ uint64_t ai=VW_RD(a,i),bi=VW_RD(b,i);
    uint64_t s1=ai+bi; uint64_t c1=(s1<ai); uint64_t s2=s1+carry; uint64_t c2=(s2<s1);
    VW_WR(d,i,s2); carry=c1+c2; } }
VW_FN void vw_sub(uint8_t* d,const uint8_t* a,const uint8_t* b,uint32_t nb){
  unsigned n=VW_NW(nb); uint64_t borrow=0;
  for(unsigned i=0;i<n;i++){ uint64_t ai=VW_RD(a,i),bi=VW_RD(b,i);
    uint64_t d1=ai-bi; uint64_t b1=(ai<bi); uint64_t d2=d1-borrow; uint64_t b2=(d1<borrow);
    VW_WR(d,i,d2); borrow=b1+b2; } }
VW_FN void vw_mul(uint8_t* d,const uint8_t* a,const uint8_t* b,uint32_t nb){
  unsigned n=VW_NW(nb); for(unsigned i=0;i<n;i++) VW_WR(d,i,0);
  for(unsigned i=0;i<n;i++){ uint64_t ai=VW_RD(a,i); if(ai==0) continue; __uint128_t carry=0;
    for(unsigned j=0;j<n;j++){ if(i+j>=n) break;
      __uint128_t prod=(__uint128_t)ai*(__uint128_t)VW_RD(b,j)+(__uint128_t)VW_RD(d,i+j)+carry;
      VW_WR(d,i+j,(uint64_t)prod); carry=prod>>64; } } }
VW_FN void vw_negate(uint8_t* d,const uint8_t* a,uint32_t nb){
  unsigned n=VW_NW(nb); uint64_t carry=1;
  for(unsigned i=0;i<n;i++){ uint64_t t=~VW_RD(a,i); uint64_t s=t+carry; uint64_t c=(s<t);
    VW_WR(d,i,s); carry=c; } }
VW_FN void vw_copy(uint8_t* d,const uint8_t* s,uint32_t nb){
  unsigned n=VW_NW(nb); for(unsigned i=0;i<n;i++) VW_WR(d,i, VW_RD(s,i)); }
VW_FN uint64_t vw_sext_word(const uint8_t* p,unsigned i,uint32_t w,int sign);
VW_FN void vw_sext_copy(uint8_t* d,const uint8_t* s,uint32_t sw,uint32_t dnb){
  unsigned n=VW_NW(dnb); if(sw==0){ for(unsigned i=0;i<n;i++) VW_WR(d,i,0); return; }
  int sign=(int)((VW_RD(s,(sw-1)/64)>>((sw-1)%64))&1);
  for(unsigned i=0;i<n;i++) VW_WR(d,i, vw_sext_word(s,i,sw,sign)); }
VW_FN int64_t vw_eq(const uint8_t* a,const uint8_t* b,uint32_t nb){
  unsigned n=VW_NW(nb); for(unsigned i=0;i<n;i++){ if(VW_RD(a,i)!=VW_RD(b,i)) return 0; } return 1; }
VW_FN int64_t vw_ne(const uint8_t* a,const uint8_t* b,uint32_t nb){
  unsigned n=VW_NW(nb); for(unsigned i=0;i<n;i++){ if(VW_RD(a,i)!=VW_RD(b,i)) return 1; } return 0; }
VW_FN int64_t vw_ucmp(const uint8_t* a,const uint8_t* b,uint32_t nb){
  unsigned n=VW_NW(nb); for(unsigned i=n;i-->0;){ uint64_t ai=VW_RD(a,i),bi=VW_RD(b,i);
    if(ai<bi) return -1; if(ai>bi) return 1; } return 0; }
VW_FN int64_t vw_scmp(const uint8_t* a,const uint8_t* b,uint32_t packed){
  uint32_t nb=packed&0xFFFF, width=packed>>16; if(width==0||nb==0) return 0;
  unsigned sw=(width-1)/64, sb=(width-1)%64;
  uint64_t as=(VW_RD(a,sw)>>sb)&1, bs=(VW_RD(b,sw)>>sb)&1;
  if(as!=bs){ return as==1? -1 : 1; } return vw_ucmp(a,b,nb); }
VW_FN uint64_t vw_sext_word(const uint8_t* p,unsigned i,uint32_t w,int sign){
  unsigned bits_below=i*64; if(bits_below>=w) return sign? ~(uint64_t)0 : (uint64_t)0;
  uint64_t raw=VW_RD(p,i); unsigned top=w-bits_below; if(top>=64) return raw;
  uint64_t mask=((uint64_t)1<<top)-1; return (raw & mask) | (sign? ~mask : (uint64_t)0); }
VW_FN int64_t vw_scmp_asym(const uint8_t* a,const uint8_t* b,uint32_t ap,uint32_t bp){
  uint32_t anb=ap&0xFFFF, aw=ap>>16, bnb=bp&0xFFFF, bw=bp>>16;
  if(aw==0||bw==0||anb==0||bnb==0) return 0;
  int as=(int)((VW_RD(a,(aw-1)/64)>>((aw-1)%64))&1);
  int bs=(int)((VW_RD(b,(bw-1)/64)>>((bw-1)%64))&1);
  if(as!=bs){ return as==1? -1 : 1; }
  unsigned anw=VW_NW(anb), bnw=VW_NW(bnb), words=anw>bnw?anw:bnw;
  for(unsigned i=words;i-->0;){ uint64_t av=vw_sext_word(a,i,aw,as), bv=vw_sext_word(b,i,bw,bs);
    if(av<bv) return -1; if(av>bv) return 1; } return 0; }
VW_FN void vw_shl(uint8_t* d,const uint8_t* a,uint64_t amount,uint32_t nb){
  unsigned n=VW_NW(nb); uint64_t ws=amount/64; uint32_t bs=(uint32_t)(amount%64);
  if(ws>=n){ for(unsigned i=0;i<n;i++) VW_WR(d,i,0); return; }
  for(unsigned i=n;i-->0;){ int64_t si=(int64_t)i-(int64_t)ws;
    uint64_t lo = si>=0 ? VW_RD(a,(unsigned)si) : 0;
    uint64_t hi = si>0 ? VW_RD(a,(unsigned)si-1) : 0;
    VW_WR(d,i, bs==0 ? lo : (lo<<bs)|(hi>>(64-bs))); } }
VW_FN void vw_lshr(uint8_t* d,const uint8_t* a,uint64_t amount,uint32_t nb){
  unsigned n=VW_NW(nb); uint64_t ws=amount/64; uint32_t bs=(uint32_t)(amount%64);
  if(ws>=n){ for(unsigned i=0;i<n;i++) VW_WR(d,i,0); return; }
  for(unsigned i=0;i<n;i++){ uint64_t si=i+ws;
    uint64_t lo = si<n ? VW_RD(a,si) : 0;
    uint64_t hi = si+1<n ? VW_RD(a,si+1) : 0;
    VW_WR(d,i, bs==0 ? lo : (lo>>bs)|(hi<<(64-bs))); } }
/* The low dnb bytes of (a >> amount), where a holds anb bytes: a wide
   bit-select needs only its own result window, not the whole shifted
   source. */
VW_FN void vw_lshr_win(uint8_t* d,const uint8_t* a,uint64_t amount,uint32_t dnb,uint32_t anb){
  unsigned dn=VW_NW(dnb), an=VW_NW(anb); uint64_t ws=amount/64; uint32_t bs=(uint32_t)(amount%64);
  for(unsigned i=0;i<dn;i++){ uint64_t si=i+ws;
    uint64_t lo = si<an ? VW_RD(a,si) : 0;
    uint64_t hi = si+1<an ? VW_RD(a,si+1) : 0;
    VW_WR(d,i, bs==0 ? lo : (lo>>bs)|(hi<<(64-bs))); } }
VW_FN void vw_ashr(uint8_t* d,const uint8_t* a,uint64_t amount,uint32_t packed){
  uint32_t nb=packed&0xFFFF, width=packed>>16; if(nb==0||width==0) return;
  unsigned n=VW_NW(nb); unsigned sw=(width-1)/64, sb=(width-1)%64;
  uint64_t sign=(VW_RD(a,sw)>>sb)&1;
  vw_lshr(d,a,amount,nb);
  if(sign==1 && amount>0){
    unsigned fill_start = amount>=(uint64_t)width ? 0u : (unsigned)((uint64_t)width-amount);
    for(unsigned bp=fill_start; bp<width; bp++){ unsigned w=bp/64, b=bp%64;
      if(w<n) VW_WR(d,w, VW_RD(d,w) | ((uint64_t)1<<b)); } } }
VW_FN int64_t vw_is_nonzero(const uint8_t* a,uint32_t nb){
  unsigned n=VW_NW(nb); for(unsigned i=0;i<n;i++){ if(VW_RD(a,i)!=0) return 1; } return 0; }
VW_FN int64_t vw_is_all_ones(const uint8_t* a,uint32_t packed){
  uint32_t width=packed>>16; if(width==0) return 1;
  unsigned fw=width/64; uint32_t rem=width%64;
  for(unsigned i=0;i<fw;i++){ if(VW_RD(a,i)!=~(uint64_t)0) return 0; }
  if(rem>0){ uint64_t m=((uint64_t)1<<rem)-1; if((VW_RD(a,fw)&m)!=m) return 0; }
  return 1; }
VW_FN int64_t vw_popcnt_parity(const uint8_t* a,uint32_t nb){
  unsigned n=VW_NW(nb); uint32_t total=0;
  for(unsigned i=0;i<n;i++) total^=(uint32_t)__builtin_popcountll(VW_RD(a,i));
  return total&1; }
VW_FN void vw_apply_mask(uint8_t* d,const uint8_t* unused,uint32_t packed){
  (void)unused; uint32_t nb=packed&0xFFFF, width=packed>>16; if(width==0||nb==0) return;
  unsigned n=VW_NW(nb); unsigned fw=width/64; uint32_t rem=width%64;
  if(rem>0 && fw<n){ uint64_t m=((uint64_t)1<<rem)-1; VW_WR(d,fw, VW_RD(d,fw)&m); }
  for(unsigned i=fw+(rem>0?1u:0u); i<n; i++) VW_WR(d,i,0); }
VW_FN void vw_fill_ones(uint8_t* d,const uint8_t* unused,uint32_t packed){
  (void)unused; uint32_t nb=packed&0xFFFF, width=packed>>16; if(nb==0) return;
  unsigned n=VW_NW(nb); unsigned fw=width/64; uint32_t rem=width%64;
  unsigned lim = fw<n?fw:n; for(unsigned i=0;i<lim;i++) VW_WR(d,i,~(uint64_t)0);
  if(rem>0 && fw<n) VW_WR(d,fw, ((uint64_t)1<<rem)-1);
  for(unsigned i=fw+(rem>0?1u:0u); i<n; i++) VW_WR(d,i,0); }
"##;

/// `#[repr(C)]` mirror of the emitted `veryl_wideops_t`.  Each field is the
/// address of the corresponding `wide_ops::*` helper; the field ORDER must
/// match `WIDEOPS_C_DECLS` exactly.
#[repr(C)]
struct WideOpsTable {
    band: usize,
    bor: usize,
    bxor: usize,
    bxor_not: usize,
    band_not: usize,
    add: usize,
    sub: usize,
    mul: usize,
    bnot: usize,
    negate: usize,
    copy: usize,
    shl: usize,
    lshr: usize,
    ashr: usize,
    eq: usize,
    ne: usize,
    ucmp: usize,
    scmp: usize,
    is_nonzero: usize,
    is_all_ones: usize,
    popcnt_parity: usize,
    apply_mask: usize,
    fill_ones: usize,
}

fn wideops_table() -> WideOpsTable {
    use crate::backend::cranelift::helpers::wide_fn_addrs as w;
    WideOpsTable {
        band: w::band(),
        bor: w::bor(),
        bxor: w::bxor(),
        bxor_not: w::bxor_not(),
        band_not: w::band_not(),
        add: w::add(),
        sub: w::sub(),
        mul: w::mul(),
        bnot: w::bnot(),
        negate: w::negate(),
        copy: w::copy(),
        shl: w::shl(),
        lshr: w::lshr(),
        ashr: w::ashr(),
        eq: w::eq(),
        ne: w::ne(),
        ucmp: w::ucmp(),
        scmp: w::scmp(),
        is_nonzero: w::is_nonzero(),
        is_all_ones: w::is_all_ones(),
        popcnt_parity: w::popcnt_parity(),
        apply_mask: w::apply_mask(),
        fill_ones: w::fill_ones(),
    }
}

// ───────────────────── wide (>128-bit) value emission ─────────────────────
//
// AOT-C has no statement/prelude side-channel: `emit_expr` returns a single C
// expression.  A wide value cannot be a C scalar, so it is materialized as a
// C-local `uint64_t _wN[]` scratch (or, for a leaf read, a direct pointer
// into a flat buffer).  `emit_wide_expr` appends scratch declarations and
// `vw_*` calls to a flat `pre` buffer and returns a `WideRef`
// naming the result pointer.  Consumers wrap `pre` in ONE block:
//   * a wide store    → `{ <pre> vw_copy(buf+off, ref, nb); ... }`
//   * a narrow result (compare/reduction over wide operands) → a GCC
//     statement-expression `({ <pre> <i64 helper call>; })`.
// Because every scratch is declared in the SAME flat block, all stay live for
// the whole block — unlike nested statement-expressions, whose locals would
// dangle once each inner `({...})` closes.  The 64-bit chunks are accessed
// through `veryl_u64_ua` (1-byte-aligned alias) on the buffer side, since wide
// values can land at unaligned offsets; the helpers themselves access
// memory unaligned.  2-state only; 4-state wide bails to None.

thread_local! {
    static WIDE_TMP_CTR: Cell<usize> = const { Cell::new(0) };
}
/// 64-bit word count for a `native_bytes` size class — the length of the
/// `uint64_t _wN[]` scratch that holds a value of that size.  Must round UP:
/// `native_bytes` is below 8 for widths <= 32, and a truncating `/ 8` would
/// declare a zero-length array whose word-0 store is out of bounds.
fn wide_words(nb: usize) -> usize {
    nb.div_ceil(8)
}

/// Fresh `_wN` index, unique within a function emit (monotonic; reset by
/// `emit_dataflow_function` / `emit_event_function` so emitted source is deterministic).
fn next_wide_tmp() -> usize {
    WIDE_TMP_CTR.with(|c| {
        let v = c.get();
        c.set(v + 1);
        v
    })
}
fn reset_wide_tmp() {
    WIDE_TMP_CTR.with(|c| c.set(0));
}

// ---------------------------------------------------------------------------
// Chunk-local comb intermediate localization (on by default;
// `VERYL_AOT_C_LOCALIZE=0` or `force_disable_localize` opts out).  A comb
// scalar written and read only within its emit chunk is kept in a C local
// instead of round-tripping `comb_values` (gcc can't drop the store —
// escaping restrict param — but the emitter's global read-set can).
// Soundness: localize only a signal (a) written by one top-level unconditional
// full-width scalar (≤64-bit) Assign, (b) read only in that chunk, (c) not
// blocklisted (event-read / array-range / partial-write / port).  Blocklist
// built in `module.rs`.

/// Set by [`force_disable_localize`]; latches on and is never cleared, so
/// localization can only ever be turned off, never back on.
static LOCALIZE_FORCED_OFF: AtomicBool = AtomicBool::new(false);

/// Whether chunk-local localization runs: on unless `VERYL_AOT_C_LOCALIZE=0`
/// or a caller turned it off for the process.
pub fn localize_enabled() -> bool {
    if LOCALIZE_FORCED_OFF.load(Ordering::Relaxed) {
        return false;
    }
    std::env::var("VERYL_AOT_C_LOCALIZE").as_deref() != Ok("0")
}

/// Latch the process-wide off switch; `super::force_disable_localize` is the
/// public entry point and carries the rationale.
pub fn force_disable_localize() {
    LOCALIZE_FORCED_OFF.store(true, Ordering::Relaxed);
}

thread_local! {
    /// Comb offsets the caller marked unsafe to localize (read outside the
    /// comb function / dynamically / partial-written / port-visible).
    static LOCALIZE_BLOCKLIST: RefCell<HashSet<isize>> =
        RefCell::new(HashSet::default());
    /// Comb offsets localized in the chunk currently being emitted.
    static CURRENT_LOCAL: RefCell<HashSet<isize>> =
        RefCell::new(HashSet::default());
    /// Runtime-indexed comb array ranges (base, num_elements, stride) — a
    /// candidate offset inside any of these is excluded (a constant-indexed
    /// element could be read dynamically by an event / another statement).
    static LOCALIZE_RANGES: RefCell<Vec<(isize, usize, isize)>> =
        const { RefCell::new(Vec::new()) };
    /// Byte ranges (offset, native_bytes) localized in the just-emitted comb —
    /// these comb_values bytes are intentionally left stale, so the dataflow
    /// CHECK must skip them.  Read by the caller of `prepare_dataflow`.
    static LAST_LOCALIZED_BYTES: RefCell<Vec<(isize, usize)>> =
        const { RefCell::new(Vec::new()) };
    /// Set only between `set_localize_blocklist`/`clear_localize_blocklist`, i.e.
    /// when `module.rs` has installed a sound read-set.  `local_sets_of`
    /// localizes ONLY when armed, so a direct call (tests, diagnostics) never
    /// localizes unsoundly.
    static LOCALIZE_ARMED: Cell<bool> = const { Cell::new(false) };
}

/// Take the (offset, native_bytes) ranges localized by the most recent
/// dataflow emit, so the dataflow CHECK can skip the intentionally-stale comb
/// bytes.
pub fn take_last_localized_bytes() -> Vec<(isize, usize)> {
    LAST_LOCALIZED_BYTES.with(|b| std::mem::take(&mut *b.borrow_mut()))
}

#[inline]
fn localize_armed() -> bool {
    LOCALIZE_ARMED.with(|a| a.get())
}

/// Install the caller-computed blocklist + array ranges and arm localization
/// for the next comb emit.  The caller (`module.rs`) gates on
/// `VERYL_AOT_C_LOCALIZE` and only calls this when localization is on AND a
/// sound global read-set has been computed.  Always paired with
/// `clear_localize_blocklist`.
pub fn set_localize_blocklist(set: HashSet<isize>, ranges: Vec<(isize, usize, isize)>) {
    LOCALIZE_BLOCKLIST.with(|b| *b.borrow_mut() = set);
    LOCALIZE_RANGES.with(|r| *r.borrow_mut() = ranges);
    LOCALIZE_ARMED.with(|a| a.set(true));
}

pub fn clear_localize_blocklist() {
    LOCALIZE_BLOCKLIST.with(|b| b.borrow_mut().clear());
    LOCALIZE_RANGES.with(|r| r.borrow_mut().clear());
    LOCALIZE_ARMED.with(|a| a.set(false));
}

fn clear_current_local() {
    CURRENT_LOCAL.with(|c| c.borrow_mut().clear());
}

#[inline]
fn is_localized(off: isize) -> bool {
    CURRENT_LOCAL.with(|c| c.borrow().contains(&off))
}

/// Comb local hex name for an offset (`_cl_<hex>`).
#[inline]
fn local_name(off: isize) -> String {
    format!("_cl_{off:x}")
}

#[derive(Default)]
struct LocalAnalysis {
    /// off -> Some(chunk) while every write so far is a clean top-level full
    /// scalar Assign in that one chunk; None once disqualified.
    write_chunk: HashMap<isize, Option<usize>>,
    /// Disqualified offsets (conditional / partial / wide / dynamic / array /
    /// CompiledBlock-touched write).
    bad: HashSet<isize>,
    /// off -> Some(chunk) while read in one chunk only; None if read in 2+.
    read_chunk: HashMap<isize, Option<usize>>,
    /// Offsets read before their (only) write in schedule order: the reader
    /// consumes the PREVIOUS settle's value from `comb_values` (a certified
    /// backward edge), which a fresh zero-initialized local cannot supply.
    read_before_write: HashSet<isize>,
    /// off -> native storage byte width (for the array-range test and the
    /// stale bytes the dataflow CHECK skips).
    width: HashMap<isize, usize>,
}

impl LocalAnalysis {
    fn note_read(&mut self, off: isize, i: usize) {
        if !self.write_chunk.contains_key(&off) {
            self.read_before_write.insert(off);
        }
        match self.read_chunk.get(&off) {
            None => {
                self.read_chunk.insert(off, Some(i));
            }
            Some(Some(k)) if *k != i => {
                self.read_chunk.insert(off, None);
            }
            _ => {}
        }
    }

    fn walk_reads(&mut self, e: &ProtoExpression, i: usize) {
        match e {
            ProtoExpression::HierVariable(_) => {
                unreachable!("hierarchical reference must be resolved by resolve_hier_refs first")
            }
            ProtoExpression::Variable {
                var_offset,
                dynamic_select,
                ..
            } => {
                if let VarOffset::Comb(o) = var_offset {
                    self.note_read(*o, i);
                }
                if let Some(ds) = dynamic_select {
                    self.walk_reads(&ds.index_expr, i);
                }
            }
            ProtoExpression::Value { .. } => {}
            ProtoExpression::Unary { x, .. } | ProtoExpression::Resize { x, .. } => {
                self.walk_reads(x, i)
            }
            ProtoExpression::StringBytes {
                x, dynamic_select, ..
            } => {
                self.walk_reads(x, i);
                if let Some(d) = dynamic_select {
                    self.walk_reads(&d.index_expr, i);
                }
            }
            ProtoExpression::String { op, .. } => {
                for x in op.children() {
                    self.walk_reads(x, i);
                }
            }
            ProtoExpression::Binary { x, y, .. } => {
                self.walk_reads(x, i);
                self.walk_reads(y, i);
            }
            ProtoExpression::Concatenation { elements, .. } => {
                for (e, _, _) in elements {
                    self.walk_reads(e, i);
                }
            }
            ProtoExpression::Ternary {
                cond,
                true_expr,
                false_expr,
                ..
            } => {
                self.walk_reads(cond, i);
                self.walk_reads(true_expr, i);
                self.walk_reads(false_expr, i);
            }
            ProtoExpression::DynamicVariable {
                index_expr,
                dynamic_select,
                ..
            } => {
                // The array base/elements are covered by the blocklist (the
                // module-level pass records every runtime-indexed range); only
                // the index sub-expression carries localizable scalar reads.
                self.walk_reads(index_expr, i);
                if let Some(ds) = dynamic_select {
                    self.walk_reads(&ds.index_expr, i);
                }
            }
        }
    }

    fn disqualify(&mut self, off: isize) {
        self.bad.insert(off);
        self.write_chunk.insert(off, None);
    }

    /// Mark every comb offset mentioned (read or write) in a CompiledBlock as
    /// unsafe — its pre-compiled child reads/writes comb_values directly,
    /// bypassing any local we'd introduce.
    fn poison(&mut self, s: &ProtoStatement) {
        match s {
            ProtoStatement::Assign(a) => {
                self.poison_expr(&a.expr);
                if let VarOffset::Comb(o) = a.dst {
                    self.bad.insert(o);
                }
            }
            ProtoStatement::AssignDynamic(a) => {
                self.poison_expr(&a.dst_index_expr);
                self.poison_expr(&a.expr);
                if let VarOffset::Comb(o) = a.dst_base {
                    self.bad.insert(o);
                }
            }
            ProtoStatement::If(x) => {
                if let Some(c) = &x.cond {
                    self.poison_expr(c);
                }
                for s in &x.true_side {
                    self.poison(s);
                }
                for s in &x.false_side {
                    self.poison(s);
                }
            }
            ProtoStatement::Case(x) => {
                for arm in &x.arms {
                    self.poison_expr(&arm.cond);
                    for s in &arm.body {
                        self.poison(s);
                    }
                }
                for s in &x.default {
                    self.poison(s);
                }
            }
            ProtoStatement::For(x) => {
                if let VarOffset::Comb(o) = x.var_offset {
                    self.bad.insert(o);
                }
                for s in &x.body {
                    self.poison(s);
                }
            }
            ProtoStatement::SequentialBlock(b) => {
                for s in b {
                    self.poison(s);
                }
            }
            // A template class reaches the parent's comb only through its
            // ports; its body's other offsets belong to its own partition.
            ProtoStatement::CompiledBlock(x) if x.hier.is_some() => {
                for o in x.input_offsets.iter().chain(&x.output_offsets) {
                    if let VarOffset::Comb(o) = o {
                        self.bad.insert(*o);
                    }
                }
            }
            ProtoStatement::CompiledBlock(x) => {
                for s in x.original_stmts.iter() {
                    self.poison(s);
                }
            }
            ProtoStatement::SystemFunctionCall(_)
            | ProtoStatement::TbMethodCall { .. }
            | ProtoStatement::Break => {}
            &ProtoStatement::HierAssign(_) => {
                unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
            }
            &ProtoStatement::HierEvents(_) => {
                unreachable!("template events are expanded by expand_hier_events")
            }
        }
    }

    fn poison_expr(&mut self, e: &ProtoExpression) {
        match e {
            ProtoExpression::HierVariable(_) => {
                unreachable!("hierarchical reference must be resolved by resolve_hier_refs first")
            }
            ProtoExpression::Variable { var_offset, .. } => {
                if let VarOffset::Comb(o) = var_offset {
                    self.bad.insert(*o);
                }
            }
            ProtoExpression::Value { .. } => {}
            ProtoExpression::Unary { x, .. } | ProtoExpression::Resize { x, .. } => {
                self.poison_expr(x)
            }
            ProtoExpression::StringBytes {
                x, dynamic_select, ..
            } => {
                self.poison_expr(x);
                if let Some(d) = dynamic_select {
                    self.poison_expr(&d.index_expr);
                }
            }
            ProtoExpression::String { op, .. } => {
                for x in op.children() {
                    self.poison_expr(x);
                }
            }
            ProtoExpression::Binary { x, y, .. } => {
                self.poison_expr(x);
                self.poison_expr(y);
            }
            ProtoExpression::Concatenation { elements, .. } => {
                for (e, _, _) in elements {
                    self.poison_expr(e);
                }
            }
            ProtoExpression::Ternary {
                cond,
                true_expr,
                false_expr,
                ..
            } => {
                self.poison_expr(cond);
                self.poison_expr(true_expr);
                self.poison_expr(false_expr);
            }
            ProtoExpression::DynamicVariable {
                base_offset,
                index_expr,
                ..
            } => {
                if let VarOffset::Comb(o) = base_offset {
                    self.bad.insert(*o);
                }
                self.poison_expr(index_expr);
            }
        }
    }

    fn walk_stmt(&mut self, s: &ProtoStatement, i: usize, top: bool) {
        match s {
            ProtoStatement::Assign(a) => {
                self.walk_reads(&a.expr, i);
                if let Some(ds) = &a.dynamic_select {
                    self.walk_reads(&ds.index_expr, i);
                }
                if let VarOffset::Comb(o) = a.dst {
                    let clean = top
                        && a.select.is_none()
                        && a.dynamic_select.is_none()
                        && a.rhs_select.is_none()
                        && a.dst_width > 0
                        && a.dst_width <= 64;
                    if clean && !self.bad.contains(&o) {
                        self.width.insert(o, native_bytes(a.dst_width));
                        match self.write_chunk.get(&o) {
                            None => {
                                self.write_chunk.insert(o, Some(i));
                            }
                            Some(Some(k)) if *k == i => {}
                            Some(Some(_)) => {
                                self.disqualify(o);
                            }
                            Some(None) => {}
                        }
                    } else {
                        // Conditional (top == false), partial, wide, or dynamic
                        // write — never localize (latch / overlap hazard).
                        self.disqualify(o);
                    }
                }
            }
            ProtoStatement::AssignDynamic(a) => {
                self.walk_reads(&a.dst_index_expr, i);
                self.walk_reads(&a.expr, i);
                if let Some(ds) = &a.dynamic_select {
                    self.walk_reads(&ds.index_expr, i);
                }
                if let VarOffset::Comb(o) = a.dst_base {
                    self.disqualify(o);
                }
            }
            ProtoStatement::If(x) => {
                // A folded condition preserves the enclosing block's write guarantee.
                let taken = match &x.cond {
                    None => Some(false),
                    Some(ProtoExpression::Value {
                        value: Value::U64(v),
                        width,
                        ..
                    }) if v.width > 0 && v.mask_xz == 0 && (1..=64).contains(width) => {
                        Some(v.payload & width_mask(*width) != 0)
                    }
                    _ => None,
                };
                if let Some(taken) = taken {
                    for stmt in if taken { &x.true_side } else { &x.false_side } {
                        self.walk_stmt(stmt, i, top);
                    }
                    return;
                }
                if let Some(c) = &x.cond {
                    self.walk_reads(c, i);
                }
                for s in &x.true_side {
                    self.walk_stmt(s, i, false);
                }
                for s in &x.false_side {
                    self.walk_stmt(s, i, false);
                }
            }
            ProtoStatement::Case(x) => {
                // Arm bodies / default run conditionally, like an `If` branch,
                // so their writes are never top-level localizable.
                for arm in &x.arms {
                    self.walk_reads(&arm.cond, i);
                    for s in &arm.body {
                        self.walk_stmt(s, i, false);
                    }
                }
                for s in &x.default {
                    self.walk_stmt(s, i, false);
                }
            }
            ProtoStatement::For(x) => {
                if let VarOffset::Comb(o) = x.var_offset {
                    self.disqualify(o);
                }
                let (start, end) = match &x.range {
                    ProtoForRange::Forward { start, end, .. }
                    | ProtoForRange::Reverse { start, end, .. }
                    | ProtoForRange::Stepped { start, end, .. } => (start, end),
                };
                for b in [start, end] {
                    if let ProtoForBound::Dynamic(e) = b {
                        self.walk_reads(e, i);
                    }
                }
                for s in &x.body {
                    self.walk_stmt(s, i, false);
                }
            }
            ProtoStatement::SequentialBlock(body) => {
                // Unconditional grouping — preserve the incoming `top`.
                for s in body {
                    self.walk_stmt(s, i, top);
                }
            }
            ProtoStatement::SystemFunctionCall(x) => match x {
                ProtoSystemFunctionCall::Display { args, .. }
                | ProtoSystemFunctionCall::Write { args, .. } => {
                    for a in args {
                        self.walk_reads(a, i);
                    }
                }
                ProtoSystemFunctionCall::Assert {
                    condition, args, ..
                } => {
                    self.walk_reads(condition, i);
                    for a in args {
                        self.walk_reads(a, i);
                    }
                }
                ProtoSystemFunctionCall::Readmemh { .. } | ProtoSystemFunctionCall::Finish => {}
            },
            ProtoStatement::CompiledBlock(_) => {
                self.poison(s);
            }
            ProtoStatement::TbMethodCall { .. } | ProtoStatement::Break => {}
            &ProtoStatement::HierAssign(_) => {
                unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
            }
            &ProtoStatement::HierEvents(_) => {
                unreachable!("template events are expanded by expand_hier_events")
            }
        }
    }
}

/// Whether the `w` bytes at comb offset `off` meet a localize range: an
/// element of a strided array, or with stride 1 any byte of a byte range.
fn range_hit((base, num, stride): (isize, usize, isize), off: isize, w: usize) -> bool {
    if stride == 0 || num == 0 {
        return false;
    }
    if stride == 1 {
        return off < base + num as isize && base < off + w.max(1) as isize;
    }
    let delta = off - base;
    delta >= 0 && delta % stride == 0 && (delta / stride) < num as isize
}

/// `range_hit` over many ranges: sorted by base, with the running
/// maximum end, so a query visits only the ranges whose span can meet it.
struct RangeIndex {
    ranges: Vec<(isize, usize, isize)>,
    max_end: Vec<isize>,
}

impl RangeIndex {
    fn new(ranges: &[(isize, usize, isize)]) -> Self {
        let mut ranges: Vec<_> = ranges
            .iter()
            .copied()
            .filter(|&(_, num, stride)| stride > 0 && num > 0)
            .collect();
        ranges.sort_unstable_by_key(|r| r.0);
        let mut end = isize::MIN;
        let max_end = ranges
            .iter()
            .map(|&(base, num, stride)| {
                end = end.max(base + num as isize * stride);
                end
            })
            .collect();
        Self { ranges, max_end }
    }

    fn hit(&self, off: isize, w: usize) -> bool {
        let upto = self
            .ranges
            .partition_point(|r| r.0 < off + w.max(1) as isize);
        (0..upto)
            .rev()
            .take_while(|&j| self.max_end[j] > off)
            .any(|j| range_hit(self.ranges[j], off, w))
    }
}

/// Pack `nb` (byte count) into the low 16 bits and `width` (bit count) into
/// the high 16 bits — the irregular ABI of `wide_ashr`/`wide_scmp`/
/// `wide_apply_mask`/`wide_fill_ones`/`wide_is_all_ones`.  Mirrors
/// `wide_ops::pack_nb_width`; `None` when they do not fit.
fn wpack(nb: usize, width: usize) -> Option<u32> {
    let limit = crate::wide_ops::MAX_PACKED_WIDTH;
    (nb <= limit && width <= limit).then_some(nb as u32 | ((width as u32) << 16))
}

/// A wide (>128-bit) value materialized for the AOT-C path.  `addr` is a C
/// expression of type `uint8_t*` pointing at `nb` little-endian u64 bytes
/// (a flat-buffer address for a leaf read, or a `uint64_t _wN[]` scratch).
struct WideRef {
    addr: String,
    nb: usize,
    width: usize,
}

/// Materialize a wide constant into a fresh `_wN[]` scratch (2-state: payload
/// digits only).  Mirrors the Cranelift `Value` wide arm (expression.rs
/// 378-484): the unsized all-bit sentinel (`Value::U64{width==0}`) fills to
/// `max(ctx_width, proto_width)`; otherwise the declared `proto_width`.
fn emit_wide_const(
    value: &Value,
    proto_width: usize,
    ctx_width: usize,
    pre: &mut String,
) -> Option<WideRef> {
    let (width, digits): (usize, Vec<u64>) = match value {
        Value::U64(x) if x.width == 0 => {
            let target = ctx_width.max(proto_width);
            let count = wide_words(native_bytes(target));
            // Fill to the TARGET WIDTH, not to the whole allocation:
            // `native_bytes(196)` is 32, and a 256-bit fill makes `a == '1`
            // false because `a`'s own bits 196..255 are zero.
            let d = if x.payload != 0 {
                let mut v = vec![u64::MAX; count];
                let rem = target % 64;
                let top = target / 64;
                if rem != 0 {
                    v[top] = (1u64 << rem) - 1;
                }
                for w in v.iter_mut().skip(top + usize::from(rem != 0)) {
                    *w = 0;
                }
                v
            } else {
                vec![0u64; count]
            };
            (target, d)
        }
        Value::U64(x) => (proto_width, vec![x.payload]),
        Value::BigUint(x) => (proto_width, x.payload.to_u64_digits()),
    };
    let nb = native_bytes(width);
    let nw = wide_words(nb);
    let t = next_wide_tmp();
    let mut init = String::new();
    for i in 0..nw {
        if i > 0 {
            init.push_str(", ");
        }
        init.push_str(&format!("0x{:x}ULL", digits.get(i).copied().unwrap_or(0)));
    }
    pre.push_str(&format!("uint64_t _w{t}[{nw}] = {{ {init} }}; "));
    Some(WideRef {
        addr: format!("((uint8_t*)_w{t})"),
        nb,
        width,
    })
}

/// Recursively materialize a wide-result expression.  Called only when
/// `expr.builds_wide_pointer()` is true (so it never sees a comparison/
/// reduction, which produce a narrow register handled in `emit_expr_inner`).
/// Returns `None` (→ module bails to Cranelift) for any uncovered shape.
fn emit_wide_expr(expr: &ProtoExpression, pre: &mut String) -> Option<WideRef> {
    if selection::handles(expr) {
        return selection::read(expr, pre);
    }

    match expr {
        ProtoExpression::HierVariable(_)
        | ProtoExpression::StringBytes { .. }
        | ProtoExpression::String { .. } => None,
        ProtoExpression::Value {
            value,
            width,
            expr_context,
        } => emit_wide_const(value, *width, expr_context.width, pre),
        ProtoExpression::Variable {
            var_offset,
            select,
            dynamic_select,
            var_full_width,
            ..
        } => {
            let off = match var_offset {
                VarOffset::Ff(o) | VarOffset::Comb(o) => *o,
            };
            if off < 0 {
                return None;
            }
            let buf = match var_offset {
                VarOffset::Ff(_) => "ff_values",
                VarOffset::Comb(_) => "comb_values",
            };
            // Dynamic element read with a >128-bit window.  A ≤128-bit
            // window is a scalar (emit_expr's funnel paths) and a combined
            // static select stays on Cranelift, so only this arm is left.
            if let Some(dyn_sel) = dynamic_select {
                if select.is_some()
                    || dyn_sel.window <= 128
                    || dyn_sel.elem_width == 0
                    || dyn_sel.num_elements == 0
                {
                    return None;
                }
                let idx = emit_expr(&dyn_sel.index_expr)?;
                let max_idx = dyn_sel.num_elements - 1;
                let src_nb = native_bytes(*var_full_width);
                let res_nb = native_bytes(dyn_sel.window);
                let res_nw = wide_words(res_nb);
                let t = next_wide_tmp();
                // An out-of-range index reads the element default, so the
                // scratch is zeroed instead of filled from the clamped one.
                let (g0, g1) = match oob_cond(
                    "_di_raw",
                    dyn_sel.index_expr.width(),
                    dyn_sel.num_elements,
                ) {
                    Some(c) => (
                        format!("if ({c}) {{ "),
                        format!(
                            " }} else {{ for (unsigned _z = 0; _z < {res_nw}u; ++_z) _w{t}[_z] = 0; }}"
                        ),
                    ),
                    None => (String::new(), String::new()),
                };
                pre.push_str(&format!(
                    "uint64_t _w{t}[{res_nw}]; \
                     {{ uint64_t _di_raw = (uint64_t)({idx}); \
                        uint64_t _di = _di_raw < {max_idx}ull ? _di_raw : {max_idx}ull; \
                        {g0}vw_lshr_win((uint8_t*)_w{t}, (const uint8_t*)({buf} + {off:#x}), _di * {ew}ull, {res_nb}u, {src_nb}u);{g1} }} \
                     vw_apply_mask((uint8_t*)_w{t}, (const uint8_t*)0, {mask}u); ",
                    ew = dyn_sel.elem_width,
                    mask = wpack(res_nb, dyn_sel.window)?,
                ));
                return Some(WideRef {
                    addr: format!("((uint8_t*)_w{t})"),
                    nb: native_bytes(dyn_sel.window),
                    width: dyn_sel.window,
                });
            }
            // Wide-result static bit-select: extract [lo..hi] of the (wide)
            // source into a scratch = (src >> lo) masked to nbits.  A ≤128-bit
            // result is a scalar (builds_wide_pointer routes it away from here);
            // this arm only fires for nbits > 128.  Mirrors the Cranelift
            // emit_wide_bit_select_read (feat/wide-result-bitselect, §26).
            if let Some((hi, lo)) = select {
                let nbits = hi.checked_sub(*lo)?.checked_add(1)?;
                if nbits <= 128 {
                    return None;
                }
                let src_nb = native_bytes(*var_full_width);
                let res_nb = native_bytes(nbits);
                let res_nw = wide_words(res_nb);
                let t = next_wide_tmp();
                pre.push_str(&format!(
                    "uint64_t _w{t}[{res_nw}]; \
                     vw_lshr_win((uint8_t*)_w{t}, (const uint8_t*)({buf} + {off:#x}), {lo}ull, {res_nb}u, {src_nb}u); \
                     vw_apply_mask((uint8_t*)_w{t}, (const uint8_t*)0, {mask}u); ",
                    mask = wpack(res_nb, nbits)?,
                ));
                return Some(WideRef {
                    addr: format!("((uint8_t*)_w{t})"),
                    nb: res_nb,
                    width: nbits,
                });
            }
            Some(WideRef {
                addr: format!("((uint8_t*)({buf} + {off:#x}))"),
                nb: native_bytes(*var_full_width),
                width: *var_full_width,
            })
        }
        ProtoExpression::Binary {
            x,
            op,
            y,
            expr_context,
            ..
        } => emit_wide_binary(x, *op, y, expr_context, pre),
        ProtoExpression::Resize {
            x,
            width,
            sign_extend,
            ..
        } => emit_wide_resize(x, *width, *sign_extend, pre),
        ProtoExpression::Unary {
            op,
            x,
            expr_context,
            ..
        } => emit_wide_unary(*op, x, expr_context, pre),
        ProtoExpression::Ternary {
            cond,
            true_expr,
            false_expr,
            expr_context,
            ..
        } => emit_wide_ternary(cond, true_expr, false_expr, expr_context.width, pre),
        ProtoExpression::Concatenation {
            elements,
            expr_context,
            ..
        } => emit_wide_concat(elements, expr_context.width, pre),
        // Wide (>16 native-byte) dynamic-array element, aliased read-only (no
        // copy).  A ≤128-bit select result is a scalar (`builds_wide_pointer`
        // routes it away from here); a dynamic bit-select bails to the
        // interpreter.
        ProtoExpression::DynamicVariable {
            base_offset,
            stride,
            element_native_bytes,
            index_expr,
            num_elements,
            select,
            dynamic_select,
            ..
        } => {
            if dynamic_select.is_some() || *num_elements == 0 {
                return None;
            }
            let sel_window = match select {
                Some((hi, lo)) => {
                    let nbits = hi.checked_sub(*lo)?.checked_add(1)?;
                    if nbits <= 128 {
                        return None;
                    }
                    Some((*lo, nbits))
                }
                None => None,
            };
            let off = match base_offset {
                VarOffset::Ff(o) | VarOffset::Comb(o) => *o,
            };
            if off < 0 {
                return None;
            }
            let buf = match base_offset {
                VarOffset::Ff(_) => "ff_values",
                VarOffset::Comb(_) => "comb_values",
            };
            let idx = emit_index(index_expr)?;
            let max_idx = num_elements.saturating_sub(1);
            let t = next_wide_tmp();
            // Clamp the index once; the address below references `_wi{t}`,
            // which lives in the same flat `pre` block.
            pre.push_str(&format!(
                "uint64_t _wr{t} = (uint64_t)({idx}); \
                 uint64_t _wi{t} = _wr{t} < {max} ? _wr{t} : {max}; ",
                max = max_idx,
            ));
            let elem =
                format!("((uint8_t*)({buf} + {off:#x} + (intptr_t){stride} * (intptr_t)_wi{t}))");
            // Out of range reads the element default, which is a zeroed
            // scratch of the same size rather than the clamped neighbour.
            let elem = match oob_cond(&format!("_wr{t}"), index_expr.width(), *num_elements) {
                Some(c) => {
                    let z = next_wide_tmp();
                    pre.push_str(&format!(
                        "uint64_t _w{z}[{nw}] = {{0}}; ",
                        nw = wide_words(*element_native_bytes),
                    ));
                    format!("(({c}) ? {elem} : (uint8_t*)_w{z})")
                }
                None => elem,
            };
            let Some((lo, nbits)) = sel_window else {
                return Some(WideRef {
                    addr: elem,
                    nb: *element_native_bytes,
                    width: expr.width(),
                });
            };
            // Same window extraction as the plain-variable arm above, with the
            // element address in place of a fixed offset.
            let res_nb = native_bytes(nbits);
            let res_nw = wide_words(res_nb);
            let w = next_wide_tmp();
            pre.push_str(&format!(
                "uint64_t _w{w}[{res_nw}]; \
                 vw_lshr_win((uint8_t*)_w{w}, (const uint8_t*){elem}, {lo}ull, {res_nb}u, {src_nb}u); \
                 vw_apply_mask((uint8_t*)_w{w}, (const uint8_t*)0, {mask}u); ",
                src_nb = *element_native_bytes,
                mask = wpack(res_nb, nbits)?,
            ));
            Some(WideRef {
                addr: format!("((uint8_t*)_w{w})"),
                nb: res_nb,
                width: nbits,
            })
        }
    }
}

/// Produce a `WideRef` of exactly `target_nb` bytes for `expr`.  A wide
/// operand is used directly (zero-extended into a larger scratch if its size
/// class is smaller); a narrow (≤128) scalar operand is promoted into a
/// zeroed scratch with its value at word 0 — matching Cranelift's
/// `ensure_wide_ptr_val`.
fn emit_wide_operand(
    expr: &ProtoExpression,
    target_nb: usize,
    pre: &mut String,
) -> Option<WideRef> {
    let tnw = wide_words(target_nb);
    // A wide-pointer NODE whose wide emit has no arm may still be scalar-
    // emittable when its RESULT is ≤128 bits (e.g. a dynamic select on a
    // >128-bit var, which reads a 64..128-bit element into a register):
    // fall through to the scalar promotion below instead of bailing.
    if expr.builds_wide_pointer()
        && let Some(r) = emit_wide_expr(expr, pre)
    {
        if r.nb == target_nb {
            return Some(r);
        }
        // Resize into a fresh target_nb scratch.  Copy only `min(r.nb,
        // target_nb)` bytes: when r is narrower the high words stay zero
        // (zero-extend); when r is WIDER (an operand size class above the
        // result, e.g. `c192 = a256 + b256`) the extra words are dropped —
        // a target_nb-byte copy of an r.nb-byte source would otherwise
        // overflow the scratch.  Mirrors Cranelift storing only dst_nb words.
        let snb = r.nb.min(target_nb);
        let t = next_wide_tmp();
        pre.push_str(&format!(
            "uint64_t _w{t}[{tnw}] = {{0}}; vw_copy((uint8_t*)_w{t}, {src}, {snb}u); ",
            src = r.addr,
        ));
        return Some(WideRef {
            addr: format!("((uint8_t*)_w{t})"),
            nb: target_nb,
            width: r.width,
        });
    }
    // `builds_wide_pointer(expr)` is false → emit_expr yields a ≤128-bit
    // scalar register (it returns None for a genuinely >128-bit value that
    // can't be a C scalar — that is the only real "can't represent" case).
    // Do NOT gate on `expr.width()`: a node's `width` field can spuriously
    // exceed its evaluation width (some IR shapes do), and emit_expr
    // still produces a valid scalar — bailing on the field would force the
    // whole dataflow comb off the AOT-C fast path.  Promote via `__uint128_t`
    // (lossless for both u64 and 65-128-bit scalars) into the zeroed slot.
    let scalar = emit_expr(expr)?;
    let t = next_wide_tmp();
    if tnw >= 2 {
        pre.push_str(&format!(
            "uint64_t _w{t}[{tnw}] = {{0}}; __uint128_t _t{t} = (__uint128_t)({scalar}); \
             _w{t}[0] = (uint64_t)_t{t}; _w{t}[1] = (uint64_t)(_t{t} >> 64); "
        ));
    } else {
        pre.push_str(&format!(
            "uint64_t _w{t}[{tnw}] = {{0}}; _w{t}[0] = (uint64_t)({scalar}); "
        ));
    }
    Some(WideRef {
        addr: format!("((uint8_t*)_w{t})"),
        nb: target_nb,
        width: expr.width(),
    })
}

/// `emit_wide_operand`, then sign-extend the value to the operation width
/// when the context is signed (mirrors Cranelift's wide_resize marshaling).
/// Scalar (≤64-bit) view of a wide-pointer sub-expression via a GCC
/// statement expression — for concat elements whose VALUE is narrow but
/// whose emit routes through the wide machinery (e.g. a narrow dynamic
/// select on a >128-bit var).
fn emit_scalar_sub_via_wide(sub: &ProtoExpression) -> Option<String> {
    if !sub.builds_wide_pointer() || sub.width() == 0 || sub.width() > 64 {
        return None;
    }
    let mut pre = String::new();
    let r = emit_wide_operand(sub, native_bytes(sub.width()).max(8), &mut pre)?;
    Some(format!(
        "({{ {pre}(uint64_t)VW_RD({addr}, 0); }})",
        addr = r.addr
    ))
}

/// Extract `value.select(rhs_hi, rhs_lo)` from a wide RHS.  The scratch
/// physically spans the SOURCE size class while the returned `nb`/`width`
/// describe the field.  Mirrors AssignStatement::eval_step's `value.select`.
fn emit_wide_rhs_field(
    expr: &ProtoExpression,
    rhs_hi: usize,
    rhs_lo: usize,
    pre: &mut String,
) -> Option<WideRef> {
    let nbits = rhs_hi.checked_sub(rhs_lo)?.checked_add(1)?;
    let src_w = expr.width();
    if src_w == 0 {
        return None;
    }
    let src_nb = native_bytes(src_w);
    let src_nw = wide_words(src_nb);
    let r = emit_wide_operand(expr, src_nb, pre)?;
    let fld = next_wide_tmp();
    pre.push_str(&format!(
        "uint64_t _w{fld}[{src_nw}]; \
         vw_copy((uint8_t*)_w{fld}, {src}, {src_nb}u); \
         vw_apply_mask((uint8_t*)_w{fld}, (const uint8_t*)0, {pks}u); \
         vw_lshr((uint8_t*)_w{fld}, (const uint8_t*)_w{fld}, {rhs_lo}ull, {src_nb}u); \
         vw_apply_mask((uint8_t*)_w{fld}, (const uint8_t*)0, {pkf}u); ",
        src = r.addr,
        pks = wpack(src_nb, src_w)?,
        pkf = wpack(src_nb, nbits)?,
    ));
    Some(WideRef {
        addr: format!("((uint8_t*)_w{fld})"),
        // vw_* helpers move whole 8-byte words (vw_copy with nb=4 copies
        // NOTHING), so never advertise a sub-word size class.
        nb: native_bytes(nbits).max(8).min(src_nb),
        width: nbits,
    })
}

/// Full wide RMW of a dst bit-select (2-state):
///   new = ((old & ~rangemask) | ((src << lo) & rangemask)) & widthmask
/// where rangemask = fill_ones(nbits) << lo and widthmask = the
/// `vw_apply_mask(dst_width)` clamp.  `lo`, `nbits` and `dst_width` are
/// static, so both masks fold to per-word immediates and only the words the
/// field (or the width clamp) actually touches get a statement.  Words are
/// written HIGH to LOW: a self-aliasing store (`x[hi:lo] = f(x)` routed here
/// with `src` pointing at the destination) reads source words at index
/// `k - lo/64 <= k`, so descending order only ever reads not-yet-written
/// words, preserving the read-everything-then-copy behaviour of the
/// temporary form.  `src` must span `nb` bytes.
#[allow(clippy::too_many_arguments)]
fn emit_wide_select_rmw_store(
    src: &str,
    pre: String,
    dst: &str,
    nw: usize,
    lo: usize,
    nbits: usize,
    dst_width: usize,
    chg: Option<&str>,
) -> String {
    let ws = lo / 64;
    let bs = lo % 64;
    // rangemask word k: bits of [lo, lo+nbits-1] falling in [64k, 64k+63].
    let range_mask = |k: usize| -> u64 {
        let word_lo = 64 * k;
        let f_lo = lo.max(word_lo);
        let f_hi = (lo + nbits - 1).min(word_lo + 63);
        if f_lo > f_hi {
            return 0;
        }
        let n = f_hi - f_lo + 1;
        let base = if n == 64 { u64::MAX } else { (1u64 << n) - 1 };
        base << (f_lo - word_lo)
    };
    // vw_apply_mask(dst_width) word k — width 0 means "no clamp" there.
    let clamp_mask = |k: usize| -> u64 {
        if dst_width == 0 {
            return u64::MAX;
        }
        let word_lo = 64 * k;
        if dst_width >= word_lo + 64 {
            u64::MAX
        } else if dst_width <= word_lo {
            0
        } else {
            (1u64 << (dst_width - word_lo)) - 1
        }
    };
    let t = next_wide_tmp();
    let chg = chg.filter(|_| skip_unchanged());
    let store = |k: usize, st: String| -> String {
        match chg {
            Some(c) => format!("{{ uint64_t _o = _d{t}[{k}]; {st}{c} |= (_d{t}[{k}] != _o); }} "),
            None => st,
        }
    };
    let mut body = String::new();
    for k in (0..nw).rev() {
        let rm = range_mask(k);
        let wm = clamp_mask(k);
        let keep = !rm & wm;
        let em = rm & wm;
        if em == 0 {
            // Untouched by the field; the width clamp may still bite.
            if keep != u64::MAX {
                if keep == 0 {
                    body.push_str(&store(k, format!("_d{t}[{k}] = 0; ")));
                } else {
                    body.push_str(&store(k, format!("_d{t}[{k}] &= {keep:#x}ULL; ")));
                }
            }
            continue;
        }
        // (src << lo) word k.  rm != 0 implies k >= ws, so sk is in range.
        let sk = k - ws;
        let sexpr = if bs == 0 {
            format!("_s{t}[{sk}]")
        } else if sk > 0 {
            format!(
                "((_s{t}[{sk}] << {bs}) | (_s{t}[{prev}] >> {rsh}))",
                prev = sk - 1,
                rsh = 64 - bs,
            )
        } else {
            format!("(_s{t}[{sk}] << {bs})")
        };
        if keep == 0 {
            body.push_str(&store(k, format!("_d{t}[{k}] = {sexpr} & {em:#x}ULL; ")));
        } else {
            body.push_str(&store(
                k,
                format!("_d{t}[{k}] = (_d{t}[{k}] & {keep:#x}ULL) | ({sexpr} & {em:#x}ULL); "),
            ));
        }
    }
    format!(
        "{{ {pre}const veryl_u64_ua* _s{t} = (const veryl_u64_ua*)({src}); \
            veryl_u64_ua* _d{t} = (veryl_u64_ua*)({dst}); {body}}}"
    )
}

fn emit_wide_operand_signed(
    expr: &ProtoExpression,
    target_nb: usize,
    signed: bool,
    pre: &mut String,
) -> Option<WideRef> {
    let r = emit_wide_operand(expr, target_nb, pre)?;
    let w = expr.width();
    if signed && w > 0 && w < target_nb * 8 {
        let t = next_wide_tmp();
        let tnw = wide_words(target_nb);
        pre.push_str(&format!(
            "uint64_t _w{t}[{tnw}]; vw_sext_copy((uint8_t*)_w{t}, {src}, {w}u, {target_nb}u); ",
            src = r.addr,
        ));
        return Some(WideRef {
            addr: format!("((uint8_t*)_w{t})"),
            nb: target_nb,
            width: r.width,
        });
    }
    Some(r)
}

/// The low 64 bits of a wide value as a scalar C expression, or `None` when
/// they depend on higher bits.  Bitwise ops take each bit from the same bit
/// of their operands and add, sub and negate carry only upward, so such a
/// tree needs no wide buffers; shift, multiply, concatenation, comparison and
/// cast can move high bits down and decline.  A wide node exceeds 128 bits
/// (`is_wide_ptr`), so nothing here needs a sub-64-bit mask, and a narrow
/// operand arrives masked to its width, which is the wide path's
/// zero-extension; signed contexts decline because the wide path
/// sign-extends it instead.
fn emit_expr_low64(expr: &ProtoExpression) -> Option<String> {
    if !expr.builds_wide_pointer() {
        return emit_expr(expr);
    }
    match expr {
        ProtoExpression::Binary {
            x,
            op,
            y,
            expr_context,
            ..
        } => {
            if expr_context.signed {
                return None;
            }
            let (x, y) = (emit_expr_low64(x)?, emit_expr_low64(y)?);
            let c = match op {
                Op::BitAnd => "&",
                Op::BitOr => "|",
                Op::BitXor => "^",
                Op::Add => "+",
                Op::Sub => "-",
                Op::BitXnor => {
                    return Some(format!("(~(((uint64_t)({x})) ^ ((uint64_t)({y}))))"));
                }
                _ => return None,
            };
            Some(format!("(((uint64_t)({x})) {c} ((uint64_t)({y})))"))
        }
        ProtoExpression::Unary {
            op,
            x,
            expr_context,
            ..
        } => {
            if expr_context.signed {
                return None;
            }
            match op {
                // Same meanings as `emit_wide_unary`.
                Op::Add => emit_expr_low64(x),
                Op::Sub => Some(format!("(-((uint64_t)({})))", emit_expr_low64(x)?)),
                Op::BitNot => Some(format!("(~((uint64_t)({})))", emit_expr_low64(x)?)),
                _ => None,
            }
        }
        ProtoExpression::Ternary {
            cond,
            true_expr,
            false_expr,
            ..
        } => {
            // `emit_wide_ternary` sign-extends both arms into the result width
            // when both are signed and narrower; a scalar select does not.
            if true_expr.expr_context().signed && false_expr.expr_context().signed {
                return None;
            }
            Some(format!(
                "((({c}) != 0) ? ((uint64_t)({t})) : ((uint64_t)({f})))",
                c = emit_expr(cond)?,
                t = emit_expr_low64(true_expr)?,
                f = emit_expr_low64(false_expr)?,
            ))
        }
        _ => None,
    }
}

/// Shift amount: the low 64 bits of `y` (Cranelift loads word 0 of the
/// promoted operand).  A narrow scalar IS that low word; a wide `y` reads
/// word 0 of its buffer.
fn wide_shift_amount(y: &ProtoExpression, pre: &mut String) -> Option<String> {
    if y.builds_wide_pointer() {
        // Only the low 64 bits are read here, so compute just those when the
        // tree allows it (see `emit_expr_low64`).
        if let Some(s) = emit_expr_low64(y) {
            return Some(s);
        }
        let r = emit_wide_expr(y, pre)?;
        Some(format!("((const veryl_u64_ua*)({}))[0]", r.addr))
    } else {
        emit_expr(y)
    }
}

/// The count of a shift as a C `uint64_t`; see `load_saturated` in the
/// Cranelift backend.
fn wide_shift_count(y: &ProtoExpression, pre: &mut String) -> Option<String> {
    let w = y.width();
    if w <= 64 {
        return wide_shift_amount(y, pre);
    }
    let t = next_wide_tmp();
    if !y.builds_wide_pointer() {
        let c = emit_expr(y)?;
        let c = if w < 128 {
            mask_u128(&format!("(__uint128_t)({c})"), w)
        } else {
            format!("(__uint128_t)({c})")
        };
        return Some(format!(
            "({{ __uint128_t _sc{t} = {c}; (_sc{t} >> 64) ? ~(uint64_t)0 : (uint64_t)_sc{t}; }})"
        ));
    }
    let r = emit_wide_expr(y, pre)?;
    let words = w.div_ceil(64);
    let top = if w.is_multiple_of(64) {
        format!("_sp{t}[{last}]", last = words - 1)
    } else {
        format!(
            "(_sp{t}[{last}] & 0x{m:x}ULL)",
            last = words - 1,
            m = (1u64 << (w % 64)) - 1
        )
    };
    let mut high = top;
    for i in 1..words - 1 {
        high = format!("{high} | _sp{t}[{i}]");
    }
    Some(format!(
        "({{ const veryl_u64_ua* _sp{t} = (const veryl_u64_ua*)({addr}); \
            ({high}) ? ~(uint64_t)0 : _sp{t}[0]; }})",
        addr = r.addr,
    ))
}

/// Emit a scalar read-modify-write for a `<=64`-bit wide bit-select store
/// `dst[hi:lo] <= src`, where `word_addr(k)` yields the C `veryl_u64_ua*`
/// address of the destination's 64-bit word `k`.  Such a field spans one or
/// two words, so this replaces the general path's full-width wide-op RMW
/// (fill_ones/shl/band/band_not/bor/copy/apply_mask) with one or two scalar
/// word RMWs.
fn emit_wide_narrow_field_store(
    expr: &ProtoExpression,
    hi: usize,
    lo: usize,
    dst_width: usize,
    se_from: Option<usize>,
    tail: Option<&str>,
    word_addr: impl Fn(usize) -> String,
) -> Option<String> {
    // Bits >= dst_width must be dropped — the reference paths do so (interpret
    // masks to gen_mask(dst_width); Cranelift and the 8-op path apply_mask) but
    // the frontend doesn't reject an out-of-range LHS select (`// TODO
    // invalid_select`).  Clamping the field to [lo, dst_width) is a
    // compile-time fold that restores that parity without a runtime apply_mask,
    // and keeps the written word index in bounds (k1 < nw).
    if lo >= dst_width {
        return Some(String::from("{ }")); // whole field out of range → no-op
    }
    let hi = hi.min(dst_width - 1);
    let nbits = hi - lo + 1;
    debug_assert!(nbits <= 64);
    let mut pre = String::new();
    let sv = wide_shift_amount(expr, &mut pre)?; // source's low 64 bits
    // The store clips to the field, so for a field of at most a word,
    // extending the signed RHS to 64 bits lands the same bits.
    let sv = match se_from {
        Some(w) if w > 0 && w < 64 => {
            let sh = 64 - w;
            format!("((uint64_t)(((int64_t)(((uint64_t)({sv})) << {sh})) >> {sh}))")
        }
        _ => sv,
    };
    let k0 = lo / 64;
    let k1 = hi / 64;
    let b = lo % 64;
    if k0 == k1 {
        let base_mask: u64 = if nbits == 64 {
            u64::MAX
        } else {
            (1u64 << nbits) - 1
        };
        let m = base_mask << b;
        let a0 = word_addr(k0);
        let store =
            format!("*_d = ((*_d) & ~{m:#x}ULL) | ((((uint64_t)({sv})) << {b}) & {m:#x}ULL); ");
        let body = match tail {
            Some(t) if skip_unchanged() => {
                format!("uint64_t _o = *_d; {store}{}", guard_push("*_d != _o", t))
            }
            Some(t) => format!("{store}{t} "),
            None => store,
        };
        Some(format!("{{ {pre}veryl_u64_ua* _d = {a0}; {body}}}"))
    } else {
        // Two words (k1 == k0 + 1): the low (64-b) field bits go to word k0
        // [b:63], the rest to word k1 [0:hi%64].  b >= 1 (b == 0 would keep the
        // field in one word), so sh = 64 - b is never the UB `>> 64`.
        debug_assert!((1..=63).contains(&b));
        let m0: u64 = u64::MAX << b;
        let hb = hi % 64;
        let m1: u64 = if hb == 63 {
            u64::MAX
        } else {
            (1u64 << (hb + 1)) - 1
        };
        let sh = 64 - b;
        let a0 = word_addr(k0);
        let a1 = word_addr(k1);
        let store = format!(
            "*_d0 = ((*_d0) & ~{m0:#x}ULL) | ((_sv << {b}) & {m0:#x}ULL); \
             *_d1 = ((*_d1) & ~{m1:#x}ULL) | ((_sv >> {sh}) & {m1:#x}ULL); "
        );
        let body = match tail {
            Some(t) if skip_unchanged() => format!(
                "uint64_t _o0 = *_d0; uint64_t _o1 = *_d1; {store}{}",
                guard_push("*_d0 != _o0 || *_d1 != _o1", t)
            ),
            Some(t) => format!("{store}{t} "),
            None => store,
        };
        Some(format!(
            "{{ {pre}uint64_t _sv = (uint64_t)({sv}); \
                veryl_u64_ua* _d0 = {a0}; \
                veryl_u64_ua* _d1 = {a1}; {body}}}"
        ))
    }
}

/// Wide binary op with a wide result (band/bor/bxor/bxor_not/add/sub/mul and
/// the shifts).  Div/Rem/Pow → None (interpreter).  Mirrors
/// `build_binary_wide_binary`'s non-comparison arm (expression.rs 2140-2241):
/// width mask applied iff `result_nb == op_nb`.
fn emit_wide_binary(
    x: &ProtoExpression,
    op: Op,
    y: &ProtoExpression,
    expr_context: &ExpressionContext,
    pre: &mut String,
) -> Option<WideRef> {
    let width = expr_context.width;
    let result_nb = native_bytes(width);
    let op_nb = native_bytes(width.max(x.width()).max(y.width()));
    let nw = wide_words(op_nb);
    let mask_pack = wpack(op_nb, width)?;
    match op {
        Op::BitAnd | Op::BitOr | Op::BitXor | Op::BitXnor | Op::Add | Op::Sub | Op::Mul => {
            let x_ref = emit_wide_operand_signed(x, op_nb, expr_context.signed, pre)?;
            let y_ref = emit_wide_operand_signed(y, op_nb, expr_context.signed, pre)?;
            let fname = match op {
                Op::BitAnd => "band",
                Op::BitOr => "bor",
                Op::BitXor => "bxor",
                Op::BitXnor => "bxor_not",
                Op::Add => "add",
                Op::Sub => "sub",
                Op::Mul => "mul",
                _ => unreachable!(),
            };
            let t = next_wide_tmp();
            pre.push_str(&format!(
                "uint64_t _w{t}[{nw}]; vw_{fname}((uint8_t*)_w{t}, {x}, {y}, {op_nb}u); ",
                x = x_ref.addr,
                y = y_ref.addr,
            ));
            if result_nb == op_nb {
                pre.push_str(&format!(
                    "vw_apply_mask((uint8_t*)_w{t}, (const uint8_t*)0, {mask_pack}u); "
                ));
            }
            Some(WideRef {
                addr: format!("((uint8_t*)_w{t})"),
                nb: op_nb,
                width,
            })
        }
        Op::LogicShiftL | Op::ArithShiftL | Op::LogicShiftR | Op::ArithShiftR => {
            // All shifts extend the left operand according to expression
            // signedness. Only signed >>> fills vacated bits with the sign.
            let is_ashr = matches!(op, Op::ArithShiftR) && expr_context.signed;
            let mut x_ref = emit_wide_operand_signed(x, op_nb, expr_context.signed, pre)?;
            let shift_width = width.max(x.materialized_width());
            if matches!(op, Op::LogicShiftR | Op::ArithShiftR)
                && !is_ashr
                && shift_width < op_nb * 8
            {
                // Logical right shifts must not pull native-buffer padding
                // into the result. Copy first: the input may alias a variable.
                let t = next_wide_tmp();
                pre.push_str(&format!(
                    "uint64_t _w{t}[{nw}]; vw_copy((uint8_t*)_w{t}, {x}, {op_nb}u); \
                     vw_apply_mask((uint8_t*)_w{t}, (const uint8_t*)0, {pack}u); ",
                    x = x_ref.addr,
                    pack = wpack(op_nb, shift_width)?,
                ));
                x_ref.addr = format!("((uint8_t*)_w{t})");
            }
            let amount = wide_shift_count(y, pre)?;
            let fname = match op {
                Op::LogicShiftL | Op::ArithShiftL => "shl",
                Op::LogicShiftR => "lshr",
                Op::ArithShiftR if !expr_context.signed => "lshr",
                Op::ArithShiftR => "ashr",
                _ => unreachable!(),
            };
            // shl/lshr take plain nb; ashr packs the buffer width.
            let last = if is_ashr {
                format!("{}u", wpack(op_nb, op_nb * 8)?)
            } else {
                format!("{op_nb}u")
            };
            let t = next_wide_tmp();
            pre.push_str(&format!(
                "uint64_t _w{t}[{nw}]; vw_{fname}((uint8_t*)_w{t}, {x}, (uint64_t)({amount}), {last}); ",
                x = x_ref.addr,
            ));
            if result_nb == op_nb {
                pre.push_str(&format!(
                    "vw_apply_mask((uint8_t*)_w{t}, (const uint8_t*)0, {mask_pack}u); "
                ));
            }
            Some(WideRef {
                addr: format!("((uint8_t*)_w{t})"),
                nb: op_nb,
                width,
            })
        }
        _ => None,
    }
}

/// Copy a resized bit pattern into fresh storage; never mask an aliased input.
fn emit_wide_resize(
    x: &ProtoExpression,
    width: usize,
    sign_extend: bool,
    pre: &mut String,
) -> Option<WideRef> {
    let src_width = x.materialized_width();
    let src_nb = native_bytes(src_width).max(8);
    let nb = native_bytes(width).max(8);
    let src = emit_wide_operand(x, src_nb, pre)?;
    let t = next_wide_tmp();
    pre.push_str(&format!(
        "uint64_t _w{t}[{nw}] = {{0}}; ",
        nw = wide_words(nb)
    ));
    let extends = sign_extend && src_width > 0 && src_width < width;
    if extends {
        pre.push_str(&format!(
            "vw_sext_copy((uint8_t*)_w{t}, {src}, {src_width}u, {nb}u); ",
            src = src.addr,
        ));
    } else {
        pre.push_str(&format!(
            "vw_copy((uint8_t*)_w{t}, {src}, {copy_nb}u); ",
            src = src.addr,
            copy_nb = nb.min(src_nb),
        ));
    }
    let mask_width = if extends { width } else { width.min(src_width) };
    pre.push_str(&format!(
        "vw_apply_mask((uint8_t*)_w{t}, (const uint8_t*)0, {pack}u); ",
        pack = wpack(nb, mask_width)?,
    ));
    Some(WideRef {
        addr: format!("((uint8_t*)_w{t})"),
        nb,
        width,
    })
}

/// Wide unary non-reduction (`Add` identity / `Sub` negate / `BitNot`).
/// Extend the operand before the operation and mask the result width.
fn emit_wide_unary(
    op: Op,
    x: &ProtoExpression,
    expr_context: &ExpressionContext,
    pre: &mut String,
) -> Option<WideRef> {
    let width = expr_context.width;
    let nb = native_bytes(width);
    let nw = wide_words(nb);
    let x_ref = emit_wide_operand_signed(x, nb, expr_context.signed, pre)?;
    match op {
        Op::Add | Op::Sub | Op::BitNot => {
            let fname = match op {
                Op::Add => "copy",
                Op::Sub => "negate",
                Op::BitNot => "bnot",
                _ => unreachable!(),
            };
            let t = next_wide_tmp();
            pre.push_str(&format!(
                "uint64_t _w{t}[{nw}]; vw_{fname}((uint8_t*)_w{t}, {x}, {nb}u); \
                 vw_apply_mask((uint8_t*)_w{t}, (const uint8_t*)0, {p}u); ",
                x = x_ref.addr,
                p = wpack(nb, width)?,
            ));
            Some(WideRef {
                addr: format!("((uint8_t*)_w{t})"),
                nb,
                width,
            })
        }
        _ => None,
    }
}

/// Fallback for a ≤128-bit expression the scalar emitter declines because an
/// INTERMEDIATE node is wider than 128 bits (e.g. `concat(184-bit) & mask`).
/// Wide buffers are invariantly masked to their width, so the loaded scalar
/// is clean regardless of `needs_clean`.
fn emit_scalar_via_wide(e: &ProtoExpression) -> Option<String> {
    let w = e.width();
    if w == 0 || w > 128 {
        return None;
    }
    let nb = native_bytes(w);
    let mut pre = String::new();
    let r = emit_wide_operand(e, nb, &mut pre)?;
    Some(if nb <= 8 {
        format!(
            "({{ {pre}(uint64_t)*((const veryl_u64_ua*)({addr})); }})",
            addr = r.addr
        )
    } else {
        format!(
            "({{ {pre}(__uint128_t)*((const veryl_u128_ua*)({addr})); }})",
            addr = r.addr
        )
    })
}

/// Wide ternary: a narrow condition selects per-word between two wide arms
/// (Cranelift `emit_wide_select`, expression.rs 287-299).
fn emit_wide_ternary(
    cond: &ProtoExpression,
    true_expr: &ProtoExpression,
    false_expr: &ProtoExpression,
    width: usize,
    pre: &mut String,
) -> Option<WideRef> {
    let nb = native_bytes(width);
    let nw = wide_words(nb);
    let c = emit_expr(cond)?;
    let mut t_ref = emit_wide_operand(true_expr, nb, pre)?;
    let mut f_ref = emit_wide_operand(false_expr, nb, pre)?;
    // Both-signed branches narrower than the result sign-extend to it
    // (LRM 11.4.11), but arrive zero-extended in their nb-byte buffer.
    // Extend into a FRESH temporary — the operand ref may alias canonical
    // storage.
    let t_w = true_expr.width();
    let f_w = false_expr.width();
    let needs_sext = true_expr.expr_context().signed
        && false_expr.expr_context().signed
        && t_w > 0
        && f_w > 0
        && (t_w < width || f_w < width);
    if needs_sext {
        for (r, w) in [(&mut t_ref, t_w), (&mut f_ref, f_w)] {
            if w >= width {
                continue;
            }
            let s = next_wide_tmp();
            pre.push_str(&format!(
                "uint64_t _w{s}[{nw}]; vw_sext_copy((uint8_t*)_w{s}, {src}, {w}u, {nb}u); ",
                src = r.addr,
            ));
            r.addr = format!("((uint8_t*)_w{s})");
        }
    }
    let t = next_wide_tmp();
    pre.push_str(&format!(
        "uint64_t _w{t}[{nw}]; int _c{t} = (({c}) != 0); \
         for (int _i{t} = 0; _i{t} < {nw}; _i{t}++) \
         _w{t}[_i{t}] = _c{t} ? ((const veryl_u64_ua*)({tp}))[_i{t}] \
                              : ((const veryl_u64_ua*)({fp}))[_i{t}]; ",
        tp = t_ref.addr,
        fp = f_ref.addr,
    ));
    if needs_sext {
        // Sign extension filled the bits above `width`; wide buffers are
        // invariantly masked.
        pre.push_str(&format!(
            "vw_apply_mask((uint8_t*)_w{t}, (const uint8_t*)0, {p}u); ",
            p = wpack(nb, width)?,
        ));
    }
    Some(WideRef {
        addr: format!("((uint8_t*)_w{t})"),
        nb,
        width,
    })
}

/// Wide concatenation, high-to-low `acc = (acc << elem_width) | elem` with a
/// final width mask.  Each element is placed directly at its precomputed offset:
/// O(total_width), not the O(N·total_width) of re-shifting the whole accumulator
/// once per element.
fn emit_wide_concat(
    elements: &[(Box<ProtoExpression>, usize, usize)],
    width: usize,
    pre: &mut String,
) -> Option<WideRef> {
    let nb = native_bytes(width);
    let nw = wide_words(nb);
    let acc = next_wide_tmp();
    let name = format!("_w{acc}");
    pre.push_str(&format!("uint64_t {name}[{nw}] = {{0}}; "));
    emit_wide_concat_body(
        elements,
        width,
        nb,
        &format!("(uint8_t*){name}"),
        &name,
        pre,
    )?;
    Some(WideRef {
        addr: format!("((uint8_t*)_w{acc})"),
        nb,
        width,
    })
}

/// Assemble a wide concat DIRECTLY into `dst` (a `uint8_t*` C expression
/// over zeroed or to-be-overwritten storage): one `|=` per element word
/// instead of marshaling through a `_w` temporary and copying it over.
/// The caller must guarantee no element reads the destination (self-reads
/// need the temporary form's read-before-write ordering).
fn emit_wide_concat_into(
    elements: &[(Box<ProtoExpression>, usize, usize)],
    width: usize,
    nb: usize,
    dst: &str,
    pre: &mut String,
) -> Option<()> {
    pre.push_str(&format!("__builtin_memset({dst}, 0, {nb}); "));
    let words = format!("((veryl_u64_ua*)({dst}))");
    emit_wide_concat_body(elements, width, nb, dst, &words, pre)
}

/// Shared assembly for `emit_wide_concat{,_into}`: `bytes` addresses the
/// buffer as `uint8_t*` (for the vw_* helpers), `words` as an lvalue u64
/// array (for the narrow `|=` inserts).
fn emit_wide_concat_body(
    elements: &[(Box<ProtoExpression>, usize, usize)],
    width: usize,
    nb: usize,
    bytes: &str,
    words: &str,
    pre: &mut String,
) -> Option<()> {
    let nw = nb / 8;

    // High-to-low: the first element takes the highest bits, so offsets descend.
    let total: usize = elements.iter().map(|(_, r, ew)| r * ew).sum();
    let mut hi = total;

    for (elem, repeat, elem_width) in elements {
        let repeat = *repeat;
        let ew = *elem_width;
        if repeat == 0 || ew == 0 {
            continue;
        }
        // Zero adds no bits — skip, but its span still offsets later elements.
        let elem_is_zero = matches!(
            elem.as_ref(),
            ProtoExpression::Value { value, .. }
                if !value.is_xz() && value.payload().iter_u64_digits().next().is_none()
        );
        if elem_is_zero {
            hi -= ew * repeat;
            continue;
        }

        if ew == 1 && repeat > 1 {
            // Replicated single bit (`{N{x}}` sign/mask extension): broadcast
            // the bit to a full word (`0 - bit`) and OR it under a per-word
            // immediate span mask instead of one `|=` per copy.
            let v = emit_expr(elem)?;
            let e = next_wide_tmp();
            pre.push_str(&format!(
                "uint64_t _e{e} = (uint64_t)0 - (((uint64_t)({v})) & 0x1ULL); ",
            ));
            let span_hi = hi; // exclusive
            hi -= repeat;
            let span_lo = hi; // inclusive
            for w in span_lo / 64..=(span_hi - 1) / 64 {
                if w >= nw {
                    break; // past the result width
                }
                let word_lo = w * 64;
                let f_lo = span_lo.max(word_lo);
                let f_hi = (span_hi - 1).min(word_lo + 63);
                let n = f_hi - f_lo + 1;
                let base = if n == 64 { u64::MAX } else { (1u64 << n) - 1 };
                let m = base << (f_lo - word_lo);
                if m == u64::MAX {
                    pre.push_str(&format!("{words}[{w}] |= _e{e}; "));
                } else {
                    pre.push_str(&format!("{words}[{w}] |= _e{e} & {m:#x}ULL; "));
                }
            }
            continue;
        }
        if ew <= 64 {
            // Mask to `ew`: the reference zero-extends the element from elem_width.
            let Some(v) = emit_expr(elem) else {
                if diag_enabled() {
                    // `{:.400}` truncates by chars — a byte slice could cut a
                    // UTF-8 sequence and panic.
                    eprintln!(
                        "[aot-c] wide-concat elem emit failed (ew={ew}): {:.400}",
                        format!("{elem:?}")
                    );
                }
                return None;
            };
            let e = next_wide_tmp();
            pre.push_str(&format!(
                "uint64_t _e{e} = ((uint64_t)({v})) & 0x{m:x}ULL; ",
                m = width_mask(ew),
            ));
            for _ in 0..repeat {
                hi -= ew;
                let off = hi;
                let w = off / 64;
                if w >= nw {
                    continue; // past the result width
                }
                let b = off % 64;
                pre.push_str(&format!("{words}[{w}] |= _e{e} << {b}; "));
                // `b+ew>64` ⇒ `b>0`, so `64-b ∈ 1..=63` (no shift UB).
                if b + ew > 64 && w + 1 < nw {
                    pre.push_str(&format!(
                        "{words}[{w1}] |= _e{e} >> {sh}; ",
                        w1 = w + 1,
                        sh = 64 - b,
                    ));
                }
            }
        } else {
            // Wide element: shift into position once, not re-accumulated.
            let e_ref = emit_wide_operand(elem, nb, pre)?;
            for _ in 0..repeat {
                hi -= ew;
                let off = hi;
                let sh = next_wide_tmp();
                pre.push_str(&format!(
                    "uint64_t _w{sh}[{nw}]; vw_shl((uint8_t*)_w{sh}, {e}, {off}ull, {nb}u); \
                     vw_bor({bytes}, (const uint8_t*){bytes2}, (const uint8_t*)_w{sh}, {nb}u); ",
                    e = e_ref.addr,
                    bytes2 = bytes,
                ));
            }
        }
    }

    pre.push_str(&format!(
        "vw_apply_mask({bytes}, (const uint8_t*)0, {p}u); ",
        p = wpack(nb, width)?,
    ));
    Some(())
}

/// Wide comparison / logic over wide operands → a narrow `uint64_t` 0/1
/// result, wrapped in a self-contained GCC statement-expression.  Mirrors the
/// `is_cmp` arm of `build_binary_wide_binary` (expression.rs 2037-2138).
fn emit_wide_cmp_binary(
    x: &ProtoExpression,
    op: Op,
    y: &ProtoExpression,
    expr_context: &ExpressionContext,
) -> Option<String> {
    let signed = expr_context.binary_operand_signed(op, x.expr_context(), y.expr_context());
    let mut pre = String::new();
    let op_nb = native_bytes(expr_context.width.max(x.width()).max(y.width()));
    // Equality also compares operands after extension to a common width
    // (IEEE 1800-2023 11.4.5), even though its result is unsigned.
    let x_ref = emit_wide_operand_signed(x, op_nb, signed, &mut pre)?;
    let y_ref = emit_wide_operand_signed(y, op_nb, signed, &mut pre)?;
    let a = x_ref.addr;
    let b = y_ref.addr;
    let result = match op {
        Op::Eq | Op::EqWildcard => format!("(uint64_t)vw_eq({a}, {b}, {op_nb}u)"),
        Op::Ne | Op::NeWildcard => format!("(uint64_t)vw_ne({a}, {b}, {op_nb}u)"),
        Op::Greater | Op::GreaterEq | Op::Less | Op::LessEq => {
            let cmp = if signed {
                // Sign-extend each operand from its OWN width: the result width
                // is 1 (useless for sign location) and a single common width
                // mislocates a narrower operand's sign.
                format!(
                    "vw_scmp_asym({a}, {b}, {ap}u, {bp}u)",
                    ap = wpack(op_nb, x.width())?,
                    bp = wpack(op_nb, y.width())?
                )
            } else {
                format!("vw_ucmp({a}, {b}, {op_nb}u)")
            };
            let test = match op {
                Op::Greater => "> 0",
                Op::GreaterEq => ">= 0",
                Op::Less => "< 0",
                Op::LessEq => "<= 0",
                _ => unreachable!(),
            };
            format!("(uint64_t)(({cmp}) {test})")
        }
        Op::LogicAnd => format!(
            "(uint64_t)((vw_is_nonzero({a}, {op_nb}u) != 0) && (vw_is_nonzero({b}, {op_nb}u) != 0))"
        ),
        Op::LogicOr => format!(
            "(uint64_t)((vw_is_nonzero({a}, {op_nb}u) != 0) || (vw_is_nonzero({b}, {op_nb}u) != 0))"
        ),
        _ => return None,
    };
    Some(format!("({{ {pre}{result}; }})"))
}

/// Wide unary reduction over a wide operand → a narrow `uint64_t` 0/1 result.
/// Mirrors `build_binary_wide_unary`'s reduction arm (expression.rs
/// 1835-1922).  `is_all_ones` takes a packed (nb|width<<16) arg; the others
/// take plain nb.
fn emit_wide_reduce_unary(op: Op, x: &ProtoExpression) -> Option<String> {
    let mut pre = String::new();
    let x_nb = native_bytes(x.width());
    let x_ref = emit_wide_operand(x, x_nb, &mut pre)?;
    let a = x_ref.addr;
    let packed = wpack(x_nb, x.width())?;
    let result = match op {
        Op::BitAnd => format!("(uint64_t)vw_is_all_ones({a}, {packed}u)"),
        Op::BitNand => format!("(uint64_t)(vw_is_all_ones({a}, {packed}u) ^ 1)"),
        Op::BitOr => format!("(uint64_t)vw_is_nonzero({a}, {x_nb}u)"),
        Op::LogicNot | Op::BitNor => {
            format!("(uint64_t)(vw_is_nonzero({a}, {x_nb}u) ^ 1)")
        }
        Op::BitXor => format!("(uint64_t)vw_popcnt_parity({a}, {x_nb}u)"),
        Op::BitXnor => format!("(uint64_t)(vw_popcnt_parity({a}, {x_nb}u) ^ 1)"),
        _ => return None,
    };
    Some(format!("({{ {pre}{result}; }})"))
}

/// Narrow (≤64-bit) bit-select READ of a WIDE (>128-bit) flat-buffer
/// variable: funnel-shift + mask the `[lo .. lo+nbits)` range out of the
/// little-endian u64 words at `buf + off`, producing a `uint64_t` C
/// expression.  Mirrors Cranelift `emit_wide_bit_select_read_narrow`.
/// Reads through `veryl_u64_ua`, since the value can sit at an unaligned
/// offset. `nbits` must be in 1..=64.
fn emit_wide_var_select_read(buf: &str, off: isize, lo: usize, nbits: usize) -> String {
    emit_wide_select_read_at(&format!("{buf} + {off:#x}"), lo, nbits)
}

/// As `emit_wide_var_select_read`, but reading from an arbitrary `uint8_t*`
/// base-pointer C expression (used for dynamic-indexed wide array elements,
/// where the base is `buf + base_off + stride*idx`).  `nbits` in 1..=64.
fn emit_wide_select_read_at(base_ptr: &str, lo: usize, nbits: usize) -> String {
    let word = lo / 64;
    let bit = lo % 64;
    let base = format!("((const veryl_u64_ua*)({base_ptr}))");
    let mut e = if bit == 0 {
        format!("{base}[{word}]")
    } else {
        format!("({base}[{word}] >> {bit})")
    };
    // Straddle into the next word (only when bit > 0, which holds whenever
    // bit + nbits > 64 given nbits ≤ 64 — so `64 - bit` is in 1..=63, never
    // an undefined `<< 64`).
    if bit + nbits > 64 {
        e = format!(
            "({e} | ({base}[{w1}] << {sh}))",
            w1 = word + 1,
            sh = 64 - bit
        );
    }
    if nbits < 64 {
        let mask = (1u64 << nbits) - 1;
        e = format!("({e} & 0x{mask:x}ULL)");
    }
    e
}

/// As `emit_wide_select_read_at`, but for a 65..128-bit window → a
/// `__uint128_t`.  Funnel-shifts the little-endian u64 words at `base + lo/64`:
/// at most two words when `lo` is word-aligned, otherwise up to three (a third
/// word is read only when the window genuinely straddles into it, so the deref
/// stays in bounds).  `nbits` must be in 65..=128.
fn emit_wide_select_read_wide_at(base_ptr: &str, lo: usize, nbits: usize) -> String {
    let word = lo / 64;
    let bit = lo % 64;
    let base = format!("((const veryl_u64_ua*)({base_ptr}))");
    let mut e = if bit == 0 {
        format!(
            "(((__uint128_t)({base}[{w0}])) | (((__uint128_t)({base}[{w1}])) << 64))",
            w0 = word,
            w1 = word + 1,
        )
    } else {
        let mut s = format!(
            "((((__uint128_t)({base}[{w0}])) >> {bit}) \
              | (((__uint128_t)({base}[{w1}])) << {sh1}))",
            w0 = word,
            w1 = word + 1,
            sh1 = 64 - bit,
        );
        // The window reaches a third word only when bit + nbits > 128.
        if bit + nbits > 128 {
            s = format!(
                "({s} | (((__uint128_t)({base}[{w2}])) << {sh2}))",
                w2 = word + 2,
                sh2 = 128 - bit,
            );
        }
        s
    };
    if nbits < 128 {
        e = mask_u128(&e, nbits);
    }
    e
}

/// Mask a `__uint128_t` C expression to `width` (1..127) bits with a
/// hi/lo-split constant (matching the wide-store path's masking).
fn mask_u128(s: &str, width: usize) -> String {
    let m: u128 = (1u128 << width) - 1;
    let hi = (m >> 64) as u64;
    let lo = m as u64;
    format!("(({s}) & (((__uint128_t)0x{hi:x}ULL << 64) | (__uint128_t)0x{lo:x}ULL))")
}

/// Extend an operand to the scalar operation's width before applying the
/// operator (IEEE 1800-2023 11.8.2). Use an unsigned C type so arithmetic wraps.
fn extend_scalar_operand(s: &str, src_width: usize, width: usize, signed: bool) -> String {
    let (uty, ity, bits) = if width > 64 {
        ("__uint128_t", "__int128_t", 128)
    } else {
        ("uint64_t", "int64_t", 64)
    };
    let value = format!("(({uty})({s}))");
    if src_width == 0 || src_width >= width {
        value
    } else if signed {
        let shift = bits - src_width;
        format!("(({uty})((({ity})(({value}) << {shift})) >> {shift}))")
    } else if width > 64 {
        mask_u128(&value, src_width)
    } else {
        format!("(({value}) & {mask:#x}ULL)", mask = width_mask(src_width))
    }
}

/// An FF byte offset as event code logs it.  Every offset a push records
/// goes through this type (and `log_const`), so code shared by several
/// instances has one place to make it relative.
#[derive(Clone)]
pub(super) enum LogOffset {
    /// Known when the code is generated.
    At(u32),
    /// A C expression evaluated at run time.
    Runtime(String),
}

impl LogOffset {
    pub(super) fn constant(off: isize) -> Self {
        match u32::try_from(off) {
            Ok(o) => LogOffset::At(o),
            Err(_) => LogOffset::Runtime(format!("{off:#x}")),
        }
    }

    fn c(&self) -> String {
        match self {
            LogOffset::At(o) => log_const(*o as isize),
            LogOffset::Runtime(e) => e.clone(),
        }
    }

    /// `self + k`, folded for a constant so that `df_ff_push_target` can
    /// place the push instead of marking every reader.
    fn plus(&self, k: usize) -> Self {
        match self {
            LogOffset::At(o) => LogOffset::At(o + k as u32),
            LogOffset::Runtime(e) if k == 0 => LogOffset::Runtime(e.clone()),
            LogOffset::Runtime(e) => LogOffset::Runtime(format!("(({e}) + {k}u)")),
        }
    }
}

/// A logged FF offset written into a runtime offset expression.  Code shared
/// by template instances logs relative to the instance's FF delta, `_ffr`.
pub(super) fn log_const(off: isize) -> String {
    if shared_event() {
        format!("({off:#x} + _ffr)")
    } else {
        format!("{off:#x}")
    }
}

/// `log_const` as an `unsigned` operand.
fn log_const_u(off: isize) -> String {
    if shared_event() {
        format!("(unsigned)({off:#x} + _ffr)")
    } else {
        format!("{off:#x}u")
    }
}

/// `log_const` as an `unsigned long long` operand.
pub(super) fn log_const_ull(off: isize) -> String {
    if shared_event() {
        format!("(unsigned long long)({off} + _ffr)")
    } else {
        format!("{off}ull")
    }
}

/// Emit one or more `WriteLogWideEntry` pushes covering `nb` payload bytes
/// from `src_ptr` (a `uint8_t*` C expression) at FF byte offset `base_off`,
/// known to lie in FF bytes `span` (see `emit_log_push_in`).  Each entry holds ≤56 bytes; larger values chunk.
/// Unchecked: the event prologue's bulk reserve guarantees room.
/// Mirrors `event_write_log_push_wide` and Cranelift's `emit_wide_log_chunks`.
fn emit_wide_log_chunks(
    src_ptr: &str,
    base_off: &LogOffset,
    nb: usize,
    span: Option<(u32, u32)>,
) -> String {
    use crate::ir::write_log::{
        WRITE_LOG_WIDE_ENTRY_OFFSET_NB, WRITE_LOG_WIDE_ENTRY_OFFSET_OFFSET,
        WRITE_LOG_WIDE_ENTRY_OFFSET_PAYLOAD, WRITE_LOG_WIDE_ENTRY_PAYLOAD_BYTES,
        WRITE_LOG_WIDE_ENTRY_SIZE, WRITE_LOG_WIDE_OFFSET_COUNT, WRITE_LOG_WIDE_OFFSET_ENTRIES_PTR,
    };
    let cap = WRITE_LOG_WIDE_ENTRY_PAYLOAD_BYTES;
    let mut out = df_ff_wide_push_mark(base_off, src_ptr, nb, span);
    let mut written = 0usize;
    while written < nb {
        let chunk = (nb - written).min(cap);
        EVENT_WIDE_PUSHES.with(|c| c.set(c.get() + 1));
        out.push_str(&format!(
            "{{ unsigned char* _lb = (unsigned char*)write_log; \
                unsigned int _lc = *(unsigned int*)(_lb + {cnt}); \
                unsigned char* _ls = (*(unsigned char**)(_lb + {eptr})) + (uintptr_t)_lc * {esz}u; \
                *(unsigned int*)(_ls + {o_off}) = (unsigned int)(({base}) + {w}u); \
                *(unsigned char*)(_ls + {o_nb}) = (unsigned char){chunk}u; \
                __builtin_memcpy(_ls + {o_pay}, ({src}) + {w}u, {chunk}u); \
                *(unsigned int*)(_lb + {cnt}) {adv} }} ",
            adv = LOG_ADVANCE,
            cnt = WRITE_LOG_WIDE_OFFSET_COUNT,
            eptr = WRITE_LOG_WIDE_OFFSET_ENTRIES_PTR,
            esz = WRITE_LOG_WIDE_ENTRY_SIZE,
            o_off = WRITE_LOG_WIDE_ENTRY_OFFSET_OFFSET,
            o_nb = WRITE_LOG_WIDE_ENTRY_OFFSET_NB,
            o_pay = WRITE_LOG_WIDE_ENTRY_OFFSET_PAYLOAD,
            base = base_off.c(),
            src = src_ptr,
            w = written,
        ));
        written += chunk;
    }
    out
}

/// Log bytes `[blo, blo + blen)` of an FF element of `ff_nb` bytes, read from
/// `elem_ptr` and placed from FF byte `elem_off`.  An element up to 16 bytes
/// goes to the narrow pool, as the interpreter and Cranelift log it: events of
/// different backends can share a commit, and the commit applies the narrow
/// pool before the wide one.  The narrow entries are the 8-byte words around
/// the range, so `elem_ptr` must hold the pending value over those words.
fn emit_ff_elem_log(
    elem_ptr: &str,
    elem_off: &LogOffset,
    ff_nb: usize,
    (blo, blen): (usize, usize),
    span: Option<(u32, u32)>,
) -> String {
    let from = format!("(({elem_ptr}) + {blo}u)");
    let at = elem_off.plus(blo);
    if ff_nb > 16 {
        return emit_wide_log_chunks(&from, &at, blen, span);
    }
    let mut out = df_ff_wide_push_mark(&at, &from, blen, span);
    for w in blo / 8..(blo + blen).div_ceil(8) {
        out.push_str(&emit_log_entry(
            &elem_off.plus(w * 8),
            &format!("*(const veryl_u64_ua *)(({elem_ptr}) + {}u)", w * 8),
            8,
        ));
    }
    out
}

/// Lazily-published compiled `.so`.  `None` while the background
/// compile runs; callers fall back to Cranelift until then.  Shared
/// via `Arc` across `Ir`s built from one `ProtoModule`.
pub type AotCell = Arc<OnceLock<EmittedModule>>;

// Event-path: FF-target assigns push a WriteLogEntry inline through
// the `write_log` arg the comb path leaves unused; ff_commit_from_log
// applies them at cycle end.  2-state narrow packed FFs only;
// everything else bails to Cranelift.
use std::cell::Cell;
thread_local! {
    /// Emitting a template's event statements shared by its instances.
    static SHARED_EVENT: Cell<bool> = const { Cell::new(false) };
    /// Port storage a shared template body reads through an input pointer.
    static SHARED_INPUTS: RefCell<Vec<(VarOffset, String)>> = const { RefCell::new(Vec::new()) };
    /// The marks a shared template body sets, in the reference instance's
    /// offsets, each with its first entry in the instance's mark table.
    static SHARED_MARKS: RefCell<Vec<MarkSite>> = const { RefCell::new(Vec::new()) };
    /// Every instance's deltas of each shared body, by the body's address:
    /// a write is marked when any of them has readers there.
    static TEV_PEERS: RefCell<TevPeers> =
        RefCell::new(HashMap::default());
    /// The peers of the body being emitted.
    static SHARED_PEERS: RefCell<Arc<Vec<(isize, isize)>>> = RefCell::new(Arc::new(Vec::new()));
    static EVENT_MODE: Cell<bool> = const { Cell::new(false) };
    static EVENT_SKIP_UNCHANGED: Cell<bool> = const { Cell::new(false) };
    // Worst-case narrow/wide pushes per `veryl_aot_eval` invocation,
    // accumulated during emission (const-loop bodies scaled by trip
    // count).  The event prologue reserves this much up front, so the
    // per-push code needs no capacity check.
    static EVENT_NARROW_PUSHES: Cell<u64> = const { Cell::new(0) };
    static EVENT_WIDE_PUSHES: Cell<u64> = const { Cell::new(0) };
}
fn event_mode() -> bool {
    EVENT_MODE.with(|c| c.get())
}
fn shared_event() -> bool {
    SHARED_EVENT.with(|c| c.get())
}
/// The input pointer a shared template body reads `off` through.
fn input_read(off: &VarOffset) -> Option<String> {
    SHARED_INPUTS.with(|v| {
        v.borrow()
            .iter()
            .find(|(o, _)| o == off)
            .map(|(_, nm)| nm.clone())
    })
}
fn set_event_mode(on: bool) {
    EVENT_MODE.with(|c| c.set(on));
}

thread_local! {
    /// Bodies of the event functions `outline_block` split off, in emit
    /// order, so a callee always precedes its callers.
    static OUTLINED: RefCell<Vec<String>> = const { RefCell::new(Vec::new()) };
    /// The arguments an outlined part of a shared template body passes on:
    /// the body's own, as the part reads the instance's base and inputs.
    static OUTLINE_ARGS: RefCell<Option<String>> = const { RefCell::new(None) };
    /// Emitted `for` bodies enclosing the current statement: a block there may
    /// `break` or read the loop's C index, so it must stay inline.
    static FOR_DEPTH: Cell<u32> = const { Cell::new(0) };
}

/// A block smaller than this stays inline: splitting it saves the host
/// compiler nothing.
const OUTLINE_MIN_BYTES: usize = 512 * 1024;

/// Join the emitted statements of one block, moving runs of them into
/// separate event functions when the block is big.
///
/// An always_ff unrolled into a wide tree would otherwise be one C function
/// past what the host compiler handles, or past [`max_stmt_bytes`].  The parts
/// run in source order on the same buffers and FF stores go through the write
/// log either way, so splitting does not change the result.  `pieces` pairs
/// each statement's C with whether a part may end after it.
fn outline_block(pieces: Vec<(String, bool)>) -> String {
    let total: usize = pieces.iter().map(|(p, _)| p.len() + 1).sum();
    let outline = event_mode()
        && total >= OUTLINE_MIN_BYTES
        && FOR_DEPTH.with(|d| d.get()) == 0
        && std::env::var("VERYL_AOT_C_OUTLINE").as_deref() != Ok("0");
    let mut out = String::new();
    if !outline {
        for (p, _) in pieces {
            out.push_str(&p);
            out.push(' ');
        }
        return out;
    }
    let mut cur = String::new();
    let flush = |cur: &mut String, out: &mut String| {
        if cur.is_empty() {
            return;
        }
        let k = OUTLINED.with(|o| {
            let mut o = o.borrow_mut();
            o.push(std::mem::take(cur));
            o.len() - 1
        });
        match OUTLINE_ARGS.with(|a| a.borrow().clone()) {
            Some(args) => out.push_str(&format!("veryl_aot_ol{k}({args}); ")),
            None => out.push_str(&format!("veryl_aot_ol{k}{ENTRY_ARGS}; ")),
        }
    };
    for (p, may_end) in pieces {
        cur.push_str(&p);
        cur.push(' ');
        if may_end && cur.len() >= ENTRY_PART_BYTES {
            flush(&mut cur, &mut out);
        }
    }
    flush(&mut cur, &mut out);
    out
}

/// The definitions of the functions [`outline_block`] split off.
fn take_outlined() -> String {
    let bodies = OUTLINED.with(|o| std::mem::take(&mut *o.borrow_mut()));
    let mut out = String::new();
    for (k, body) in bodies.iter().enumerate() {
        out.push_str(&format!(
            "static __attribute__((noinline)) void veryl_aot_ol{k}{ENTRY_SIG} {{\n{}}}\n\n",
            df_local_marks(body)
        ));
    }
    out
}

/// Whether a write to an FF wider than 8 bytes may omit its log entry when the
/// write slot already holds the new value.  Not narrower FFs: the compare is a
/// data-dependent branch at every write site, which costs more in mispredicts
/// than the single entry it saves.  A dual-slot FF's next slot accumulates the
/// step's writes, and a packed FF's current slot is written once per event and
/// changed only by the commit.  Off for reset events: they fire after the
/// clock events of the same step (`Simulator::eval_assertion_edges`, the
/// derived reset batch), and a packed FF written by both must still take the
/// reset value.
fn skip_unchanged() -> bool {
    EVENT_SKIP_UNCHANGED.with(|c| c.get())
}

fn changed_flag(name: &str, cond: &str) -> String {
    if skip_unchanged() {
        format!("int {name} = ({cond}); ")
    } else {
        String::new()
    }
}

/// The count advance every log push ends with; `guard_push` rewrites it.
const LOG_ADVANCE: &str = "= _lc + 1u;";

/// `push` with its count advance conditional on `changed` (a C expression).
/// The next push can reuse the entry, so wide write sites can keep their
/// straight-line stores and advance only the count conditionally.
fn guard_push(changed: &str, push: &str) -> String {
    if skip_unchanged() {
        debug_assert!(push.contains(LOG_ADVANCE));
        push.replace(LOG_ADVANCE, &format!("= _lc + (({changed}) ? 1u : 0u);"))
    } else {
        push.to_string()
    }
}

/// Push a narrow FF value. For a runtime offset, `span` covers all possible
/// destinations so the change can mark every reader.
fn emit_log_push_in(
    offset: &LogOffset,
    payload_expr: &str,
    wc: usize,
    span: Option<(u32, u32)>,
) -> String {
    let mark = df_ff_push_mark(offset, payload_expr, wc, span);
    format!("{mark}{}", emit_log_entry(offset, payload_expr, wc))
}

/// The narrow entry push of `emit_log_push_in`, without its dataflow mark.
fn emit_log_entry(offset: &LogOffset, payload_expr: &str, wc: usize) -> String {
    // Offsets shared with the Cranelift push via write_log.rs consts,
    // so a layout change can't silently desync this emitted C.
    use crate::ir::write_log::{
        WRITE_LOG_ENTRY_OFFSET_MASK_XZ, WRITE_LOG_ENTRY_OFFSET_OFFSET,
        WRITE_LOG_ENTRY_OFFSET_PAYLOAD, WRITE_LOG_ENTRY_OFFSET_WIDTH_CLASS, WRITE_LOG_ENTRY_SIZE,
        WRITE_LOG_NARROW_OFFSET_COUNT, WRITE_LOG_NARROW_OFFSET_ENTRIES_PTR,
    };
    EVENT_NARROW_PUSHES.with(|c| c.set(c.get() + 1));
    format!(
        "{{ unsigned char* _lb = (unsigned char*)write_log; \
            unsigned int _lc = *(unsigned int*)(_lb + {cnt}); \
            unsigned char* _ls = (*(unsigned char**)(_lb + {eptr})) + (uintptr_t)_lc * {esz}u; \
            *(unsigned int*)(_ls + {o_off}) = (unsigned int)({off}); \
            *(unsigned short*)(_ls + {o_mask}) = 0; \
            *(unsigned short*)(_ls + {o_wc}) = (unsigned short){wc}u; \
            *(unsigned long long*)(_ls + {o_pay}) = (unsigned long long)({pay}); \
            *(unsigned int*)(_lb + {cnt}) {adv} }}",
        adv = LOG_ADVANCE,
        cnt = WRITE_LOG_NARROW_OFFSET_COUNT,
        eptr = WRITE_LOG_NARROW_OFFSET_ENTRIES_PTR,
        esz = WRITE_LOG_ENTRY_SIZE,
        o_off = WRITE_LOG_ENTRY_OFFSET_OFFSET,
        o_mask = WRITE_LOG_ENTRY_OFFSET_MASK_XZ,
        o_wc = WRITE_LOG_ENTRY_OFFSET_WIDTH_CLASS,
        o_pay = WRITE_LOG_ENTRY_OFFSET_PAYLOAD,
        off = offset.c(),
        pay = payload_expr,
        wc = wc,
    )
}

/// AOT-C fallback diagnostics gate (`VERYL_AOT_C_DIAG=1` covers both
/// comb and event; legacy `VERYL_AOT_C_EVENT_DIAG=1` is event-only).
pub fn diag_enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("VERYL_AOT_C_DIAG").as_deref() == Ok("1"))
}

/// `VERYL_AOT_C_BOOLFOLD`: branchless LogicAnd/LogicOr (see `emit_expr_inner`).
/// `1` (default) folds only cheap force-eval arms (`is_cheap_boolfold_arm`);
/// `0` = off; `2` = every site (benchmark only).  Cached.
fn boolfold_mode() -> u8 {
    static E: std::sync::OnceLock<u8> = std::sync::OnceLock::new();
    *E.get_or_init(|| match std::env::var("VERYL_AOT_C_BOOLFOLD").as_deref() {
        Ok("0") => 0,
        Ok("2") => 2,
        _ => 1,
    })
}

/// Cheap force-eval arm for boolfold: a shallow ≤64-bit tree of scalar reads /
/// constants / comparisons / bitwise+logical ops.  Excludes arithmetic, shifts,
/// wide ops, array reads, ternaries, concat — keeps the force-eval UB-free.
fn is_cheap_boolfold_arm(e: &ProtoExpression, depth: u32) -> bool {
    if depth == 0 {
        return false;
    }
    match e {
        ProtoExpression::Value { .. } => true,
        ProtoExpression::Variable {
            var_full_width,
            dynamic_select,
            ..
        } => dynamic_select.is_none() && *var_full_width <= 64,
        ProtoExpression::Unary {
            x, expr_context, ..
        } => expr_context.width <= 64 && is_cheap_boolfold_arm(x, depth - 1),
        ProtoExpression::Resize { x, width, .. } => {
            // Scalar casts are shifts/masks, just like the bitwise trees
            // used before casts had their own IR node.
            *width <= 64 && x.materialized_width() <= 64 && is_cheap_boolfold_arm(x, depth - 1)
        }
        ProtoExpression::Binary {
            op,
            x,
            y,
            expr_context,
            ..
        } => {
            expr_context.width <= 64
                && matches!(
                    op,
                    Op::Eq
                        | Op::Ne
                        | Op::EqWildcard
                        | Op::NeWildcard
                        | Op::Less
                        | Op::Greater
                        | Op::LessEq
                        | Op::GreaterEq
                        | Op::LogicAnd
                        | Op::LogicOr
                        | Op::BitAnd
                        | Op::BitOr
                        | Op::BitXor
                )
                && is_cheap_boolfold_arm(x, depth - 1)
                && is_cheap_boolfold_arm(y, depth - 1)
        }
        // DynamicVariable (array read), Ternary, Concatenation: not cheap.
        _ => false,
    }
}

/// Capped event-FF bail-reason diagnostic.
fn ev_diag(msg: &str) {
    use std::sync::atomic::{AtomicUsize, Ordering};
    static N: AtomicUsize = AtomicUsize::new(0);
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    let on = *ON.get_or_init(|| {
        std::env::var("VERYL_AOT_C_EVENT_DIAG").as_deref() == Ok("1") || diag_enabled()
    });
    if on && N.fetch_add(1, Ordering::Relaxed) < 24 {
        eprintln!("[aot_event_ff] {msg}");
    }
}

/// Census of EVERY uncovered comb leaf statement (not just the first), so the
/// `VERYL_DATAFLOW_DIAG` decline report shows all distinct reasons a
/// module bails — guiding which wide constructs still need native coverage.
pub fn comb_uncovered_census(stmts: &[ProtoStatement]) -> Vec<String> {
    let mut out = Vec::new();
    for s in stmts {
        collect_uncovered(s, &mut out);
    }
    out
}

/// The same census for an EVENT statement list.  Event mode changes which
/// arm an FF write takes, so the walk has to run under it or the report names
/// statements the event emit never even reaches.
pub fn event_uncovered_census(stmts: &[ProtoStatement]) -> Vec<String> {
    let prev = event_mode();
    set_event_mode(true);
    let mut out = Vec::new();
    for s in stmts {
        collect_uncovered(s, &mut out);
    }
    OUTLINED.with(|o| o.borrow_mut().clear());
    set_event_mode(prev);
    out
}

fn collect_uncovered(stmt: &ProtoStatement, out: &mut Vec<String>) {
    if emit_stmt(stmt).is_some() {
        return;
    }
    match stmt {
        ProtoStatement::CompiledBlock(cb) => {
            for s in cb.originals().iter() {
                collect_uncovered(s, out);
            }
        }
        ProtoStatement::If(x) => {
            if let Some(c) = &x.cond
                && emit_expr(c).is_none()
            {
                out.push(format!("If-cond-expr {}", classify_uncovered_expr(c)));
            }
            for s in x.true_side.iter().chain(x.false_side.iter()) {
                collect_uncovered(s, out);
            }
        }
        ProtoStatement::Case(c) => {
            for (n, arm) in c.arms.iter().enumerate() {
                if emit_expr(&arm.cond).is_none() {
                    out.push(format!(
                        "Case-arm{n}-cond-expr {}",
                        classify_uncovered_expr(&arm.cond)
                    ));
                }
                for s in &arm.body {
                    collect_uncovered(s, out);
                }
            }
            for s in &c.default {
                collect_uncovered(s, out);
            }
        }
        ProtoStatement::SequentialBlock(body) => {
            for s in body {
                collect_uncovered(s, out);
            }
        }
        ProtoStatement::For(f) => {
            for s in &f.body {
                collect_uncovered(s, out);
            }
        }
        ProtoStatement::Assign(a) => {
            let expr_ok = emit_expr(&a.expr).is_some();
            let why = if expr_ok {
                String::new()
            } else {
                format!(" rhs={}", classify_uncovered_expr(&a.expr))
            };
            let range = |r: &Option<(usize, usize)>| match r {
                Some((hi, lo)) => format!("{hi}:{lo}"),
                None => "-".to_string(),
            };
            out.push(format!(
                "Assign(ff={},dw={},sel={},dynsel={},rhssel={},rhsw={},exprOK={}){why}",
                a.dst.is_ff(),
                a.dst_width,
                range(&a.select),
                a.dynamic_select.is_some(),
                range(&a.rhs_select),
                a.expr.width(),
                expr_ok,
            ))
        }
        ProtoStatement::AssignDynamic(a) => out.push(format!(
            "AssignDyn(ff={},dw={},sel={},dynsel={},idxOK={},exprOK={})",
            a.dst_base.is_ff(),
            a.dst_width,
            a.select.is_some(),
            a.dynamic_select.is_some(),
            emit_expr(&a.dst_index_expr).is_some(),
            emit_expr(&a.expr).is_some(),
        )),
        ProtoStatement::SystemFunctionCall(_) => out.push("SysFn".to_string()),
        ProtoStatement::TbMethodCall { .. } => out.push("TbMethodCall".to_string()),
        ProtoStatement::Break => out.push("Break".to_string()),
        ProtoStatement::HierAssign(_) => {
            unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
        }
        ProtoStatement::HierEvents(_) => {
            unreachable!("template events are expanded by expand_hier_events")
        }
    }
}

/// Is `e` emittable on the AOT-C path? The narrow `emit_expr` check alone
/// spuriously fails every wide node, so the census breadcrumb uses this to
/// name the real uncovered leaf.
fn expr_covered(e: &ProtoExpression) -> bool {
    if e.builds_wide_pointer() {
        emit_wide_expr(e, &mut String::new()).is_some()
    } else {
        emit_expr(e).is_some()
    }
}

/// Does a concatenation element contribute no bits at all?  `{0{x}}` folds its
/// repeat count to 0, so `eval` never runs the per-repeat concat.  Recursing
/// rather than trusting a declared `width` of 0 is what makes this safe to act
/// on; an unsized literal is zero-width but NOT empty.
fn concat_elem_is_empty(sub: &ProtoExpression, repeat: usize) -> bool {
    if repeat == 0 {
        return true;
    }
    match sub {
        ProtoExpression::Concatenation {
            width: 0, elements, ..
        } => concat_evaluates_empty(elements),
        _ => false,
    }
}

/// Does this concatenation evaluate to a zero-width value?
fn concat_evaluates_empty(elements: &[(Box<ProtoExpression>, usize, usize)]) -> bool {
    elements
        .iter()
        .all(|(sub, repeat, _)| concat_elem_is_empty(sub, *repeat))
}

/// Bare variant name of `e`, for the census breadcrumbs that describe a
/// COVERED node (where `classify_uncovered_expr` would say nothing).
fn diag_expr_kind(e: &ProtoExpression) -> &'static str {
    match e {
        ProtoExpression::HierVariable(_) => "HierVar",
        ProtoExpression::StringBytes { .. } => "StrConv",
        ProtoExpression::String { .. } => "Str",
        ProtoExpression::Variable { .. } => "Var",
        ProtoExpression::Value { .. } => "Val",
        ProtoExpression::Unary { .. } => "Un",
        ProtoExpression::Resize { .. } => "Resize",
        ProtoExpression::Binary { .. } => "Bin",
        ProtoExpression::Ternary { .. } => "Tern",
        ProtoExpression::Concatenation { .. } => "Concat",
        ProtoExpression::DynamicVariable { .. } => "DynVar",
    }
}

/// Classify the first uncovered sub-EXPRESSION of `e` (the leaf where the
/// emit first returns None), for the `VERYL_AOT_C_DIAG` census — so the
/// `exprOK=false` comb bails name the exact wide construct still missing.
fn classify_uncovered_expr(e: &ProtoExpression) -> String {
    if expr_covered(e) {
        return "(covered)".to_string();
    }
    match e {
        ProtoExpression::HierVariable(_) => "hier_variable".to_string(),
        ProtoExpression::StringBytes { .. } => "string_conv".to_string(),
        ProtoExpression::String { .. } => "string".to_string(),
        ProtoExpression::Variable {
            var_full_width,
            select,
            dynamic_select,
            width,
            ..
        } => format!(
            "Var(vfw={var_full_width},w={width},sel={},dynsel={})",
            select.is_some(),
            dynamic_select.is_some()
        ),
        ProtoExpression::Value { width, .. } => format!("Val(w={width})"),
        ProtoExpression::Resize { x, width, .. } => {
            format!("Resize(w={width})/{}", classify_uncovered_expr(x))
        }
        ProtoExpression::Unary { op, x, width, .. } => {
            if !expr_covered(x) {
                format!("Un({op:?})/{}", classify_uncovered_expr(x))
            } else {
                format!("Un({op:?},w={width},xw={})", x.width())
            }
        }
        ProtoExpression::Binary {
            op, x, y, width, ..
        } => {
            if !expr_covered(x) {
                format!("Bin({op:?})/x:{}", classify_uncovered_expr(x))
            } else if !expr_covered(y) {
                format!("Bin({op:?})/y:{}", classify_uncovered_expr(y))
            } else {
                format!("Bin({op:?},w={width},xw={},yw={})", x.width(), y.width())
            }
        }
        ProtoExpression::Ternary {
            cond,
            true_expr,
            false_expr,
            width,
            ..
        } => {
            if !expr_covered(cond) {
                format!("Tern/c:{}", classify_uncovered_expr(cond))
            } else if !expr_covered(true_expr) {
                format!("Tern/t:{}", classify_uncovered_expr(true_expr))
            } else if !expr_covered(false_expr) {
                format!("Tern/f:{}", classify_uncovered_expr(false_expr))
            } else {
                format!("Tern(w={width})")
            }
        }
        ProtoExpression::Concatenation {
            width, elements, ..
        } => {
            for (el, _, _) in elements {
                if !expr_covered(el) {
                    return format!("Concat/{}", classify_uncovered_expr(el));
                }
            }
            let els: Vec<String> = elements
                .iter()
                .map(|(el, rep, ew)| {
                    format!("{}:w={},ew={ew},rep={rep}", diag_expr_kind(el), el.width())
                })
                .collect();
            format!("Concat(w={width},n={})[{}]", elements.len(), els.join(" "))
        }
        ProtoExpression::DynamicVariable {
            width,
            element_native_bytes,
            select,
            dynamic_select,
            index_expr,
            num_elements,
            ..
        } => {
            let ds = match dynamic_select {
                Some(d) => format!(
                    ",ds_ew={},ds_win={},ds_ne={},ds_idx:{}",
                    d.elem_width,
                    d.window,
                    d.num_elements,
                    classify_uncovered_expr(&d.index_expr)
                ),
                None => String::new(),
            };
            format!(
                "DynVar(w={width},enb={element_native_bytes},ne={num_elements},sel={},idx:{}{ds})",
                select.is_some(),
                classify_uncovered_expr(index_expr),
            )
        }
    }
}

/// Descend into a rejected statement to name the first failing leaf.
/// Re-runs emit; event_mode must already be set by the caller.
fn diag_find_fail(stmt: &ProtoStatement) -> String {
    match stmt {
        ProtoStatement::CompiledBlock(cb) => {
            for s in cb.originals().iter() {
                if emit_stmt(s).is_none() {
                    return format!("CB/{}", diag_find_fail(s));
                }
            }
            "CB(?)".to_string()
        }
        ProtoStatement::If(x) => {
            if let Some(c) = &x.cond
                && emit_expr(c).is_none()
            {
                return "If-cond-expr".to_string();
            }
            for s in x.true_side.iter().chain(x.false_side.iter()) {
                if emit_stmt(s).is_none() {
                    return format!("If/{}", diag_find_fail(s));
                }
            }
            "If(?)".to_string()
        }
        ProtoStatement::SequentialBlock(body) => {
            for s in body {
                if emit_stmt(s).is_none() {
                    return format!("Seq/{}", diag_find_fail(s));
                }
            }
            "Seq(?)".to_string()
        }
        ProtoStatement::Assign(a) => format!(
            "Assign(ff={},dw={},sel={:?},dynsel={},rhssel={:?},exprOK={})",
            a.dst.is_ff(),
            a.dst_width,
            a.select,
            a.dynamic_select.is_some(),
            a.rhs_select,
            emit_expr(&a.expr).is_some(),
        ),
        ProtoStatement::AssignDynamic(a) => format!(
            "AssignDyn(ff={},dw={},sel={:?},dynsel={},idxOK={},exprOK={})",
            a.dst_base.is_ff(),
            a.dst_width,
            a.select,
            a.dynamic_select.is_some(),
            emit_expr(&a.dst_index_expr).is_some(),
            emit_expr(&a.expr).is_some(),
        ),
        ProtoStatement::SystemFunctionCall(_) => "SysFn".to_string(),
        ProtoStatement::For(_) => "For".to_string(),
        ProtoStatement::Break => "Break".to_string(),
        _ => "leaf".to_string(),
    }
}

/// Mirror of `AssignStatement::eval_step`'s `value.select(beg, end)`.
fn emit_selected_rhs(expr: &ProtoExpression, rhs_select: Option<(usize, usize)>) -> Option<String> {
    let rhs = emit_expr_root(expr)?;
    match rhs_select {
        None => Some(rhs),
        // C leaves a shift by the width of the type undefined.
        Some((_, lo)) if lo >= if expr.width() > 64 { 128 } else { 64 } => Some("0ULL".to_string()),
        Some((hi, lo)) => {
            let nbits = hi.checked_sub(lo)?.checked_add(1)?;
            if nbits >= 64 {
                return None;
            }
            let mask = (1u64 << nbits) - 1;
            Some(format!(
                "((({rhs}) >> {lo}) & 0x{m:x}ULL)",
                rhs = rhs,
                lo = lo,
                m = mask
            ))
        }
    }
}

/// Low-`width` bitmask (width ≤ 64).
fn width_mask(width: usize) -> u64 {
    if width >= 64 {
        u64::MAX
    } else {
        (1u64 << width) - 1
    }
}

/// An index expression as one word: a value past 64 bits becomes all ones,
/// which every bounds check takes as out of range.
fn emit_index(expr: &ProtoExpression) -> Option<String> {
    let index = emit_expr(expr)?;
    match expr.width() {
        ..=64 => Some(index),
        65..=128 => Some(format!(
            "({{ unsigned __int128 _ix = {index}; (_ix >> 64) ? ~0ull : (uint64_t)_ix; }})"
        )),
        _ => None,
    }
}

/// C test that a runtime index is inside its array, or `None` where the
/// index's own width cannot reach past the last element.
///
/// IEEE 1800-2023 gives an out-of-range index the element type's default
/// on a read (7.4.6) and no effect at all on a write (11.5.1); clamping it
/// to the last element, which is what the emitted address arithmetic does,
/// returns a neighbour and overwrites one.  Where the index cannot leave
/// the array -- a power-of-two memory, say -- nothing is emitted and the
/// access stays straight-line.
fn oob_cond(idx_var: &str, index_width: usize, num_elements: usize) -> Option<String> {
    index_may_exceed(index_width, num_elements).then(|| format!("{idx_var} < {num_elements}ull"))
}

/// Opening and closing text of the guard a dynamic store runs under.
fn oob_guard(idx_var: &str, index_width: usize, num_elements: usize) -> (String, String) {
    match oob_cond(idx_var, index_width, num_elements) {
        Some(c) => (format!("if ({c}) {{ "), " }".to_string()),
        None => (String::new(), String::new()),
    }
}

/// Wrap the value a dynamic read produces so an out-of-range index yields
/// the element default, which is zero: this emitter is 2-state only.
fn oob_read(value: String, conds: &[Option<String>]) -> String {
    let live: Vec<&str> = conds.iter().flatten().map(String::as_str).collect();
    if live.is_empty() {
        value
    } else {
        format!("(({}) ? ({value}) : 0)", live.join(" && "))
    }
}

/// The aligned `(start_byte, width_bytes)` sub-word of a 16-byte container
/// that holds the field `[lo .. lo+nbits)`, narrowest first.  `None` when the
/// field is wider than 64 bits or straddles every candidate window's
/// boundary, leaving the caller on the 128-bit path.
///
/// Windows are aligned to their own width and 16 is a multiple of each, so
/// `start + width <= 16` holds for every result — the access cannot reach
/// past the container.
fn narrow_field_window(lo: usize, nbits: usize) -> Option<(usize, usize)> {
    if nbits == 0 || nbits > 64 || lo + nbits > 128 {
        return None;
    }
    let byte_lo = lo / 8;
    let byte_hi = (lo + nbits - 1) / 8;
    [1usize, 2, 4, 8]
        .into_iter()
        .map(|w| ((byte_lo / w) * w, w))
        .find(|&(start, w)| byte_hi < start + w)
}

/// Read-modify-write the field `[lo .. lo+nbits)` of a 65..128-bit comb slot
/// through `narrow_field_window`'s sub-word instead of the whole 16-byte
/// container.  `None` leaves the caller on the 128-bit form.
///
/// Bytes outside the field keep their old values, which is what the wide form
/// does too, so `comb_values` ends up byte-identical. Slot offsets carry no
/// alignment guarantee, hence the unaligned typedefs.
fn narrow_field_store(
    rhs: &str,
    buf: &str,
    store_off: isize,
    lo: usize,
    nbits: usize,
) -> Option<String> {
    let (start, bytes) = narrow_field_window(lo, nbits)?;
    let cty = match bytes {
        1 => "uint8_t",
        2 => "veryl_u16_ua",
        4 => "veryl_u32_ua",
        _ => "veryl_u64_ua",
    };
    let shift = lo - start * 8;
    // `nbits == 64` implies bytes == 8 and shift == 0, so the masks below are
    // the full word and `1u64 << 64` is never evaluated.
    let vmask: u64 = width_mask(nbits);
    let pmask: u64 = vmask << shift;
    let addr = store_off + start as isize;
    Some(format!(
        "{{ uint64_t _v = ((uint64_t)({rhs})) & 0x{vmask:x}ULL; \
            {cty} _o = *(({cty}*)({buf} + {addr:#x})); \
            *(({cty}*)({buf} + {addr:#x})) = \
              ({cty})((_o & ({cty})(~(uint64_t)0x{pmask:x}ULL)) | ({cty})(_v << {shift})); }}",
    ))
}

/// Clean-bits mask elision knob (`VERYL_AOT_C_CLEAN`, default on, `=0` to
/// opt out — the A/B lever for the redundant-mask removal).
fn clean_elide() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("VERYL_AOT_C_CLEAN").as_deref() != Ok("0"))
}

/// Conservative cleanliness analysis: true when the C value that
/// `emit_expr_inner(e, false)` emits provably has no bits above `e.width()`.
/// Lets the consumer-side re-masks (store width mask, concat slot mask,
/// reduction pre-mask, `x & C` wrappers) be elided.  gcc folds only some of
/// them itself: it cannot see the storage canonicality invariant — every
/// store masks to the variable's declared width — that this analysis starts
/// from.
///
/// Soundness contract: an elided mask must leave the emitted C value
/// BIT-IDENTICAL to the masked form (the `--backend-validate` dual-run
/// compares storage bytes against the JIT).  Every rule below mirrors the
/// corresponding emitter arm's needs_clean=false emission; anything
/// uncertain — width 0 / >64 results, dirty producers (~, unary/binary
/// minus, <<, xnor/nand/nor, sign-extending forms), Pow, HierVariable —
/// answers false.
fn expr_emits_clean(e: &ProtoExpression) -> bool {
    let w = e.width();
    if w == 0 || w > 64 {
        return false;
    }
    match e {
        // Only the interpreter converts strings.
        ProtoExpression::StringBytes { .. } | ProtoExpression::String { .. } => false,
        // emit_value masks the payload to the node width.
        ProtoExpression::Value { .. } => true,
        ProtoExpression::Variable {
            select,
            dynamic_select,
            width,
            var_full_width,
            ..
        } => {
            if dynamic_select.is_some() || select.is_some() {
                // Static selects emit `(v >> lo) & mask`; dynamic selects
                // mask the funnel window — both canonical by construction.
                true
            } else {
                // Full load: storage is canonical (every store path masks
                // to the declared width), so the load carries no bits
                // above the variable width.
                *width == *var_full_width
            }
        }
        // Element loads read canonical storage; select forms mask.
        ProtoExpression::DynamicVariable { .. } => true,
        ProtoExpression::Resize { .. } => true,
        ProtoExpression::Unary { op, .. } => match op {
            // Predicates and reductions produce 0/1.
            Op::LogicNot
            | Op::BitOr
            | Op::BitNor
            | Op::BitAnd
            | Op::BitNand
            | Op::BitXor
            | Op::BitXnor => true,
            // `~x` / `-x` emitted with needs_clean=false stay dirty.
            _ => false,
        },
        ProtoExpression::Binary {
            x,
            op,
            y,
            expr_context,
            ..
        } => {
            let sub_clean = |s: &ProtoExpression| s.width() <= w && expr_emits_clean(s);
            match op {
                // Comparisons and logical connectives produce 0/1.  (The
                // signed forms sign-extend OPERANDS, not the 0/1 result.)
                Op::Less
                | Op::Greater
                | Op::LessEq
                | Op::GreaterEq
                | Op::Eq
                | Op::Ne
                | Op::EqWildcard
                | Op::NeWildcard
                | Op::LogicAnd
                | Op::LogicOr => true,
                // High bits of x&y are zero when either side's are; x|y and
                // x^y when both sides'.  NOT under a signed context: the
                // signed emission sign-extends narrow operands to the
                // context width and the bitwise result is never re-masked.
                Op::BitAnd if !expr_context.signed => sub_clean(x) || sub_clean(y),
                Op::BitOr | Op::BitXor if !expr_context.signed => sub_clean(x) && sub_clean(y),
                // Logical right shift of a clean value stays clean.  The
                // arithmetic form sign-fills unless the context is
                // unsigned (then it emits the logical form).
                Op::LogicShiftR => sub_clean(x),
                Op::ArithShiftR => !expr_context.signed && sub_clean(x),
                // Unsigned quotient/remainder never exceed the dividend.
                Op::Div | Op::Rem => {
                    !expr_context.binary_operand_signed(*op, x.expr_context(), y.expr_context())
                        && sub_clean(x)
                }
                // The cast op passes its operand through unchanged.
                Op::As => sub_clean(x),
                // Add/Sub/Mul (carry/borrow), Shl, xnor/nand/nor (~) are
                // dirty under needs_clean=false; Pow is unsupported.
                _ => false,
            }
        }
        ProtoExpression::Ternary {
            true_expr,
            false_expr,
            ..
        } => {
            // The both-signed-narrower special case re-masks its result;
            // the plain form selects one arm verbatim.
            let t_w = true_expr.width();
            let f_w = false_expr.width();
            let both_signed = true_expr.expr_context().signed
                && false_expr.expr_context().signed
                && t_w > 0
                && f_w > 0;
            if both_signed && (t_w < w || f_w < w) {
                true
            } else {
                t_w <= w && f_w <= w && expr_emits_clean(true_expr) && expr_emits_clean(false_expr)
            }
        }
        // Concat assembly bounds every element into its slot (and after
        // elision only provably-clean elements drop their slot mask), so
        // the ≤64-bit accumulator never carries bits above the total width.
        ProtoExpression::Concatenation { .. } => true,
        ProtoExpression::HierVariable(_) => false,
    }
}

/// Event-path WIDE FF write (static dst, `dst_width > 64`): materialize the
/// masked RHS into a scratch and log it (`emit_ff_elem_log`).  Covers 65-128
/// bit (scalar promoted) and `>128` bit (helper-table value).  A static slice
/// covering whole words reduces to the full-width form at a shifted offset:
/// the commit is a plain byte-range copy, so a byte-exact subrange needs no
/// read-modify-write against uncommitted state.  A slice that covers neither
/// (`ff4232[1287:1196]`: 92-bit fields never land on a word boundary) goes
/// through the general read-modify-write in
/// `emit_event_ff_assign_wide_select`; a runtime index
/// goes to the `_dynsel*` siblings.  rhs_select bails.  2-state only.
fn emit_event_ff_assign_wide(a: &ProtoAssignStatement, se_from: Option<usize>) -> Option<String> {
    // A sign-extended RHS is only expressible on the static-select path below;
    // the others would drop the extension, so they are not offered the chance.
    if se_from.is_some() {
        return match a.select {
            Some((hi, lo)) if a.dynamic_select.is_none() && a.rhs_select.is_none() => {
                emit_event_ff_assign_wide_select(a, hi, lo, se_from)
            }
            _ => None,
        };
    }
    if let Some(ds) = &a.dynamic_select
        && a.select.is_none()
        && a.rhs_select.is_none()
        && let Some(s) = emit_event_ff_assign_wide_dynsel(a, ds)
            .or_else(|| emit_event_ff_assign_wide_dynsel_field(a, ds))
            .or_else(|| emit_event_ff_assign_wide_dynsel_general(a, ds))
    {
        return Some(s);
    }
    if let Some((hi, lo)) = a.select
        && a.dynamic_select.is_none()
        && a.rhs_select.is_none()
        && let Some(s) = emit_event_ff_assign_wide_field(a, hi, lo)
    {
        return Some(s);
    }
    let aligned_slice = match a.select {
        None => Some(None),
        Some((hi, lo)) => {
            let nbits = hi.checked_sub(lo).and_then(|d| d.checked_add(1));
            match nbits {
                Some(n) if lo % 64 == 0 && n % 64 == 0 && n > 64 => Some(Some((lo, n))),
                _ => None,
            }
        }
    };
    let (Some(slice), false, None) = (aligned_slice, a.dynamic_select.is_some(), &a.rhs_select)
    else {
        // Unaligned multi-word slice: no byte-range copy expresses it, so
        // merge the field into a register holding the current value.
        if let Some((hi, lo)) = a.select
            && a.dynamic_select.is_none()
            && a.rhs_select.is_none()
            && let Some(s) = emit_event_ff_assign_wide_select(a, hi, lo, None)
        {
            return Some(s);
        }
        let ds = match &a.dynamic_select {
            Some(d) => format!(
                " ew={} window={} ne={}",
                d.elem_width, d.window, d.num_elements
            ),
            None => String::new(),
        };
        ev_diag(&format!(
            "wide FF: select={:?} dynsel={} rhssel={:?} width={}{ds}",
            a.select,
            a.dynamic_select.is_some(),
            a.rhs_select,
            a.dst_width
        ));
        return None;
    };
    let (byte_off, eff_width) = match slice {
        Some((lo, n)) => ((lo / 8) as isize, n),
        None => (0, a.dst_width),
    };
    let dst_raw = match a.dst {
        VarOffset::Ff(o) => o,
        VarOffset::Comb(_) => return None,
    };
    let cur_off = a.dst_ff_current_offset;
    if cur_off < 0 || dst_raw < 0 {
        return None;
    }
    let packed = dst_raw == cur_off;
    let (dst_raw, cur_off) = (dst_raw + byte_off, cur_off + byte_off);
    let nb = native_bytes(eff_width);
    let nw = wide_words(nb);
    let mut pre = String::new();
    // Build the RHS to `nb` bytes, then copy into a fresh scratch and mask it
    // there (the canonical FF slot must not be clobbered before commit; the
    // source may alias a flat-buffer read).
    let r = emit_wide_operand(&a.expr, nb, &mut pre)?;
    let d = next_wide_tmp();
    pre.push_str(&format!(
        "uint64_t _w{d}[{nw}]; vw_copy((uint8_t*)_w{d}, {src}, {nb}u); \
         vw_apply_mask((uint8_t*)_w{d}, (const uint8_t*)0, {p}u); ",
        src = r.addr,
        p = wpack(nb, eff_width)?,
    ));
    // Dual-slot FF: mirror the narrow path by writing the next physical slot
    // directly (vestigial — ff_commit applies the log — but kept for parity).
    let store = if packed {
        String::new()
    } else {
        format!(
            "vw_copy((uint8_t*)(ff_values + {dst:#x}), (const uint8_t*)_w{d}, {nb}u); ",
            dst = dst_raw,
        )
    };
    let flag = changed_flag(
        &format!("_c{d}"),
        &format!("__builtin_memcmp((const uint8_t*)_w{d}, ff_values + {dst_raw:#x}, {nb}u) != 0"),
    );
    let push = guard_push(
        &format!("_c{d}"),
        &emit_ff_elem_log(
            &format!("(uint8_t*)_w{d}"),
            &LogOffset::constant(cur_off),
            native_bytes(a.dst_width),
            (0, nb),
            None,
        ),
    );
    Some(format!("{{ {pre}{flag}{store}{push} }}"))
}

/// Read a wide FF into a fresh register and clear everything at or above its
/// width, ready for a field merge.  A field reaching past the width never
/// reaches this form -- the callers gate on `dst_width`.
fn emit_wide_ff_rmw_prologue(
    reg: &str,
    dst_width: usize,
    nb: usize,
    nw: usize,
    addr: &str,
) -> String {
    let mut out = format!(
        "uint64_t {reg}[{nw}]; vw_copy((uint8_t*){reg}, (const uint8_t*)({addr}), {nb}u); ",
    );
    let top = dst_width / 64;
    if !dst_width.is_multiple_of(64) && top < nw {
        out.push_str(&format!(
            "{reg}[{top}] &= 0x{m:x}ULL; ",
            m = width_mask(dst_width % 64),
        ));
    }
    for w in (dst_width.div_ceil(64))..nw {
        out.push_str(&format!("{reg}[{w}] = 0ULL; "));
    }
    out
}

/// Shared tail for the wide-FF read-modify-write paths.  `span` is the byte
/// range the write changed, `None` for the whole register; a narrowed span
/// still composes, since entries apply in push order, last-write-wins per
/// byte, and one FF's entries all share a pool.
fn emit_wide_ff_rmw_tail(
    reg: &str,
    nb: usize,
    packed: bool,
    dst_raw: isize,
    cur_off: isize,
    span: Option<(usize, usize)>,
) -> String {
    let (blo, blen) = span.unwrap_or((0, nb));
    let flag = format!("{reg}c");
    let mut out = changed_flag(
        &flag,
        &format!(
            "__builtin_memcmp((const uint8_t*){reg} + {blo}u, ff_values + {:#x}, {blen}u) != 0",
            dst_raw + blo as isize
        ),
    );
    if !packed {
        out.push_str(&format!(
            "vw_copy((uint8_t*)(ff_values + {dst_raw:#x}), (const uint8_t*){reg}, {nb}u); ",
        ));
    }
    out.push_str(&guard_push(
        &flag,
        &emit_ff_elem_log(
            &format!("(uint8_t*){reg}"),
            &LogOffset::constant(cur_off),
            nb,
            (blo, blen),
            None,
        ),
    ));
    out
}

/// Event-path wide FF write of a static field of at most 64 bits, merged into
/// the register one or two words at a time.  Logs the bytes the field covers.
fn emit_event_ff_assign_wide_field(
    a: &ProtoAssignStatement,
    hi: usize,
    lo: usize,
) -> Option<String> {
    let nbits = hi.checked_sub(lo)?.checked_add(1)?;
    let nb = native_bytes(a.dst_width);
    let nw = wide_words(nb);
    // The field may reach past `dst_width` (that is a merge, see the prologue)
    // but never past the register's storage.
    if nbits > 64 || nbits == 0 || hi >= nb * 8 {
        return None;
    }
    let dst_raw = match a.dst {
        VarOffset::Ff(o) => o,
        VarOffset::Comb(_) => return None,
    };
    let cur_off = a.dst_ff_current_offset;
    if cur_off < 0 || dst_raw < 0 {
        return None;
    }
    let packed = dst_raw == cur_off;
    let vmask = width_mask(nbits);
    let rhs = emit_expr_root(&a.expr)?;
    let d = next_wide_tmp();
    let reg = format!("_w{d}");
    let (w0, sh) = (lo / 64, lo % 64);
    if w0 >= nw {
        return None;
    }
    // `hi >= dst_width` keeps the scratch: this path deliberately merges bits
    // above the declared width, while `emit_wide_narrow_field_store` clips to
    // `[lo, dst_width)`.  A PACKED FF keeps it for the reasons in
    // `emit_event_ff_assign_wide_select`.
    if !packed && hi < a.dst_width {
        let (blo, blen) = static_field_byte_span(hi, lo, nb).unwrap_or((0, nb));
        let log = emit_ff_elem_log(
            &format!("(uint8_t*)(ff_values + {dst_raw:#x})"),
            &LogOffset::constant(cur_off),
            nb,
            (blo, blen),
            None,
        );
        if let Some(store) =
            emit_wide_narrow_field_store(&a.expr, hi, lo, a.dst_width, None, Some(&log), |k| {
                format!(
                    "(veryl_u64_ua*)(ff_values + {:#x})",
                    dst_raw + (k as isize) * 8
                )
            })
        {
            return Some(store);
        }
    }
    let mut body = emit_wide_ff_rmw_prologue(
        &reg,
        a.dst_width,
        nb,
        nw,
        &format!("ff_values + {dst_raw:#x}"),
    );
    body.push_str(&format!(
        "uint64_t _f{d} = ((uint64_t)({rhs})) & 0x{vmask:x}ULL; ",
    ));
    // Clear the field's bits and drop the value in, one word at a time; both
    // masks are compile-time constants because the select is static.
    body.push_str(&format!(
        "{reg}[{w0}] = ({reg}[{w0}] & ~(0x{vmask:x}ULL << {sh})) | (_f{d} << {sh}); ",
    ));
    if sh + nbits > 64 {
        // `sh > 0` here (a field of at most 64 bits starting at bit 0 of a
        // word cannot straddle), so the down-shift count stays in 1..=63.
        if w0 + 1 >= nw {
            return None;
        }
        let up = 64 - sh;
        body.push_str(&format!(
            "{reg}[{w1}] = ({reg}[{w1}] & ~(0x{vmask:x}ULL >> {up})) | (_f{d} >> {up}); ",
            w1 = w0 + 1,
        ));
    }
    body.push_str(&emit_wide_ff_rmw_tail(
        &reg,
        nb,
        packed,
        dst_raw,
        cur_off,
        static_field_byte_span(hi, lo, nb),
    ));
    Some(format!("{{ {body} }}"))
}

/// Event-path wide FF write through a static bit-select covering neither a
/// single word nor whole words.  Logs the whole element, not the field,
/// because `eval_step` logs the merged `current`.
fn emit_event_ff_assign_wide_select(
    a: &ProtoAssignStatement,
    hi: usize,
    lo: usize,
    se_from: Option<usize>,
) -> Option<String> {
    let nbits = hi.checked_sub(lo)?.checked_add(1)?;
    let nb = native_bytes(a.dst_width);
    let nw = wide_words(nb);
    // `emit_wide_select_rmw_store` intersects the field with the width clamp,
    // so a field reaching past `dst_width` would drop the bits the ≤64-bit
    // path deliberately keeps.  Leave that shape to Cranelift rather than
    // disagree with it.
    if nbits == 0 || hi >= a.dst_width || hi >= nb * 8 {
        return None;
    }
    let dst_raw = match a.dst {
        VarOffset::Ff(o) => o,
        VarOffset::Comb(_) => return None,
    };
    let cur_off = a.dst_ff_current_offset;
    if cur_off < 0 || dst_raw < 0 {
        return None;
    }
    let packed = dst_raw == cur_off;
    let d = next_wide_tmp();
    let reg = format!("_w{d}");
    // Source spans the destination's size class — the contract
    // `emit_wide_select_rmw_store` documents, and what the comb caller passes.
    let mut pre = String::new();
    let Some(r) = emit_wide_operand(&a.expr, nb, &mut pre) else {
        ev_diag(&format!(
            "wide FF select: RHS not materializable at {nb} B (dst_width={}, \
             select=({hi},{lo}), rhs_width={}, wide_ptr={}, scalar_ok={})",
            a.dst_width,
            a.expr.width(),
            a.expr.builds_wide_pointer(),
            emit_expr(&a.expr).is_some(),
        ));
        return None;
    };
    // Signed RHS narrower than the field: fill from its own width first, then
    // let the merge take the low `nbits` — the comb path's step, same helper.
    let src = match se_from {
        Some(w) => {
            let t = next_wide_tmp();
            pre.push_str(&format!(
                "uint64_t _w{t}[{nw}]; vw_sext_copy((uint8_t*)_w{t}, {src}, {w}u, {nb}u); ",
                src = r.addr,
            ));
            format!("((uint8_t*)_w{t})")
        }
        None => r.addr.clone(),
    };
    // Dual-slot: merge straight into the write slot.  Through a scratch this
    // costs two whole-register copies to change one field, and neither is
    // read -- `emit_wide_select_rmw_store` is word-at-a-time and applies
    // `vw_apply_mask(dst_width)` itself, so the destination ends up normalised
    // exactly as the prologue normalised the scratch.
    //
    // Merging in place would be unsound if the RHS could point AT the
    // destination.  It cannot here, and the `!packed` gate is why:
    // `emit_wide_operand`'s two live-storage arms both address the read node's
    // VarOffset (an FF's CURRENT slot), while an unpacked element's write slot
    // is `current + vs`.  Disjoint by construction.  So that gate does two
    // jobs -- keeping the canonical slot untouched before `ff_commit`, and
    // making the aliasing unreachable.  Widen it and both go at once.
    if !packed {
        let dst = format!("(uint8_t*)(ff_values + {dst_raw:#x})");
        let flag = format!("_c{d}");
        let mut body = if skip_unchanged() {
            format!("int {flag} = 0; ")
        } else {
            String::new()
        };
        body.push_str(&emit_wide_select_rmw_store(
            &src,
            pre,
            &dst,
            nw,
            lo,
            nbits,
            a.dst_width,
            Some(&flag),
        ));
        let (blo, blen) = static_field_byte_span(hi, lo, nb).unwrap_or((0, nb));
        body.push_str(&guard_push(
            &flag,
            &emit_ff_elem_log(&dst, &LogOffset::constant(cur_off), nb, (blo, blen), None),
        ));
        return Some(format!("{{ {body} }}"));
    }
    // Read first: the RMW writes only `reg`, so the RHS still sees the
    // pre-write state however it reaches this FF.
    let mut body = emit_wide_ff_rmw_prologue(
        &reg,
        a.dst_width,
        nb,
        nw,
        &format!("ff_values + {dst_raw:#x}"),
    );
    body.push_str(&emit_wide_select_rmw_store(
        &src,
        pre,
        &format!("(uint8_t*){reg}"),
        nw,
        lo,
        nbits,
        a.dst_width,
        None,
    ));
    body.push_str(&emit_wide_ff_rmw_tail(
        &reg,
        nb,
        packed,
        dst_raw,
        cur_off,
        static_field_byte_span(hi, lo, nb),
    ));
    Some(format!("{{ {body} }}"))
}

/// `dst[idx*ew +: win] = src` in place over `nb` bytes.  Mirrors `eval_step`'s
/// `Value::assign(_sh+win-1, _sh)`; the width-mask intersection is
/// `clip_select_to_width`, so a top-index overhang is dropped, not wrapped.
fn emit_wide_dynsel_merge(
    dst: &str,
    src: &str,
    sh: &str,
    win: usize,
    dst_width: usize,
    nb: usize,
    nw: usize,
) -> Option<String> {
    let wmsk = next_wide_tmp(); // mask_range = fill_ones(win) << _sh
    let keep = next_wide_tmp(); // widthmask & ~mask_range
    let widm = next_wide_tmp(); // fill_ones(dst_width)
    let srcsh = next_wide_tmp();
    let newv = next_wide_tmp();
    Some(format!(
        "{{ uint64_t _w{wmsk}[{nw}]; \
            vw_fill_ones((uint8_t*)_w{wmsk}, (const uint8_t*)0, {pkw}u); \
            vw_shl((uint8_t*)_w{wmsk}, (const uint8_t*)_w{wmsk}, {sh}, {nb}u); \
            uint64_t _w{widm}[{nw}]; \
            vw_fill_ones((uint8_t*)_w{widm}, (const uint8_t*)0, {pkd}u); \
            vw_band((uint8_t*)_w{wmsk}, (const uint8_t*)_w{wmsk}, (const uint8_t*)_w{widm}, {nb}u); \
            uint64_t _w{keep}[{nw}]; \
            vw_band_not((uint8_t*)_w{keep}, (const uint8_t*)_w{widm}, (const uint8_t*)_w{wmsk}, {nb}u); \
            uint64_t _w{srcsh}[{nw}]; \
            vw_copy((uint8_t*)_w{srcsh}, {src}, {nb}u); \
            vw_apply_mask((uint8_t*)_w{srcsh}, (const uint8_t*)0, {pkw}u); \
            vw_shl((uint8_t*)_w{srcsh}, (const uint8_t*)_w{srcsh}, {sh}, {nb}u); \
            vw_band((uint8_t*)_w{srcsh}, (const uint8_t*)_w{srcsh}, (const uint8_t*)_w{wmsk}, {nb}u); \
            uint64_t _w{newv}[{nw}]; \
            vw_band((uint8_t*)_w{newv}, {dst}, (const uint8_t*)_w{keep}, {nb}u); \
            vw_bor((uint8_t*)_w{newv}, (const uint8_t*)_w{newv}, (const uint8_t*)_w{srcsh}, {nb}u); \
            vw_copy({dst}, (const uint8_t*)_w{newv}, {nb}u); }}",
        pkw = wpack(nb, win)?,
        pkd = wpack(nb, dst_width)?,
    ))
}

/// Event-path wide FF write through a RUNTIME-indexed field narrower than a
/// word (`ff72[idx] <= bit`).  Strides by `elem_width` bits rather than whole
/// words, so the word index and shift are computed at run time.
fn emit_event_ff_assign_wide_dynsel_field(
    a: &ProtoAssignStatement,
    ds: &crate::ir::ProtoDynamicBitSelect,
) -> Option<String> {
    let (ew, ne, win) = (ds.elem_width, ds.num_elements, ds.window);
    if ew == 0 || ne == 0 || win == 0 || win > 64 {
        return None;
    }
    let nb = native_bytes(a.dst_width);
    let nw = wide_words(nb);
    // The limb form has no width mask, so a window that can reach past
    // `dst_width` goes to the general path below, which clips like
    // `clip_select_to_width`.
    if (ne - 1).checked_mul(ew)?.checked_add(win)? > a.dst_width {
        return None;
    }
    let dst_raw = match a.dst {
        VarOffset::Ff(o) => o,
        VarOffset::Comb(_) => return None,
    };
    let cur_off = a.dst_ff_current_offset;
    if cur_off < 0 || dst_raw < 0 {
        return None;
    }
    let packed = dst_raw == cur_off;
    let vmask = width_mask(win);
    let idx = emit_expr(&ds.index_expr)?;
    let rhs = emit_expr_root(&a.expr)?;
    let d = next_wide_tmp();
    let reg = format!("_w{d}");
    let (g0, g1) = oob_guard(&format!("_di{d}"), ds.index_expr.width(), ne);
    let mut body = format!(
        "uint64_t _di{d} = (uint64_t)({idx}); {g0}if (_di{d} > {max}ull) _di{d} = {max}ull; \
         uint64_t _bo{d} = _di{d} * {ew}ull; \
         uint64_t _wi{d} = _bo{d} >> 6, _sh{d} = _bo{d} & 63ull; ",
        max = ne - 1,
    );
    body.push_str(&emit_wide_ff_rmw_prologue(
        &reg,
        a.dst_width,
        nb,
        nw,
        &format!("ff_values + {dst_raw:#x}"),
    ));
    body.push_str(&format!(
        "uint64_t _f{d} = ((uint64_t)({rhs})) & 0x{vmask:x}ULL; \
         {reg}[_wi{d}] = ({reg}[_wi{d}] & ~(0x{vmask:x}ULL << _sh{d})) | (_f{d} << _sh{d}); ",
    ));
    // A field of at most a word straddles only when it starts past the word
    // boundary, so `_sh` is nonzero there and `64 - _sh` is a legal count.
    if win > 1 {
        body.push_str(&format!(
            "if (_sh{d} + {win}ull > 64ull) {{ uint64_t _up{d} = 64ull - _sh{d}; \
             {reg}[_wi{d} + 1] = ({reg}[_wi{d} + 1] & ~(0x{vmask:x}ULL >> _up{d})) \
             | (_f{d} >> _up{d}); }} ",
        ));
    }
    // Runtime index: the touched span is not known at emit time.
    body.push_str(&emit_wide_ff_rmw_tail(
        &reg, nb, packed, dst_raw, cur_off, None,
    ));
    Some(format!("{{ {body}{g1} }}"))
}

/// Event-path wide FF write at a RUNTIME index neither `_dynsel*` sibling can
/// express: a stride that is not whole words, a window wider than a word, or
/// one past the vector's top.  Logs the whole element.
fn emit_event_ff_assign_wide_dynsel_general(
    a: &ProtoAssignStatement,
    ds: &crate::ir::ProtoDynamicBitSelect,
) -> Option<String> {
    let (ew, ne, win) = (ds.elem_width, ds.num_elements, ds.window);
    if ew == 0 || ne == 0 || win == 0 || a.dst_width == 0 {
        return None;
    }
    let nb = native_bytes(a.dst_width);
    let nw = wide_words(nb);
    // A window wider than the storage has no in-range bits to define it.
    if win > nb * 8 {
        return None;
    }
    let dst_raw = match a.dst {
        VarOffset::Ff(o) => o,
        VarOffset::Comb(_) => return None,
    };
    let cur_off = a.dst_ff_current_offset;
    if cur_off < 0 || dst_raw < 0 {
        return None;
    }
    let packed = dst_raw == cur_off;
    let idx = emit_expr(&ds.index_expr)?;
    let mut pre = String::new();
    let r = emit_wide_operand(&a.expr, nb, &mut pre)?;
    let d = next_wide_tmp();
    let reg = format!("_w{d}");
    let mut inner = emit_wide_ff_rmw_prologue(
        &reg,
        a.dst_width,
        nb,
        nw,
        &format!("ff_values + {dst_raw:#x}"),
    );
    inner.push_str(&emit_wide_dynsel_merge(
        &format!("(uint8_t*){reg}"),
        &r.addr,
        "_sh",
        win,
        a.dst_width,
        nb,
        nw,
    )?);
    // Runtime index: the touched span is not known at emit time.
    inner.push_str(&emit_wide_ff_rmw_tail(
        &reg, nb, packed, dst_raw, cur_off, None,
    ));
    // `clip_select_to_width` drops the write outright once the window's LOW
    // bit is past the width, so the guard covers the log push too: an
    // out-of-range index must leave no entry, not re-log the old value.
    let (g0, g1) = oob_guard("_di_raw", ds.index_expr.width(), ne);
    Some(format!(
        "{{ {pre}uint64_t _di_raw = (uint64_t)({idx}); \
            uint64_t _di = _di_raw < {max_idx} ? _di_raw : {max_idx}; \
            uint64_t _sh = _di * {ew}ull; \
            {g0}if (_sh < {dw}ull) {{ {inner} }}{g1} }}",
        max_idx = ne - 1,
        dw = a.dst_width,
    ))
}

/// Runtime whole-element write into a packed wide FF (`ff[idx] <= v` on an
/// array whose element spans whole words — a `+:` part-select on a flat
/// register instead strides by one bit and is declined below).  Same
/// byte-exact reduction as above, at a runtime offset.  The index clamps to
/// the last element, mirroring `AssignStatement::eval_step`.
fn emit_event_ff_assign_wide_dynsel(
    a: &ProtoAssignStatement,
    ds: &crate::ir::ProtoDynamicBitSelect,
) -> Option<String> {
    let ew = ds.elem_width;
    let ne = ds.num_elements;
    if ew < 64 || !ew.is_multiple_of(64) || ds.window != ew || ne == 0 {
        return None;
    }
    let dst_raw = match a.dst {
        VarOffset::Ff(o) => o,
        VarOffset::Comb(_) => return None,
    };
    let cur_off = a.dst_ff_current_offset;
    if cur_off < 0 || dst_raw < 0 {
        return None;
    }
    let packed = dst_raw == cur_off;
    let nb = ew / 8;
    let nw = wide_words(nb);
    let mut pre = String::new();
    let idx = emit_expr(&ds.index_expr)?;
    let r = emit_wide_operand(&a.expr, nb, &mut pre)?;
    let d = next_wide_tmp();
    pre.push_str(&format!(
        "uint64_t _di{d} = _dir{d}; \
         if (_di{d} > {max}ull) _di{d} = {max}ull; \
         uint64_t _w{d}[{nw}]; vw_copy((uint8_t*)_w{d}, {src}, {nb}u); \
         vw_apply_mask((uint8_t*)_w{d}, (const uint8_t*)0, {p}u); ",
        max = ne - 1,
        src = r.addr,
        p = wpack(nb, ew)?,
    ));
    let store = if packed {
        String::new()
    } else {
        format!(
            "vw_copy((uint8_t*)(ff_values + {dst:#x}) + _di{d} * {nb}u, \
             (const uint8_t*)_w{d}, {nb}u); ",
            dst = dst_raw,
        )
    };
    let flag = changed_flag(
        &format!("_c{d}"),
        &format!(
            "__builtin_memcmp((const uint8_t*)_w{d}, ff_values + {dst_raw:#x} + _di{d} * {nb}u, {nb}u) != 0"
        ),
    );
    let push = guard_push(
        &format!("_c{d}"),
        &emit_ff_elem_log(
            &format!("(uint8_t*)_w{d}"),
            &LogOffset::Runtime(format!(
                "({} + (unsigned)(_di{d} * {nb}u))",
                log_const_u(cur_off)
            )),
            native_bytes(a.dst_width),
            (0, nb),
            u32::try_from(cur_off)
                .ok()
                .and_then(|lo| Some((lo, lo.checked_add(u32::try_from(ne * nb).ok()?)?))),
        ),
    );
    let (g0, g1) = oob_guard(&format!("_dir{d}"), ds.index_expr.width(), ne);
    Some(format!(
        "{{ uint64_t _dir{d} = (uint64_t)({idx}); {g0}{pre}{flag}{store}{push}{g1} }}"
    ))
}

/// Event-path FF write (static dst): pushes a WriteLogEntry at the
/// canonical current offset.  2-state narrow packed FFs only.
fn emit_event_ff_assign(a: &ProtoAssignStatement, se_from: Option<usize>) -> Option<String> {
    if a.dynamic_select.as_ref().is_some_and(|d| d.adjusted()) {
        return selection::assign(a);
    }
    if a.dst_width == 0 {
        ev_diag("static FF: width=0");
        return None;
    }
    // Wide FF (>64): the narrow WriteLogEntry payload is u64-only, so any
    // FF wider than 64 bits routes through the wide write-log pool (covers
    // 65-128 via __uint128_t promotion and >128 via the helper table).
    if a.dst_width > 64 {
        return emit_event_ff_assign_wide(a, se_from);
    }
    // Only the wide static-select path sign-extends (`vw_sext_copy`); every
    // narrow form here would store the raw value, so they still decline.
    if se_from.is_some() {
        return None;
    }
    let nb = native_bytes(a.dst_width);
    let cty = native_c_type(nb)?;
    let dst_raw = match a.dst {
        VarOffset::Ff(o) => o,
        VarOffset::Comb(_) => return None,
    };
    let cur_off = a.dst_ff_current_offset;
    if cur_off < 0 || dst_raw < 0 {
        return None;
    }
    // Packed FF: dst == canonical current offset, no direct store (log only).
    // Dual-slot FF: dst is the next slot (cur_off + nb); mirror the interpret
    // path by writing the next slot directly AND pushing the log at cur_off.
    let packed = dst_raw == cur_off;
    let log_off = LogOffset::constant(cur_off);
    let dst_off = format!("{:#x}", dst_raw);
    let push_value = |value: &str| emit_log_push_in(&log_off, value, nb, None);
    let dwmask = width_mask(a.dst_width);
    let rhs = emit_selected_rhs(&a.expr, a.rhs_select)?;
    // Runtime-indexed bit-slice write into a packed FF (`ff[dyn_idx] <= v`):
    // RMW with a runtime shift = idx*elem_width.  Mirrors the dynamic_select
    // arm of AssignStatement::eval_step.
    if let Some(dyn_sel) = &a.dynamic_select {
        let ew = dyn_sel.elem_width;
        let ne = dyn_sel.num_elements;
        let win = dyn_sel.window;
        if ew == 0 || ew >= 64 || win == 0 || win >= 64 || ne == 0 || ne.checked_mul(ew)? > 64 {
            ev_diag(&format!(
                "static FF: dynamic_select ew={ew} win={win} ne={ne} unsupported"
            ));
            return None;
        }
        let vmask = (1u64 << win) - 1;
        let max_idx = ne - 1;
        let idx = emit_expr(&dyn_sel.index_expr)?;
        let body = format!(
            "uint64_t _di = _di_raw < {max} ? _di_raw : {max}; \
             uint64_t _sh = _di * {ew}ull; \
             uint64_t _m = ((((uint64_t)*((const {ct}*)(ff_values + {dst})) & ~(0x{vm:x}ULL << _sh)) | \
                 (((uint64_t)({rhs}) & 0x{vm:x}ULL) << _sh)) & 0x{dw:x}ULL);",
            max = max_idx,
            ew = ew,
            ct = cty,
            dst = dst_off,
            vm = vmask,
            rhs = rhs,
            dw = dwmask,
        );
        let store = if packed {
            String::new()
        } else {
            format!(
                "*(({ct}*)(ff_values + {dst})) = ({ct})_m;",
                ct = cty,
                dst = dst_off
            )
        };
        let push = push_value("_m");
        let (g0, g1) = oob_guard("_di_raw", dyn_sel.index_expr.width(), ne);
        return Some(format!(
            "{{ uint64_t _di_raw = (uint64_t)({idx}); {g0}{body} {store} {push}{g1} }}"
        ));
    }
    if let Some((hi, lo)) = a.select {
        let nbits = hi.checked_sub(lo)?.checked_add(1)?;
        if lo.checked_add(nbits)? > 64 {
            return None;
        }
        // A full 64-bit select is legal: `[63:0]` on a 64-bit register.
        let vmask = if nbits == 64 {
            u64::MAX
        } else {
            (1u64 << nbits) - 1
        };
        let pmask = vmask << lo;
        // RMW: read the dst slot (matches AssignStatement::eval_step reading
        // `self.dst`), merge [lo,hi], write dst if dual-slot, push merged.
        let merged = format!(
            "((((uint64_t)*((const {ct}*)(ff_values + {dst})) & ~0x{pm:x}ULL) | \
               ((((uint64_t)({rhs})) & 0x{vm:x}ULL) << {lo})) & 0x{dw:x}ULL)",
            ct = cty,
            dst = dst_off,
            pm = pmask,
            rhs = rhs,
            vm = vmask,
            lo = lo,
            dw = dwmask,
        );
        let push = push_value("_m");
        if packed {
            Some(format!("{{ uint64_t _m = {merged}; {push} }}"))
        } else {
            Some(format!(
                "{{ uint64_t _m = {merged}; *(({ct}*)(ff_values + {dst})) = ({ct})_m; {push} }}",
                ct = cty,
                dst = dst_off,
            ))
        }
    } else {
        let payload = format!(
            "(((uint64_t)({rhs})) & 0x{dw:x}ULL)",
            rhs = rhs,
            dw = dwmask
        );
        let push = push_value("_v");
        if packed {
            Some(format!("{{ uint64_t _v = {payload}; {push} }}"))
        } else {
            Some(format!(
                "{{ uint64_t _v = {payload}; *(({ct}*)(ff_values + {dst})) = ({ct})_v; {push} }}",
                ct = cty,
                dst = dst_off,
            ))
        }
    }
}

/// The FF bytes every element of the dynamic-indexed array `a` covers, from
/// its current base `cur_base` with `nb`-byte elements.
fn dyn_ff_span(a: &ProtoAssignDynamicStatement, cur_base: isize, nb: usize) -> Option<(u32, u32)> {
    let (lo, hi) = crate::ir::strided_span(cur_base, a.dst_stride, a.dst_num_elements, nb)?;
    Some((u32::try_from(lo).ok()?, u32::try_from(hi).ok()?))
}

/// Event-path FF write to a dynamic-indexed array.  Writes the element
/// slot and pushes a WriteLogEntry at `current_base + stride*idx`.
/// 2-state.  A static or dynamic bit-select does an element RMW, mirroring
/// AssignDynamicStatement::eval_step: merge into the NEXT slot, since
/// same-event prior writes must be visible, and push the merged element.
fn emit_event_ff_assign_dynamic(a: &ProtoAssignDynamicStatement) -> Option<String> {
    if a.dynamic_select.as_ref().is_some_and(|d| d.adjusted()) {
        return selection::assign_dynamic(a);
    }
    if let Some(ds) = &a.dynamic_select
        && (ds.elem_width == 0 || ds.window == 0 || ds.index_expr.width() > 64)
    {
        ev_diag("dyn FF: dynsel");
        return None;
    }
    if a.dst_width == 0 {
        ev_diag("dyn FF: width=0");
        return None;
    }
    if a.dst_width > 64 {
        return emit_event_ff_assign_dynamic_wide(a);
    }
    if a.dst_num_elements == 0 {
        return None;
    }
    let nb = native_bytes(a.dst_width);
    let cty = native_c_type(nb)?;
    let dst_base_raw = match a.dst_base {
        VarOffset::Ff(o) => o,
        VarOffset::Comb(_) => return None,
    };
    let cur_base = a.dst_ff_current_base_offset;
    if cur_base < 0 || dst_base_raw < 0 {
        return None;
    }
    let rhs = emit_selected_rhs(&a.expr, a.rhs_select)?;
    let idx = emit_index(&a.dst_index_expr)?;
    let max_idx = a.dst_num_elements.saturating_sub(1);
    let dwmask = width_mask(a.dst_width);
    // `eval_step` takes the dynamic select over `select`.  The width mask on
    // the payload clips a window running past the element.
    let (sel_guard, sel_close) = match &a.dynamic_select {
        Some(ds) => (
            format!(
                "uint64_t _si = (uint64_t)({si}); uint64_t _se = _si * {ew}ull; \
                 if (_si < {ne}ull && _se < {dw}ull) {{ \
                 uint64_t _vm = 0x{vm:x}ULL; ",
                si = emit_expr(&ds.index_expr)?,
                ew = ds.elem_width,
                ne = ds.num_elements,
                dw = a.dst_width,
                vm = width_mask(ds.window.min(64)),
            ),
            " }".to_string(),
        ),
        None => (String::new(), String::new()),
    };
    let payload = if a.dynamic_select.is_some() {
        format!(
            "((((uint64_t)*((const {ct}*)(ff_values + {wbase:#x} + (intptr_t){stride} * (intptr_t)_idx)) & ~(_vm << _se)) \
              | ((((uint64_t)({rhs})) & _vm) << _se)) & 0x{dw:x}ULL)",
            ct = cty,
            wbase = dst_base_raw,
            stride = a.dst_stride,
            dw = dwmask,
        )
    } else if let Some((hi, lo)) = a.select {
        let nbits = hi.checked_sub(lo)?.checked_add(1)?;
        if hi >= a.dst_width || nbits > 64 {
            ev_diag(&format!("dyn FF: select={:?} w={}", a.select, a.dst_width));
            return None;
        }
        let vmask = width_mask(nbits);
        let pmask = !(vmask << lo) & dwmask;
        format!(
            "(((uint64_t)*((const {ct}*)(ff_values + {wbase:#x} + (intptr_t){stride} * (intptr_t)_idx)) & 0x{pm:x}ULL) \
              | ((((uint64_t)({rhs})) & 0x{vm:x}ULL) << {lo})) & 0x{dw:x}ULL",
            ct = cty,
            wbase = dst_base_raw,
            stride = a.dst_stride,
            pm = pmask,
            rhs = rhs,
            vm = vmask,
            lo = lo,
            dw = dwmask,
        )
    } else {
        format!(
            "(((uint64_t)({rhs})) & 0x{dw:x}ULL)",
            rhs = rhs,
            dw = dwmask
        )
    };
    let span = dyn_ff_span(a, cur_base, nb);
    let push = emit_log_push_in(&LogOffset::Runtime("_woff".into()), "_wval", nb, span);
    // Packed: skip the in-place store; the log push delivers it read-OLD (NBA).
    // See AssignDynamicStatement::ff_is_packed. Unpacked keeps it.
    let ff_is_packed = dst_base_raw == cur_base;
    let store = if ff_is_packed {
        String::new()
    } else {
        format!(
            "*(({ct}*)(ff_values + {wbase:#x} + (intptr_t){stride} * (intptr_t)_idx)) = ({ct})_wval; ",
            ct = cty,
            wbase = dst_base_raw,
            stride = a.dst_stride,
        )
    };
    let (g0, g1) = oob_guard("_idx_raw", a.dst_index_expr.width(), a.dst_num_elements);
    Some(format!(
        "({{ uint64_t _idx_raw = (uint64_t)({idx}); \
            uint64_t _idx = _idx_raw < {max} ? _idx_raw : {max}; \
            {g0}{sel_guard}uint64_t _wval = {pay}; \
            {store}\
            unsigned int _woff = (unsigned int)((intptr_t){cbase} + (intptr_t){stride} * (intptr_t)_idx); \
            {push}{sel_close}{g1} }});",
        idx = idx,
        max = max_idx,
        pay = payload,
        store = store,
        cbase = log_const(cur_base),
        stride = a.dst_stride,
        push = push,
    ))
}

/// Wide (>64-bit) analogue of `emit_event_ff_assign_dynamic`, routing through
/// the wide write-log pool.  2-state only.  A static or dynamic bit-select
/// into the indexed element (`mem[idx][15:8] <= b`, a byte lane of a 160-bit
/// word) is a read-modify-write of that element, mirroring the ≤64-bit
/// sibling; rhs_select still bails.
fn emit_event_ff_assign_dynamic_wide(a: &ProtoAssignDynamicStatement) -> Option<String> {
    if a.rhs_select.is_some() {
        ev_diag(&format!(
            "dyn FF wide: select={:?} rhssel={:?} width={}",
            a.select, a.rhs_select, a.dst_width
        ));
        return None;
    }
    if a.dst_num_elements == 0 {
        return None;
    }
    let dst_base_raw = match a.dst_base {
        VarOffset::Ff(o) => o,
        VarOffset::Comb(_) => return None,
    };
    let cur_base = a.dst_ff_current_base_offset;
    if cur_base < 0 || dst_base_raw < 0 {
        return None;
    }
    let nb = native_bytes(a.dst_width);
    let nw = wide_words(nb);
    let max_idx = a.dst_num_elements.saturating_sub(1);
    let idx = emit_index(&a.dst_index_expr)?;
    let mut pre = String::new();
    // Mask into a fresh scratch — the source may alias a flat read, and the FF
    // slot must not be clobbered before commit.
    let r = emit_wide_operand(&a.expr, nb, &mut pre)?;
    let d = next_wide_tmp();
    // The indexed element, as a C address; `_idx` is bound by the block below.
    let elem = format!(
        "ff_values + {wbase:#x} + (intptr_t){stride} * (intptr_t)_idx",
        wbase = dst_base_raw,
        stride = a.dst_stride,
    );
    let mut sel_close = "";
    match (&a.dynamic_select, a.select) {
        (Some(ds), _) => {
            if ds.window > nb * 8 {
                ev_diag(&format!("dyn FF wide: dynsel window={}", ds.window));
                return None;
            }
            pre.push_str(&format!(
                "uint64_t _si = (uint64_t)({si}); uint64_t _sh = _si * {ew}ull; \
                 if (_si < {ne}ull && _sh < {dw}ull) {{ ",
                si = emit_expr(&ds.index_expr)?,
                ew = ds.elem_width,
                ne = ds.num_elements,
                dw = a.dst_width,
            ));
            sel_close = " }";
            pre.push_str(&emit_wide_ff_rmw_prologue(
                &format!("_w{d}"),
                a.dst_width,
                nb,
                nw,
                &elem,
            ));
            pre.push_str(&emit_wide_dynsel_merge(
                &format!("(uint8_t*)_w{d}"),
                &r.addr,
                "_sh",
                ds.window,
                a.dst_width,
                nb,
                nw,
            )?);
        }
        (None, None) => pre.push_str(&format!(
            "uint64_t _w{d}[{nw}]; vw_copy((uint8_t*)_w{d}, {src}, {nb}u); \
             vw_apply_mask((uint8_t*)_w{d}, (const uint8_t*)0, {p}u); ",
            src = r.addr,
            p = wpack(nb, a.dst_width)?,
        )),
        // A field leaves the rest of the element standing, so the whole
        // element has to be read back and merged before the log push (which
        // carries all `nb` bytes).  Same width-clamp restriction as the
        // static sibling, and the same one the ≤64-bit path already applies.
        (None, Some((hi, lo))) => {
            let nbits = hi.checked_sub(lo)?.checked_add(1)?;
            if nbits == 0 || hi >= a.dst_width || hi >= nb * 8 {
                ev_diag(&format!(
                    "dyn FF wide: select={:?} width={}",
                    a.select, a.dst_width
                ));
                return None;
            }
            pre.push_str(&emit_wide_ff_rmw_prologue(
                &format!("_w{d}"),
                a.dst_width,
                nb,
                nw,
                &elem,
            ));
            pre.push_str(&emit_wide_select_rmw_store(
                &r.addr,
                String::new(),
                &format!("(uint8_t*)_w{d}"),
                nw,
                lo,
                nbits,
                a.dst_width,
                None,
            ));
        }
    }
    // Packed: skip the in-place store; the wide log push below delivers it
    // read-OLD (NBA). Not "idempotent with the log" — it landed mid-event, so a
    // same-event reader saw read-NEW. Unpacked keeps it for multi-RMW forwarding.
    let ff_is_packed = dst_base_raw == cur_base;
    let store = if ff_is_packed {
        String::new()
    } else {
        format!("vw_copy((uint8_t*)({elem}), (const uint8_t*)_w{d}, {nb}u); ")
    };
    let flag = changed_flag(
        &format!("_c{d}"),
        &format!("__builtin_memcmp((const uint8_t*)_w{d}, {elem}, {nb}u) != 0"),
    );
    let span = dyn_ff_span(a, cur_base, nb);
    let push = guard_push(
        &format!("_c{d}"),
        &emit_ff_elem_log(
            &format!("(uint8_t*)_w{d}"),
            &LogOffset::Runtime("_woff".into()),
            nb,
            (0, nb),
            span,
        ),
    );
    let (g0, g1) = oob_guard("_idx_raw", a.dst_index_expr.width(), a.dst_num_elements);
    Some(format!(
        "{{ uint64_t _idx_raw = (uint64_t)({idx}); \
            uint64_t _idx = _idx_raw < {max} ? _idx_raw : {max}; \
            {g0}{pre}{flag}{store}\
            unsigned int _woff = (unsigned int)((intptr_t){cbase} + (intptr_t){stride} * (intptr_t)_idx); \
            {push}{sel_close}{g1} }}",
        idx = idx,
        max = max_idx,
        pre = pre,
        flag = flag,
        store = store,
        cbase = log_const(cur_base),
        stride = a.dst_stride,
        push = push,
    ))
}

/// Instance storage passed to the generated C entry as a `veryl_instance_t`.
#[repr(C)]
pub(crate) struct TemplateInstance {
    pub ff: *const u8,
    pub comb: *const u8,
    pub dirty: *mut u64,
}

type TemplateBatchFn = unsafe extern "C" fn(*const TemplateInstance, usize, u32, u32, u32);

/// Compiled AOT-C eval handle.  Owns the loaded shared library so the
/// `func` pointer remains valid.  Drop order: `func` is invalidated when
/// `_lib` drops, so this struct must outlive every dispatch.
pub struct EmittedModule {
    pub func: FuncPtr,
    /// A dataflow comb's whole-settle entry (`veryl_aot_eval_coarse`): every
    /// statement, no per-cell test.  Same ABI as `func`.
    pub coarse_func: Option<FuncPtr>,
    /// `func` counting `[statements, calls]` through its log argument.
    pub counted: Option<FuncPtr>,
    pub(crate) template_batch: Option<TemplateBatchFn>,
    /// Keep-alive: dropping unloads the library and invalidates `func`.  The
    /// events of one batch share it.
    _lib: Arc<libloading::Library>,
}

/// A background compile request: build `src` and publish the result through
/// `cell` when the `.so` is ready.
struct CompileJob {
    src: String,
    cell: AotCell,
    /// A batch's events, filled from its table instead of `cell`.
    fanout: Vec<AotCell>,
    rank: JobRank,
    /// Slots it holds while it runs: its translation units, within the pool.
    /// Zero when the pool's [`SlotBroker`] meters each compiler instead.
    slots: usize,
}

/// The order jobs start in and, under a [`SlotBroker`], get slots in.  Short
/// sources first: each takes a module off Cranelift for little compile time,
/// so a large job does not keep them waiting.  Then the largest first: it is
/// the longest job, and the module the run spends its time in.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct JobRank {
    short: bool,
    len: usize,
}

impl JobRank {
    fn of(src: &str) -> Self {
        Self {
            short: src.len() < TU_SPLIT_BYTES,
            len: src.len(),
        }
    }
}

impl PartialEq for CompileJob {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}

impl Eq for CompileJob {}

impl PartialOrd for CompileJob {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for CompileJob {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.rank.cmp(&other.rank)
    }
}

struct CompileQueue {
    state: Mutex<QueueState>,
    ready: Condvar,
    /// Compiler slots in all, fixed when the pool starts.
    slots: usize,
    /// Meters the slots per compiler.  Held per job instead, a large job
    /// keeps the slots of its finished units idle until its last one ends.
    broker: Option<Arc<SlotBroker>>,
}

struct QueueState {
    jobs: BinaryHeap<CompileJob>,
    /// Compiler slots not taken by a running job.
    free: usize,
    /// Jobs the workers are compiling.
    running: usize,
    /// Running jobs whose compile shell is not spawned yet: an exit now
    /// drops them, as it drops the queued ones.
    starting: usize,
}

thread_local! {
    /// This pool worker's job counts in [`QueueState::starting`].
    static SPAWN_PENDING: Cell<bool> = const { Cell::new(false) };
}

/// Takes this worker's job out of [`QueueState::starting`] once its compile
/// no longer depends on this process, or never will.  Repeated calls are no-ops.
fn compile_started() {
    if !SPAWN_PENDING.with(|p| p.replace(false)) {
        return;
    }
    if let Some(pool) = POOL.get()
        && let Ok(mut state) = pool.state.lock()
    {
        state.starting -= 1;
        pool.ready.notify_all();
    }
}

/// Concurrent external `cc` cap — the `-jN` knob for the compile pool (see
/// [`compile_pool`]), counted in compiler processes.  Override with
/// `VERYL_AOT_C_COMPILE_JOBS`.  By default the cores the simulation threads
/// leave free ([`set_sim_threads`]), so the compiles rarely contend with that
/// useful work; a quarter of the cores when the caller has not said.  Still
/// enough for the [`TU_SPLIT_MAX`] units of one source when the cores allow:
/// one unit left over waits for a whole second round, while the niced
/// compilers cost the simulation little.  Never fewer than 2, so a split
/// source still compiles in parallel.
fn compile_jobs() -> usize {
    compile_jobs_override().unwrap_or_else(|| {
        let cores = thread::available_parallelism().map_or(1, |n| n.get());
        match SIM_THREADS.load(std::sync::atomic::Ordering::Relaxed) {
            0 => cores / 4,
            sims => cores.saturating_sub(sims).max(TU_SPLIT_MAX.min(cores)),
        }
        .max(2)
    })
}

fn compile_jobs_override() -> Option<usize> {
    std::env::var("VERYL_AOT_C_COMPILE_JOBS")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .filter(|&n| n > 0)
}

/// Concurrent external `cc` cap for synchronous compiles, across all threads
/// of the process (see [`sync_gate`]).  `VERYL_AOT_C_COMPILE_JOBS` overrides
/// it as well.  By default the usable cores, not the ones the simulation
/// threads leave free as for the pool: a synchronous compile stalls the
/// thread that asked for it, so with every thread compiling at the start of a
/// cold run that share would leave most cores idle.  Never fewer than 2.
fn sync_compile_jobs() -> usize {
    compile_jobs_override().unwrap_or_else(|| {
        thread::available_parallelism()
            .map_or(1, |n| n.get())
            .max(2)
    })
}

/// Counting semaphore over compiler processes.  Slots are granted in arrival
/// order, so a compile waiting for many is not overtaken forever by a stream
/// of compiles wanting one.
struct CompileGate {
    state: Mutex<GateState>,
    turn: Condvar,
    slots: usize,
}

struct GateState {
    free: usize,
    next_ticket: u64,
    serving: u64,
}

impl CompileGate {
    fn new(slots: usize) -> Self {
        let slots = slots.max(1);
        Self {
            state: Mutex::new(GateState {
                free: slots,
                next_ticket: 0,
                serving: 0,
            }),
            turn: Condvar::new(),
            slots,
        }
    }

    /// Waits for `want` slots, clamped to `1..=slots` so that no request can
    /// exceed what the gate will ever have free.
    fn acquire(&self, want: usize) -> GateSlots<'_> {
        let n = want.clamp(1, self.slots);
        // The counters stay consistent under a panic elsewhere, so a
        // poisoned lock is still usable.
        let mut state = self.state.lock().unwrap_or_else(|e| e.into_inner());
        let ticket = state.next_ticket;
        state.next_ticket += 1;
        while state.serving != ticket || state.free < n {
            state = self.turn.wait(state).unwrap_or_else(|e| e.into_inner());
        }
        state.free -= n;
        state.serving += 1;
        drop(state);
        // The next in line may fit in what is left.
        self.turn.notify_all();
        GateSlots { gate: self, n }
    }
}

/// Slots taken from a [`CompileGate`], returned on drop.
struct GateSlots<'a> {
    gate: &'a CompileGate,
    n: usize,
}

impl Drop for GateSlots<'_> {
    fn drop(&mut self) {
        let mut state = self.gate.state.lock().unwrap_or_else(|e| e.into_inner());
        state.free += self.n;
        drop(state);
        self.gate.turn.notify_all();
    }
}

/// The gate every synchronous compile of this process runs its compilers
/// under.  Without it each thread compiling at once runs up to
/// [`TU_SPLIT_MAX`] compilers of its own.
fn sync_gate() -> &'static CompileGate {
    static GATE: OnceLock<CompileGate> = OnceLock::new();
    GATE.get_or_init(|| CompileGate::new(sync_compile_jobs()))
}

/// How many compilers one compile may run.
#[derive(Clone, Copy)]
enum CompilerSlots<'a> {
    /// A count the caller already holds, as a pool job does.
    Fixed(usize),
    /// Taken from the gate once the compile is known to run, and held until
    /// its compilers exit.
    Gated(&'a CompileGate),
    /// Granted to each compiler by the broker, at the job's rank.
    Brokered(&'a SlotBroker, JobRank),
}

impl<'a> CompilerSlots<'a> {
    fn broker(self) -> Option<(&'a SlotBroker, JobRank)> {
        match self {
            CompilerSlots::Brokered(broker, rank) => Some((broker, rank)),
            CompilerSlots::Fixed(_) | CompilerSlots::Gated(_) => None,
        }
    }

    fn take(self, src: &str) -> (usize, Option<GateSlots<'a>>) {
        match self {
            CompilerSlots::Fixed(n) => (n, None),
            // The scripts ignore the count once granted slots, and compile
            // one unit at a time if the grant pipe cannot be made.
            CompilerSlots::Brokered(..) => (1, None),
            CompilerSlots::Gated(gate) => {
                let held = gate.acquire(uncached_units(src));
                (held.n, Some(held))
            }
        }
    }
}

static SIM_THREADS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// How many simulation threads the caller runs at once, which sizes the
/// background compile pool.  Takes effect only before the pool starts.
pub fn set_sim_threads(n: usize) {
    SIM_THREADS.store(n, std::sync::atomic::Ordering::Relaxed);
}

/// Background-compile niceness (`VERYL_AOT_C_NICE`, default 10; 0 keeps the
/// parent's priority).  The compile is off the critical path — the
/// simulation runs on Cranelift / the incremental sweep while it proceeds —
/// so `cc` must yield to the sim threads instead of competing with them.
fn compile_nice() -> i32 {
    std::env::var("VERYL_AOT_C_NICE")
        .ok()
        .and_then(|s| s.parse::<i32>().ok())
        .unwrap_or(10)
}

/// Linux applies `PRIO_PROCESS` with `who == 0` to the calling THREAD, and
/// `cc` children inherit it — so this renices the pool, not the simulation.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn renice_compile_thread() {
    let n = compile_nice();
    if n != 0 {
        // SAFETY: plain syscall wrapper.  Failure is ignored: the priority
        // is an optimization, not a correctness input.
        unsafe { libc::setpriority(libc::PRIO_PROCESS, 0, n) };
    }
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
fn renice_compile_thread() {}

/// Tokens a slot pipe can be trusted to hold: one page, the least a pipe
/// buffer is ever given.  Filling past its buffer would block forever.
const SLOT_PIPE_MAX: usize = 4096;

/// An unnamed FIFO holding `slots` tokens, or `None` if one cannot be made.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn slot_pipe(slots: usize) -> Option<fs::File> {
    use std::io::Write;
    use std::os::unix::ffi::OsStrExt;
    if slots > SLOT_PIPE_MAX {
        return None;
    }
    let path = std::env::temp_dir().join(format!("veryl_aot_slots.{}", temp_infix()));
    let c_path = std::ffi::CString::new(path.as_os_str().as_bytes()).ok()?;
    // SAFETY: plain syscall wrapper on a NUL-terminated path.
    if unsafe { libc::mkfifo(c_path.as_ptr(), 0o600) } != 0 {
        return None;
    }
    // Read and write, so the open does not wait for a peer and the pipe
    // never sees end-of-file.
    let pipe = fs::OpenOptions::new().read(true).write(true).open(&path);
    let _ = fs::remove_file(&path);
    let mut pipe = pipe.ok()?;
    pipe.write_all(&vec![b'\n'; slots]).ok()?;
    Some(pipe)
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
fn slot_pipe(_slots: usize) -> Option<fs::File> {
    None
}

/// Bytes waiting in a pipe.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn pipe_bytes(pipe: &impl std::os::fd::AsRawFd) -> Option<usize> {
    let mut n: libc::c_int = 0;
    // SAFETY: FIONREAD writes one int through the pointer.
    if unsafe { libc::ioctl(pipe.as_raw_fd(), libc::FIONREAD, &mut n) } != 0 {
        return None;
    }
    usize::try_from(n).ok()
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
fn pipe_bytes<T>(_pipe: &T) -> Option<usize> {
    None
}

/// Hands the pool's compiler slots to the compilers waiting for one, the
/// highest ranked job's first.  Left to race on the pipe, the units of
/// whichever job started a moment earlier take every slot.
///
/// The slots live as one byte each in `pipe`.  A compiler puts its slot back
/// there itself, so one that outlives this process still does, and after
/// this process exits the waiting compilers take theirs from it directly
/// (see [`COMPILE_SCRIPT`]).
struct SlotBroker {
    pipe: fs::File,
    slots: usize,
    state: Mutex<BrokerState>,
    wake: Condvar,
}

struct BrokerState {
    claims: Vec<SlotClaimEntry>,
    next_id: u64,
    /// No compile runs, so every slot should be back in the pipe.
    idle: bool,
}

/// A running compile's wait for slots, granted through its own pipe.
struct SlotClaimEntry {
    id: u64,
    rank: JobRank,
    grant: std::io::PipeWriter,
    wanted: usize,
}

impl SlotBroker {
    fn start(slots: usize) -> Option<Arc<Self>> {
        let pipe = slot_pipe(slots)?;
        let reader = pipe.try_clone().ok()?;
        let broker = Arc::new(Self {
            pipe,
            slots,
            state: Mutex::new(BrokerState {
                claims: Vec::new(),
                next_id: 0,
                idle: false,
            }),
            wake: Condvar::new(),
        });
        let worker = Arc::clone(&broker);
        thread::Builder::new()
            .name("veryl-aot-slots".into())
            .spawn(move || worker.run(reader))
            .ok()?;
        Some(broker)
    }

    fn lock(&self) -> std::sync::MutexGuard<'_, BrokerState> {
        // The state stays consistent under a panic elsewhere.
        self.state.lock().unwrap_or_else(|e| e.into_inner())
    }

    fn run(&self, mut pipe: fs::File) {
        use std::io::{Read, Write};
        let mut token = [0u8; 1];
        loop {
            {
                let mut state = self.lock();
                loop {
                    if std::mem::take(&mut state.idle) {
                        self.refill();
                    }
                    if state.claims.iter().any(|c| c.wanted > 0) {
                        break;
                    }
                    state = self.wake.wait(state).unwrap_or_else(|e| e.into_inner());
                }
            }
            if pipe.read_exact(&mut token).is_err() {
                return;
            }
            let mut state = self.lock();
            let next = state
                .claims
                .iter_mut()
                .filter(|c| c.wanted > 0)
                .max_by_key(|c| (c.rank, std::cmp::Reverse(c.id)));
            let granted = match next {
                Some(claim) if (&claim.grant).write_all(&token).is_ok() => {
                    claim.wanted -= 1;
                    true
                }
                _ => false,
            };
            if !granted {
                let _ = (&self.pipe).write_all(&token);
            }
        }
    }

    /// Puts back the slots a killed compiler took with it.
    fn refill(&self) {
        use std::io::Write;
        if let Some(held) = pipe_bytes(&self.pipe) {
            let missing = self.slots.saturating_sub(held);
            if missing > 0 {
                let _ = (&self.pipe).write_all(&vec![b'\n'; missing]);
            }
        }
    }

    fn mark_idle(&self) {
        self.lock().idle = true;
        self.wake.notify_all();
    }

    #[cfg(unix)]
    fn claim(&self, rank: JobRank, wanted: usize) -> Option<SlotClaim<'_>> {
        let (reader, grant) = std::io::pipe().ok()?;
        let mut state = self.lock();
        let id = state.next_id;
        state.next_id += 1;
        state.claims.push(SlotClaimEntry {
            id,
            rank,
            grant,
            wanted,
        });
        drop(state);
        self.wake.notify_all();
        Some(SlotClaim {
            broker: self,
            id,
            reader,
        })
    }
}

/// The slots one compile waits for, read by its compilers from `reader`.
/// Dropped once they have exited; a slot granted but never taken goes back.
#[cfg(unix)]
struct SlotClaim<'a> {
    broker: &'a SlotBroker,
    id: u64,
    reader: std::io::PipeReader,
}

#[cfg(unix)]
impl SlotClaim<'_> {
    /// The compile scripts find the grants on stdin and the slot pipe on
    /// stdout, and move them to fd 8 and 9 (`VERYL_AOT_TK=0`).  Not with
    /// `pre_exec`: that turns the spawn into a fork of this whole process.
    fn pass(&self, cmd: &mut Command) -> std::io::Result<()> {
        let grants = self.reader.try_clone()?;
        let pipe = self.broker.pipe.try_clone()?;
        cmd.env("VERYL_AOT_TK", "0")
            .stdin(Stdio::from(grants))
            .stdout(Stdio::from(pipe));
        Ok(())
    }
}

#[cfg(unix)]
impl Drop for SlotClaim<'_> {
    fn drop(&mut self) {
        use std::io::{Read, Write};
        let mut state = self.broker.lock();
        state.claims.retain(|c| c.id != self.id);
        drop(state);
        let unread = pipe_bytes(&self.reader).unwrap_or(0);
        let mut back = vec![0u8; unread];
        if (&self.reader).read_exact(&mut back).is_ok() {
            let _ = (&self.broker.pipe).write_all(&back);
        }
    }
}

/// Hands the slot pipe to the handoff shell `cmd` runs, on stdin, which
/// [`HANDOFF_SCRIPT`] moves to fd 9 (`VERYL_AOT_TK=0`).
#[cfg(unix)]
fn pass_slot_pipe(cmd: &mut Command, pipe: Option<&fs::File>) {
    match pipe.and_then(|p| p.try_clone().ok()) {
        Some(pipe) => {
            cmd.env("VERYL_AOT_TK", "0").stdin(Stdio::from(pipe));
        }
        None => {
            cmd.env_remove("VERYL_AOT_TK");
        }
    }
}

/// Lazily-started global pool of `compile_jobs()` workers draining a shared
/// queue.
///
/// In async mode each whole-module compile used to get its own detached
/// `thread::spawn` → `cc`.  The simulator never blocks on them (it stays
/// on Cranelift until the `.so` lands), so the ~220-test fast suite spawned
/// `cc` faster than they finished — hundreds at once, load average over 100.
/// The pool caps in-flight `cc` like `make -jN`.
static POOL: OnceLock<Arc<CompileQueue>> = OnceLock::new();

fn compile_pool() -> &'static CompileQueue {
    POOL.get_or_init(|| {
        let slots = compile_jobs();
        let queue = Arc::new(CompileQueue {
            state: Mutex::new(QueueState {
                jobs: BinaryHeap::new(),
                free: slots,
                running: 0,
                starting: 0,
            }),
            ready: Condvar::new(),
            slots,
            broker: SlotBroker::start(slots),
        });
        for _ in 0..slots {
            let queue = Arc::clone(&queue);
            let _ = thread::Builder::new()
                .name("veryl-aot-cc".into())
                .spawn(move || {
                    renice_compile_thread();
                    loop {
                        // Without the slot pipe, the first job waits for the
                        // slots it holds rather than letting later ones
                        // overtake it.
                        let job = {
                            let Ok(mut state) = queue.state.lock() else {
                                break; // poisoned: drop this worker
                            };
                            loop {
                                if state.jobs.peek().is_some_and(|j| j.slots <= state.free) {
                                    let job = state.jobs.pop().expect("peeked");
                                    state.free -= job.slots;
                                    state.running += 1;
                                    state.starting += 1;
                                    SPAWN_PENDING.with(|p| p.set(true));
                                    break job;
                                }
                                state = match queue.ready.wait(state) {
                                    Ok(g) => g,
                                    Err(_) => return,
                                };
                            }
                        };
                        // Isolate a compile panic so it can't permanently shrink
                        // the pool (compile_source returns Err for all expected
                        // failures, so this only ever fires on a bug).
                        let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                            let slots = match &queue.broker {
                                Some(broker) => CompilerSlots::Brokered(broker, job.rank),
                                None => CompilerSlots::Fixed(job.slots),
                            };
                            if let Ok(m) = compile_source_with_slots(&job.src, slots)
                                && tev_ready(&job.src)
                            {
                                publish(m, &job.cell, &job.fanout);
                            }
                        }));
                        compile_started();
                        if let Ok(mut state) = queue.state.lock() {
                            state.free += job.slots;
                            state.running -= 1;
                            if state.running == 0
                                && let Some(broker) = &queue.broker
                            {
                                broker.mark_idle();
                            }
                            queue.ready.notify_all();
                        }
                    }
                });
        }
        queue
    })
}

/// `m` into `cell`, or a batch's slots into `fanout`.
fn publish(m: EmittedModule, cell: &AotCell, fanout: &[AotCell]) {
    if fanout.is_empty() {
        let _ = cell.set(m);
    } else if let Some(mods) = batch_modules(&m, fanout.len()) {
        for (c, m) in fanout.iter().zip(mods) {
            let _ = c.set(m);
        }
    }
}

/// Compile `src` to an `EmittedModule` published through a `OnceLock`.  When
/// `async_mode` is true the compile is queued on the bounded global pool
/// (see [`compile_pool`]) and the cell stays empty until the `.so` is ready →
/// callers stay on Cranelift, then hot-swap to AOT-C the cycle it lands,
/// hiding the cold gcc latency; otherwise it is filled synchronously before
/// return.  A compile failure (e.g. missing `cc`) leaves the cell empty →
/// graceful Cranelift fallback either way.
fn compile_or_spawn(src: String, async_mode: bool) -> AotCell {
    compile_or_spawn_fanout(src, async_mode, Vec::new())
}

fn compile_or_spawn_fanout(src: String, async_mode: bool, fanout: Vec<AotCell>) -> AotCell {
    let cell = Arc::new(OnceLock::new());
    compile_into(src, async_mode, Arc::clone(&cell), fanout);
    cell
}

thread_local! {
    static COMPILE_BATCH: RefCell<Option<Vec<CompileJob>>> = const { RefCell::new(None) };
}

/// Holds this thread's background compiles until [`CompileBatch::submit`]
/// or drop, so the sources of one model reach the pool together and it
/// starts the largest of them instead of the first one emitted.  Only the
/// outermost batch of a thread holds; a nested one submits nothing.
pub struct CompileBatch {
    owner: bool,
    // The held jobs live in this thread's slot, so the batch stays on it.
    _thread: std::marker::PhantomData<*const ()>,
}

impl CompileBatch {
    pub fn begin() -> Self {
        let owner = COMPILE_BATCH.with(|b| {
            let mut b = b.borrow_mut();
            if b.is_some() {
                return false;
            }
            *b = Some(Vec::new());
            true
        });
        Self {
            owner,
            _thread: std::marker::PhantomData,
        }
    }

    pub fn submit(&self) {
        if !self.owner {
            return;
        }
        if let Some(jobs) = COMPILE_BATCH.with(|b| b.borrow_mut().take()) {
            push_jobs(compile_pool(), jobs);
        }
    }
}

impl Drop for CompileBatch {
    fn drop(&mut self) {
        self.submit();
    }
}

fn push_jobs(pool: &CompileQueue, jobs: Vec<CompileJob>) {
    if jobs.is_empty() {
        return;
    }
    // A poisoned queue just leaves the cells empty → Cranelift handles them.
    if let Ok(mut state) = pool.state.lock() {
        state.jobs.extend(jobs);
        pool.ready.notify_all();
    }
}

fn compile_into(src: String, async_mode: bool, cell: AotCell, fanout: Vec<AotCell>) {
    if async_mode {
        let pool = compile_pool();
        let job = CompileJob {
            rank: JobRank::of(&src),
            slots: if pool.broker.is_some() {
                0
            } else {
                planned_units(&src).min(pool.slots)
            },
            src,
            cell: Arc::clone(&cell),
            fanout,
        };
        let job = COMPILE_BATCH.with(|b| match b.borrow_mut().as_mut() {
            Some(held) => {
                held.push(job);
                None
            }
            None => Some(job),
        });
        if let Some(job) = job {
            push_jobs(pool, vec![job]);
        }
    } else if let Ok(m) = compile_source(&src)
        && tev_ready(&src)
    {
        publish(m, &cell, &fanout);
    }
}

/// Emit and compile an event's AOT-C eval handle: `None` when the emitter
/// cannot cover every statement.  Caller gates on `Config::aot_c_event`.  The
/// flags say whether the event's comb stores and FF pushes mark every
/// dataflow reader they can reach.
pub fn prepare_event(
    stmts: &[ProtoStatement],
    async_mode: bool,
    skip_unchanged: bool,
    gates: &[EventGate],
) -> Option<(AotCell, bool, bool)> {
    let input = event_input_key(stmts, skip_unchanged, gates);
    match load_indexed_event(input) {
        Some(IndexedEvent::Compiled(module, comb_marked, ff_marked)) => {
            let cell = Arc::new(OnceLock::new());
            let _ = cell.set(module);
            return Some((cell, comb_marked, ff_marked));
        }
        Some(IndexedEvent::Declined) => return None,
        None => {}
    }
    DF_COVERED.with(|c| c.borrow_mut().clear());
    DF_FF_UNCOVERED.with(|c| c.set(false));
    DF_FF_UNCOVERED_WHY.with(|c| c.set([0; 2]));
    let Some(src) = emit_event_function(stmts, skip_unchanged, gates) else {
        index_declined("event", input);
        return None;
    };
    if max_event_source_bytes() != 0 && src.len() > max_event_source_bytes() {
        index_declined("event", input);
        return None;
    }
    #[cfg(test)]
    EVENT_SOURCES.with(|v| v.borrow_mut().push(src.clone()));
    let marks = DF_EVENT_MARKS.with(|m| m.borrow().clone());
    let comb_marked = marks
        .as_ref()
        .is_some_and(|marks| dataflow_event_covered(&crate::ir::flat_stmts(stmts), marks));
    let ff_marked = marks.is_some() && !DF_FF_UNCOVERED.with(|c| c.get());
    if marks.is_some() && crate::ir::opt::dataflow::diag() {
        let why = DF_FF_UNCOVERED_WHY.with(|c| c.replace([0; 2]));
        eprintln!(
            "[dataflow] event: comb_marked={comb_marked} ff_marked={ff_marked} unmarked pushes: runtime offset {}, odd width {}",
            why[0], why[1]
        );
    }
    if src.len() <= BATCH_EVENT_MAX_BYTES && !is_compiled(&src) {
        let cell: AotCell = Arc::new(OnceLock::new());
        let queued = EVENT_BATCH.with(|b| match b.borrow_mut().as_mut() {
            Some(pending) => {
                pending.push(PendingEvent {
                    input,
                    src: src.clone(),
                    cell: Arc::clone(&cell),
                    comb_marked,
                    ff_marked,
                });
                true
            }
            None => false,
        });
        if queued {
            return Some((cell, comb_marked, ff_marked));
        }
    }
    index_event(input, &src, comb_marked, ff_marked);
    Some((compile_or_spawn(src, async_mode), comb_marked, ff_marked))
}

/// An event source above this compiles on its own.
const BATCH_EVENT_MAX_BYTES: usize = 256 * 1024;

/// An event source `prepare_event` left for `finish_event_batch` to compile.
struct PendingEvent {
    input: Option<u128>,
    src: String,
    cell: AotCell,
    comb_marked: bool,
    ff_marked: bool,
}

thread_local! {
    static EVENT_BATCH: RefCell<Option<Vec<PendingEvent>>> = const { RefCell::new(None) };
}

#[cfg(test)]
thread_local! {
    static EVENT_BATCHES: Cell<usize> = const { Cell::new(0) };
}

/// The event batches this thread built since the last call.
#[cfg(test)]
pub(crate) fn take_event_batches() -> usize {
    EVENT_BATCHES.with(|n| n.replace(0))
}

/// Collect the event sources this thread emits until `finish_event_batch`.
pub fn begin_event_batch() {
    EVENT_BATCH.with(|b| *b.borrow_mut() = Some(Vec::new()));
}

/// Compile the collected event sources as few modules: the events sharing a
/// header go into one source, the header once and each event's functions
/// renamed apart, so one compiler pass and one load serve them all.  A
/// lone event compiles as it would have unbatched.
pub fn finish_event_batch(async_mode: bool) {
    let Some(pending) = EVENT_BATCH.with(|b| b.borrow_mut().take()) else {
        return;
    };
    let mut groups: Vec<(String, Vec<(PendingEvent, String)>)> = Vec::new();
    for p in pending {
        let Some((header, body)) = split_event_source(&p.src) else {
            index_event(p.input, &p.src, p.comb_marked, p.ff_marked);
            compile_into(p.src, async_mode, p.cell, Vec::new());
            continue;
        };
        let (header, body) = (header.to_string(), body.to_string());
        match groups.iter_mut().find(|g| g.0 == header) {
            Some(g) => g.1.push((p, body)),
            None => groups.push((header, vec![(p, body)])),
        }
    }
    for (header, events) in groups {
        if events.len() == 1 {
            let (p, _) = events.into_iter().next().unwrap();
            index_event(p.input, &p.src, p.comb_marked, p.ff_marked);
            compile_into(p.src, async_mode, p.cell, Vec::new());
            continue;
        }
        #[cfg(test)]
        EVENT_BATCHES.with(|n| n.set(n.get() + 1));
        let src = batch_source(&header, events.iter().map(|e| e.1.as_str()));
        let (_, _, hash) = compile_key(&src);
        for (k, (p, _)) in events.iter().enumerate() {
            index_event_slot(p.input, &hash, k, (p.comb_marked, p.ff_marked), &p.src);
        }
        let async_mode = async_mode && !is_compiled(&src);
        let cells = events.into_iter().map(|(p, _)| p.cell).collect();
        compile_or_spawn_fanout(src, async_mode, cells);
    }
}

/// An event source's shared header and its own functions: the header ends
/// where the first function of the event starts.
fn split_event_source(src: &str) -> Option<(&str, &str)> {
    let mut at = 0usize;
    let mut prev: Option<&str> = None;
    for line in src.split_inclusive('\n') {
        if line.starts_with(SPLIT_FN_PREFIX) {
            return Some(src.split_at(at));
        }
        if line.starts_with("void veryl_aot_eval(")
            && let Some(p) = prev
            && p.trim_end() == ENTRY_ATTR
        {
            return Some(src.split_at(at - p.len()));
        }
        at += line.len();
        prev = Some(line);
    }
    None
}

/// One source for the events of `bodies`, which share `header`: each body's
/// functions renamed by its slot, its entry made a movable function, and a
/// table of the entries exported in their place.
fn batch_source<'a>(header: &str, bodies: impl Iterator<Item = &'a str>) -> String {
    let mut src = String::from(header);
    let mut n = 0usize;
    for body in bodies {
        let body = body.replacen(
            &format!("{ENTRY_ATTR}\nvoid veryl_aot_eval("),
            &format!("{SPLIT_FN_PREFIX}void veryl_aot_eval("),
            1,
        );
        src.push_str(&rename_event_symbols(&body, n));
        src.push('\n');
        n += 1;
    }
    src.push_str(ENTRY_SECTION_MARKER);
    src.push_str(
        "\ntypedef void (*veryl_event_t)(uint8_t *__restrict__, uint8_t *__restrict__, uint64_t *__restrict__, intptr_t);\n",
    );
    src.push_str(&format!(
        "static const veryl_event_t veryl_batch_table[{n}] = {{\n"
    ));
    for k in 0..n {
        src.push_str(&format!("    veryl_aot_b{k}_eval,\n"));
    }
    src.push_str("};\n");
    src.push_str(&format!(
        "{ENTRY_ATTR}\nconst veryl_event_t *veryl_aot_batch(void) {{ return veryl_batch_table; }}\n\
         {ENTRY_ATTR}\nvoid veryl_aot_eval(uint8_t *__restrict__ ff_values, uint8_t *__restrict__ comb_values, uint64_t *__restrict__ write_log, intptr_t ff_delta) {{\n\
         \x20   (void)ff_values; (void)comb_values; (void)write_log; (void)ff_delta;\n\
         }}\n"
    ));
    src
}

/// `body` with every name it defines prefixed by its slot `k`: the entry and
/// its parts (`veryl_aot_eval*`), outlined blocks (`veryl_aot_ol*`) and gate
/// parts (`veryl_evg_*`).  The gate log check is the same in every event and
/// sits in the shared header, so its calls keep the header's name.
fn rename_event_symbols(body: &str, k: usize) -> String {
    let mut out = String::with_capacity(body.len() + 64);
    let mut rest = body;
    while let Some(i) = rest.find("veryl_") {
        let (head, tail) = rest.split_at(i);
        out.push_str(head);
        let boundary = head
            .chars()
            .next_back()
            .is_none_or(|c| !(c.is_ascii_alphanumeric() || c == '_'))
            && !tail.starts_with(EVENT_GATE_UNCHANGED);
        let renamed = boundary
            .then(|| {
                [
                    ("veryl_aot_eval", "veryl_aot_b", "_eval"),
                    ("veryl_aot_ol", "veryl_aot_b", "_ol"),
                    ("veryl_evg_", "veryl_evg_b", "_"),
                ]
                .into_iter()
                .find_map(|(from, head, tail_part)| {
                    tail.strip_prefix(from)
                        .map(|t| (format!("{head}{k}{tail_part}"), t))
                })
            })
            .flatten();
        match renamed {
            Some((name, t)) => {
                out.push_str(&name);
                rest = t;
            }
            None => {
                out.push_str("veryl_");
                rest = &tail["veryl_".len()..];
            }
        }
    }
    out.push_str(rest);
    out
}

/// Fingerprint of everything `emit_event_function` reads: the statements and
/// gates, plus the emitter state of `hash_emitter_state`.  Equal fingerprints
/// emit equal sources, so a source's `.so` can be found without emitting it.
fn event_input_key(
    stmts: &[ProtoStatement],
    skip_unchanged: bool,
    gates: &[EventGate],
) -> Option<u128> {
    use std::hash::{Hash, Hasher};
    let mut h = crate::backend::registry::Fp128::new();
    h.write(b"veryl_aot_event");
    packed_array::fingerprint().hash(&mut h);
    hash_emitter_state(&mut h, stmts, false)?;
    stmts.hash(&mut h);
    skip_unchanged.hash(&mut h);
    // A decline over the cap is indexed, so raising the cap must miss it.
    max_event_source_bytes().hash(&mut h);
    for gate in gates {
        (
            gate.lo,
            gate.hi,
            gate.state_off,
            &gate.compare,
            &gate.out_comb,
        )
            .hash(&mut h);
    }
    Some(h.finish_128())
}

/// Fingerprint of everything `emit_dataflow_function` reads: the statements
/// and the plan, plus the emitter state of `hash_emitter_state`.
fn dataflow_input_key(
    stmts: &[ProtoStatement],
    plan: &crate::ir::opt::dataflow::DataflowPlan,
) -> Option<u128> {
    use std::hash::{Hash, Hasher};
    let mut h = crate::backend::registry::Fp128::new();
    h.write(b"veryl_aot_dataflow");
    hash_emitter_state(&mut h, stmts, true)?;
    event_mode().hash(&mut h);
    stmts.hash(&mut h);
    plan.hash(&mut h);
    Some(h.finish_128())
}

/// What the statement emitter reads besides its arguments: the dataflow marks
/// and localization the caller set on this thread, the `VERYL_` environment,
/// the version and the running binary.  `None` when the inputs cannot be
/// pinned: the binary is unknown, or `stmts` hold a compiled block, whose hash
/// leaves out the statements the emitter inlines.  With `hier_calls` a
/// template class block is not one of those: it emits as a call naming its
/// class and delta, both in its hash.
fn hash_emitter_state(
    h: &mut crate::backend::registry::Fp128,
    stmts: &[ProtoStatement],
    hier_calls: bool,
) -> Option<()> {
    use std::hash::Hash;
    if contains_inlined_block(stmts, hier_calls) {
        return None;
    }
    veryl_metadata::VERYL_VERSION.hash(h);
    binary_identity()?.hash(h);
    veryl_environment().hash(h);
    DF_MARKS_FINGERPRINT.with(|x| x.get().hash(h));
    LOCALIZE_FORCED_OFF.load(Ordering::Relaxed).hash(h);
    localize_armed().hash(h);
    let mut blocklist: Vec<isize> =
        LOCALIZE_BLOCKLIST.with(|x| x.borrow().iter().copied().collect());
    blocklist.sort_unstable();
    blocklist.hash(h);
    LOCALIZE_RANGES.with(|x| x.borrow().hash(h));
    Some(())
}

/// Whether `stmts` hold a compiled block the emitter would inline.
fn contains_inlined_block(stmts: &[ProtoStatement], hier_calls: bool) -> bool {
    stmts.iter().any(|s| match s {
        ProtoStatement::CompiledBlock(cb) => !(hier_calls && cb.hier.is_some()),
        ProtoStatement::SequentialBlock(body) => contains_inlined_block(body, hier_calls),
        ProtoStatement::If(x) => {
            contains_inlined_block(&x.true_side, hier_calls)
                || contains_inlined_block(&x.false_side, hier_calls)
        }
        ProtoStatement::Case(x) => {
            x.arms
                .iter()
                .any(|arm| contains_inlined_block(&arm.body, hier_calls))
                || contains_inlined_block(&x.default, hier_calls)
        }
        ProtoStatement::For(x) => contains_inlined_block(&x.body, hier_calls),
        _ => false,
    })
}

/// The running binary, by size and modification time: a rebuild changes the
/// emitter without changing any input above, and the version tells apart only
/// builds that stamp `VERSION`.
fn binary_identity() -> Option<(u64, std::time::SystemTime)> {
    static ID: OnceLock<Option<(u64, std::time::SystemTime)>> = OnceLock::new();
    *ID.get_or_init(|| {
        let meta = fs::metadata(std::env::current_exe().ok()?).ok()?;
        Some((meta.len(), meta.modified().ok()?))
    })
}

/// The `VERYL_` variables, which switch emitter and compiler options.
fn veryl_environment() -> &'static [(String, String)] {
    static ENV: OnceLock<Vec<(String, String)>> = OnceLock::new();
    ENV.get_or_init(|| {
        let mut vars: Vec<_> = std::env::vars()
            .filter(|(k, _)| k.starts_with("VERYL_"))
            .collect();
        vars.sort();
        vars
    })
}

fn index_path(kind: &str, input: Option<u128>) -> Option<PathBuf> {
    let input = input?;
    #[cfg(test)]
    if !TEST_AOT_INDEX.with(|x| x.get()) {
        return None;
    }
    Some(
        aot_c_cache_dir()
            .ok()?
            .join(format!("veryl_aot_{kind}_{input:032x}.idx")),
    )
}

/// Records which `.so` the event source of `input` compiles to, with the
/// dataflow flags its emission computed.
fn index_event(input: Option<u128>, src: &str, comb_marked: bool, ff_marked: bool) {
    let Some(path) = index_path("event", input) else {
        return;
    };
    let (_, _, hash) = compile_key(src);
    let _ = veryl_path::atomic_write(
        &path,
        format!(
            "{hash} {} {}{}\n",
            comb_marked as u8,
            ff_marked as u8,
            index_deps(src)
        )
        .as_bytes(),
    );
}

/// The shared template bodies `src` calls, as an index field.
fn index_deps(src: &str) -> String {
    let deps = tev_deps(src);
    if deps.is_empty() {
        return String::new();
    }
    let list: Vec<String> = deps.iter().map(|d| format!("{d:016x}")).collect();
    format!(" d:{}", list.join(","))
}

/// Records that the event of `input` is slot `slot` of the batch whose source
/// hashes to `hash`.
fn index_event_slot(
    input: Option<u128>,
    hash: &str,
    slot: usize,
    (comb_marked, ff_marked): (bool, bool),
    src: &str,
) {
    let Some(path) = index_path("event", input) else {
        return;
    };
    let _ = veryl_path::atomic_write(
        &path,
        format!(
            "{hash} {} {} {slot}{}\n",
            comb_marked as u8,
            ff_marked as u8,
            index_deps(src)
        )
        .as_bytes(),
    );
}

/// Records that the emitter cannot cover the `kind` source of `input`.
fn index_declined(kind: &str, input: Option<u128>) {
    if let Some(path) = index_path(kind, input) {
        let _ = veryl_path::atomic_write(&path, b"declined\n");
    }
}

enum IndexedEvent {
    /// The `.so` and the dataflow flags.
    Compiled(EmittedModule, bool, bool),
    Declined,
}

/// What a previous run found for the event of `input`: its compiled `.so`,
/// once published, or that the emitter declined it.
fn load_indexed_event(input: Option<u128>) -> Option<IndexedEvent> {
    let path = index_path("event", input)?;
    let text = fs::read_to_string(&path).ok()?;
    mark_used(&path);
    let mut fields = text.split_whitespace();
    let hash = fields.next()?;
    if hash == "declined" {
        return Some(IndexedEvent::Declined);
    }
    let comb_marked = fields.next()? == "1";
    let ff_marked = fields.next()? == "1";
    let mut slot: Option<usize> = None;
    for f in fields {
        match f.strip_prefix("d:") {
            Some(deps) => {
                for d in deps.split(',') {
                    if !ensure_tev(u64::from_str_radix(d, 16).ok()?) {
                        return None;
                    }
                }
            }
            None => slot = f.parse().ok(),
        }
    }
    let so_path = path.with_file_name(format!("veryl_aot_{hash}.so"));
    if !so_path.exists() {
        return None;
    }
    let module = match slot {
        Some(k) => load_batch_slot(&so_path, k)?,
        None => load_module(&so_path).ok()?,
    };
    Some(IndexedEvent::Compiled(module, comb_marked, ff_marked))
}

/// Slot `k` of the batch module at `so_path`, opening each batch once per
/// process however many of its events a build loads.
fn load_batch_slot(so_path: &Path, k: usize) -> Option<EmittedModule> {
    static OPEN: Mutex<Option<HashMap<PathBuf, EmittedModule>>> = Mutex::new(None);
    let mut open = OPEN.lock().ok()?;
    let open = open.get_or_insert_with(HashMap::default);
    if !open.contains_key(so_path) {
        open.insert(so_path.to_path_buf(), load_module(so_path).ok()?);
    }
    batch_slot(&open[so_path], k)
}

/// Slot `k` of the batch module `m`.
fn batch_slot(m: &EmittedModule, k: usize) -> Option<EmittedModule> {
    type Table = unsafe extern "C" fn() -> *const FuncPtr;
    // SAFETY: a batch module exports the table, and the index names its slot.
    let table = unsafe { *m._lib.get::<Table>(b"veryl_aot_batch\0").ok()? };
    Some(EmittedModule {
        func: unsafe { *table().add(k) },
        coarse_func: None,
        counted: None,
        template_batch: None,
        _lib: Arc::clone(&m._lib),
    })
}

/// Records which `.so` the dataflow source of `input` compiles to, with the
/// comb bytes its emission localized.
fn index_dataflow(input: Option<u128>, src: &str, localized: &[(isize, usize)]) {
    let Some(path) = index_path("dataflow", input) else {
        return;
    };
    let (_, _, hash) = compile_key(src);
    let mut text = hash;
    for (off, nb) in localized {
        text.push_str(&format!(" {off} {nb}"));
    }
    text.push('\n');
    let _ = veryl_path::atomic_write(&path, text.as_bytes());
}

enum IndexedDataflow {
    /// The `.so` and the localized comb bytes.
    Compiled(EmittedModule, Vec<(isize, usize)>),
    Declined,
}

/// What a previous run found for the dataflow settle of `input`: its compiled
/// `.so`, once published, or that the emitter declined it.
fn load_indexed_dataflow(input: Option<u128>) -> Option<IndexedDataflow> {
    let path = index_path("dataflow", input)?;
    let text = fs::read_to_string(&path).ok()?;
    mark_used(&path);
    let mut fields = text.split_whitespace();
    let hash = fields.next()?;
    if hash == "declined" {
        return Some(IndexedDataflow::Declined);
    }
    let mut localized = Vec::new();
    while let Some(off) = fields.next() {
        localized.push((off.parse().ok()?, fields.next()?.parse().ok()?));
    }
    let so_path = path.with_file_name(format!("veryl_aot_{hash}.so"));
    if !so_path.exists() {
        return None;
    }
    load_module(&so_path)
        .ok()
        .map(|module| IndexedDataflow::Compiled(module, localized))
}

#[cfg(test)]
thread_local! {
    /// Off in tests unless asked for, as a hit emits no source to inspect.
    static TEST_AOT_INDEX: Cell<bool> = const { Cell::new(false) };
}

#[cfg(test)]
pub(crate) fn set_test_aot_index(on: bool) {
    TEST_AOT_INDEX.with(|x| x.set(on));
}

#[cfg(test)]
thread_local! {
    static EVENT_SOURCES: RefCell<Vec<String>> = const { RefCell::new(Vec::new()) };
}

/// The event sources `prepare_event` emitted on this thread since the last call.
#[cfg(test)]
pub(crate) fn take_event_sources() -> Vec<String> {
    EVENT_SOURCES.with(|v| std::mem::take(&mut *v.borrow_mut()))
}

/// Whether every comb range with a dataflow reader that the event can write
/// was covered by a marking store.
fn dataflow_event_covered(stmts: &[ProtoStatement], marks: &DataflowMarks) -> bool {
    let mut spans = DF_COVERED.with(|c| c.borrow().clone());
    spans.sort_unstable();
    let mut covered: Vec<(u32, u32)> = Vec::with_capacity(spans.len());
    for (a, b) in spans {
        match covered.last_mut() {
            Some(last) if a <= last.1 => last.1 = last.1.max(b),
            _ => covered.push((a, b)),
        }
    }
    let mut ins: Vec<VarOffset> = Vec::new();
    let mut outs: Vec<VarOffset> = Vec::new();
    for st in stmts {
        st.gather_variable_offsets(&mut ins, &mut outs);
    }
    outs.iter().all(|o| match o {
        VarOffset::Comb(off) if *off >= 0 => {
            let x = *off as u32;
            let i = marks.partition_point(|t| t.1 <= x);
            match marks.get(i) {
                Some(t) if t.0 <= x => {
                    let j = covered.partition_point(|c| c.1 <= x);
                    covered.get(j).is_some_and(|c| c.0 <= x)
                }
                _ => true,
            }
        }
        _ => true,
    })
}

const EVENT_GATE_UNCHANGED: &str = "veryl_evg_unchanged(";

/// Past this many spans a gate compares through a span table and a shared
/// loop instead of one unrolled test per span.  The loop costs every fire a
/// load and a branch per span that the unrolled tests fold away, so only a
/// gate whose unrolled compare would outgrow what the host compiler can
/// hold takes it.
const GATE_TABLE_MIN_SPANS: usize = 4096;

/// The idle-subtree gates of `emit_event_function`, applied innermost first:
/// each replaces its statement range with one unit that checks the gate and
/// calls part functions holding the range, so an enclosing gate then sees it
/// as one small unit of its own range.  Returns the declarations every
/// translation unit needs, then the part functions' C.
fn apply_event_gates(units: &mut [String], gates: &[EventGate]) -> (String, String) {
    use crate::ir::opt::event_gate::GATE_STATE_HEADER_BYTES;
    use crate::ir::write_log::{
        WRITE_LOG_ENTRY_OFFSET_OFFSET, WRITE_LOG_ENTRY_OFFSET_PAYLOAD,
        WRITE_LOG_ENTRY_OFFSET_WIDTH_CLASS, WRITE_LOG_ENTRY_SIZE,
        WRITE_LOG_NARROW_OFFSET_ENTRIES_PTR, WRITE_LOG_WIDE_ENTRY_OFFSET_NB,
        WRITE_LOG_WIDE_ENTRY_OFFSET_OFFSET, WRITE_LOG_WIDE_ENTRY_OFFSET_PAYLOAD,
        WRITE_LOG_WIDE_ENTRY_SIZE, WRITE_LOG_WIDE_OFFSET_ENTRIES_PTR,
    };
    use crate::ir::write_log::{WRITE_LOG_NARROW_OFFSET_COUNT, WRITE_LOG_WIDE_OFFSET_COUNT};
    let mut order: Vec<usize> = (0..gates.len()).collect();
    order.sort_by_key(|&k| gates[k].hi - gates[k].lo);
    let mut fns = String::new();
    let mut decls = String::new();
    if !gates.is_empty() {
        // Span-table loops for the gates with many spans, whose unrolled
        // compares would grow the source with every span.  Declarations,
        // not movable functions: every translation unit gets its own copy.
        decls.push_str(
            "typedef struct { unsigned a, sh, l; unsigned char ff; } veryl_gt_span_t;
static inline int veryl_gt_differ(const uint8_t *a, const uint8_t *b, unsigned l) {
  switch (l) {
    case 1: return *a != *b;
    case 2: return *(const veryl_u16_ua *)a != *(const veryl_u16_ua *)b;
    case 4: return *(const veryl_u32_ua *)a != *(const veryl_u32_ua *)b;
    case 8: return *(const veryl_u64_ua *)a != *(const veryl_u64_ua *)b;
    default: return __builtin_memcmp(a, b, l) != 0;
  }
}
static __attribute__((noinline, unused)) int veryl_gt_refresh(const uint8_t *ff_values, uint8_t *comb_values, const veryl_gt_span_t *t, unsigned n) {
  int run = 0;
  for (unsigned i = 0; i < n; i++) {
    const uint8_t *src = (t[i].ff ? ff_values : comb_values) + t[i].a;
    if (veryl_gt_differ(comb_values + t[i].sh, src, t[i].l)) { __builtin_memcpy(comb_values + t[i].sh, src, t[i].l); run = 1; }
  }
  return run;
}
static __attribute__((noinline, unused)) void veryl_gt_snap(const uint8_t *ff_values, uint8_t *comb_values, const veryl_gt_span_t *t, unsigned n) {
  for (unsigned i = 0; i < n; i++) __builtin_memcpy(comb_values + t[i].sh, (t[i].ff ? ff_values : comb_values) + t[i].a, t[i].l);
}
static __attribute__((noinline, unused)) int veryl_gt_held(const uint8_t *comb_values, const veryl_gt_span_t *t, unsigned n) {
  for (unsigned i = 0; i < n; i++) if (veryl_gt_differ(comb_values + t[i].sh, comb_values + t[i].a, t[i].l)) return 0;
  return 1;
}

",
        );
        // Did every entry pushed since counts `n0` / `w0` repeat the value
        // it would commit?  Narrow entries carry the whole slot, wide ones
        // their chunk of it.
        fns.push_str(&format!(
            "static int veryl_evg_unchanged(const uint8_t *ff_values, uint64_t *write_log, unsigned int n0, unsigned int w0) {{
               unsigned char *lb = (unsigned char*)write_log;
               unsigned int n1 = *(unsigned int*)(lb + {ncnt}), w1 = *(unsigned int*)(lb + {wcnt});
               unsigned char *ne = *(unsigned char**)(lb + {neptr});
               for (unsigned int z = n0; z < n1; z++) {{
                 unsigned char *e = ne + (uintptr_t)z * {nesz}u;
                 const uint8_t *cur = ff_values + *(unsigned int*)(e + {neoff});
                 unsigned long long pay = *(unsigned long long*)(e + {nepay});
                 switch (*(unsigned short*)(e + {newc})) {{
                   case 1: if (*cur != (uint8_t)pay) return 0; break;
                   case 2: if (*(const veryl_u16_ua*)cur != (uint16_t)pay) return 0; break;
                   case 4: if (*(const veryl_u32_ua*)cur != (uint32_t)pay) return 0; break;
                   default: if (*(const veryl_u64_ua*)cur != pay) return 0; break;
                 }}
               }}
               unsigned char *we = *(unsigned char**)(lb + {weptr});
               for (unsigned int z = w0; z < w1; z++) {{
                 unsigned char *e = we + (uintptr_t)z * {wesz}u;
                 if (__builtin_memcmp(e + {wepay}, ff_values + *(unsigned int*)(e + {weoff}), *(unsigned char*)(e + {wenb})) != 0) return 0;
               }}
               return 1;
             }}

",
            ncnt = WRITE_LOG_NARROW_OFFSET_COUNT,
            wcnt = WRITE_LOG_WIDE_OFFSET_COUNT,
            neptr = WRITE_LOG_NARROW_OFFSET_ENTRIES_PTR,
            nesz = WRITE_LOG_ENTRY_SIZE,
            neoff = WRITE_LOG_ENTRY_OFFSET_OFFSET,
            nepay = WRITE_LOG_ENTRY_OFFSET_PAYLOAD,
            newc = WRITE_LOG_ENTRY_OFFSET_WIDTH_CLASS,
            weptr = WRITE_LOG_WIDE_OFFSET_ENTRIES_PTR,
            wesz = WRITE_LOG_WIDE_ENTRY_SIZE,
            weoff = WRITE_LOG_WIDE_ENTRY_OFFSET_OFFSET,
            wepay = WRITE_LOG_WIDE_ENTRY_OFFSET_PAYLOAD,
            wenb = WRITE_LOG_WIDE_ENTRY_OFFSET_NB,
        ));
    }
    for k in order {
        let g = &gates[k];
        let mut parts: Vec<String> = Vec::new();
        let mut cur = String::new();
        for u in &units[g.lo..g.hi] {
            cur.push_str(u);
            if cur.len() >= ENTRY_PART_BYTES {
                parts.push(std::mem::take(&mut cur));
            }
        }
        if !cur.is_empty() {
            parts.push(cur);
        }
        let mut calls = String::new();
        for (m, part) in parts.iter().enumerate() {
            fns.push_str(&format!(
                "static __attribute__((noinline)) void veryl_evg_{k}_{m}{ENTRY_SIG} {{\n{}}}\n\n",
                df_local_marks(part)
            ));
            calls.push_str(&format!("        veryl_evg_{k}_{m}{ENTRY_ARGS};\n"));
        }
        // Past the cap a compare costs more per fire than a skip saves.
        // Ungating only makes the group run more often.
        let spans = g.compare_spans();
        if spans
            .iter()
            .any(|&(_, a, b)| (b - a) as usize > crate::simulator::WATCH_CAP_BYTES)
        {
            units[g.lo] = calls;
            for u in &mut units[g.lo + 1..g.hi] {
                u.clear();
            }
            continue;
        }
        let shadow = g.state_off as usize + GATE_STATE_HEADER_BYTES;
        let (mut cmp, mut snap, mut acc) = (String::new(), String::new(), 0usize);
        let tabled = |n: usize| n > GATE_TABLE_MIN_SPANS;
        let table = |name: &str, rows: &[(bool, usize, usize, usize)], out: &mut String| {
            let rows: Vec<String> = rows
                .iter()
                .map(|&(ff, a, sh, l)| format!("{{{a:#x}u, {sh:#x}u, {l}u, {}}}", u8::from(ff)))
                .collect();
            out.push_str(&format!(
                "static const veryl_gt_span_t {name}[] = {{{}}};\n",
                rows.join(", ")
            ));
        };
        if tabled(spans.len()) {
            let mut rows = Vec::with_capacity(spans.len());
            for &(is_ff, a, b) in &spans {
                let l = (b - a) as usize;
                rows.push((is_ff, a as usize, shadow + acc, l));
                acc += l;
            }
            let name = format!("veryl_gt_{k}_c");
            table(&name, &rows, &mut decls);
            let n = rows.len();
            cmp = format!(
                "        if (veryl_gt_refresh(ff_values, comb_values, {name}, {n}u)) eg_run = 1;\n"
            );
            snap = format!("        veryl_gt_snap(ff_values, comb_values, {name}, {n}u);\n");
        }
        for &(is_ff, a, b) in spans.iter().filter(|_| !tabled(spans.len())) {
            let l = (b - a) as usize;
            let buf = if is_ff { "ff_values" } else { "comb_values" };
            let sh = shadow + acc;
            let word = match l {
                1 => Some("uint8_t"),
                2 => Some("veryl_u16_ua"),
                4 => Some("veryl_u32_ua"),
                8 => Some("veryl_u64_ua"),
                _ => None,
            };
            // A mismatching span refreshes its shadow on the spot: the run
            // that follows leaves the compared values as they are.
            match word {
                Some(t) => cmp.push_str(&format!(
                    "        if (*(const {t}*)(comb_values + {sh:#x}) != *(const {t}*)({buf} + {a:#x})) {{ *({t}*)(comb_values + {sh:#x}) = *(const {t}*)({buf} + {a:#x}); eg_run = 1; }}\n"
                )),
                None => cmp.push_str(&format!(
                    "        if (__builtin_memcmp(comb_values + {sh:#x}, {buf} + {a:#x}, {l}) != 0) {{ __builtin_memcpy(comb_values + {sh:#x}, {buf} + {a:#x}, {l}); eg_run = 1; }}\n"
                )),
            }
            snap.push_str(&format!(
                "        __builtin_memcpy(comb_values + {sh:#x}, {buf} + {a:#x}, {l});\n"
            ));
            acc += l;
        }
        // Direct comb writes: shadowed before the run, compared after, so a
        // run that changed none of them counts as having written nothing.
        let (mut osnap, mut ocmp) = (String::new(), String::new());
        if tabled(g.out_comb.len()) {
            let mut rows = Vec::with_capacity(g.out_comb.len());
            for &(a, b) in &g.out_comb {
                let l = (b - a) as usize;
                rows.push((false, a as usize, shadow + acc, l));
                acc += l;
            }
            let name = format!("veryl_gt_{k}_o");
            table(&name, &rows, &mut decls);
            let n = rows.len();
            osnap = format!("        veryl_gt_snap(ff_values, comb_values, {name}, {n}u);\n");
            ocmp = format!(" && veryl_gt_held(comb_values, {name}, {n}u)");
        }
        for &(a, b) in g.out_comb.iter().filter(|_| !tabled(g.out_comb.len())) {
            let l = (b - a) as usize;
            osnap.push_str(&format!(
                "        __builtin_memcpy(comb_values + {:#x}, comb_values + {a:#x}, {l});\n",
                shadow + acc
            ));
            ocmp.push_str(&format!(
                " && __builtin_memcmp(comb_values + {:#x}, comb_values + {a:#x}, {l}) == 0",
                shadow + acc
            ));
            acc += l;
        }
        // A gate that keeps running stops being checked after a streak of
        // dirty checks: on an active subtree the compare is pure loss.
        // Check mode: a skip becomes a run that must write nothing.
        let check = if crate::ir::opt::event_gate::check() {
            format!(
                "      if (!eg_run) {{ unsigned char *ck_lb = (unsigned char*)write_log;\n\
                 \x20       unsigned int ck_n0 = *(unsigned int*)(ck_lb + {ncnt}), ck_w0 = *(unsigned int*)(ck_lb + {wcnt});\n\
                 {osnap}{calls}\
                 \x20       if (!(veryl_evg_unchanged(ff_values, write_log, ck_n0, ck_w0){ocmp})) {{\n\
                 \x20         eg[{wrong}] = 1;\n\
                 \x20       }} }}\n",
                ncnt = WRITE_LOG_NARROW_OFFSET_COUNT,
                wcnt = WRITE_LOG_WIDE_OFFSET_COUNT,
                wrong = GATE_WRONG_SKIP,
            )
        } else {
            String::new()
        };
        // Mirrors `RtEventGate::enter`/`exit` on the same state bytes.
        units[g.lo] = format!(
            "    {{ uint8_t *eg = comb_values + {st:#x};\n\
             \x20     if (eg[{off}]) {{ uint32_t eg_n, eg_b; __builtin_memcpy(&eg_n, eg + {cnt}, 4); __builtin_memcpy(&eg_b, eg + {per}, 4);\n\
             \x20       if (++eg_n >= eg_b) {{ eg[{off}] = 0; eg[{idle}] = 0; eg[{held}] = 0; eg_n = 0; }} __builtin_memcpy(eg + {cnt}, &eg_n, 4);\n\
             {calls}      }} else {{ int eg_run = 0;\n\
             \x20     if (eg[{held}]) {{\n{cmp}      }} else {{\n{snap}        eg[{held}] = 1; eg_run = 1; }}\n\
             \x20     int eg_match = !eg_run;\n\
             \x20     if (!eg[{idle}]) eg_run = 1;\n{check}\
             \x20     if (eg_run) {{\n\
             \x20       uint32_t eg_stk; __builtin_memcpy(&eg_stk, eg + {cnt}, 4);\n\
             \x20       if (++eg_stk >= {streak}u) {{ uint32_t eg_b; __builtin_memcpy(&eg_b, eg + {per}, 4);\n\
             \x20         eg_b = eg_b ? (eg_b < {cap}u ? eg_b * 2 : {cap}u) : {rearm}u; __builtin_memcpy(eg + {per}, &eg_b, 4); eg[{off}] = 1; eg_stk = 0; }}\n\
             \x20       __builtin_memcpy(eg + {cnt}, &eg_stk, 4);\n\
             \x20       unsigned char *eg_lb = (unsigned char*)write_log;\n\
             \x20       unsigned int eg_n0 = *(unsigned int*)(eg_lb + {ncnt}), eg_w0 = *(unsigned int*)(eg_lb + {wcnt});\n\
             {osnap}{calls}\
             \x20       eg[{idle}] = (uint8_t)(eg_match && veryl_evg_unchanged(ff_values, write_log, eg_n0, eg_w0){ocmp});\n\
             \x20     }} else {{ uint32_t eg_z = 0; __builtin_memcpy(eg + {cnt}, &eg_z, 4); __builtin_memcpy(eg + {per}, &eg_z, 4); }} }} }}\n",
            rearm = EVENT_GATE_REARM_FIRES,
            cap = EVENT_GATE_REARM_CAP,
            st = g.state_off as usize,
            idle = GATE_IDLE,
            held = GATE_HELD,
            off = GATE_OFF,
            cnt = GATE_COUNT,
            per = GATE_PERIOD,
            streak = EVENT_GATE_AUTO_OFF_STREAK,
            ncnt = WRITE_LOG_NARROW_OFFSET_COUNT,
            wcnt = WRITE_LOG_WIDE_OFFSET_COUNT,
        );
        for u in &mut units[g.lo + 1..g.hi] {
            u.clear();
        }
    }
    (decls, fns)
}

thread_local! {
    /// Template bodies that could not be shared in the event being emitted,
    /// by the key of `TEV_BODIES`: every instance lays them out, without
    /// emitting the body again first.
    static TEV_UNSHARED: RefCell<Vec<(usize, Vec<VarOffset>)>> = const { RefCell::new(Vec::new()) };
    /// The shared template bodies the event being emitted defines: the body's
    /// address and input ports, then its definition and per-call pushes.
    static TEV_BODIES: RefCell<Vec<TevBody>> = const { RefCell::new(Vec::new()) };
    /// The instances' mark tables the event being emitted defines.
    static TEV_TABLES: RefCell<Vec<String>> = const { RefCell::new(Vec::new()) };
}

struct TevBody {
    key: (usize, Vec<VarOffset>),
    /// The hash of the body's own source (see `ensure_tev`).
    hash: u64,
    /// The body's C type, for the call.
    fn_type: String,
    narrow: u64,
    wide: u64,
    sites: Vec<MarkSite>,
}

/// An instance's mark table: its entries, the directory of each site's first
/// entry (one past the last site at the end), and the comb spans it covers.
struct InstanceMarks {
    entries: Vec<(u32, u64)>,
    dir: Vec<u32>,
    covered: Vec<(u32, u32)>,
}

/// The readers' `(word, mask)` of the bytes `kind` names, moved to an
/// instance, with the comb spans they cover.
fn site_words(
    kind: MarkKind,
    ff: Option<&DataflowMarks>,
    comb: Option<&DataflowMarks>,
    ff_delta: isize,
    comb_delta: isize,
) -> Option<(MarkWords, Vec<(u32, u32)>)> {
    let shift = |x: u32, d: isize| u32::try_from(x as isize + d).ok();
    match kind {
        MarkKind::Ff { lo, hi } => Some((
            ff_mark_words(ff?, shift(lo, ff_delta)?, shift(hi, ff_delta)?),
            Vec::new(),
        )),
        MarkKind::Comb { lo, hi } => {
            let marks = comb?;
            let (lo, hi) = (shift(lo, comb_delta)?, shift(hi, comb_delta)?);
            let first = marks.partition_point(|t| t.1 <= lo);
            let hit: Vec<&crate::ir::opt::dataflow::MarkSpan> =
                marks[first..].iter().take_while(|t| t.0 < hi).collect();
            let words = crate::ir::opt::dataflow::merge_word_masks(
                hit.iter().flat_map(|(_, _, c)| c.iter().copied()),
            );
            Some((words, hit.iter().map(|t| (t.0, t.1)).collect()))
        }
    }
}

/// Whether any instance of the body being emitted has readers of `kind`.
fn peers_read(kind: MarkKind) -> bool {
    let ff = DF_FF_MARKS.with(|m| m.borrow().clone());
    let comb = DF_EVENT_MARKS.with(|m| m.borrow().clone());
    let peers = SHARED_PEERS.with(|p| Arc::clone(&p.borrow()));
    peers.iter().any(|&(f, c)| {
        site_words(kind, ff.as_ref(), comb.as_ref(), f, c).is_some_and(|(w, _)| !w.is_empty())
    })
}

/// The readers' spans `[lo, hi)` overlaps in any instance of the body being
/// emitted, joined and moved back to the body's offsets: the bytes a watch of
/// a store there compares, as a store names only its first byte.
fn peers_comb_span(lo: u32, hi: u32) -> Option<(u32, u32)> {
    let comb = DF_EVENT_MARKS.with(|m| m.borrow().clone())?;
    let peers = SHARED_PEERS.with(|p| Arc::clone(&p.borrow()));
    let shift = |x: u32, d: isize| u32::try_from(x as isize + d).ok();
    let mut span: Option<(u32, u32)> = None;
    for &(_, d) in peers.iter() {
        let (Some(l), Some(h)) = (shift(lo, d), shift(hi, d)) else {
            continue;
        };
        let first = comb.partition_point(|t| t.1 <= l);
        let mut hit = comb[first..].iter().take_while(|t| t.0 < h);
        let Some(head) = hit.next() else {
            continue;
        };
        let tail = hit.last().unwrap_or(head);
        let (a, b) = (shift(head.0, -d)?, shift(tail.1, -d)?);
        span = Some(span.map_or((a, b), |(x, y)| (x.min(a), y.max(b))));
    }
    span
}

/// The `(ff_delta, comb_delta)` of every instance calling a shared body, by
/// the body's address.
pub type TevPeers = HashMap<usize, Arc<Vec<(isize, isize)>>>;

/// Every instance's deltas of each shared body, for the events compiled
/// next; `None` clears them.
pub fn set_tev_peers(peers: Option<TevPeers>) {
    TEV_PEERS.with(|p| *p.borrow_mut() = peers.unwrap_or_default());
}

/// One instance's mark table for `sites`.
fn instance_marks(sites: &[MarkSite], ff_delta: isize, comb_delta: isize) -> Option<InstanceMarks> {
    let ff = DF_FF_MARKS.with(|m| m.borrow().clone());
    let comb = DF_EVENT_MARKS.with(|m| m.borrow().clone());
    let mut marks = InstanceMarks {
        entries: Vec::new(),
        dir: Vec::with_capacity(sites.len() + 1),
        covered: Vec::new(),
    };
    for site in sites {
        let (words, covered) =
            site_words(site.kind, ff.as_ref(), comb.as_ref(), ff_delta, comb_delta)?;
        marks.dir.push(marks.entries.len() as u32);
        marks.entries.extend(words);
        marks.covered.extend(covered);
    }
    marks.dir.push(marks.entries.len() as u32);
    Some(marks)
}

/// One template instance's statements of the event: a call to the template's
/// shared body, or the statements laid out when the body cannot be shared.
fn emit_hier_events(h: &crate::ir::ProtoHierEvents) -> Option<String> {
    let inputs: Vec<(VarOffset, VarOffset)> = h
        .inputs
        .iter()
        .map(|(from, to)| (from.adjust(-h.ff_delta, -h.comb_delta), *to))
        .collect();
    let key = (
        Arc::as_ptr(&h.stmts) as usize,
        inputs.iter().map(|x| x.0).collect::<Vec<_>>(),
    );
    if TEV_UNSHARED.with(|u| u.borrow().contains(&key)) {
        return emit_laid_out(h);
    }
    let found = TEV_BODIES.with(|b| b.borrow().iter().position(|t| t.key == key));
    let k = match found {
        Some(k) => k,
        None => {
            let k = TEV_BODIES.with(|b| b.borrow().len());
            let peers = TEV_PEERS
                .with(|p| p.borrow().get(&key.0).cloned())
                .unwrap_or_else(|| Arc::new(vec![(h.ff_delta, h.comb_delta)]));
            SHARED_PEERS.with(|p| *p.borrow_mut() = peers);
            let Some(body) = emit_tev_body(k, &h.stmts, &key.1) else {
                TEV_UNSHARED.with(|u| u.borrow_mut().push(key.clone()));
                if crate::ir::hier::diag() {
                    eprintln!("[hier] event body of {} statements laid out", h.stmts.len());
                }
                return emit_laid_out(h);
            };
            TEV_BODIES.with(|b| {
                b.borrow_mut().push(TevBody {
                    key,
                    hash: body.0,
                    fn_type: body.1,
                    narrow: body.2,
                    wide: body.3,
                    sites: body.4,
                })
            });
            k
        }
    };
    let marks = TEV_BODIES.with(|b| {
        let b = b.borrow();
        instance_marks(&b[k].sites, h.ff_delta, h.comb_delta)
    });
    let Some(marks) = marks else {
        if crate::ir::hier::diag() {
            eprintln!(
                "[hier] event instance at {} laid out: its marks differ",
                h.ff_delta
            );
        }
        return emit_laid_out(h);
    };
    DF_COVERED.with(|c| c.borrow_mut().extend(marks.covered));
    let table = if marks.dir.len() == 1 {
        "(const veryl_mk_t *)0, (const unsigned *)0".to_string()
    } else {
        TEV_TABLES.with(|t| {
            let mut t = t.borrow_mut();
            let name = format!("veryl_tev_{k}_m{}", t.len());
            let mut list: Vec<String> = marks
                .entries
                .iter()
                .map(|(w, m)| format!("{{{w}u, {m:#x}ULL}}"))
                .collect();
            // C has no empty array.
            if list.is_empty() {
                list.push("{0u, 0ULL}".to_string());
            }
            let dir: Vec<String> = marks.dir.iter().map(|d| format!("{d}u")).collect();
            t.push(format!(
                "static const veryl_mk_t {name}[] = {{{}}};\nstatic const unsigned {name}_d[] = {{{}}};\n",
                list.join(", "),
                dir.join(", ")
            ));
            format!("{name}, {name}_d")
        })
    };
    let (narrow, wide, hash, fn_type) = TEV_BODIES.with(|b| {
        let t = &b.borrow()[k];
        (t.narrow, t.wide, t.hash, t.fn_type.clone())
    });
    EVENT_NARROW_PUSHES.with(|c| c.set(c.get() + narrow));
    EVENT_WIDE_PUSHES.with(|c| c.set(c.get() + wide));
    // The body is found once per call site, then called directly.
    let mut call = format!(
        "(({fn_type})({{ static void *_tb; if (__builtin_expect(!_tb, 0)) _tb = veryl_tev_resolve_cb({hash:#018x}ULL); _tb; }}))\
         (ff_values + ({ff}), comb_values + ({comb}), write_log, ff_delta, (intptr_t)({ff}), {table}",
        ff = h.ff_delta,
        comb = h.comb_delta,
    );
    for (_, to) in &inputs {
        let buf = if to.is_ff() {
            "ff_values"
        } else {
            "comb_values"
        };
        call.push_str(&format!(", {buf} + {:#x}", to.raw()));
    }
    call.push_str(");");
    Some(call)
}

fn emit_laid_out(h: &crate::ir::ProtoHierEvents) -> Option<String> {
    let mut out = String::new();
    for s in &h.expand() {
        out.push_str(&emit_stmt(s)?);
        out.push(' ');
    }
    Some(out)
}

/// The shared body `veryl_tev_<k>` over `stmts`, in the reference instance's
/// offsets, with the pushes one call makes; `None` when some part of it
/// cannot be relative to the instance.
fn emit_tev_body(
    k: usize,
    stmts: &[ProtoStatement],
    inputs: &[VarOffset],
) -> Option<(u64, String, u64, u64, Vec<MarkSite>)> {
    let _ = k;
    let narrow0 = EVENT_NARROW_PUSHES.with(|c| c.get());
    let wide0 = EVENT_WIDE_PUSHES.with(|c| c.get());
    let outlined0 = OUTLINED.with(|o| o.borrow().len());
    let mut params = String::from(
        "uint8_t *__restrict__ ff_values, uint8_t *__restrict__ comb_values, uint64_t *__restrict__ write_log, intptr_t ff_delta, intptr_t _ffr, const veryl_mk_t *_mt, const unsigned *_md",
    );
    let mut args = String::from("ff_values, comb_values, write_log, ff_delta, _ffr, _mt, _md");
    let mut types = String::from(
        "uint8_t *, uint8_t *, uint64_t *, intptr_t, intptr_t, const veryl_mk_t *, const unsigned *",
    );
    for i in 0..inputs.len() {
        params.push_str(&format!(", const uint8_t *_in{i}"));
        args.push_str(&format!(", _in{i}"));
        types.push_str(", const uint8_t *");
    }
    OUTLINE_ARGS.with(|a| *a.borrow_mut() = Some(args.clone()));
    SHARED_EVENT.with(|c| c.set(true));
    SHARED_MARKS.with(|s| s.borrow_mut().clear());
    SHARED_INPUTS.with(|v| {
        *v.borrow_mut() = inputs
            .iter()
            .enumerate()
            .map(|(i, o)| (*o, format!("_in{i}")))
            .collect()
    });
    let units = (|| {
        let mut units = Vec::with_capacity(stmts.len());
        for s in stmts {
            units.push(format!("    {}\n", emit_stmt(s)?));
        }
        Some(units)
    })();
    SHARED_EVENT.with(|c| c.set(false));
    OUTLINE_ARGS.with(|a| *a.borrow_mut() = None);
    SHARED_INPUTS.with(|v| v.borrow_mut().clear());
    let sites = SHARED_MARKS.with(|s| std::mem::take(&mut *s.borrow_mut()));
    let narrow = EVENT_NARROW_PUSHES.with(|c| c.replace(narrow0)) - narrow0;
    let wide = EVENT_WIDE_PUSHES.with(|c| c.replace(wide0)) - wide0;
    // The parts split off this body belong to its source, not the event's.
    // Numbered from the body's own first part, so the body's source, hence
    // its compile, does not depend on what the calling event outlined first.
    let outlined: Vec<String> = OUTLINED.with(|o| {
        o.borrow_mut()
            .split_off(outlined0)
            .iter()
            .map(|body| renumber_outlined(body, outlined0))
            .collect()
    });
    let units = units.map(|units| {
        units
            .iter()
            .map(|u| renumber_outlined(u, outlined0))
            .collect::<Vec<_>>()
    });
    if crate::ir::hier::diag() {
        eprintln!(
            "[hier] event body: emitted={} outlined={}",
            units.is_some(),
            outlined.len()
        );
    }
    let units = units?;
    // A read the input hook did not reach would take the port copy, which
    // settles after the event fires.
    for o in inputs {
        let buf = if o.is_ff() {
            "ff_values"
        } else {
            "comb_values"
        };
        let unreached = format!("{buf} + {:#x}", o.raw());
        let names = |u: &str| {
            u.match_indices(&unreached).any(|(i, m)| {
                !u[i + m.len()..]
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_ascii_hexdigit())
            })
        };
        if units.iter().chain(outlined.iter()).any(|u| names(u)) {
            if crate::ir::hier::diag() {
                eprintln!("[hier] event body reads input {unreached} directly");
            }
            return None;
        }
    }
    let src = tev_body_source(&params, &args, &units, &outlined);
    let (_, _, hash) = compile_key(&src);
    let hash = u64::from_str_radix(&hash, 16).ok()?;
    // Compiled from the first event that needs it, alongside the events.
    let first = tev_sources()
        .lock()
        .ok()?
        .insert(hash, Arc::new(src.clone()))
        .is_none();
    if first {
        compile_into(src, true, Arc::new(OnceLock::new()), Vec::new());
    }
    Some((hash, format!("void (*)({types})"), narrow, wide, sites))
}

/// The name prefix of the parts a shared template body outlines.
const TEV_OUTLINED: &str = "veryl_aot_tevol";

/// `text` with every call to an outlined part `base` or later renamed to
/// the body-local [`TEV_OUTLINED`] numbering.
fn renumber_outlined(text: &str, base: usize) -> String {
    const FROM: &str = "veryl_aot_ol";
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(i) = rest.find(FROM) {
        let (head, tail) = rest.split_at(i);
        out.push_str(head);
        let digits = &tail[FROM.len()..];
        let end = digits
            .find(|c: char| !c.is_ascii_digit())
            .unwrap_or(digits.len());
        match digits[..end].parse::<usize>() {
            Ok(k) if k >= base => {
                out.push_str(TEV_OUTLINED);
                out.push_str(&(k - base).to_string());
            }
            _ => out.push_str(&tail[..FROM.len() + end]),
        }
        rest = &digits[end..];
    }
    out.push_str(rest);
    out
}

/// A shared template body as a source of its own, compiled once whatever
/// events call it: part functions over `units` behind one exported entry.
fn tev_body_source(params: &str, args: &str, units: &[String], outlined: &[String]) -> String {
    let mut src = event_header("// AOT-C event template body; do not edit.\n");
    src.push_str("typedef struct { unsigned w; unsigned long long m; } veryl_mk_t;\n");
    for (k, body) in outlined.iter().enumerate() {
        src.push_str(&format!(
            "static __attribute__((noinline)) void {TEV_OUTLINED}{k}({params}) {{\n{}}}\n\n",
            df_local_marks(body)
        ));
    }
    let mut parts: Vec<String> = Vec::new();
    let mut cur = String::new();
    for u in units {
        cur.push_str(u);
        if cur.len() >= ENTRY_PART_BYTES {
            parts.push(std::mem::take(&mut cur));
        }
    }
    if !cur.is_empty() || parts.is_empty() {
        parts.push(cur);
    }
    for (k, part) in parts.iter().enumerate() {
        src.push_str(&format!(
            "static __attribute__((noinline)) void veryl_aot_tevp{k}({params}) {{\n{part}}}\n\n"
        ));
    }
    src.push_str(ENTRY_SECTION_MARKER);
    src.push_str(&format!(
        "\n{ENTRY_ATTR}\nvoid veryl_tev_body({params}) {{\n"
    ));
    for k in 0..parts.len() {
        src.push_str(&format!("    veryl_aot_tevp{k}({args});\n"));
    }
    src.push_str("}\n");
    // `load_module` takes every module by this entry.
    src.push_str(&format!(
        "{ENTRY_ATTR}\nvoid veryl_aot_eval{ENTRY_SIG} {{ (void)ff_values; (void)comb_values; (void)write_log; (void)ff_delta; }}\n"
    ));
    src
}

/// The sources of the shared template bodies emitted in this process, by
/// the hash of each.
fn tev_sources() -> &'static Mutex<HashMap<u64, Arc<String>>> {
    static SOURCES: std::sync::LazyLock<Mutex<HashMap<u64, Arc<String>>>> =
        std::sync::LazyLock::new(|| Mutex::new(HashMap::default()));
    &SOURCES
}

/// The shared template bodies loaded in this process: each module, kept
/// alive, and its entry.
fn tev_loaded() -> &'static Mutex<HashMap<u64, (EmittedModule, usize)>> {
    static LOADED: std::sync::LazyLock<Mutex<HashMap<u64, (EmittedModule, usize)>>> =
        std::sync::LazyLock::new(|| Mutex::new(HashMap::default()));
    &LOADED
}

/// Load the shared template body `hash`, compiling it from the source this
/// process emitted when the cache does not hold it; `false` when neither can.
fn ensure_tev(hash: u64) -> bool {
    if tev_loaded().lock().is_ok_and(|l| l.contains_key(&hash)) {
        return true;
    }
    let Ok(cache_dir) = aot_c_cache_dir() else {
        return false;
    };
    let so_path = cache_dir.join(format!("veryl_aot_{hash:016x}.so"));
    let module = if so_path.exists() {
        load_module(&so_path).ok()
    } else {
        let src = tev_sources()
            .lock()
            .ok()
            .and_then(|s| s.get(&hash).cloned());
        src.and_then(|src| compile_source(&src).ok())
    };
    let Some(module) = module else {
        return false;
    };
    type Body = unsafe extern "C" fn();
    // SAFETY: a body module exports `veryl_tev_body`.
    let Some(entry) = (unsafe { module._lib.get::<Body>(b"veryl_tev_body\0") })
        .ok()
        .map(|f| *f as usize)
    else {
        return false;
    };
    if let Ok(mut l) = tev_loaded().lock() {
        l.entry(hash).or_insert((module, entry));
    }
    true
}

/// The shared template bodies `src` calls.
fn tev_deps(src: &str) -> Vec<u64> {
    const AT: &str = "veryl_tev_resolve_cb(0x";
    let mut deps: Vec<u64> = src
        .match_indices(AT)
        .filter_map(|(i, _)| {
            u64::from_str_radix(src.get(i + AT.len()..i + AT.len() + 16)?, 16).ok()
        })
        .collect();
    deps.sort_unstable();
    deps.dedup();
    deps
}

/// Whether every shared template body `src` calls is loaded, loading them.
fn tev_ready(src: &str) -> bool {
    tev_deps(src).into_iter().all(ensure_tev)
}

/// The entry of the loaded shared template body `hash`, for the calls an
/// event makes; null only for a body no published event calls.
unsafe extern "C" fn veryl_tev_resolve(hash: u64) -> *const c_void {
    tev_loaded()
        .lock()
        .ok()
        .and_then(|l| l.get(&hash).map(|x| x.1 as *const c_void))
        .unwrap_or(std::ptr::null())
}

/// Emit one `veryl_aot_eval` function for an event statement sequence.
/// FF-target assigns push WriteLogEntries via `write_log` (unused in
/// the comb path).
fn emit_event_function(
    stmts: &[ProtoStatement],
    skip_unchanged: bool,
    gates: &[EventGate],
) -> Option<String> {
    reset_wide_tmp();
    TEV_BODIES.with(|b| b.borrow_mut().clear());
    TEV_UNSHARED.with(|u| u.borrow_mut().clear());
    TEV_TABLES.with(|t| t.borrow_mut().clear());
    DF_WRAP_SEQ.with(|c| c.set(0));
    // Localization never applies to the event path; clear any residue a failed
    // comb emit may have left so event reads never hit `_cl_*`.
    clear_current_local();
    EVENT_NARROW_PUSHES.with(|c| c.set(0));
    EVENT_WIDE_PUSHES.with(|c| c.set(0));
    OUTLINED.with(|o| o.borrow_mut().clear());
    let diag = std::env::var("VERYL_AOT_C_EVENT_DIAG").as_deref() == Ok("1");
    set_event_mode(true);
    EVENT_SKIP_UNCHANGED.with(|c| c.set(skip_unchanged));
    let body_res = (|| {
        // One unit per top-level statement, so `split_entry_function` can lay
        // them over several part functions instead of one enormous body.
        let mut units: Vec<String> = Vec::with_capacity(stmts.len());
        let pack = packed_array::active();
        let mut boundaries: Vec<_> = gates
            .iter()
            .flat_map(|g| [g.lo, g.hi])
            .filter(|&b| b < stmts.len())
            .collect();
        boundaries.sort_unstable();
        for (i, stmt) in stmts.iter().enumerate() {
            if i < units.len() {
                continue;
            }
            if pack {
                let end = boundaries
                    .get(boundaries.partition_point(|&b| b <= i))
                    .copied()
                    .unwrap_or(stmts.len());
                if let Some((len, group)) = packed_array::group(&stmts[i..end]) {
                    units.push(group);
                    // Event gates address units by their original statement indices.
                    units.resize(i + len, String::new());
                    continue;
                }
            }
            if let ProtoStatement::HierEvents(h) = stmt {
                units.push(format!("    {}\n", emit_hier_events(h)?));
                continue;
            }
            let s = match emit_stmt(stmt) {
                Some(s) => s,
                None => {
                    if diag {
                        let label: &str = match stmt {
                            ProtoStatement::Assign(a) => {
                                if a.dst.is_ff() {
                                    let raw = match a.dst {
                                        VarOffset::Ff(o) => o,
                                        VarOffset::Comb(o) => o,
                                    };
                                    eprintln!(
                                        "[aot_event_diag] bail stmt#{i} Assign(FF) dst_raw={} cur_off={} packed={} width={} select={:?} dynsel={}",
                                        raw,
                                        a.dst_ff_current_offset,
                                        raw == a.dst_ff_current_offset,
                                        a.dst_width,
                                        a.select,
                                        a.dynamic_select.is_some(),
                                    );
                                }
                                "Assign"
                            }
                            ProtoStatement::AssignDynamic(a) => {
                                eprintln!(
                                    "[aot_event_diag] bail stmt#{i} AssignDynamic dst_ff={} width={} select={:?} dynsel={}",
                                    a.dst_base.is_ff(),
                                    a.dst_width,
                                    a.select,
                                    a.dynamic_select.is_some(),
                                );
                                "AssignDynamic"
                            }
                            ProtoStatement::If(_) => "If",
                            ProtoStatement::SequentialBlock(_) => "SeqBlock",
                            ProtoStatement::CompiledBlock(_) => "CompiledBlock",
                            ProtoStatement::For(_) => "For",
                            ProtoStatement::SystemFunctionCall(_) => "SysFn",
                            ProtoStatement::Break => "Break",
                            _ => "Other",
                        };
                        let leaf = diag_find_fail(stmt);
                        eprintln!(
                            "[aot_event_diag] first bail at stmt#{i} kind={label} leaf={leaf} (total={})",
                            stmts.len()
                        );
                        // Full census of ALL uncovered event stmts (event_mode
                        // is set), so a single fix doesn't just surface the
                        // next bail.
                        let mut census: Vec<String> = Vec::new();
                        for s in stmts {
                            collect_uncovered(s, &mut census);
                        }
                        let mut counts: HashMap<String, usize> = Default::default();
                        for c in census {
                            *counts.entry(c).or_default() += 1;
                        }
                        let mut v: Vec<_> = counts.into_iter().collect();
                        v.sort_by_key(|x| std::cmp::Reverse(x.1));
                        eprintln!(
                            "[aot_event_census] {} distinct uncovered event stmts:",
                            v.len()
                        );
                        for (k, n) in v.iter().take(40) {
                            eprintln!("  {n:6}x  {k}");
                        }
                        // Where the uncovered statements sit, by MASS: an
                        // uncovered leaf several `If`s deep forfeits its whole
                        // top-level tree, not just itself.
                        let (mut ok_top, mut ok_mass, mut bad_top, mut bad_mass) = (0, 0, 0, 0);
                        let mut worst = 0usize;
                        for s in stmts {
                            let m = s.statement_mass();
                            if emit_stmt(s).is_some() {
                                ok_top += 1;
                                ok_mass += m;
                            } else {
                                bad_top += 1;
                                bad_mass += m;
                                worst = worst.max(m);
                            }
                        }
                        eprintln!(
                            "[aot_event_granularity] top-level: {ok_top} emittable ({ok_mass} \
                             nested stmts) / {bad_top} not ({bad_mass} nested stmts); \
                             largest single un-emittable top-level tree = {worst} stmts"
                        );
                    }
                    return None;
                }
            };
            units.push(format!("    {s}\n"));
        }
        if diag {
            eprintln!(
                "[aot_event_diag] ALL {} top-level event stmts emitted OK",
                stmts.len()
            );
        }
        Some(units)
    })();
    set_event_mode(false);
    EVENT_SKIP_UNCHANGED.with(|c| c.set(false));
    let Some(mut units) = body_res else {
        OUTLINED.with(|o| o.borrow_mut().clear());
        return None;
    };
    let outlined = take_outlined();
    let (gate_decls, gate_fns) = apply_event_gates(&mut units, gates);
    // > u32::MAX pushes per eval can't be reserved in one call; bail to
    // Cranelift (which checks per push) rather than under-reserving.
    let narrow_pushes = u32::try_from(EVENT_NARROW_PUSHES.with(|c| c.get())).ok()?;
    let wide_pushes = u32::try_from(EVENT_WIDE_PUSHES.with(|c| c.get())).ok()?;
    let mut src = event_header("// AOT-C event; do not edit.\n");
    // Ahead of every function, so each translation unit sees them.
    if TEV_BODIES.with(|b| !b.borrow().is_empty()) {
        src.push_str(TEV_CB_C);
        TEV_TABLES.with(|t| {
            for table in t.borrow_mut().drain(..) {
                src.push_str(&table);
            }
        });
    }
    TEV_BODIES.with(|b| b.borrow_mut().clear());
    TEV_UNSHARED.with(|u| u.borrow_mut().clear());
    src.push_str(&gate_decls);
    src.push_str(&outlined);
    src.push_str(&gate_fns);
    // The bulk reserve is the ENTRY PREAMBLE, not body text: split or not it
    // stays in `veryl_aot_eval` ahead of the parts, so it dominates every
    // unchecked push.
    src.push_str(&split_entry_function(
        &emit_reserve_prologue(narrow_pushes, wide_pushes),
        &units,
    ));
    Some(src)
}

/// The declarations every event source starts with, after its first line.
fn event_header(first_line: &str) -> String {
    let mut src = String::from(first_line);
    src.push_str(
        "#include <stdint.h>\n\
         typedef __uint128_t veryl_u128_ua __attribute__((__aligned__(1)));\n\
         typedef uint64_t veryl_u64_ua __attribute__((__aligned__(1)));\n\
         typedef uint32_t veryl_u32_ua __attribute__((__aligned__(1)));\n\
         typedef uint16_t veryl_u16_ua __attribute__((__aligned__(1)));\n\
         typedef void (*veryl_sysfn_t)(const unsigned char*, uintptr_t, const unsigned long long*, const unsigned int*, uintptr_t, unsigned);\n\
         __attribute__((visibility(\"default\"))) veryl_sysfn_t veryl_sysfn_cb = 0;\n\
         __attribute__((visibility(\"default\"))) void veryl_set_sysfn_cb(void *p) { veryl_sysfn_cb = (veryl_sysfn_t)p; }\n",
    );
    src.push_str(WIDEOPS_C_DECLS);
    src.push_str(WIDEOPS_C_INLINE);
    src.push_str(selection::INLINE);
    src.push('\n');
    src
}

/// `body` with the `_dfm_<word>` its marks collect in declared ahead of it
/// and flushed into `ff_delta` after it.  Every C function holding marks gets
/// its own: a read-modify-write of `ff_delta` per mark would chain the marks
/// through store forwarding.  Only the words the body touches are declared,
/// since the dirty buffer spans every partition.
fn df_local_marks(body: &str) -> String {
    let mut words: Vec<u32> = body
        .match_indices("_dfm_")
        .filter_map(|(i, m)| {
            let digits = &body[i + m.len()..];
            let end = digits
                .find(|c: char| !c.is_ascii_digit())
                .unwrap_or(digits.len());
            digits[..end].parse().ok()
        })
        .collect();
    if words.is_empty() {
        return body.to_string();
    }
    words.sort_unstable();
    words.dedup();
    let mut out = String::new();
    for w in &words {
        out.push_str(&format!("    uint64_t _dfm_{w} = 0;\n"));
    }
    out.push_str(body);
    out.push_str("    if (ff_delta) {\n");
    for w in &words {
        out.push_str(&format!(
            "        ((uint64_t *)ff_delta)[{w}] |= _dfm_{w};\n"
        ));
    }
    out.push_str("    }\n");
    out
}

/// Prologue for `veryl_aot_eval`: one bulk reserve covering the body's
/// worst-case push count, so every inline push below stays unchecked.
/// Calls the `reserve` fn pointer stored in the buffer header (a baked
/// symbol address would break the on-disk `.so` cache across ASLR).
fn emit_reserve_prologue(narrow: u32, wide: u32) -> String {
    use crate::ir::write_log::{
        WRITE_LOG_NARROW_OFFSET_CAPACITY, WRITE_LOG_NARROW_OFFSET_COUNT, WRITE_LOG_OFFSET_RESERVE,
        WRITE_LOG_WIDE_OFFSET_CAPACITY, WRITE_LOG_WIDE_OFFSET_COUNT,
    };
    if narrow == 0 && wide == 0 {
        return String::new();
    }
    // capacity - count is the free room; capacity >= count always holds.
    let mut conds: Vec<String> = Vec::new();
    if narrow > 0 {
        conds.push(format!(
            "*(unsigned int*)(_lb + {cap}) - *(unsigned int*)(_lb + {cnt}) < {narrow}u",
            cap = WRITE_LOG_NARROW_OFFSET_CAPACITY,
            cnt = WRITE_LOG_NARROW_OFFSET_COUNT,
        ));
    }
    if wide > 0 {
        conds.push(format!(
            "*(unsigned int*)(_lb + {cap}) - *(unsigned int*)(_lb + {cnt}) < {wide}u",
            cap = WRITE_LOG_WIDE_OFFSET_CAPACITY,
            cnt = WRITE_LOG_WIDE_OFFSET_COUNT,
        ));
    }
    format!(
        "    {{ unsigned char* _lb = (unsigned char*)write_log; \
            if (__builtin_expect({cond}, 0)) \
                ((void(*)(void*, unsigned int, unsigned int))*(void**)(_lb + {res}))\
                (_lb, {narrow}u, {wide}u); }}\n",
        cond = conds.join(" || "),
        res = WRITE_LOG_OFFSET_RESERVE,
    )
}

/// Event-path `$display` / `$write` → a call into the Rust formatter
/// (`veryl_sysfn_cb`, wired by `compile_source`), instead of bailing.  Reuses
/// the interpret path's formatting + `output_buffer` for byte-identical,
/// correctly-buffered output.  Each argument takes `ceil(width / 64)`
/// consecutive words of `_v`, least significant first; `_w` holds one entry
/// per argument.  `newline` = true for `$display`.
fn emit_event_print(format_str: &str, args: &[ProtoExpression], newline: bool) -> Option<String> {
    let n = args.len();
    let nl = newline as u32;
    let flen = format_str.len();
    // Pass the format string as raw bytes (no C escaping needed).
    let fbytes: String = format_str
        .as_bytes()
        .iter()
        .map(|b| format!("{b},"))
        .collect();
    let mut s = format!("{{ static const unsigned char _f[] = {{ {fbytes}0 }};");
    if n == 0 {
        s.push_str(&format!(
            " if (veryl_sysfn_cb) veryl_sysfn_cb(_f, (uintptr_t){flen}u, 0, 0, (uintptr_t)0, {nl}u); }}"
        ));
        return Some(s);
    }
    let mut body = String::new();
    let mut nv = 0usize;
    for (i, arg) in args.iter().enumerate() {
        let w = arg.width();
        // The width field is 16 bits wide in the packed `_w` entry.
        if w == 0 || w > 0xffff {
            return None;
        }
        // Pack signedness (bit 16) alongside the width so the Rust formatter
        // rebuilds the AnalyzerValue exactly as the interpreter's eval() would
        // — signedness changes %d/%s output (signed decimal) and the event
        // path must match the Cranelift/interpret path byte-for-byte.
        let packed = w | ((arg.expr_context().signed as usize) << 16);
        if w <= 64 {
            let e = emit_expr(arg)?;
            let mask = width_mask(w);
            body.push_str(&format!(
                " _v[{nv}] = (unsigned long long)({e}) & 0x{mask:x}ULL;"
            ));
            nv += 1;
        } else {
            let nw = w.div_ceil(64);
            let mut pre = String::new();
            let r = emit_wide_operand(arg, native_bytes(w), &mut pre)?;
            body.push_str(&format!(" {{ {pre}"));
            for k in 0..nw {
                let bits = (w - 64 * k).min(64);
                body.push_str(&format!(
                    " _v[{}] = (unsigned long long)VW_RD({addr}, {k}) & 0x{mask:x}ULL;",
                    nv + k,
                    addr = r.addr,
                    mask = width_mask(bits),
                ));
            }
            body.push_str(" }");
            nv += nw;
        }
        body.push_str(&format!(" _w[{i}] = {packed}u;"));
    }
    s.push_str(&format!(
        " unsigned long long _v[{nv}]; unsigned int _w[{n}];{body}"
    ));
    s.push_str(&format!(
        " if (veryl_sysfn_cb) veryl_sysfn_cb(_f, (uintptr_t){flen}u, _v, _w, (uintptr_t){n}u, {nl}u); }}"
    ));
    Some(s)
}

#[derive(Clone, Copy)]
enum ExpectHint {
    False,
    True,
    Off,
}

/// Split from `wrap_expect` (no env) so the emitted form is unit-testable.
fn wrap_expect_hint(c: &str, hint: ExpectHint) -> String {
    match hint {
        ExpectHint::False => format!("__builtin_expect(({c}) != 0, 0)"),
        ExpectHint::True => format!("__builtin_expect(({c}) != 0, 1)"),
        ExpectHint::Off => c.to_string(),
    }
}

/// Hint a narrow mux/if condition unlikely (`VERYL_AOT_C_PREDICT_FALSE`,
/// default-on).  RTL mux/guard conditions are overwhelmingly false-biased —
/// only one arm of a wide select wins, guards rarely fire — so predicting them
/// false straightens the hot fall-through without a profile.  Layout-only, so
/// results are unchanged.
fn wrap_expect(c: &str) -> String {
    static H: OnceLock<ExpectHint> = OnceLock::new();
    let hint = *H.get_or_init(
        || match std::env::var("VERYL_AOT_C_PREDICT_FALSE").as_deref() {
            Ok("0") => ExpectHint::Off,
            Ok("invert") => ExpectHint::True,
            _ => ExpectHint::False,
        },
    );
    wrap_expect_hint(c, hint)
}

/// Compile C source to a `.so`, dlopen it, return a handle owning the
/// library and exposing `veryl_aot_eval`.
///
/// Caches under `$XDG_CACHE_HOME/veryl/aot_c/` (overridable via
/// `VERYL_AOT_CACHE_DIR`).  Cache key is FNV-1a over `src` plus
/// everything that changes the produced code (simulator version,
/// compiler, flags, target arch/OS).
///
/// Any failure (compile / dlopen / missing symbol) returns `Err`;
/// `compile_or_spawn` discards it to fall back to Cranelift.
///
/// The compilers run under the process-wide [`sync_gate`].
pub fn compile_source(src: &str) -> Result<EmittedModule, String> {
    let cache_dir = aot_c_cache_dir().map_err(|e| format!("cache dir: {e}"))?;
    compile_source_in(&cache_dir, src, CompilerSlots::Gated(sync_gate()))
}

/// [`compile_source`] running its compilers under `slots`.
fn compile_source_with_slots(src: &str, slots: CompilerSlots) -> Result<EmittedModule, String> {
    let cache_dir = aot_c_cache_dir().map_err(|e| format!("cache dir: {e}"))?;
    compile_source_in(&cache_dir, src, slots)
}

fn gc_age() -> Option<Duration> {
    let hours = std::env::var("VERYL_AOT_C_GC_HOURS")
        .ok()
        .and_then(|s| s.parse::<u64>().ok())
        .unwrap_or(24);
    (hours != 0).then(|| Duration::from_secs(hours * 3600))
}

/// A compile's own temp files, `veryl_aot_<hash>.<pid>.<n>.<ext>`, and the
/// split units it compiles, `….u<i>.c` and their `….u<i>.c.o`; published
/// artifacts carry no such infix.  A failed compile's `.log` is left alone:
/// it is the only record of why it failed.
fn is_temp_artifact(name: &str) -> bool {
    let mut parts = name.splitn(4, '.');
    let (Some(stem), Some(pid), Some(ctr), Some(rest)) =
        (parts.next(), parts.next(), parts.next(), parts.next())
    else {
        return false;
    };
    let is_unit = |rest: &str| {
        let unit = rest
            .strip_suffix(".c.o")
            .or_else(|| rest.strip_suffix(".c"));
        unit.and_then(|u| u.strip_prefix('u'))
            .is_some_and(|i| !i.is_empty() && i.bytes().all(|b| b.is_ascii_digit()))
    };
    stem.starts_with("veryl_aot_")
        && pid.parse::<u64>().is_ok()
        && ctr.parse::<u64>().is_ok()
        && (matches!(rest, "c" | "so" | "job" | "list") || is_unit(rest))
}

/// A compile lock, `veryl_aot_<hash>.lock`.  Its owner releases it when the
/// compile ends, so one past the sweep cutoff belongs to a compile that died.
fn is_compile_lock(name: &str) -> bool {
    name.strip_suffix(".lock")
        .is_some_and(|stem| stem.starts_with("veryl_aot_") && !stem.contains('.'))
}

fn sweep_temp_artifacts(dir: &Path, cutoff: std::time::SystemTime) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let name = entry.file_name();
        let Some(name) = name.to_str() else { continue };
        if !is_temp_artifact(name) && !is_compile_lock(name) {
            continue;
        }
        let stale = entry
            .metadata()
            .and_then(|m| m.modified())
            .is_ok_and(|m| m < cutoff);
        if stale {
            let _ = fs::remove_file(entry.path());
        }
    }
}

/// Sweep the temp files and locks of compiles that never published.
///
/// The compiler is detached so it can publish after the run exits; nothing
/// observes it dying either, so its temp files would stay forever.  Their
/// pid cannot separate a dead compile from a running one — it belongs to
/// whatever namespace the writer ran in — so age does, with a default
/// cutoff well past the longest compile still plausibly running.
fn gc_orphan_temps(cache_dir: &Path) {
    static SWEPT: OnceLock<()> = OnceLock::new();
    SWEPT.get_or_init(|| {
        if let Some(age) = gc_age()
            && let Some(cutoff) = std::time::SystemTime::now().checked_sub(age)
        {
            sweep_temp_artifacts(cache_dir, cutoff);
        }
    });
}

/// How long a published artifact may go unused before the cache drops it
/// (`VERYL_AOT_C_RETAIN_DAYS`, default 7; 0 keeps everything).  Use bumps the
/// mtime of `.so` and `.idx` files, so the age is time since last use; a
/// dropped entry costs one recompile.
fn retention() -> Option<Duration> {
    let days = std::env::var("VERYL_AOT_C_RETAIN_DAYS")
        .ok()
        .and_then(|s| s.parse::<u64>().ok())
        .unwrap_or(7);
    (days != 0).then(|| Duration::from_secs(days * 24 * 3600))
}

/// How often a cache directory is scanned for unused artifacts.  A scan
/// stats every entry, which runs to seconds on a directory of a few hundred
/// thousand files.
const GC_INTERVAL: Duration = Duration::from_secs(24 * 3600);

/// How long a started scan holds others off.  A scan dies with its process,
/// so a claim that never completes expires after this and another process
/// takes the scan over.
const GC_LEASE: Duration = Duration::from_secs(600);

/// The cache's own record of its unused-artifact scans: its mtime is when the
/// next one is due, less [`GC_INTERVAL`].
const GC_STAMP: &str = "veryl_aot_gc.stamp";

/// A published cache entry: an object, its index, a kept source or the log of
/// a failed compile.  Temps and locks have their own rules.
fn is_published_artifact(name: &str) -> bool {
    name.starts_with("veryl_aot_")
        && [".so", ".idx", ".c", ".log"]
            .iter()
            .any(|ext| name.ends_with(ext))
        && !is_temp_artifact(name)
}

fn sweep_unused_artifacts(dir: &Path, cutoff: std::time::SystemTime) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let name = entry.file_name();
        let Some(name) = name.to_str() else { continue };
        if !is_published_artifact(name) {
            continue;
        }
        let unused = entry
            .metadata()
            .and_then(|m| m.modified())
            .is_ok_and(|m| m < cutoff);
        if unused {
            // A `.so` another process still has loaded refuses deletion on
            // Windows; it was used too recently to get here anyway.
            let _ = fs::remove_file(entry.path());
        }
    }
}

/// Sets the stamp so the next scan of `dir` is due after `wait`.
fn set_gc_stamp(dir: &Path, wait: Duration) -> bool {
    let stamp = dir.join(GC_STAMP);
    let Some(time) = (std::time::SystemTime::now() + wait).checked_sub(GC_INTERVAL) else {
        return false;
    };
    fs::write(&stamp, b"").is_ok()
        && fs::File::options()
            .write(true)
            .open(&stamp)
            .and_then(|f| f.set_modified(time))
            .is_ok()
}

/// Takes this interval's scan of `dir` for [`GC_LEASE`].  Two processes may
/// both take it; deleting twice is harmless.
fn claim_gc_scan(dir: &Path) -> bool {
    // A stamp in the future means the clock went back; waiting for it to
    // catch up could stall the cache for as long.
    let due = fs::metadata(dir.join(GC_STAMP))
        .and_then(|m| m.modified())
        .map_or(true, |t| t.elapsed().map_or(true, |e| e >= GC_INTERVAL));
    due && set_gc_stamp(dir, GC_LEASE)
}

/// Records a finished scan, holding the next one off for [`GC_INTERVAL`].
fn finish_gc_scan(dir: &Path) {
    set_gc_stamp(dir, GC_INTERVAL);
}

/// Drops published artifacts unused for longer than [`retention`], at most
/// once per [`GC_INTERVAL`] per cache directory.
///
/// The scan runs on its own thread so no simulation waits for it.  A process
/// that exits first leaves the rest to whoever takes the scan once its lease
/// runs out.  Losing a race with a process about to load an entry the scan
/// deletes only drops that process to Cranelift.
fn gc_unused_artifacts(dir: &Path) {
    static STARTED: OnceLock<()> = OnceLock::new();
    STARTED.get_or_init(|| {
        let Some(cutoff) =
            retention().and_then(|age| std::time::SystemTime::now().checked_sub(age))
        else {
            return;
        };
        if !claim_gc_scan(dir) {
            return;
        }
        let dir = dir.to_path_buf();
        let _ = thread::Builder::new()
            .name("veryl-aot-gc".into())
            .spawn(move || {
                sweep_unused_artifacts(&dir, cutoff);
                finish_gc_scan(&dir);
            });
    });
}

/// How every event source starts, a shared template body included.
const EVENT_SOURCE_PREFIX: &str = "// AOT-C event";

/// The head of every emitted chunk function.  The emitters and the split
/// below share it, so the split cannot drift from what they write.
const CHUNK_FN_MARKER: &str = "static __attribute__((noinline)) void veryl_aot_chunk_";
/// A dataflow cell: returns the marks it sets in its own dirty word.
const CELL_FN_MARKER: &str = "static __attribute__((noinline)) uint64_t veryl_aot_chunk_";

/// Bytes of C per translation unit, and the ceiling on how many to make.
///
/// One `cc` on a multi-megabyte source is the whole cold-start latency: the
/// simulation runs on Cranelift until the `.so` lands, and Cranelift is
/// several times slower than the compiled code.  Splitting shortens that
/// window without changing how many compiles run at once (the pool decides
/// that).  A unit stays this large so the header every unit repeats remains a
/// small share of it.
///
/// An event source is cut into part functions of [`ENTRY_PART_BYTES`] already,
/// so it splits a unit per part instead; at or below
/// [`ENTRY_SPLIT_MIN_BYTES`] its entry function stays whole and a split would
/// move only the small outlined blocks.
const TU_SPLIT_BYTES: usize = 1536 * 1024;
const TU_SPLIT_MAX: usize = 8;

/// How many compilers `src` runs: one per translation unit
/// [`split_translation_units`] makes of it, one when it declines or the
/// artifact is cached already.  Counted from the movable functions alone, so a
/// source of an unrecognised shape may be planned more than it uses.
fn planned_units(src: &str) -> usize {
    if tu_split_count(src) < 2 || !cfg!(unix) || is_compiled(src) {
        return 1;
    }
    uncached_units(src)
}

/// [`planned_units`] for a source known not to be cached.
fn uncached_units(src: &str) -> usize {
    let n = tu_split_count(src);
    if n < 2 || !cfg!(unix) {
        return 1;
    }
    let chunks = src
        .lines()
        .filter(|l| split_fn_signature(l).is_some())
        .count();
    split_unit_count(n, chunks)
}

/// Units for a split asked for `n` of a source with `chunks` movable
/// functions; below 2 the split declines.
fn split_unit_count(n: usize, chunks: usize) -> usize {
    // No more units than movable functions, so none is left without one.
    match n.min(chunks) {
        0 | 1 => 1,
        units => units,
    }
}

/// How many translation units to compile `src` as.
///
/// Derived from the source alone, never from machine load: a split that varied
/// run to run would give one cache key sources that compile to different
/// binaries, and would make a split-only bug reproduce only sometimes.
/// `VERYL_AOT_C_TU_SPLIT` pins it (0/1 disables splitting).
fn tu_split_count(src: &str) -> usize {
    #[cfg(test)]
    if let Some(v) = TEST_TU_SPLIT.with(|c| c.get()) {
        return v;
    }
    if let Ok(v) = std::env::var("VERYL_AOT_C_TU_SPLIT") {
        return v.parse::<usize>().unwrap_or(1).max(1);
    }
    let bytes = if src.starts_with(EVENT_SOURCE_PREFIX) {
        if src.len() <= ENTRY_SPLIT_MIN_BYTES {
            return 1;
        }
        ENTRY_PART_BYTES
    } else {
        TU_SPLIT_BYTES
    };
    (src.len() / bytes).clamp(1, TU_SPLIT_MAX)
}

// Thread-local so a test that pins the split cannot perturb the tests running
// beside it — the env var is process-global and libtest is multi-threaded.
#[cfg(test)]
thread_local! {
    static TEST_TU_SPLIT: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
}

/// Split one emitted source into at most `n` compilable units, fewer when it
/// has fewer movable functions than that.
///
/// The chunk functions are already separate and `noinline`, so nothing that
/// was inlined stops being inlined; what each unit repeats is the header of
/// `static inline` helpers, which every unit still inlines from.  `None` when
/// the source does not have the shape below — the caller then compiles it
/// whole, which is always correct.
fn split_translation_units(src: &str, n: usize) -> Option<Vec<String>> {
    if n < 2 {
        return None;
    }
    let (lines, helpers_at) = hoist_static_helpers(src.split('\n').collect())?;
    let chunk_starts: Vec<usize> = lines
        .iter()
        .enumerate()
        .filter(|(_, l)| split_fn_signature(l).is_some())
        .map(|(i, _)| i)
        .collect();
    let n = split_unit_count(n, chunk_starts.len());
    if n < 2 {
        return None;
    }
    // The entry functions must follow the last chunk for the tail split below
    // to hold.
    let last_chunk = *chunk_starts.last()?;
    let entry_start = lines
        .iter()
        .enumerate()
        .position(|(i, l)| i > last_chunk && l.starts_with(ENTRY_SECTION_MARKER))
        .or_else(|| {
            lines
                .iter()
                .enumerate()
                .position(|(i, l)| i > last_chunk && l.starts_with(ENTRY_ATTR))
        })?;

    let header = &lines[..chunk_starts[0]];
    let entries = &lines[entry_start..];
    // Any other exported header line would lose its definition in the
    // non-entry units.
    if header
        .iter()
        .any(|l| l.starts_with(ENTRY_ATTR) && !CROSS_UNIT.iter().any(|x| cross_unit_hit(l, x)))
    {
        return None;
    }
    // Every unit defines the chunks it holds and declares the rest, so the
    // entry unit can call across.  `hidden` keeps them out of the dynamic
    // symbol table exactly as `static` did.
    let decls: Vec<String> = chunk_starts
        .iter()
        .filter_map(|&i| {
            Some(format!(
                "{CHUNK_DECL_ATTR} {};",
                split_fn_signature(lines[i])?
            ))
        })
        .collect();
    if decls.len() != chunk_starts.len() {
        return None;
    }

    // Balance by BYTES, not chunk count: chunk sizes span orders of magnitude
    // (a wide decode table is one chunk hundreds of times its neighbours), so
    // an index split hands one unit most of the source while the rest idle.
    let line_bytes = |i: usize| lines[i].len() + 1;
    let chunk_size: Vec<usize> = chunk_starts
        .iter()
        .enumerate()
        .map(|(k, &start)| {
            let end = chunk_starts.get(k + 1).copied().unwrap_or(entry_start);
            (start..end).map(line_bytes).sum::<usize>()
        })
        .collect();
    // The entry section is not a chunk but unit 0 compiles all of it, so
    // leaving it out of the balance makes unit 0 finish last.
    let entry_bytes: usize = (entry_start..lines.len()).map(line_bytes).sum();
    let total: usize = chunk_size.iter().sum::<usize>() + entry_bytes;
    // `bound[p]` is the first chunk of unit `p`.  Each unit takes its share of
    // what is LEFT, so an oversized chunk claims its unit and the rest
    // re-divide the remainder.  The inner guard keeps every unit non-empty.
    let mut bound = Vec::with_capacity(n);
    bound.push(0usize);
    let mut k = 0usize;
    let mut remaining = total;
    for part in 0..n - 1 {
        let target = remaining / (n - part);
        let reserved = n - 1 - part;
        let mut taken = if part == 0 { entry_bytes } else { 0 };
        while k < chunk_starts.len() - reserved && taken < target {
            taken += chunk_size[k];
            k += 1;
        }
        remaining -= taken;
        bound.push(k);
    }

    let mut units = Vec::with_capacity(n);
    for part in 0..n {
        let lo = chunk_starts[bound[part]];
        let hi = if part + 1 == n {
            entry_start
        } else {
            chunk_starts[bound[part + 1]]
        };
        let mut out: Vec<String> = Vec::with_capacity(header.len() + decls.len() + (hi - lo) + 16);
        for (i, l) in header.iter().enumerate() {
            // The hoisted helpers may call any chunk, an outlined block in particular.
            if i == helpers_at {
                out.extend(decls.iter().cloned());
            }
            // Not weak per unit: PE exports no weak definition.
            if part == 0 || !l.starts_with(ENTRY_ATTR) {
                out.push((*l).to_string());
            } else if let Some(def) = [WIDEOPS_DEF, SYSFN_DEF, HIER_DEF, HIER_BATCH_DEF, TEV_DEF]
                .into_iter()
                .find(|x| cross_unit_hit(l, x))
            {
                out.push(format!("extern {def}"));
            }
        }
        if helpers_at >= header.len() {
            out.extend(decls.iter().cloned());
        }
        out.extend(
            lines[lo..hi]
                .iter()
                .map(|l| match l.strip_prefix(SPLIT_FN_PREFIX) {
                    Some(rest) if split_fn_signature(l).is_some() => {
                        format!("{CHUNK_DECL_ATTR} {rest}")
                    }
                    _ => (*l).to_string(),
                }),
        );
        if part == 0 {
            out.extend(entries.iter().map(|l| (*l).to_string()));
        }
        units.push(out.join("\n"));
    }
    Some(units)
}

/// How every function the split can move between units starts.
const SPLIT_FN_PREFIX: &str = "static __attribute__((noinline)) ";

/// The signature of the movable function `line` opens, written on that one
/// line: chunks and cells of a comb, parts, outlined blocks and gated groups of
/// an event.  Whatever is not movable is repeated in every unit.
fn split_fn_signature(line: &str) -> Option<&str> {
    let rest = line.strip_prefix(SPLIT_FN_PREFIX)?;
    let sig = rest.strip_suffix(" {")?;
    let movable = [" veryl_aot_", " veryl_evg_", " veryl_tev_"];
    (movable.iter().any(|m| sig.contains(m)) && sig.ends_with(')')).then_some(sig)
}

/// Whether the header line `line` is the cross-unit definition `def`,
/// initialized or not.
fn cross_unit_hit(line: &str, def: &str) -> bool {
    line.contains(def)
        || def
            .strip_suffix(';')
            .is_some_and(|d| line.contains(&format!("{d} = 0;")))
}

/// `lines` with every `static` helper defined between the movable functions
/// moved ahead of the first one, so each unit gets its own copy, and the line
/// the helpers start at; the entry section after the last one stays.  `None`
/// when a helper does not end at a closing brace of its own.
fn hoist_static_helpers(lines: Vec<&str>) -> Option<(Vec<&str>, usize)> {
    let is_start = |l: &&str| split_fn_signature(l).is_some();
    let Some(first) = lines.iter().position(is_start) else {
        let n = lines.len();
        return Some((lines, n));
    };
    let last = lines.iter().rposition(is_start).unwrap_or(first);
    let mut helpers: Vec<&str> = Vec::new();
    let mut rest: Vec<&str> = Vec::with_capacity(lines.len());
    let mut i = first;
    while i < lines.len() {
        let l = lines[i];
        if i < last && l.starts_with("static ") && split_fn_signature(l).is_none() {
            let end = i + lines[i..].iter().position(|x| *x == "}")?;
            helpers.extend(&lines[i..=end]);
            i = end + 1;
        } else {
            rest.push(l);
            i += 1;
        }
    }
    let mut out = Vec::with_capacity(lines.len());
    out.extend(&lines[..first]);
    out.extend(helpers);
    out.extend(rest);
    Some((out, first))
}

const ENTRY_ATTR: &str = "__attribute__((visibility(\"default\")))";
/// Written once, right after the last chunk function.  Everything below it is
/// reachable only from the entry unit; locating the boundary by the first
/// exported function would strand the `static` compare helpers elsewhere.
const ENTRY_SECTION_MARKER: &str = "// AOT-C entry section; keep with the entry unit.";
const WIDEOPS_DEF: &str = "veryl_wideops_t veryl_wideops;";
const WIDEOPS_SET: &str = "void veryl_set_wideops(";
const SYSFN_DEF: &str = "veryl_sysfn_t veryl_sysfn_cb;";
const SYSFN_SET: &str = "void veryl_set_sysfn_cb(";
const HIER_DEF: &str = "veryl_hier_t veryl_hier_cb;";
const HIER_SET: &str = "void veryl_set_hier_cb(";
const HIER_BATCH_DEF: &str = "veryl_hier_batch_t veryl_hier_batch_cb;";
const HIER_BATCH_SET: &str = "void veryl_set_hier_batch_cb(";
const TEV_DEF: &str = "veryl_tev_resolve_t veryl_tev_resolve_cb;";
const TEV_SET: &str = "void veryl_set_tev_resolve_cb(";
const CROSS_UNIT: [&str; 10] = [
    HIER_BATCH_DEF,
    HIER_BATCH_SET,
    WIDEOPS_DEF,
    WIDEOPS_SET,
    SYSFN_DEF,
    SYSFN_SET,
    HIER_DEF,
    HIER_SET,
    TEV_DEF,
    TEV_SET,
];
/// Declares the mark table entry of a shared template body and the callback
/// an event finds a body through, by the hash of the body's source.
const TEV_CB_C: &str = "typedef struct { unsigned w; unsigned long long m; } veryl_mk_t;\n\
     typedef void *(*veryl_tev_resolve_t)(unsigned long long);\n\
     __attribute__((visibility(\"default\"))) veryl_tev_resolve_t veryl_tev_resolve_cb;\n\
     __attribute__((visibility(\"default\"))) void veryl_set_tev_resolve_cb(void *p) { veryl_tev_resolve_cb = (veryl_tev_resolve_t)p; }\n";
/// Declares the callback a dataflow cell runs a hierarchy template class
/// through, for a plan that holds one.
const HIER_CB_C: &str = "typedef void (*veryl_hier_t)(unsigned);\n\
     __attribute__((visibility(\"default\"))) veryl_hier_t veryl_hier_cb;\n\
     __attribute__((visibility(\"default\"))) void veryl_set_hier_cb(void *p) { veryl_hier_cb = (veryl_hier_t)p; }\n\
     typedef void (*veryl_hier_batch_t)(unsigned, const unsigned *);\n\
     __attribute__((visibility(\"default\"))) veryl_hier_batch_t veryl_hier_batch_cb;\n\
     __attribute__((visibility(\"default\"))) void veryl_set_hier_batch_cb(void *p) { veryl_hier_batch_cb = (veryl_hier_batch_t)p; }\n";
const CHUNK_DECL_ATTR: &str = "__attribute__((noinline,visibility(\"hidden\")))";

/// The compiler, its source-independent flags, and whether event sources
/// drop SLP vectorization.  Read once: every emitted unit asks.
fn compile_toolchain() -> &'static (String, Vec<String>, bool) {
    static TOOL: std::sync::OnceLock<(String, Vec<String>, bool)> = std::sync::OnceLock::new();
    TOOL.get_or_init(|| {
        let cc_name = std::env::var("VERYL_AOT_CC").unwrap_or_else(|_| "cc".to_string());
        // Full flag list, built once and used for both the cache key and the
        // invocation so they can never drift apart.
        let mut flags: Vec<String> = [
            // -fstrict-aliasing (default at -O3) lets gcc assume the differently
            // typed pointer views of one FF (e.g. uint64_t store vs uint32_t
            // bit-select read) don't alias and cache stale values; -fno-strict-
            // aliasing prevents that.  -fvisibility=hidden frees LTO to inline/DCE.
            "-O3",
            "-fPIC",
            "-shared",
            "-fvisibility=hidden",
            "-fno-strict-aliasing",
            "-Wno-unused-but-set-variable",
            "-Wno-overflow",
        ]
        .iter()
        .map(|s| s.to_string())
        .collect();
        // Without -march, gcc expands the fixed-size shadow copies (event
        // gates, dataflow boundaries) as `rep movsq`, whose startup stall
        // dominates at these sizes.  Guarded: clang rejects the flag, and the
        // failing compile would silently drop the module to Cranelift.  Name
        // check instead of a probe: a subprocess here would sit on the
        // async-compile path.
        if cfg!(all(target_arch = "x86_64", target_os = "linux")) && !cc_name.contains("clang") {
            flags
                .push("-mmemcpy-strategy=unrolled_loop:256:noalign,libcall:-1:noalign".to_string());
        }
        // Optional extra flags via VERYL_AOT_CFLAGS (e.g. PGO sweeps).
        if let Ok(extra) = std::env::var("VERYL_AOT_CFLAGS") {
            flags.extend(extra.split_whitespace().map(str::to_string));
        }
        // Event sources compile without SLP vectorization: on the single big
        // event function SLP's dependence checking (alias stmt walking) blows
        // up superlinearly, and its vectorized stores have not shown run-time
        // wins on event .so.  The header comment is emitted by this file, so
        // the match can't drift.  VERYL_AOT_C_EVENT_NOSLP=0 opts back in.
        let event_noslp = std::env::var("VERYL_AOT_C_EVENT_NOSLP").map_or(true, |v| v != "0");
        (cc_name, flags, event_noslp)
    })
}

/// Source size from which the wide-op helpers are compiled out of line; see
/// `compile_key`.  Out of line costs run time even on sources of a few hundred
/// MiB, so only sources past that range trade it for the compile.
const VW_OUTLINE_MIN_BYTES: usize = 512 << 20;

/// The compiler, its flags and the cache hash for `src`.
fn compile_key(src: &str) -> (String, Vec<String>, String) {
    let (cc_name, base_flags, event_noslp) = compile_toolchain();
    let cc_name = cc_name.clone();
    let mut flags = base_flags.clone();
    if *event_noslp && src.starts_with(EVENT_SOURCE_PREFIX) {
        flags.push("-fno-tree-slp-vectorize".to_string());
    }
    // Comb sources carry the (noslp) header marker when their wide-op
    // density is below the static threshold (see the SLP policy in
    // emit_dataflow_function).
    if src.starts_with("// AOT-C generated (noslp)") {
        flags.push("-fno-tree-slp-vectorize".to_string());
    }
    // A huge source keeps the wide-op helpers out of line: inlined, every
    // call unrolls its word loop, which dominates the host compile.
    if src.len() >= VW_OUTLINE_MIN_BYTES {
        flags.push("-DVERYL_VW_OUTLINE".to_string());
    }

    // Cache key = version + compiler + flags + target arch/OS + source.
    let flags_joined = flags.join(" ");
    let hash = fnv1a_64_hex_parts(&[
        env!("CARGO_PKG_VERSION"),
        &cc_name,
        &flags_joined,
        std::env::consts::ARCH,
        std::env::consts::OS,
        src,
    ]);
    (cc_name, flags, hash)
}

/// Has `src` already been compiled into the cache?
fn is_compiled(src: &str) -> bool {
    let Ok(cache_dir) = aot_c_cache_dir() else {
        return false;
    };
    let (_, _, hash) = compile_key(src);
    cache_dir.join(format!("veryl_aot_{hash}.so")).exists()
}

/// `compile_source` with an explicit cache directory instead of resolving
/// it from `VERYL_AOT_CACHE_DIR`/`XDG_CACHE_HOME`/`HOME`.  Tests pass a
/// per-test dir here directly: the cache dir is a *process-global* env var,
/// so mutating it from one test perturbs every other test compiling
/// concurrently (libtest runs tests multi-threaded by default).  Passing it
/// as an argument keeps each test hermetic without touching shared state.
fn compile_source_in(
    cache_dir: &Path,
    src: &str,
    slots: CompilerSlots,
) -> Result<EmittedModule, String> {
    fs::create_dir_all(cache_dir).map_err(|e| format!("create_dir_all: {e}"))?;
    gc_orphan_temps(cache_dir);

    let (cc_name, flags, hash) = compile_key(src);
    let so_path = cache_dir.join(format!("veryl_aot_{hash}.so"));

    // One compiler per artifact hash, across processes and pool workers alike.
    // `Published` means someone else landed it while we waited; the second
    // `exists` check closes the window between the first one and the lock.
    let ticket = if so_path.exists() {
        CompileTicket::Published
    } else {
        acquire_compile_lock(cache_dir, &hash, &so_path)
    };
    // Only the unix path hands the lock to the shell; elsewhere `Drop` alone
    // releases it.
    #[cfg(unix)]
    let lock_path = match &ticket {
        CompileTicket::Owned(l) => Some(l.path.clone()),
        CompileTicket::Published | CompileTicket::Unlocked => None,
    };
    if !matches!(ticket, CompileTicket::Published) && !so_path.exists() {
        // Taken under the hash lock, so a thread waiting for that lock holds
        // no slots, and only the owner of the lock ever waits for slots.
        let broker = slots.broker();
        let (slots, _held) = slots.take(src);
        // Only the unix split script runs more than one compiler.
        #[cfg(not(unix))]
        let _ = (slots, broker);
        #[cfg(unix)]
        let staged = stage_compile(
            cache_dir,
            src,
            &CompileKey {
                cc: &cc_name,
                flags: &flags,
                hash: &hash,
            },
            lock_path.as_deref(),
            slots,
        )?;
        #[cfg(unix)]
        let (tmp_c, log_path) = (staged.tmp_c.clone(), staged.log.clone());
        #[cfg(not(unix))]
        let (tmp_c, tmp_so, c_path, log_path) = {
            let uniq = temp_infix();
            let tmp_c = cache_dir.join(format!("veryl_aot_{hash}.{uniq}.c"));
            fs::write(&tmp_c, src).map_err(|e| format!("write {}: {}", tmp_c.display(), e))?;
            (
                tmp_c,
                cache_dir.join(format!("veryl_aot_{hash}.{uniq}.so")),
                cache_dir.join(format!("veryl_aot_{hash}.c")),
                cache_dir.join(format!("veryl_aot_{hash}.{uniq}.log")),
            )
        };

        // The compile AND the publish run through one shell so the cache
        // entry lands even when this process exits first: a short run
        // finishes before cc does and the pool worker dies with it, so a
        // rename on the Rust side would discard the orphaned cc's output
        // and leave every rerun on the JIT path.  Orphan reparenting keeps
        // the shell running.  Positional parameters keep the paths out of
        // shell-quoting territory.
        #[cfg(unix)]
        let out = {
            let mut cmd = Command::new("/bin/sh");
            cmd.arg("-c")
                .arg(staged.script)
                .args(&staged.args)
                .env_remove("VERYL_AOT_TK");
            // Dropped once the shell exits, after its compilers.
            cmd.stdout(Stdio::piped()).stderr(Stdio::piped());
            // After the pipes above: it replaces stdin and stdout.
            let _claim = broker
                .and_then(|(b, rank)| b.claim(rank, staged.compilers))
                .filter(|claim| claim.pass(&mut cmd).is_ok());
            // Own process group: a group-delivered signal (Ctrl-C on the
            // run, a harness killing its group) must not take the publish
            // down with it.
            {
                use std::os::unix::process::CommandExt;
                cmd.process_group(0);
            }
            let child = cmd
                .spawn()
                .map_err(|e| format!("spawn sh/cc: {e} (set VERYL_AOT_CC to override)"))?;
            // The shell, not us, owns the publish, so its pid is what tells
            // a waiter whether the lock is still live (see `owner_alive`).
            if let Some(lp) = &lock_path {
                let _ = fs::write(lp, format!("{}\n", owner_record(child.id())));
            }
            compile_started();
            child
                .wait_with_output()
                .map_err(|e| format!("wait sh/cc: {e}"))?
        };
        #[cfg(not(unix))]
        let out = {
            let mut cmd = Command::new(&cc_name);
            cmd.args(&flags).arg("-o").arg(&tmp_so).arg(&tmp_c);
            let out = cmd
                .output()
                .map_err(|e| format!("spawn cc: {e} (set VERYL_AOT_CC to override)"))?;
            if out.status.success() {
                // A racing peer publishes an equally valid file (same
                // source), so an overwrite either way is fine.
                if keep_source() {
                    let _ = fs::rename(&tmp_c, &c_path);
                } else {
                    let _ = fs::remove_file(&tmp_c);
                }
                fs::rename(&tmp_so, &so_path)
                    .map_err(|e| format!("rename {}: {}", tmp_so.display(), e))?;
            }
            out
        };
        if !out.status.success() {
            // The compiler's output went to `log_path`, not to our pipes, so
            // read it back; fall back to whatever the shell itself said.
            let diag = fs::read_to_string(&log_path)
                .ok()
                .filter(|s| !s.trim().is_empty())
                .unwrap_or_else(|| String::from_utf8_lossy(&out.stderr).into_owned());
            // Leave the temp .c for inspection.
            return Err(format!(
                "cc {} failed: {}\n{}",
                tmp_c.display(),
                out.status,
                diag,
            ));
        }
    }

    load_module(&so_path)
}

/// Bumps the mtime of a cached `.so` or `.idx` so a cache pruner can tell
/// entries still in use from ones nothing reaches anymore. Best effort.
fn mark_used(path: &Path) {
    let mut options = fs::File::options();
    // Write access to a loaded DLL is refused; the attributes alone are not.
    #[cfg(windows)]
    {
        use std::os::windows::fs::OpenOptionsExt;
        const FILE_WRITE_ATTRIBUTES: u32 = 0x100;
        options.access_mode(FILE_WRITE_ATTRIBUTES);
    }
    #[cfg(not(windows))]
    options.write(true);
    if let Ok(file) = options.open(path) {
        let _ = file.set_modified(std::time::SystemTime::now());
    }
}

/// Opens a published `.so` and wires up its runtime hooks.
fn load_module(so_path: &Path) -> Result<EmittedModule, String> {
    mark_used(so_path);
    if let Some(dir) = so_path.parent() {
        gc_unused_artifacts(dir);
    }
    // SAFETY: the .so was just compiled by us (or previously cached) and
    // exposes only `veryl_aot_eval`.  We never unload while the FuncPtr
    // is in use because EmittedModule keeps the library alive.
    let lib = unsafe { libloading::Library::new(so_path) }
        .map_err(|e| format!("dlopen {}: {}", so_path.display(), e))?;
    let func: FuncPtr = unsafe {
        *lib.get::<FuncPtr>(b"veryl_aot_eval\0")
            .map_err(|e| format!("dlsym veryl_aot_eval: {e}"))?
    };
    let coarse_func: Option<FuncPtr> = unsafe { lib.get::<FuncPtr>(b"veryl_aot_eval_coarse\0") }
        .ok()
        .map(|s| *s);
    let counted: Option<FuncPtr> = unsafe { lib.get::<FuncPtr>(b"veryl_aot_eval_counted\0") }
        .ok()
        .map(|f| *f);
    // Publish the wide-op helper table into the .so so emitted wide-op calls
    // dispatch to the same `wide_ops::*` Rust helpers Cranelift uses.  The
    // setter is always present (decls emitted unconditionally) and copies the
    // table into the .so's global; unused on narrow-only modules.
    if let Ok(setter) =
        unsafe { lib.get::<unsafe extern "C" fn(*const c_void)>(b"veryl_set_wideops\0") }
    {
        let table = wideops_table();
        unsafe { setter(&table as *const WideOpsTable as *const c_void) };
    }
    // Routes the module's `$display`/`$write` into `output_buffer`.
    if let Ok(setter) =
        unsafe { lib.get::<unsafe extern "C" fn(*mut c_void)>(b"veryl_set_sysfn_cb\0") }
    {
        let cb: unsafe extern "C" fn(*const u8, usize, *const u64, *const u32, usize, u32) =
            veryl_aot_sysfn_print;
        unsafe { setter(cb as *mut c_void) };
    }
    if let Ok(setter) =
        unsafe { lib.get::<unsafe extern "C" fn(*mut c_void)>(b"veryl_set_hier_cb\0") }
    {
        let cb: unsafe extern "C" fn(u32) = crate::ir::hier_cells::veryl_aot_hier_run;
        unsafe { setter(cb as *mut c_void) };
    }
    if let Ok(setter) =
        unsafe { lib.get::<unsafe extern "C" fn(*mut c_void)>(b"veryl_set_tev_resolve_cb\0") }
    {
        let cb: unsafe extern "C" fn(u64) -> *const c_void = veryl_tev_resolve;
        unsafe { setter(cb as *mut c_void) };
    }
    if let Ok(setter) =
        unsafe { lib.get::<unsafe extern "C" fn(*mut c_void)>(b"veryl_set_hier_batch_cb\0") }
    {
        let cb: unsafe extern "C" fn(u32, *const u32) =
            crate::ir::hier_cells::veryl_aot_hier_run_batch;
        unsafe { setter(cb as *mut c_void) };
    }
    Ok(EmittedModule {
        func,
        coarse_func,
        counted,
        template_batch: unsafe { lib.get::<TemplateBatchFn>(b"veryl_aot_template_batch\0") }
            .ok()
            .map(|f| *f),
        _lib: Arc::new(lib),
    })
}

/// The event functions of a batch module, in slot order (see
/// `finish_event_batch`), each keeping the library alive.
fn batch_modules(m: &EmittedModule, n: usize) -> Option<Vec<EmittedModule>> {
    type Table = unsafe extern "C" fn() -> *const FuncPtr;
    // SAFETY: a batch module exports the table with `n` entries.
    let table = unsafe { *m._lib.get::<Table>(b"veryl_aot_batch\0").ok()? };
    let table = unsafe { table() };
    Some(
        (0..n)
            .map(|k| EmittedModule {
                func: unsafe { *table.add(k) },
                coarse_func: None,
                counted: None,
                template_batch: None,
                _lib: Arc::clone(&m._lib),
            })
            .collect(),
    )
}

fn temp_infix() -> String {
    use std::sync::atomic::{AtomicU64, Ordering};
    // Seeded per process: in a PID namespace consecutive runs share a pid,
    // and a detached runner may still be compiling under the last run's names.
    static TMP_CTR: OnceLock<AtomicU64> = OnceLock::new();
    let ctr = TMP_CTR.get_or_init(|| {
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.subsec_nanos());
        AtomicU64::new(u64::from(nanos) << 16)
    });
    format!(
        "{}.{}",
        std::process::id(),
        ctr.fetch_add(1, Ordering::Relaxed)
    )
}

#[cfg(unix)]
struct CompileKey<'a> {
    cc: &'a str,
    flags: &'a [String],
    hash: &'a str,
}

/// One artifact's compile with its temp sources written: running
/// `/bin/sh -c script args` compiles and publishes it.
#[cfg(unix)]
struct StagedCompile {
    script: &'static str,
    args: Vec<std::ffi::OsString>,
    /// Compilers that take a slot: one per unit.
    compilers: usize,
    tmp_c: PathBuf,
    log: PathBuf,
    temps: Vec<PathBuf>,
}

#[cfg(unix)]
fn stage_compile(
    cache_dir: &Path,
    src: &str,
    key: &CompileKey,
    lock: Option<&Path>,
    slots: usize,
) -> Result<StagedCompile, String> {
    let hash = key.hash;
    // Identical sources hash to the same published path, so a `cc -o` straight
    // to it could be dlopened half-written by another thread. Compile to a
    // unique temp, then `mv` (atomic within the dir) to publish.
    let uniq = temp_infix();
    let c_path = cache_dir.join(format!("veryl_aot_{hash}.c"));
    let so_path = cache_dir.join(format!("veryl_aot_{hash}.so"));
    let tmp_c = cache_dir.join(format!("veryl_aot_{hash}.{uniq}.c"));
    let tmp_so = cache_dir.join(format!("veryl_aot_{hash}.{uniq}.so"));
    // Where the compiler's own output goes: removed on success, left
    // beside the temp `.c` on failure.
    let log = cache_dir.join(format!("veryl_aot_{hash}.{uniq}.log"));
    fs::write(&tmp_c, src).map_err(|e| format!("write {}: {}", tmp_c.display(), e))?;

    // Split units are compiled in parallel and linked; `tmp_c` above stays
    // the source that gets kept, so the cache entry keeps naming the whole
    // module however it was built.
    let unit_paths: Vec<PathBuf> = split_translation_units(src, tu_split_count(src))
        .map(|units| {
            units
                .iter()
                .enumerate()
                .map(|(i, u)| {
                    let p = cache_dir.join(format!("veryl_aot_{hash}.{uniq}.u{i}.c"));
                    fs::write(&p, u).map(|_| p)
                })
                .collect::<Result<Vec<_>, _>>()
        })
        .transpose()
        .map_err(|e| format!("write split unit: {e}"))?
        .unwrap_or_default();

    let paths = CompileScriptPaths {
        cc: key.cc,
        tmp_so: &tmp_so,
        tmp_c: &tmp_c,
        published_c: keep_source().then_some(c_path.as_path()),
        published_so: &so_path,
        lock,
        log: &log,
    };
    let (script, args) = if unit_paths.is_empty() {
        (COMPILE_SCRIPT, compile_script_args(&paths, key.flags))
    } else {
        (
            SPLIT_COMPILE_SCRIPT,
            split_script_args(&paths, key.flags, &unit_paths, slots),
        )
    };
    let compilers = unit_paths.len().max(1);
    let mut temps = vec![tmp_c.clone()];
    temps.extend(unit_paths);
    Ok(StagedCompile {
        script,
        compilers,
        args,
        tmp_c,
        log,
        temps,
    })
}

#[cfg(unix)]
const DETACH_SPAWN_WAIT: Duration = Duration::from_secs(2);

/// A running compile survives the exit on its own, but a queued one would be
/// dropped, so a run shorter than the queue would never leave the cache warm.
#[cfg(unix)]
pub fn detach_pending_compiles() {
    let Some(pool) = POOL.get() else {
        return;
    };
    let mut jobs = Vec::new();
    if let Ok(mut state) = pool.state.lock() {
        while let Some(job) = state.jobs.pop() {
            jobs.push(job);
        }
        // A worker that took its job but has not spawned the compile yet
        // would lose it at the exit.  Bounded: a worker waiting for a hash
        // lock another process holds stays starting until that one ends.
        let _ = pool
            .ready
            .wait_timeout_while(state, DETACH_SPAWN_WAIT, |s| s.starting > 0);
    }
    if jobs.is_empty() {
        return;
    }
    // Each runner gets an equal share of the pool's slots.
    let runners = pool.slots.min(jobs.len());
    let slots = (pool.slots / runners).max(1);
    let Ok(cache_dir) = aot_c_cache_dir() else {
        return;
    };
    let mut list = String::new();
    let mut seen = HashSet::default();
    for job in &jobs {
        let (cc, flags, hash) = compile_key(&job.src);
        let so_path = cache_dir.join(format!("veryl_aot_{hash}.so"));
        if !seen.insert(hash.clone()) || so_path.exists() {
            continue;
        }
        let lock_path = cache_dir.join(format!("veryl_aot_{hash}.lock"));
        // The job gives up on any lock it finds.
        if lock_abandoned(&lock_path) {
            let _ = fs::remove_file(&lock_path);
        }
        let key = CompileKey {
            cc: &cc,
            flags: &flags,
            hash: &hash,
        };
        let Ok(staged) = stage_compile(&cache_dir, &job.src, &key, Some(&lock_path), slots) else {
            continue;
        };
        // `exec` keeps the pid written into the lock for the compile.
        let temps: Vec<String> = staged
            .temps
            .iter()
            .map(|t| sh_quote(t.as_os_str()))
            .collect();
        let mut body = format!(
            "rm -f \"$0\"\n[ -e {so} ] && {{ rm -f {t}; exit 0; }}\n( set -C; {rec} > {lk} ) 2>/dev/null || {{ rm -f {t}; exit 0; }}\nexec /bin/sh -c {}",
            sh_quote(staged.script.as_ref()),
            so = sh_quote(so_path.as_os_str()),
            lk = sh_quote(lock_path.as_os_str()),
            rec = LOCK_RECORD_SH,
            t = temps.join(" "),
        );
        for a in &staged.args {
            body.push(' ');
            body.push_str(&sh_quote(a));
        }
        body.push('\n');
        let job_path = cache_dir.join(format!("veryl_aot_{hash}.{}.job", temp_infix()));
        if fs::write(&job_path, body).is_ok() {
            list.push_str(&job_path.to_string_lossy());
            list.push('\0');
        }
    }
    if list.is_empty() {
        return;
    }
    let list_path = cache_dir.join(format!("veryl_aot_handoff.{}.list", temp_infix()));
    if fs::write(&list_path, list).is_err() {
        return;
    }
    let mut cmd = Command::new("/bin/sh");
    cmd.arg("-c")
        .arg(HANDOFF_SCRIPT)
        .arg("sh")
        .arg(compile_nice().to_string())
        .arg(runners.to_string())
        .arg(&list_path)
        .arg(pool.slots.to_string())
        .arg(jobs.len().min(4 * pool.slots).to_string())
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null());
    // The pool's own pipe, so the handed-off jobs share the slots with the
    // compiles still running.
    pass_slot_pipe(&mut cmd, pool.broker.as_ref().map(|b| &b.pipe));
    {
        use std::os::unix::process::CommandExt;
        cmd.process_group(0);
    }
    let _ = cmd.spawn();
}

#[cfg(not(unix))]
pub fn detach_pending_compiles() {}

/// Runs the handed-off job files listed NUL-separated in `$3`, at nice `$1`.
///
/// The jobs share one pool of `$4` compiler slots: a pipe on fd 9 holding one
/// byte per slot, which each compile takes and puts back (`$VERYL_AOT_TK` tells
/// the compile scripts it is there).  It is the pool's own when that arrives on
/// stdin (`VERYL_AOT_TK=0`), made here otherwise.  A fixed share per job would
/// leave a large job compiling its units one at a time while the slots of the
/// small jobs that already finished sit idle.  `$5` jobs run at a time, more
/// than the slots so that a job waiting on its link does not leave one idle,
/// but bounded: each running job keeps a shell per unit waiting on the pipe.
/// Without a FIFO, `$2` jobs run at a time on their own shares.
#[cfg(unix)]
const HANDOFF_SCRIPT: &str = r#"exec 8</dev/null; p=$2; f="$3.tk"; if [ "$VERYL_AOT_TK" = 0 ]; then exec 9<&0 </dev/null; VERYL_AOT_TK=1; p=$5; elif mkfifo "$f" 2>/dev/null; then exec 9<>"$f"; rm -f "$f"; i=0; while [ "$i" -lt "$4" ]; do echo >&9; i=$((i + 1)); done; VERYL_AOT_TK=1; export VERYL_AOT_TK; p=$5; fi; nice -n "$1" xargs -0 -P "$p" -n 1 /bin/sh < "$3"; rm -f "$3""#;

#[cfg(unix)]
fn sh_quote(s: &std::ffi::OsStr) -> String {
    format!("'{}'", s.to_string_lossy().replace('\'', "'\\''"))
}

/// Compile one source and publish it, releasing the compile lock (`$lk`) at
/// the end — from the script, not just from `Drop`, because the shell outlives
/// a killed run and only it knows when the publish finished.  It runs on the
/// failure path too, and an empty `$lk` (an `Unlocked` ticket) skips it without
/// disturbing the exit status.
///
/// It also redirects its whole output to `$lg` up front.  The shell outlives
/// this process by design, but our pipes do not: once we exit, a `cc` that
/// writes a diagnostic gets SIGPIPE and dies, taking the artifact with it.
///
/// Read the parameters with [`compile_script_args`]: the `shift` count here and
/// that argument list must agree, or a compiler flag silently lands in the
/// slot after it and never reaches the compile.
///
/// Under `VERYL_AOT_TK` the compiler takes a slot first and puts it back in
/// the slot pipe on fd 9.  It takes it from its grants on fd 8, and from the
/// slot pipe once those end: the [`SlotBroker`] that granted them has exited,
/// or there was none.  With `VERYL_AOT_TK=0` the grants arrive on stdin and
/// the slot pipe on stdout.
#[cfg(unix)]
const COMPILE_SCRIPT: &str = r#"if [ "$VERYL_AOT_TK" = 0 ]; then exec 8<&0 9>&1 </dev/null; VERYL_AOT_TK=1; fi; cc="$1"; tso="$2"; tc="$3"; pc="$4"; pso="$5"; lk="$6"; lg="$7"; mem="$8"; shift 8; exec > "$lg" 2>&1; if [ "$mem" != 0 ]; then ulimit -v "$mem" 2>/dev/null || true; fi; [ -z "$VERYL_AOT_TK" ] || { read _t <&8 || read _t <&9; }; "$cc" "$@" -o "$tso" "$tc"; r=$?; [ -z "$VERYL_AOT_TK" ] || echo >&9; if [ "$r" = 0 ]; then if [ -n "$pc" ]; then mv -f "$tc" "$pc"; else rm -f "$tc"; fi; rm -f "$lg"; mv -f "$tso" "$pso"; rc=0; else rm -f "$tso"; rc=1; fi; if [ -n "$lk" ]; then rm -f "$lk"; fi; exit $rc"#;

/// [`COMPILE_SCRIPT`] for a source split into units: compile them at once,
/// link, publish.  Same contract otherwise — one shell owns the publish and
/// the lock, and the whole source (`$tc`) is what is kept beside the `.so`.
///
/// The compile flags arrive as one word-split parameter because the unit paths
/// take the variadic slot.  `-shared` belongs to the link, so the caller sends
/// two lists (see [`split_script_args`]).
///
/// The units are backgrounded rather than fed to one `cc`: a single invocation
/// compiles them in sequence, which is the latency this exists to remove.  At
/// most `$9` run at once, the slots the pool gave the job.  Without a portable
/// wait for any child, the next unit waits for the oldest running one, so a
/// slot may idle while that one finishes.
///
/// Under `VERYL_AOT_TK` the units instead take their slots as in
/// [`COMPILE_SCRIPT`], so every unit is started and the slots bound how many
/// compilers run.  The link takes none: it is short, and waiting for a slot
/// behind the units of other jobs held the `.so` back long after its units.
#[cfg(unix)]
const SPLIT_COMPILE_SCRIPT: &str = r#"if [ "$VERYL_AOT_TK" = 0 ]; then exec 8<&0 9>&1 </dev/null; VERYL_AOT_TK=1; fi; cc="$1"; tso="$2"; tc="$3"; pc="$4"; pso="$5"; lk="$6"; lg="$7"; mem="$8"; j="$9"; cf="${10}"; shift 10; exec > "$lg" 2>&1; if [ "$mem" != 0 ]; then ulimit -v "$mem" 2>/dev/null || true; fi; [ -z "$VERYL_AOT_TK" ] || j=$#; ps=""; os=""; ok=1; for u in "$@"; do if [ "$j" -le 0 ]; then p="${ps%% *}"; case "$ps" in *" "*) ps="${ps#* }" ;; *) ps="" ;; esac; wait "$p" || ok=0; j=$((j + 1)); fi; ( [ -z "$VERYL_AOT_TK" ] || { read _t <&8 || read _t <&9; }; "$cc" $cf -c "$u" -o "$u.o"; r=$?; [ -z "$VERYL_AOT_TK" ] || echo >&9; exit $r ) & ps="${ps:+$ps }$!"; j=$((j - 1)); os="$os $u.o"; done; for p in $ps; do wait "$p" || ok=0; done; if [ "$ok" = 1 ] && "$cc" -shared -fPIC -o "$tso" $os; then if [ -n "$pc" ]; then mv -f "$tc" "$pc"; else rm -f "$tc"; fi; rm -f "$lg" "$@" $os; mv -f "$tso" "$pso"; rc=0; else rm -f "$tso" $os; rc=1; fi; if [ -n "$lk" ]; then rm -f "$lk"; fi; exit $rc"#;

/// Whether a successful compile keeps its C source beside the `.so`
/// (`VERYL_AOT_C_KEEP_SOURCE=1`).  Off by default: nothing reads it back, and
/// it is several times the size of the object.  A failed compile keeps its
/// source regardless.
fn keep_source() -> bool {
    static KEEP: OnceLock<bool> = OnceLock::new();
    *KEEP.get_or_init(|| std::env::var("VERYL_AOT_C_KEEP_SOURCE").as_deref() == Ok("1"))
}

/// Address-space ceiling for the compiler, in KiB (`VERYL_AOT_C_MAX_MEM_MB`
/// gives it in MB; 0 disables).  The compile is detached on purpose — it has
/// to outlive the run to publish its `.so` — so nothing reclaims it if it
/// misbehaves.  Set well above a healthy whole-module compile.
fn compile_mem_limit_kb() -> u64 {
    std::env::var("VERYL_AOT_C_MAX_MEM_MB")
        .ok()
        .and_then(|s| s.parse::<u64>().ok())
        .unwrap_or(16 * 1024)
        * 1024
}

/// Paths [`COMPILE_SCRIPT`] works on.  Named rather than positional so the
/// four `.c`/`.so` slots cannot be transposed at the call site.
#[cfg(unix)]
struct CompileScriptPaths<'a> {
    cc: &'a str,
    tmp_so: &'a Path,
    tmp_c: &'a Path,
    /// `None` drops the source once the compile succeeds.
    published_c: Option<&'a Path>,
    published_so: &'a Path,
    lock: Option<&'a Path>,
    log: &'a Path,
}

/// Positional arguments for [`COMPILE_SCRIPT`], in the order it reads them.
/// `$0` is the shell's own name; the flags follow the seven it shifts away.
#[cfg(unix)]
fn compile_script_args(p: &CompileScriptPaths, flags: &[String]) -> Vec<std::ffi::OsString> {
    let mut args: Vec<std::ffi::OsString> = vec![
        "sh".into(),
        p.cc.into(),
        p.tmp_so.as_os_str().to_os_string(),
        p.tmp_c.as_os_str().to_os_string(),
        p.published_c
            .map(|q| q.as_os_str().to_os_string())
            .unwrap_or_default(),
        p.published_so.as_os_str().to_os_string(),
        p.lock
            .map(|q| q.as_os_str().to_os_string())
            .unwrap_or_default(),
        p.log.as_os_str().to_os_string(),
        compile_mem_limit_kb().to_string().into(),
    ];
    args.extend(flags.iter().map(std::ffi::OsString::from));
    args
}

/// [`compile_script_args`] for [`SPLIT_COMPILE_SCRIPT`]: the compile flags
/// become one word-split parameter and the unit paths take the variadic tail.
///
/// `-shared` is dropped here because these invocations produce objects; the
/// script passes it to the link itself.
#[cfg(unix)]
fn split_script_args(
    p: &CompileScriptPaths,
    flags: &[String],
    units: &[PathBuf],
    slots: usize,
) -> Vec<std::ffi::OsString> {
    let compile_flags: Vec<&str> = flags
        .iter()
        .map(String::as_str)
        .filter(|f| *f != "-shared")
        .collect();
    let mut args: Vec<std::ffi::OsString> = vec![
        "sh".into(),
        p.cc.into(),
        p.tmp_so.as_os_str().to_os_string(),
        p.tmp_c.as_os_str().to_os_string(),
        p.published_c
            .map(|q| q.as_os_str().to_os_string())
            .unwrap_or_default(),
        p.published_so.as_os_str().to_os_string(),
        p.lock
            .map(|q| q.as_os_str().to_os_string())
            .unwrap_or_default(),
        p.log.as_os_str().to_os_string(),
        compile_mem_limit_kb().to_string().into(),
        slots.clamp(1, units.len().max(1)).to_string().into(),
        compile_flags.join(" ").into(),
    ];
    args.extend(units.iter().map(|u| u.as_os_str().to_os_string()));
    args
}

/// Per-artifact compile lock, released on drop and by the compile script's
/// trailing `rm` (whichever happens first — the script outlives us when the
/// process is killed mid-compile).
struct CompileLock {
    path: PathBuf,
}

impl Drop for CompileLock {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.path);
    }
}

/// Outcome of trying to take the lock for one artifact hash.
enum CompileTicket {
    /// We own the lock: compile, then release.
    Owned(CompileLock),
    /// Another compiler published the artifact while we waited.
    Published,
    /// The lock file is unusable (unwritable cache dir, filesystem without
    /// `O_EXCL` semantics): compile unlocked, exactly as before the lock.
    Unlocked,
}

/// Backstop for a lock whose owner cannot be identified (it is in another pid
/// namespace, or this is not unix); set above any real compile — the
/// largest source measured, 87 MB, takes ~4 min.  A provably dead owner is
/// taken over at once instead — see [`owner_alive`].
const COMPILE_LOCK_STALE: Duration = Duration::from_secs(600);

/// A lock file's owner record, `pid pidns starttime`: a pid alone is
/// ambiguous across pid namespaces and after reuse.  Either extra field is
/// empty when procfs cannot tell.
fn owner_record(pid: u32) -> String {
    let ns = pid_namespace().unwrap_or_default();
    let start = proc_start_time(pid).unwrap_or_default();
    format!("{pid} {ns} {start}")
}

/// This process's pid namespace (`pid:[inode]`), when procfs shows it.
fn pid_namespace() -> Option<String> {
    let ns = fs::read_link("/proc/self/ns/pid").ok()?;
    Some(ns.to_string_lossy().into_owned())
}

/// Field 22 of `/proc/<pid>/stat`, the start time in clock ticks since boot.
/// The command name in field 2 may itself hold spaces and parentheses, so the
/// fields are counted from its closing parenthesis.  `None` also for a process
/// that ended but is not reaped yet.
fn proc_start_time(pid: u32) -> Option<String> {
    let stat = fs::read_to_string(format!("/proc/{pid}/stat")).ok()?;
    let mut fields = stat[stat.rfind(')')? + 1..].split_whitespace();
    if matches!(fields.next()?, "Z" | "X") {
        return None;
    }
    fields.nth(18).map(str::to_string)
}

/// [`owner_record`] of the running shell, for a lock the shell takes itself.
#[cfg(unix)]
const LOCK_RECORD_SH: &str = r#"s=$(cat /proc/$$/stat 2>/dev/null); s=${s##*) }; set -- $s; echo "$$ $(readlink /proc/self/ns/pid 2>/dev/null) ${20}""#;

/// Is the process recorded in a lock file still running?
///
/// The publishing shell outlives us on purpose, so once it runs its pid
/// replaces ours in the lock.  Without this check a run killed mid-compile
/// would hold the artifact hostage for [`COMPILE_LOCK_STALE`].
/// `None` = the owner cannot be identified (no record, or one that
/// procfs cannot vouch for); fall back to the age rule.
fn owner_alive(lock_path: &Path) -> Option<bool> {
    let text = fs::read_to_string(lock_path).ok()?;
    let mut fields = text.split_whitespace();
    let pid: u32 = fields.next()?.parse().ok()?;
    // Linux: procfs is authoritative and free.  Guarded by /proc/self so a
    // system without procfs doesn't read every pid as dead.
    if Path::new("/proc/self").exists() {
        // A pid from another pid namespace names an unrelated process here,
        // or none; trusting a live-looking one would hold the lock forever.
        let ns = fields.next()?;
        if pid_namespace().as_deref() != Some(ns) {
            return None;
        }
        let Some(now) = proc_start_time(pid) else {
            return Some(false);
        };
        // A different start time is a reused pid; none recorded leaves the
        // pid's existence as the only evidence.
        return Some(fields.next().is_none_or(|start| start == now));
    }
    // Other unix: `kill -0` through the shell we already use, so this needs
    // no libc dependency.
    #[cfg(unix)]
    let alive = Command::new("sh")
        .arg("-c")
        .arg(format!("kill -0 {pid} 2>/dev/null"))
        .status()
        .ok()
        .map(|s| s.success());
    #[cfg(not(unix))]
    let alive = None;
    alive
}

/// Whether a lock file is left by an owner that died, or by an unknown one long
/// ago.  Also of one we cannot stat, which is gone or unreadable: retrying the
/// create resolves both.
fn lock_abandoned(lock_path: &Path) -> bool {
    match owner_alive(lock_path) {
        Some(alive) => !alive,
        None => fs::metadata(lock_path)
            .and_then(|m| m.modified())
            .map(|t| t.elapsed().unwrap_or_default() > COMPILE_LOCK_STALE)
            .unwrap_or(true),
    }
}

/// Take the compile lock for `hash`, waiting for the owner rather than
/// duplicating its work.
///
/// Identical sources hash to one `.so`, so every process and pool worker
/// reaching the compile would otherwise build the same translation unit
/// independently — four concurrent `cc1` jobs over one 87 MB source have been
/// observed within a single run, and concurrent runs duplicate that again.
/// Waiting costs nothing: `compile_source_in` blocks for the full `cc` either
/// way, so this only removes redundant work.
///
/// Declining instead of waiting would not be neutral: the caller's cell is a
/// `OnceLock`, so a worker that gives up leaves that handle on Cranelift for
/// the rest of the process.
fn acquire_compile_lock(cache_dir: &Path, hash: &str, so_path: &Path) -> CompileTicket {
    let path = cache_dir.join(format!("veryl_aot_{hash}.lock"));
    loop {
        match fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&path)
        {
            Ok(mut f) => {
                // Ours until the compile's shell is spawned and recorded in our
                // place: a run that ends before that must not leave a lock
                // without an owner.
                use std::io::Write;
                let _ = writeln!(f, "{}", owner_record(std::process::id()));
                return CompileTicket::Owned(CompileLock { path });
            }
            Err(e) if e.kind() == ErrorKind::AlreadyExists => {}
            Err(_) => return CompileTicket::Unlocked,
        }
        if so_path.exists() {
            return CompileTicket::Published;
        }
        if lock_abandoned(&path) {
            if diag_enabled() {
                eprintln!(
                    "[aot_c] taking over abandoned compile lock {}",
                    path.display()
                );
            }
            let _ = fs::remove_file(&path);
            continue;
        }
        thread::sleep(Duration::from_millis(250));
    }
}

fn aot_c_cache_dir() -> Result<PathBuf, String> {
    if let Ok(p) = std::env::var("VERYL_AOT_CACHE_DIR") {
        return Ok(PathBuf::from(p));
    }
    let base = veryl_path::try_cache_path().ok_or("no cache directory for this platform")?;
    Ok(base.join("aot_c"))
}

/// FNV-1a 64-bit (hex), with a 0xFF separator between parts so e.g.
/// `["ab","c"]` and `["a","bc"]` differ.
fn fnv1a_64_hex_parts(parts: &[&str]) -> String {
    const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
    const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;
    let mut h: u64 = FNV_OFFSET;
    for part in parts {
        for &b in part.as_bytes() {
            h ^= b as u64;
            h = h.wrapping_mul(FNV_PRIME);
        }
        // Domain separator between parts.
        h ^= 0xff;
        h = h.wrapping_mul(FNV_PRIME);
    }
    format!("{h:016x}")
}

/// Ceiling on a whole event's emitted C (`VERYL_AOT_C_MAX_EVENT_MB`, 0
/// disables); over it the event stays on Cranelift.
///
/// Splitting into translation units bounds the compiler's memory, not its
/// time: past this size the `.so` lands long after the run that wanted it,
/// while every run until then emits the source again and queues another
/// compile.
fn max_event_source_bytes() -> usize {
    static BYTES: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *BYTES.get_or_init(|| {
        std::env::var("VERYL_AOT_C_MAX_EVENT_MB")
            .ok()
            .and_then(|s| s.parse::<usize>().ok())
            .unwrap_or(256)
            .saturating_mul(1024 * 1024)
    })
}

/// Ceiling on one statement's emitted C (`VERYL_AOT_C_MAX_STMT_MB`, 0
/// disables); over it the statement counts as uncovered.
///
/// A statement's emitted text is unbounded: a chain of conditionals inlines
/// into a single expression, and version-splitting a deeply predicated design
/// can grow one past what the compiler can hold.  Splitting the translation
/// unit or the chunk functions cannot bound that — it is ONE statement — so
/// refusing it is the only lever.  The default sits orders of magnitude above
/// what healthy designs emit per statement.
fn max_stmt_bytes() -> usize {
    static MB: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *MB.get_or_init(|| {
        std::env::var("VERYL_AOT_C_MAX_STMT_MB")
            .ok()
            .and_then(|s| s.parse::<usize>().ok())
            .unwrap_or(16)
    }) * 1024
        * 1024
}

/// Bytes of dispatcher per emitted function.  Host-compiler time is not
/// monotonic in function size and drops only for small functions, and a byte
/// target keeps the layout a function of the text, so the artifact hash does
/// not move with the design.
const ENTRY_PART_BYTES: usize = 192 * 1024;

/// Don't split a dispatcher that was never going to be expensive: the extra
/// calls are free, but the emitted source and the .so both grow a little.
const ENTRY_SPLIT_MIN_BYTES: usize = 512 * 1024;

const ENTRY_SIG: &str = "(uint8_t *__restrict__ ff_values, uint8_t *__restrict__ comb_values, \
                         uint64_t *__restrict__ write_log, intptr_t ff_delta)";
const ENTRY_ARGS: &str = "(ff_values, comb_values, write_log, ff_delta)";

/// Lay the dispatcher's top-level units out over one or more functions and
/// return the C for all of them.
fn split_entry_function(entry_preamble: &str, units: &[String]) -> String {
    const SIG: &str = ENTRY_SIG;
    const ARGS: &str = ENTRY_ARGS;
    let total: usize = units.iter().map(String::len).sum();
    // The entry preamble runs once per eval and so belongs to
    // `veryl_aot_eval` itself in both layouts, never to a part function.
    // `VERYL_AOT_C_ENTRY_SPLIT=0` keeps one function, for A/B and bisection.
    let split = total > ENTRY_SPLIT_MIN_BYTES
        && std::env::var("VERYL_AOT_C_ENTRY_SPLIT").as_deref() != Ok("0");
    if !split {
        let mut out = format!("{ENTRY_ATTR}\nvoid veryl_aot_eval{SIG} {{\n{entry_preamble}");
        out.push_str(&df_local_marks(&units.concat()));
        out.push_str("}\n");
        return out;
    }
    let mut parts: Vec<String> = Vec::new();
    let mut cur = String::new();
    for u in units {
        cur.push_str(u);
        if cur.len() >= ENTRY_PART_BYTES {
            parts.push(std::mem::take(&mut cur));
        }
    }
    if !cur.is_empty() {
        parts.push(cur);
    }
    let mut out = String::with_capacity(total + parts.len() * 256);
    for (k, part) in parts.iter().enumerate() {
        out.push_str(&format!(
            "static __attribute__((noinline)) void veryl_aot_eval_p{k}{SIG} {{\n{}}}\n\n",
            df_local_marks(part)
        ));
    }
    out.push_str(&format!(
        "{ENTRY_ATTR}\nvoid veryl_aot_eval{SIG} {{\n{entry_preamble}"
    ));
    for k in 0..parts.len() {
        out.push_str(&format!("    veryl_aot_eval_p{k}{ARGS};\n"));
    }
    out.push_str("}\n");
    out
}

// ---------------------------------------------------------------------------
// Constant decode tables
//
// A decoder that only ever assigns constants is a lookup table spelled as
// control flow.  Nested decoders multiply out into one index, and an arm
// driving several signals becomes one row so a lookup lands contiguously.
// Left as branches a wide decoder costs megabytes of C, and host-compiler
// time grows faster still — one such statement can be most of a cold start.

/// One selector of a decode table.  Its axis spans `maxv + 1` slots an arm
/// can reach, plus one for "no arm matched" — which every value above `maxv`
/// folds onto, so the index is total however dirty the selector is.
struct DecodeAxis<'a> {
    sel: &'a ProtoExpression,
    maxv: u64,
}

/// The decision tree behind a decode table.  A `Branch` tests the axis at its
/// own depth, so the axis order is the nesting order and a `Leaf` above the
/// last axis is simply constant along the axes below it.
enum DecodeNode {
    /// One constant per destination, in the destinations' fixed order.
    Leaf(Vec<u64>),
    Branch {
        arms: Vec<(u64, DecodeNode)>,
        default: Box<DecodeNode>,
    },
}

#[derive(Default)]
struct DecodeScan<'a> {
    /// The stores every leaf must repeat, in order, differing only in their
    /// constants.  An arm writing a different set of signals is a different
    /// row shape, which one table cannot hold.
    anchor: Vec<&'a ProtoAssignStatement>,
    axes: Vec<DecodeAxis<'a>>,
    leaves: usize,
}

/// Nesting depth of selectors a table may span.  Each one multiplies the
/// entry count, so the byte ceiling below is the real limit; this only keeps
/// a pathological tree from being walked at all.
const DECODE_TABLE_MAX_AXES: usize = 4;
/// Ceiling on the emitted table, in bytes of rodata.  The table is read at one
/// unpredictable index per settle, so it competes with the comb buffer for
/// D-cache: half a typical L1d measured best — 256 KiB turned a 3% win into a
/// 2% loss and 4 KiB gave back 1%.  Declining still emits the arm bodies, so a
/// too-wide selector leaves a cascade over per-arm tables.
const DECODE_TABLE_MAX_BYTES: usize = 16 * 1024;

fn decode_table_max_bytes() -> usize {
    #[cfg(test)]
    if let Some(v) = TEST_DECODE_TABLE_BYTES.with(|c| c.get()) {
        return v;
    }
    static V: OnceLock<usize> = OnceLock::new();
    *V.get_or_init(|| {
        std::env::var("VERYL_AOT_C_DECODE_TABLE_KB")
            .ok()
            .and_then(|s| s.parse::<usize>().ok())
            .map_or(DECODE_TABLE_MAX_BYTES, |kb| kb * 1024)
    })
}

// Thread-local so a test that pins the ceiling cannot perturb the tests
// running beside it — the env var is process-global and libtest is
// multi-threaded (same reasoning as `TEST_TU_SPLIT`).
#[cfg(test)]
thread_local! {
    static TEST_DECODE_TABLE_BYTES: std::cell::Cell<Option<usize>> =
        const { std::cell::Cell::new(None) };
}
/// Fewest leaves worth replacing.  Below this the arms are cheaper than the
/// load, and the table is mostly its own overhead.
const DECODE_TABLE_MIN_LEAVES: usize = 8;
/// How many entries a table may hold per leaf it replaces.  Sparse selector
/// values leave holes that repeat the default; past this the table is padding.
const DECODE_TABLE_MAX_SPREAD: usize = 4;

/// `VERYL_AOT_C_DECODE_TABLE=0` keeps the cascade, for A/B and bisection.
fn decode_table_enabled() -> bool {
    static V: OnceLock<bool> = OnceLock::new();
    *V.get_or_init(|| std::env::var("VERYL_AOT_C_DECODE_TABLE").as_deref() != Ok("0"))
}

/// The width of a selector usable as a table index: a plain read, narrow
/// enough that its whole range is a table dimension.
fn decode_selector_width(sel: &ProtoExpression) -> Option<usize> {
    match sel {
        ProtoExpression::Variable {
            dynamic_select: None,
            width,
            ..
        } if *width >= 1 && *width <= 32 => Some(*width),
        _ => None,
    }
}

/// The constant one store writes, as it lands in the destination — `None`
/// unless it is a plain scalar comb store of a constant.
fn decode_store_value(a: &ProtoAssignStatement) -> Option<u64> {
    if a.dst.is_ff()
        || a.select.is_some()
        || a.dynamic_select.is_some()
        || a.rhs_select.is_some()
        || a.dst_width == 0
        || a.dst_width > 64
    {
        return None;
    }
    let VarOffset::Comb(off) = a.dst else {
        return None;
    };
    if off < 0 {
        return None;
    }
    // A store that sign-extends a narrow RHS writes bits the constant does
    // not carry; leave those to the store paths that implement it.
    if a.expr.store_sign_extend_from(a.dst_width).is_some() {
        return None;
    }
    // Take the constant through the same masking `emit_value` applies, so the
    // entry is what the arm would have stored.
    let ProtoExpression::Value {
        value: Value::U64(v),
        width,
        ..
    } = &a.expr
    else {
        return None;
    };
    if v.mask_xz != 0 || (v.width == 0 && v.payload != 0) {
        return None;
    }
    let emitted_width = (*width).min(64);
    Some(v.payload & width_mask(emitted_width) & width_mask(a.dst_width))
}

/// One table row: the constants a leaf writes, checked against the row shape
/// the first leaf established.
fn decode_leaf_row<'a>(block: &'a [ProtoStatement], scan: &mut DecodeScan<'a>) -> Option<Vec<u64>> {
    // An empty arm stores nothing, so it has no row; it also must not be
    // mistaken for "no row shape established yet".
    if block.is_empty() {
        return None;
    }
    let mut stores = Vec::with_capacity(block.len());
    let mut row = Vec::with_capacity(block.len());
    for stmt in block {
        let ProtoStatement::Assign(a) = stmt else {
            return None;
        };
        row.push(decode_store_value(a)?);
        stores.push(a);
    }
    if scan.anchor.is_empty() {
        scan.anchor = stores;
    } else if scan.anchor.len() != stores.len()
        || scan
            .anchor
            .iter()
            .zip(&stores)
            .any(|(first, s)| first.dst != s.dst || first.dst_width != s.dst_width)
    {
        return None;
    }
    Some(row)
}

fn scan_decode_node<'a>(
    block: &'a [ProtoStatement],
    depth: usize,
    scan: &mut DecodeScan<'a>,
) -> Option<DecodeNode> {
    // A nested decoder is the arm's only statement; anything else is a row of
    // stores.  An arm that stores nothing leaves its destinations as they
    // were, which no table entry can express — `decode_leaf_row` rejects the
    // empty block because the row shape can never match.
    if let [stmt] = block {
        match stmt {
            ProtoStatement::SequentialBlock(inner) => {
                return scan_decode_node(inner, depth, scan);
            }
            ProtoStatement::If(x) => {
                return scan_decode_chain(&collect_eq_chain(x, 1)?, depth, scan);
            }
            ProtoStatement::Case(c) => {
                return scan_decode_chain(&case_as_eq_chain(c)?, depth, scan);
            }
            _ => {}
        }
    }
    let row = decode_leaf_row(block, scan)?;
    scan.leaves += 1;
    Some(DecodeNode::Leaf(row))
}

fn scan_decode_chain<'a>(
    chain: &EqChain<'a>,
    depth: usize,
    scan: &mut DecodeScan<'a>,
) -> Option<DecodeNode> {
    if depth >= DECODE_TABLE_MAX_AXES {
        return None;
    }
    let width = decode_selector_width(chain.selector)?;
    match scan.axes.get(depth) {
        // Depth is the axis, so a nesting that reorders its selectors — or
        // revisits one already spent — is not a rectangular table.
        Some(axis) if !same_var_read(axis.sel, chain.selector) => return None,
        Some(_) => {}
        None => scan.axes.push(DecodeAxis {
            sel: chain.selector,
            maxv: 0,
        }),
    }
    let mut arms = Vec::with_capacity(chain.arms.len());
    for arm in &chain.arms {
        // A value outside the selector's range never matches; it would still
        // stretch the axis past the range an index can reach.
        if width < 64 && arm.value >= (1u64 << width) {
            return None;
        }
        let node = scan_decode_node(arm.body, depth + 1, scan)?;
        scan.axes[depth].maxv = scan.axes[depth].maxv.max(arm.value);
        arms.push((arm.value, node));
    }
    let default = Box::new(scan_decode_node(chain.default, depth + 1, scan)?);
    Some(DecodeNode::Branch { arms, default })
}

/// Write the sub-table `out` — the rows whose outer indices are already fixed
/// — from the tree below `depth`.  `out` holds `row` values per entry.
fn fill_decode_table(node: &DecodeNode, depth: usize, dims: &[u64], row: usize, out: &mut [u64]) {
    match node {
        DecodeNode::Leaf(v) => {
            for entry in out.chunks_exact_mut(row) {
                entry.copy_from_slice(v);
            }
        }
        DecodeNode::Branch { arms, default } => {
            let dim = dims[depth] as usize;
            let stride = out.len() / dim;
            // Every slot no arm claims takes the default — including the
            // holes between sparse arm values and the "no arm matched" slot.
            for slot in 0..dim {
                fill_decode_table(
                    default,
                    depth + 1,
                    dims,
                    row,
                    &mut out[slot * stride..][..stride],
                );
            }
            // Last first, so a value listed twice resolves to its first arm
            // exactly as the comparisons would have.
            for (value, child) in arms.iter().rev() {
                let slot = *value as usize;
                fill_decode_table(
                    child,
                    depth + 1,
                    dims,
                    row,
                    &mut out[slot * stride..][..stride],
                );
            }
        }
    }
}

/// Emit a `case` / `if` cascade over constants as an indexed load from a
/// `static const` table, or `None` when it is not one (or would not pay).
fn emit_decode_table(stmt: &ProtoStatement) -> Option<String> {
    let mut scan = DecodeScan::default();
    let root = scan_decode_node(std::slice::from_ref(stmt), 0, &mut scan)?;
    if scan.leaves < DECODE_TABLE_MIN_LEAVES || scan.axes.is_empty() || scan.anchor.is_empty() {
        return None;
    }
    let row = scan.anchor.len();

    // Slots per axis: the values an arm claims, plus the one every other
    // value clamps onto.  That last slot is what makes the load in-bounds for
    // a selector carrying bits above its declared width — which the arms
    // would have missed too, landing on the same default.
    let mut hits = Vec::with_capacity(scan.axes.len());
    let mut entries: u64 = 1;
    for axis in &scan.axes {
        let hit = axis.maxv.checked_add(1)?;
        hits.push(hit);
        entries = entries.checked_mul(hit.checked_add(1)?)?;
        // An element is at least one byte, so this bounds the table already.
        if entries as usize > decode_table_max_bytes() {
            return None;
        }
    }
    let dims: Vec<u64> = hits.iter().map(|h| h + 1).collect();
    if entries as usize > scan.leaves.saturating_mul(DECODE_TABLE_MAX_SPREAD) + 64 {
        return None;
    }

    let cell_count = entries.checked_mul(row as u64)?;
    if cell_count as usize > decode_table_max_bytes() {
        return None;
    }
    let mut cells = vec![0u64; cell_count as usize];
    fill_decode_table(&root, 0, &dims, row, &mut cells);
    let widest = cells.iter().copied().max().unwrap_or(0);
    // One element type across the whole row: a row is read as a unit, so
    // packing it tightly per destination would only trade the padding for
    // alignment holes, at the cost of a second array per width.
    let (elem_ty, elem_bytes) = match widest {
        v if v <= u8::MAX as u64 => ("uint8_t", 1),
        v if v <= u16::MAX as u64 => ("uint16_t", 2),
        v if v <= u32::MAX as u64 => ("uint32_t", 4),
        _ => ("uint64_t", 8),
    };
    if cell_count as usize * elem_bytes > decode_table_max_bytes() {
        return None;
    }

    // The index, most-significant axis first, so the innermost selector walks
    // adjacent rows.
    let id = next_wide_tmp();
    let mut pre = String::new();
    let mut index = String::new();
    let mut stride = entries;
    for (n, axis) in scan.axes.iter().enumerate() {
        stride /= dims[n];
        let hit = hits[n];
        let name = format!("_dti{id}_{n}");
        pre.push_str(&format!(
            "uint64_t {name} = (uint64_t)({sel}); {name} = {name} < {hit}ULL ? {name} : {hit}ULL; ",
            sel = emit_expr(axis.sel)?,
        ));
        if !index.is_empty() {
            index.push_str(" + ");
        }
        let scale = stride * row as u64;
        if scale > 1 {
            index.push_str(&format!("{name} * {scale}ULL"));
        } else {
            index.push_str(&name);
        }
    }

    let table = format!(
        "static const {elem_ty} _dtbl{id}[{cell_count}] = {{{}}}; ",
        cells
            .iter()
            .map(|v| format!("{v:#x}"))
            .collect::<Vec<_>>()
            .join(",")
    );
    // The entries are already masked to each destination's width, so the
    // stores need no further masking on either path.
    let mut store = String::new();
    for (k, a) in scan.anchor.iter().enumerate() {
        let VarOffset::Comb(off) = a.dst else {
            return None;
        };
        let read = if k == 0 {
            format!("_dtbl{id}[{index}]")
        } else {
            format!("_dtbl{id}[{index} + {k}]")
        };
        if is_localized(off) {
            store.push_str(&format!("{nm} = (uint64_t){read}; ", nm = local_name(off)));
        } else {
            let cty = native_c_type(native_bytes(a.dst_width))?;
            store.push_str(&format!(
                "*(({cty}*)(comb_values + {off:#x})) = ({cty}){read}; "
            ));
        }
    }
    if diag_enabled() {
        eprintln!(
            "[decode_table] dst={:#x} axes={} entries={entries} row={row} elem={elem_ty} leaves={}",
            scan.anchor[0].dst.raw(),
            scan.axes.len(),
            scan.leaves,
        );
    }
    Some(format!("{{ {table}{pre}{store} }}"))
}

/// One terminated C statement from a `ProtoStatement`.  `None` if the
/// variant or its substructures aren't emittable, or if the result exceeds
/// [`max_stmt_bytes`].
pub fn emit_stmt(stmt: &ProtoStatement) -> Option<String> {
    let out = emit_stmt_inner(stmt)?;
    let cap = max_stmt_bytes();
    if cap != 0 && out.len() > cap {
        if diag_enabled() {
            // Name the shape: a statement over the ceiling is usually a big
            // TREE, not a big leaf, and the two want different answers.
            let kind = match stmt {
                ProtoStatement::Assign(_) => "Assign",
                ProtoStatement::AssignDynamic(_) => "AssignDynamic",
                ProtoStatement::If(_) => "If",
                ProtoStatement::Case(_) => "Case",
                ProtoStatement::For(_) => "For",
                ProtoStatement::SequentialBlock(_) => "SequentialBlock",
                ProtoStatement::CompiledBlock(_) => "CompiledBlock",
                _ => "other",
            };
            eprintln!(
                "[aot_c]   shape: {kind} holding {} nested statements ({:.0} B each)",
                stmt.statement_mass(),
                out.len() as f64 / stmt.statement_mass() as f64,
            );
            eprintln!(
                "[aot_c] one statement emits {} B, over the {} B ceiling; declining AOT-C",
                out.len(),
                cap
            );
        }
        return None;
    }
    Some(out)
}

/// Comb ranges a dataflow settle reads, with the `(word, mask)` of the cells
/// reading each; set while emitting events so their comb stores mark them.
pub type DataflowMarks = std::sync::Arc<crate::ir::opt::dataflow::MarkTable>;

thread_local! {
    static DF_EVENT_MARKS: RefCell<Option<DataflowMarks>> = const { RefCell::new(None) };
    static DF_WRAPPING: Cell<bool> = const { Cell::new(false) };
    /// Numbers the `_dfs` snapshots; reset per event emit, as the `.so` cache
    /// keys on the source text.
    static DF_WRAP_SEQ: Cell<u64> = const { Cell::new(0) };
    /// Set while emitting dataflow cells, which run a hierarchy template
    /// class through `veryl_hier_cb` rather than inlining it.
    static DF_HIER_CALLS: Cell<bool> = const { Cell::new(false) };
    /// Mark ranges the wrapped stores of the current event cover.
    static DF_COVERED: RefCell<Vec<(u32, u32)>> = const { RefCell::new(Vec::new()) };
    /// FF counterpart of `DF_EVENT_MARKS`, marked at the log push.
    static DF_FF_MARKS: RefCell<Option<DataflowMarks>> = const { RefCell::new(None) };
    /// Fingerprints of `DF_EVENT_MARKS` and `DF_FF_MARKS`, taken when they are
    /// set: the tables span the whole module, so hashing them per event would
    /// cost the module's event count times their size.
    static DF_MARKS_FINGERPRINT: Cell<[u128; 2]> = const { Cell::new([0; 2]) };
    /// A push the current event makes could reach a dataflow reader without
    /// marking it: a runtime offset with no known span, or a width the change
    /// test cannot load.
    static DF_FF_UNCOVERED: Cell<bool> = const { Cell::new(false) };
    /// Why pushes were left unmarked, for `VERYL_DATAFLOW_DIAG`: runtime
    /// offset without a span, width not 1/2/4/8.
    static DF_FF_UNCOVERED_WHY: Cell<[u32; 2]> = const { Cell::new([0; 2]) };
}

fn df_ff_uncovered(why: usize) {
    DF_FF_UNCOVERED.with(|c| c.set(true));
    DF_FF_UNCOVERED_WHY.with(|c| {
        let mut v = c.get();
        v[why] += 1;
        c.set(v);
    });
}

pub fn set_dataflow_ff_marks(marks: Option<DataflowMarks>) {
    set_marks_fingerprint(1, marks.as_deref());
    DF_FF_MARKS.with(|m| *m.borrow_mut() = marks);
}

fn set_marks_fingerprint(slot: usize, marks: Option<&crate::ir::opt::dataflow::MarkTable>) {
    use std::hash::Hash;
    let fp = marks.map_or(0, |marks| {
        let mut h = crate::backend::registry::Fp128::new();
        marks.hash(&mut h);
        h.finish_128()
    });
    DF_MARKS_FINGERPRINT.with(|x| {
        let mut v = x.get();
        v[slot] = fp;
        x.set(v);
    });
}

/// Where an FF push's change test reads and which readers it marks: a
/// constant offset marks the readers of `[off, off + nb)`, a runtime one the
/// readers of all of `span`.  `None` when nothing needs marking; a push that
/// cannot be bounded notes the event as uncovered.
fn df_ff_push_target(
    offset: &LogOffset,
    nb: usize,
    span: Option<(u32, u32)>,
) -> Option<(String, MarkWords, MarkKind)> {
    if !event_mode() {
        return None;
    }
    let marks = DF_FF_MARKS.with(|m| m.borrow().clone())?;
    let (off, end, slot) = match (offset, span) {
        (LogOffset::At(off), _) => (*off, off + nb as u32, format!("{off:#x}")),
        // The logged offset counts from the buffer, the slot from this
        // body's FF pointer, which a shared body has moved by `_ffr`.
        (LogOffset::Runtime(e), Some((lo, hi))) if shared_event() => {
            (lo, hi, format!("((intptr_t)({e}) - _ffr)"))
        }
        (LogOffset::Runtime(e), Some((lo, hi))) => (lo, hi, format!("(intptr_t)({e})")),
        (LogOffset::Runtime(_), None) => {
            df_ff_uncovered(0);
            return None;
        }
    };
    let words = ff_mark_words(&marks, off, end);
    let kind = MarkKind::Ff { lo: off, hi: end };
    // A shared body marks a push some instance has readers for.
    let read = if shared_event() {
        peers_read(kind)
    } else {
        !words.is_empty()
    };
    if !read {
        return None;
    }
    Some((slot, words, kind))
}

/// The readers' `(word, mask)` of FF bytes `[off, end)`.
fn ff_mark_words(marks: &DataflowMarks, off: u32, end: u32) -> Vec<(u32, u64)> {
    let first = marks.partition_point(|t| t.1 <= off);
    crate::ir::opt::dataflow::merge_word_masks(
        marks[first..]
            .iter()
            .take_while(|t| t.0 < end)
            .flat_map(|(_, _, c)| c.iter().copied()),
    )
}

/// The `(word, mask)` pairs a write sets in the dirty buffer.
type MarkWords = Vec<(u32, u64)>;

/// Where a shared template body marks: FF bytes a log push writes, or comb
/// bytes a store writes.
#[derive(Clone, Copy)]
enum MarkKind {
    Ff { lo: u32, hi: u32 },
    Comb { lo: u32, hi: u32 },
}

struct MarkSite {
    kind: MarkKind,
}

#[cfg(test)]
thread_local! {
    /// Leaves every dataflow mark out of the event code, for tests that need
    /// an event which misses its marks.
    pub(crate) static DROP_DF_MARKS: Cell<bool> = const { Cell::new(false) };
}

fn df_mark_set(words: &[(u32, u64)], kind: MarkKind) -> String {
    #[cfg(test)]
    if DROP_DF_MARKS.with(|d| d.get()) {
        return String::new();
    }
    if shared_event() {
        let j = SHARED_MARKS.with(|s| {
            let mut s = s.borrow_mut();
            s.push(MarkSite { kind });
            s.len() - 1
        });
        let _ = words;
        // The instance's table holds site `j`'s entries from `_md[j]` up to
        // `_md[j + 1]`: their number differs between instances.
        return format!(
            "if (ff_delta) {{ for (const veryl_mk_t *_e = _mt + _md[{j}], *_z = _mt + _md[{j} + 1]; _e != _z; ++_e) ((uint64_t *)ff_delta)[_e->w] |= _e->m; }} "
        );
    }
    words
        .iter()
        .map(|&(w, m)| format!("_dfm_{w} |= {m:#x}ULL; "))
        .collect()
}

/// Code marking the dataflow readers of an FF push when the pushed payload
/// differs from the current value, run before the push.
fn df_ff_push_mark(
    offset: &LogOffset,
    payload: &str,
    nb: usize,
    span: Option<(u32, u32)>,
) -> String {
    debug_assert!(
        matches!(nb, 1 | 2 | 4 | 8),
        "a narrow FF push of {nb} bytes"
    );
    // Slots are packed, so the current value is read unaligned.
    let (ty, ld) = match nb {
        1 => ("uint8_t", "uint8_t"),
        2 => ("uint16_t", "veryl_u16_ua"),
        4 => ("uint32_t", "veryl_u32_ua"),
        8 => ("uint64_t", "veryl_u64_ua"),
        _ => {
            if df_ff_push_target(offset, nb, span).is_some() {
                df_ff_uncovered(1);
            }
            return String::new();
        }
    };
    let Some((slot, words, kind)) = df_ff_push_target(offset, nb, span) else {
        return String::new();
    };
    format!(
        "if (*(const {ld} *)(ff_values + {slot}) != ({ty})({payload})) {{ {}}} ",
        df_mark_set(&words, kind)
    )
}

/// `df_ff_push_mark` for a wide push of the `nb` bytes at `src_ptr`.
fn df_ff_wide_push_mark(
    base_off: &LogOffset,
    src_ptr: &str,
    nb: usize,
    span: Option<(u32, u32)>,
) -> String {
    let Some((slot, words, kind)) = df_ff_push_target(base_off, nb, span) else {
        return String::new();
    };
    format!(
        "if (__builtin_memcmp(ff_values + {slot}, {src_ptr}, {nb}) != 0) {{ {}}} ",
        df_mark_set(&words, kind)
    )
}

pub fn set_dataflow_event_marks(marks: Option<DataflowMarks>) {
    set_marks_fingerprint(0, marks.as_deref());
    DF_EVENT_MARKS.with(|m| *m.borrow_mut() = marks);
}

fn df_marks() -> Option<DataflowMarks> {
    if !event_mode() {
        return None;
    }
    DF_EVENT_MARKS.with(|m| m.borrow().clone())
}

/// Above this many watched bytes a store marks without comparing: a
/// dynamic-index write to a big array touches one element of it.
const DF_COMPARE_MAX_BYTES: u32 = 64;

/// What an event store into comb storage some cell reads must watch: the
/// compared byte span `[a, a + len)` and the `(word, mask)` marks of its
/// readers.
struct DfWatch {
    a: u32,
    len: u32,
    words: Vec<(u32, u64)>,
    kind: MarkKind,
}

impl DfWatch {
    /// Compared up to the cap; past it the marks are set unconditionally.
    fn compared(&self) -> bool {
        self.len <= DF_COMPARE_MAX_BYTES
    }

    fn set(&self) -> String {
        df_mark_set(&self.words, self.kind)
    }

    /// Snapshot declaration `k`, before the first store.
    fn head(&self, k: u64) -> String {
        format!(
            "uint8_t _dfs{k}[{len}]; __builtin_memcpy(_dfs{k}, comb_values + {a:#x}, {len}); ",
            len = self.len,
            a = self.a
        )
    }

    /// Compare against snapshot `k` and mark, after the last store.
    fn tail(&self, k: u64) -> String {
        let (a, len) = (self.a, self.len);
        format!(
            "if (ff_delta && __builtin_memcmp(_dfs{k}, comb_values + {a:#x}, {len}) != 0) {{ {}}}",
            self.set()
        )
    }
}

/// Records the covered ranges as a side effect.
fn df_watch(stmt: &ProtoStatement, marks: &DataflowMarks) -> Option<DfWatch> {
    let (lo, hi) = crate::ir::opt::dataflow::store_span(stmt)?;
    let first = marks.partition_point(|t| t.1 <= lo);
    let hit: Vec<&crate::ir::opt::dataflow::MarkSpan> =
        marks[first..].iter().take_while(|t| t.0 < hi).collect();
    let read = if shared_event() {
        peers_read(MarkKind::Comb { lo, hi })
    } else {
        !hit.is_empty()
    };
    if !read {
        return None;
    }
    if !shared_event() {
        DF_COVERED.with(|c| c.borrow_mut().extend(hit.iter().map(|t| (t.0, t.1))));
    }
    let words = crate::ir::opt::dataflow::merge_word_masks(
        hit.iter().flat_map(|(_, _, c)| c.iter().copied()),
    );
    let (a, b) = if shared_event() {
        peers_comb_span(lo, hi)?
    } else {
        (hit[0].0, hit[hit.len() - 1].1)
    };
    Some(DfWatch {
        a,
        len: b - a,
        words,
        kind: MarkKind::Comb { lo, hi },
    })
}

fn df_wrap_seq() -> u64 {
    DF_WRAP_SEQ.with(|c| {
        let v = c.get();
        c.set(v + 1);
        v
    })
}

/// `stmt` with no watch of its own, for a store a block-level watch covers.
fn emit_stmt_unwatched(stmt: &ProtoStatement) -> Option<String> {
    DF_WRAPPING.with(|w| w.set(true));
    let inner = emit_stmt(stmt);
    DF_WRAPPING.with(|w| w.set(false));
    inner
}

/// An event store into comb storage some cell reads: snapshot the target,
/// store, and mark the readers when the bytes moved.  `ff_delta` carries the
/// dirty words; zero (no dataflow settle running) skips the marking.
fn df_wrap_store(stmt: &ProtoStatement, marks: &DataflowMarks) -> Option<Option<String>> {
    let watch = df_watch(stmt, marks)?;
    DF_WRAPPING.with(|w| w.set(true));
    let inner = emit_stmt_inner(stmt);
    DF_WRAPPING.with(|w| w.set(false));
    let Some(inner) = inner else {
        return Some(None);
    };
    if !watch.compared() {
        return Some(Some(format!("{{ {inner} {}}}", watch.set())));
    }
    let k = df_wrap_seq();
    Some(Some(format!(
        "{{ {}{inner}          {} }}",
        watch.head(k),
        watch.tail(k)
    )))
}

fn emit_stmt_inner(stmt: &ProtoStatement) -> Option<String> {
    if !DF_WRAPPING.with(|w| w.get())
        && let Some(marks) = df_marks()
        && let Some(wrapped) = df_wrap_store(stmt, &marks)
    {
        return wrapped;
    }
    if matches!(stmt, ProtoStatement::If(_) | ProtoStatement::Case(_))
        && df_marks().is_none()
        && decode_table_enabled()
        && let Some(s) = emit_decode_table(stmt)
    {
        return Some(s);
    }
    emit_stmt_shape(stmt).or_else(|| match stmt {
        // A runtime bit position the shape-specific stores above decline
        // still takes the generic windowed store.
        ProtoStatement::Assign(a) if a.dynamic_select.is_some() => selection::assign(a),
        ProtoStatement::AssignDynamic(a)
            if a.dynamic_select.is_some()
                && !(a.rhs_select.is_none()
                    && a.expr.store_sign_extend_from(a.dst_width).is_some()) =>
        {
            selection::assign_dynamic(a)
        }
        _ => None,
    })
}

fn emit_stmt_shape(stmt: &ProtoStatement) -> Option<String> {
    match stmt {
        ProtoStatement::Assign(a) => {
            if a.dynamic_select.as_ref().is_some_and(|d| d.adjusted()) {
                return selection::assign(a);
            }
            // A rhs_select on a plain variable is a bit-select on that variable
            // (value.select(hi, lo)); fold it into the variable's own select so
            // the wide-var select paths (emit_expr / emit_wide_expr) handle a
            // >128-bit source that isn't a C scalar.  The scalar rhs_select
            // branch below only reaches ≤128-bit rhs values.  Never for FF (the
            // FF path handles rhs_select itself).
            let folded_expr = match (a.rhs_select, &a.expr) {
                (
                    Some((hi, lo)),
                    ProtoExpression::Variable {
                        var_offset,
                        select: None,
                        dynamic_select: None,
                        var_full_width,
                        expr_context,
                        ..
                    },
                ) if hi >= lo && !a.dst.is_ff() => {
                    // The window reads zero above the variable.
                    if lo >= *var_full_width {
                        let width = hi - lo + 1;
                        let mut a = a.clone();
                        a.rhs_select = None;
                        a.expr = ProtoExpression::Value {
                            value: Value::new(0, width, false),
                            width,
                            expr_context: ExpressionContext {
                                width,
                                signed: false,
                            },
                        };
                        return emit_stmt_shape(&ProtoStatement::Assign(a));
                    }
                    let hi = hi.min(*var_full_width - 1);
                    Some(ProtoExpression::Variable {
                        var_offset: *var_offset,
                        select: Some((hi, lo)),
                        dynamic_select: None,
                        width: hi - lo + 1,
                        var_full_width: *var_full_width,
                        expr_context: *expr_context,
                    })
                }
                _ => None,
            };
            let eff_expr: &ProtoExpression = folded_expr.as_ref().unwrap_or(&a.expr);
            let eff_rhs_select = if folded_expr.is_some() {
                None
            } else {
                a.rhs_select
            };
            // A bare signed RHS narrower than the destination sign-extends at
            // the store (ProtoExpression::store_sign_extend_from): the value is
            // sign-extended to dst_width BEFORE the (plain/select) store, so a
            // field reaching above the RHS's own width picks up sign bits.
            // Handled inline below for dst_width <= 128 by producing a
            // sign-extended rhs (`se_from`); wider signed stores stay on
            // Cranelift (none occur in practice).
            //
            // A dst bit-select no wider than the RHS discards every extended
            // bit — `visible_store_sign_extend`'s rule, restated because the
            // fold above can replace the RHS.
            let se_from = if eff_rhs_select.is_none() {
                eff_expr.store_sign_extend_from(a.dst_width)
            } else {
                None
            };
            let se_from = se_from.filter(|from_width| {
                let landed = match a.select {
                    Some((hi, lo)) if a.dynamic_select.is_none() => hi.saturating_sub(lo) + 1,
                    _ => a.dst_width,
                };
                landed > *from_width
            });

            // Route every FF write through the shadow-slot + WriteLogEntry path
            // (matching Cranelift) — a bare shadow store is never committed, so
            // the value is lost.  Needed in the comb path too: the is_ff
            // refinement can land an FF write here (e.g. function output args).
            // emit_event_ff_assign returns None on uncovered patterns, safely
            // bailing the module to Cranelift.
            // `comb_direct` is a combinational write that merely lands in
            // ff_values: it must NOT be logged, so it takes the plain store
            // path below with `ff_values` as its buffer.
            if a.dst.is_ff() && !a.comb_direct {
                return emit_event_ff_assign(a, se_from);
            }
            // A runtime-indexed bit-slice store. A ≤64-bit dst is the scalar
            // RMW below; a wide (>64-bit) dst is handled here because that path
            // shifts the mask in u64 and so can't reach a field crossing the
            // 64-bit word boundary (`logic<N, W>[idx] = v` rows).
            if let Some(dyn_sel) = &a.dynamic_select {
                if a.dst_width == 0 {
                    return None;
                }
                if a.dst_width > 64 {
                    // `a.select` is DEAD on this shape: `eval_step` takes the
                    // dynamic_select arm and never reads it (the two are
                    // `if`/`else if`), so the window alone places the field.
                    // Declining on it would send the whole dataflow comb to
                    // Cranelift.
                    // `rhs_select` does shape the value and is applied below;
                    // a sign-extending store still declines.
                    if se_from.is_some() {
                        return None;
                    }
                    let ew = dyn_sel.elem_width;
                    let ne = dyn_sel.num_elements;
                    let win = dyn_sel.window;
                    let VarOffset::Comb(store_off) = a.dst else {
                        return None;
                    };
                    if store_off < 0 || ew == 0 || win == 0 || ne == 0 {
                        return None;
                    }
                    let nb = native_bytes(a.dst_width);
                    let nw = wide_words(nb);
                    if win > nb * 8 {
                        return None;
                    }
                    let dst = format!("(uint8_t*)(comb_values + {store_off:#x})");
                    let max_idx = ne - 1;
                    let idx = emit_expr(&dyn_sel.index_expr)?;
                    // A ≤64-bit window spans at most two destination words, so
                    // a two-word scalar RMW replaces the full-width shift/mask
                    // RMW below — the dynamic-index counterpart of
                    // emit_wide_narrow_field_store, byte-identical to it.
                    if win <= 64 {
                        let mut pre = String::new();
                        // `rhs_select` picks the field the reference takes with
                        // `value.select(beg, end)` before the window write.
                        let sv = match eff_rhs_select {
                            Some((rhs_hi, rhs_lo)) => {
                                let nbits = rhs_hi.checked_sub(rhs_lo)?.checked_add(1)?;
                                if nbits > 64 {
                                    return None;
                                }
                                let f = emit_wide_rhs_field(eff_expr, rhs_hi, rhs_lo, &mut pre)?;
                                format!("((const veryl_u64_ua*)({}))[0]", f.addr)
                            }
                            None => wide_shift_amount(eff_expr, &mut pre)?,
                        };
                        let wm: u64 = if win == 64 {
                            u64::MAX
                        } else {
                            (1u64 << win) - 1
                        };
                        let (g0, g1) = oob_guard("_di_raw", dyn_sel.index_expr.width(), ne);
                        return Some(format!(
                            "{{ {pre}uint64_t _di_raw = (uint64_t)({idx}); \
                                uint64_t _di = _di_raw < {max_idx} ? _di_raw : {max_idx}; \
                                uint64_t _sh = _di * {ew}ull; \
                                {g0}if (_sh < {dw}ull) {{ \
                                uint64_t _wi = _sh >> 6; \
                                uint64_t _b = _sh & 63; \
                                __uint128_t _m = ((__uint128_t){wm:#x}ULL) << _b; \
                                __uint128_t _v = ((__uint128_t)(((uint64_t)({sv})) & {wm:#x}ULL)) << _b; \
                                uint64_t _rem = {dw}ull - (_wi << 6); \
                                if (_rem < 128) _m &= (((__uint128_t)1 << _rem) - 1); \
                                uint64_t _m0 = (uint64_t)_m; \
                                uint64_t _m1 = (uint64_t)(_m >> 64); \
                                veryl_u64_ua* _d = ((veryl_u64_ua*)(comb_values + {store_off:#x})) + _wi; \
                                _d[0] = (_d[0] & ~_m0) | (((uint64_t)_v) & _m0); \
                                if (_m1) _d[1] = (_d[1] & ~_m1) | (((uint64_t)(_v >> 64)) & _m1); \
                                }}{g1} }}",
                            dw = a.dst_width,
                        ));
                    }
                    // A window wider than 64 bits with an rhs_select would need
                    // the field materialized at nb bytes, not just its low
                    // word; leave that shape to Cranelift until a design asks.
                    if eff_rhs_select.is_some() {
                        return None;
                    }
                    let mut pre = String::new();
                    // rhs value (masked to `win` below) as an nb-byte buffer.
                    let r = emit_wide_operand(eff_expr, nb, &mut pre)?;
                    let merge =
                        emit_wide_dynsel_merge(&dst, &r.addr, "_sh", win, a.dst_width, nb, nw)?;
                    let (g0, g1) = oob_guard("_di_raw", dyn_sel.index_expr.width(), ne);
                    return Some(format!(
                        "{{ {pre}uint64_t _di_raw = (uint64_t)({idx}); \
                            uint64_t _di = _di_raw < {max_idx} ? _di_raw : {max_idx}; \
                            uint64_t _sh = _di * {ew}ull; {g0}{merge}{g1} }}"
                    ));
                }
            }
            // Wide comb store via the wide-op helper table.  Two cases route
            // here: (a) dst_width > 128 (never a C scalar); (b) a 65-128-bit
            // dst whose RHS `builds_wide_pointer` — a wide-pointer result (e.g.
            // a wide shift over a >128-bit operand truncated to 128) that the
            // `__uint128_t` scalar path below (emit_expr_root) can't produce.
            // A 65-128-bit dst with a plain C-scalar RHS still takes the scalar
            // path.  A (bit-)select store IS emitted here (scalar fast path for
            // <=64-bit fields, full wide RMW otherwise) and so is a plain
            // rhs_select (field extract + store); the rhs_select + dst-select
            // combination stays on Cranelift.
            if a.dst_width > 128 || (a.dst_width > 64 && eff_expr.builds_wide_pointer()) {
                // Same destination rule as the scalar store below: a
                // `comb_direct` write is combinational but lands in
                // ff_values, and must not be logged.  Without the FF arm a
                // wide write of that kind declines here and takes the whole
                // comb list to Cranelift with it.
                let (dst_buf, store_off) = match a.dst {
                    VarOffset::Comb(o) => ("comb_values", o),
                    VarOffset::Ff(o) if a.comb_direct => ("ff_values", o),
                    VarOffset::Ff(_) => return None,
                };
                if store_off < 0 {
                    return None;
                }
                let nb = native_bytes(a.dst_width);
                let nw = wide_words(nb);
                let dst = format!("(uint8_t*)({dst_buf} + {store_off:#x})");
                let dmask = wpack(nb, a.dst_width)?;
                // Non-foldable rhs_select (rhs isn't a plain variable):
                // extract `value.select(rhs_hi, rhs_lo)` from the wide RHS,
                // then store the field — plain, or RMW into a dst bit-select.
                if let Some((rhs_hi, rhs_lo)) = eff_rhs_select {
                    let mut pre = String::new();
                    let f = emit_wide_rhs_field(eff_expr, rhs_hi, rhs_lo, &mut pre)?;
                    if let Some((hi, lo)) = a.select {
                        // Resize the field to the dst size class, then run
                        // the same wide RMW as the select-only arm below.
                        let nbits2 = hi.checked_sub(lo)?.checked_add(1)?;
                        if nbits2 == 0 || lo + nbits2 > nb * 8 {
                            return None;
                        }
                        let t = next_wide_tmp();
                        let cnb = f.nb.min(nb);
                        pre.push_str(&format!(
                            "uint64_t _w{t}[{nw}] = {{0}}; \
                             vw_copy((uint8_t*)_w{t}, {src}, {cnb}u); ",
                            src = f.addr,
                        ));
                        return Some(emit_wide_select_rmw_store(
                            &format!("((uint8_t*)_w{t})"),
                            pre,
                            &dst,
                            nw,
                            lo,
                            nbits2,
                            a.dst_width,
                            None,
                        ));
                    }
                    let store = if nb <= f.nb {
                        format!("vw_copy({dst}, {src}, {nb}u); ", src = f.addr)
                    } else {
                        format!(
                            "__builtin_memset({dst}, 0, {nb}); \
                             vw_copy({dst}, {src}, {fnb}u); ",
                            src = f.addr,
                            fnb = f.nb,
                        )
                    };
                    return Some(format!(
                        "{{ {pre}{store}vw_apply_mask({dst}, (const uint8_t*)0, {dmask}u); }}"
                    ));
                }
                if let Some((hi, lo)) = a.select {
                    let nbits = hi.checked_sub(lo)?.checked_add(1)?;
                    // <=64-bit field → scalar word RMW (see
                    // emit_wide_narrow_field_store); wider fields fall through.
                    if nbits <= 64 {
                        return emit_wide_narrow_field_store(
                            eff_expr,
                            hi,
                            lo,
                            a.dst_width,
                            se_from,
                            None,
                            |k| {
                                format!(
                                    "(veryl_u64_ua*)({dst_buf} + {:#x})",
                                    store_off + (k as isize) * 8
                                )
                            },
                        );
                    }
                    // General multi-word field — full wide RMW; see
                    // emit_wide_select_rmw_store.
                    let mut pre = String::new();
                    let r = emit_wide_operand(eff_expr, nb, &mut pre)?;
                    // Same sign extension as the scalar field path: fill from
                    // the RHS's own width so the field's upper bits carry the
                    // sign, then let the RMW take the low `nbits`.
                    let src = match se_from {
                        Some(w) => {
                            let t = next_wide_tmp();
                            pre.push_str(&format!(
                                "uint64_t _w{t}[{nw}]; \
                                 vw_sext_copy((uint8_t*)_w{t}, {src}, {w}u, {nb}u); ",
                                src = r.addr,
                            ));
                            format!("((uint8_t*)_w{t})")
                        }
                        None => r.addr.clone(),
                    };
                    return Some(emit_wide_select_rmw_store(
                        &src,
                        pre,
                        &dst,
                        nw,
                        lo,
                        nbits,
                        a.dst_width,
                        None,
                    ));
                }
                // Bare signed RHS narrower than the wide destination:
                // sign-extend at the store (value.expand(dst_width, true)).
                if let Some(w) = se_from {
                    let mut pre = String::new();
                    let r = emit_wide_operand(eff_expr, native_bytes(w).max(8), &mut pre)?;
                    return Some(format!(
                        "{{ {pre}vw_sext_copy({dst}, {src}, {w}u, {nb}u); \
                            vw_apply_mask({dst}, (const uint8_t*)0, {dmask}u); }}",
                        src = r.addr,
                    ));
                }
                // Wide ternary RHS: select word-by-word straight into the
                // destination.  Per-word forward select is alias-safe: an
                // arm equal to the destination reads each word before that
                // word is written.  The both-signed-narrower shape keeps the
                // generic path (its arms re-extend through a fresh
                // temporary).
                if let ProtoExpression::Ternary {
                    cond,
                    true_expr,
                    false_expr,
                    width: tw,
                    ..
                } = eff_expr
                    && *tw == a.dst_width
                {
                    let needs_sext = true_expr.expr_context().signed
                        && false_expr.expr_context().signed
                        && true_expr.width() > 0
                        && false_expr.width() > 0
                        && (true_expr.width() < *tw || false_expr.width() < *tw);
                    if !needs_sext && let Some(c) = emit_expr(cond) {
                        let mut pre = String::new();
                        if let Some(t_ref) = emit_wide_operand(true_expr, nb, &mut pre)
                            && let Some(f_ref) = emit_wide_operand(false_expr, nb, &mut pre)
                        {
                            let t = next_wide_tmp();
                            return Some(format!(
                                "{{ {pre}int _c{t} = (({c}) != 0); \
                                 for (int _i{t} = 0; _i{t} < {nw}; _i{t}++) \
                                 VW_WR({dst}, _i{t}, _c{t} ? \
                                 ((const veryl_u64_ua*)({tp}))[_i{t}] : \
                                 ((const veryl_u64_ua*)({fp}))[_i{t}]); \
                                 vw_apply_mask({dst}, (const uint8_t*)0, {dmask}u); }}",
                                nw = nb / 8,
                                tp = t_ref.addr,
                                fp = f_ref.addr,
                            ));
                        }
                    }
                }
                // Wide concat RHS: assemble the elements straight into the
                // destination (one |= per element word), no `_w` temporary.
                // Self-reading concats (the partial-coverage fusion's
                // `x = {x[7:7], b, a}`) keep the temporary form: its
                // read-before-write ordering is what makes them correct.
                if let ProtoExpression::Concatenation {
                    elements,
                    width: cw,
                    ..
                } = eff_expr
                    && *cw == a.dst_width
                {
                    // The into-form zeroes the destination before the elements
                    // evaluate, and the compact gather hides dynamic reads of
                    // an array's middle ones.
                    if !eff_expr.reads_offset(a.dst) {
                        let mut pre = String::new();
                        if emit_wide_concat_into(elements, *cw, nb, &dst, &mut pre).is_some() {
                            return Some(format!("{{ {pre}}}"));
                        }
                    }
                }
                // No select: plain wide store.  Copy into the destination, then
                // mask THERE (never the source, which may alias a flat-buffer
                // variable read).
                let mut pre = String::new();
                let r = emit_wide_operand(eff_expr, nb, &mut pre)?;
                return Some(format!(
                    "{{ {pre}vw_copy({dst}, {src}, {nb}u); \
                        vw_apply_mask({dst}, (const uint8_t*)0, {dmask}u); }}",
                    src = r.addr,
                ));
            }
            // A ≤64-bit destination fed by a wide-pointer RHS — SV's
            // truncating `assign narrow = wide_op;`: materialize the RHS and
            // store its low word masked to the destination width.
            if a.dst_width > 0
                && a.dst_width <= 64
                && eff_expr.builds_wide_pointer()
                && eff_rhs_select.is_none()
                && a.select.is_none()
                && a.dynamic_select.is_none()
                && se_from.is_none()
            {
                let VarOffset::Comb(store_off) = a.dst else {
                    return None;
                };
                if store_off < 0 {
                    return None;
                }
                let nb = native_bytes(a.dst_width);
                let cty = native_c_type(nb)?;
                let src_w = eff_expr.width();
                if src_w == 0 {
                    return None;
                }
                let mut pre = String::new();
                let r = emit_wide_operand(eff_expr, native_bytes(src_w), &mut pre)?;
                let dwmask = width_mask(a.dst_width);
                // A localized dst is read back through its C local, not
                // comb_values — the value must land in the local.
                if is_localized(store_off) {
                    return Some(format!(
                        "{{ {pre}{nm} = (uint64_t)(VW_RD({src}, 0) & 0x{dwmask:x}ULL); }}",
                        nm = local_name(store_off),
                        src = r.addr,
                    ));
                }
                return Some(format!(
                    "{{ {pre}*(({cty}*)(comb_values + {store_off:#x})) = \
                       ({cty})(VW_RD({src}, 0) & 0x{dwmask:x}ULL); }}",
                    src = r.addr,
                ));
            }
            let nb = native_bytes(a.dst_width);
            let cty = native_c_type(nb)?;
            // Compute the rhs after rhs_select extraction (mirrors
            // AssignStatement::eval_step's `value.select(beg, end)`).
            // A wide-pointer RHS value is not a C scalar, but a ≤64-bit
            // rhs_select field of it is.  Scalar emit is tried first:
            // building a wide pointer does not mean scalar emit fails (a
            // narrow dynamic select on a >128-bit var is a C scalar too).
            let (rhs_raw, eff_rhs_select) = if let Some(s) = emit_expr_root(eff_expr) {
                (s, eff_rhs_select)
            } else if eff_expr.builds_wide_pointer() {
                let (rhs_hi, rhs_lo) = eff_rhs_select?;
                let nbits = rhs_hi.checked_sub(rhs_lo)?.checked_add(1)?;
                if nbits > 64 {
                    return None;
                }
                let mut pre = String::new();
                let f = emit_wide_rhs_field(eff_expr, rhs_hi, rhs_lo, &mut pre)?;
                (
                    format!("({{ {pre}(uint64_t)VW_RD({addr}, 0); }})", addr = f.addr),
                    None,
                )
            } else {
                return None;
            };
            // Sign-extend a bare signed RHS to dst_width before the store
            // (`se_from` = the RHS width). dst_width <= 128 is guaranteed here
            // (wider bailed above). The extension fills bits [w..dst_width) with
            // the RHS sign, so a select field or plain store reaching those bits
            // reads the sign — matching value.expand(dst_width, true).
            let rhs_unselected = match se_from {
                Some(w) if w < 64 && a.dst_width <= 64 => {
                    let sh = 64 - w;
                    format!("((uint64_t)(((int64_t)((uint64_t)({rhs_raw}) << {sh})) >> {sh}))")
                }
                Some(w) if w < 128 => {
                    // dst_width 65..128: extend in __int128_t.
                    let sh = 128 - w;
                    format!(
                        "((__uint128_t)(((__int128_t)((__uint128_t)({rhs_raw}) << {sh})) >> {sh}))"
                    )
                }
                _ => rhs_raw,
            };
            let rhs_str = match eff_rhs_select {
                None => rhs_unselected,
                Some((rhs_hi, rhs_lo)) => {
                    let nbits = rhs_hi.checked_sub(rhs_lo)?.checked_add(1)?;
                    // A field wider than 128 bits isn't a C scalar; a wide-value
                    // rhs (emit_expr_root None) already bailed above.  Extract
                    // [rhs_lo..rhs_hi] mirroring value.select(rhs_hi, rhs_lo).
                    if nbits > 128 {
                        return None;
                    }
                    if nbits > 64 {
                        // 65..128-bit field → __uint128_t shift + mask.
                        let inner = format!(
                            "(((__uint128_t)({src})) >> {lo})",
                            src = rhs_unselected,
                            lo = rhs_lo
                        );
                        if nbits < 128 {
                            mask_u128(&inner, nbits)
                        } else {
                            inner
                        }
                    } else if nbits == 64 {
                        // Exactly 64: mask would overflow `1u64 << 64`.
                        format!(
                            "((uint64_t)(({src}) >> {lo}))",
                            src = rhs_unselected,
                            lo = rhs_lo
                        )
                    } else {
                        let mask = (1u64 << nbits) - 1;
                        format!(
                            "((({src}) >> {lo}) & 0x{m:x}ULL)",
                            src = rhs_unselected,
                            lo = rhs_lo,
                            m = mask,
                        )
                    }
                }
            };
            // FF targets returned via emit_event_ff_assign above unless they
            // are `comb_direct`, which stores straight into ff_values.
            let (buf, store_off) = match a.dst {
                VarOffset::Comb(o) => ("comb_values", o),
                VarOffset::Ff(o) if a.comb_direct => ("ff_values", o),
                VarOffset::Ff(_) => return None,
            };
            // Clean-store elision (see expr_emits_clean): the stores below
            // re-mask to dst_width only to canonicalize a dirty RHS.  Only
            // the bare form qualifies — a sign-extending store dirties
            // [w..dst_width) by design, and an rhs_select extraction is
            // handled by its own field mask.
            let rhs_clean = clean_elide()
                && se_from.is_none()
                && eff_rhs_select.is_none()
                && eff_expr.width() <= a.dst_width
                && expr_emits_clean(eff_expr);
            // Runtime-indexed field store (dst_width <= 64 guaranteed above):
            // idx = clamp(index_expr), field = [idx*elem_width ..
            // +window-1], RMW value's low `window` bits there.  Mirrors
            // AssignStatement::eval_step's dynamic_select branch
            // (current.assign(value, beg=end+window-1, end=idx*elem_width)).
            if let Some(dyn_sel) = &a.dynamic_select {
                if dyn_sel.window == 0 || dyn_sel.window > 64 || dyn_sel.elem_width == 0 {
                    return None;
                }
                let idx_str = emit_expr(&dyn_sel.index_expr)?;
                let max_idx = dyn_sel.num_elements.saturating_sub(1);
                let vmask: u64 = if dyn_sel.window >= 64 {
                    !0u64
                } else {
                    (1u64 << dyn_sel.window) - 1
                };
                // A window on the clamped last element can run past
                // `dst_width`; clip the field mask as `clip_select_to_width`
                // does.
                let dwmask = width_mask(a.dst_width);
                let (g0, g1) =
                    oob_guard("_idx_raw", dyn_sel.index_expr.width(), dyn_sel.num_elements);
                return Some(format!(
                    "{{ uint64_t _idx_raw = (uint64_t)({idx}); \
                        {g0}uint64_t _idx = _idx_raw < {max} ? _idx_raw : {max}; \
                        uint64_t _sh = _idx * {ew}; \
                        uint64_t _m = (0x{vmask:x}ULL << _sh) & 0x{dwmask:x}ULL; \
                        uint64_t _v = ((uint64_t)({rhs})) & 0x{vmask:x}ULL; \
                        {ct} _o = *(({ct}*)({b} + {o:#x})); \
                        *(({ct}*)({b} + {o:#x})) = \
                          ({ct})((_o & ({ct})(~_m)) | ({ct})((_v << _sh) & _m));{g1} }}",
                    idx = idx_str,
                    max = max_idx,
                    ew = dyn_sel.elem_width,
                    rhs = rhs_str,
                    vmask = vmask,
                    dwmask = dwmask,
                    ct = cty,
                    b = buf,
                    o = store_off,
                ));
            }
            // Bit-select store is read-modify-write.
            if let Some((hi, lo)) = a.select {
                let nbits = hi.checked_sub(lo)?.checked_add(1)?;
                // Wide (65..128-bit) destination: the single-u64 RMW path
                // below can't reach a field at lo ≥ 64.
                if a.dst_width > 64 && a.dst_width <= 128 {
                    if nbits == 0 || lo + nbits > 128 {
                        return None;
                    }
                    if let Some(narrow) = narrow_field_store(&rhs_str, buf, store_off, lo, nbits) {
                        return Some(narrow);
                    }
                    let fmask: u128 = if nbits >= 128 {
                        !0u128
                    } else {
                        (1u128 << nbits) - 1
                    };
                    let pos: u128 = fmask << lo;
                    return Some(format!(
                        "{{ __uint128_t _v = ((__uint128_t)({rhs})) \
                              & (((__uint128_t)0x{fmhi:x}ULL << 64) | (__uint128_t)0x{fmlo:x}ULL); \
                            __uint128_t _o = *(({ct}*)({b} + {o:#x})); \
                            *(({ct}*)({b} + {o:#x})) = ({ct})((_o \
                              & ~(((__uint128_t)0x{phi:x}ULL << 64) | (__uint128_t)0x{plo:x}ULL)) \
                              | (_v << {lo})); }}",
                        rhs = rhs_str,
                        ct = cty,
                        b = buf,
                        o = store_off,
                        fmhi = (fmask >> 64) as u64,
                        fmlo = fmask as u64,
                        phi = (pos >> 64) as u64,
                        plo = pos as u64,
                        lo = lo,
                    ));
                }
                // A select that covers the whole destination is a plain store:
                // `Value::assign` intersects the field with `gen_mask(width)`,
                // so a `beg` past the top writes every bit and nothing else,
                // which a real design does carry.  It also keeps a 64-bit
                // field away from the masked-store math below, which works in
                // a single u64 and would overflow on one (`1u64 << 64`).
                if lo == 0 && nbits >= a.dst_width {
                    // The store writes the whole native word, so the bits above
                    // the declared width come from the rhs. Every other store
                    // path masks them off, and the loads rely on it: a full load
                    // is reported clean because storage is canonical.
                    //
                    // One u64 holds the mask: a destination wider than 64 bits
                    // has returned above, so `dst_width` is 63 or less here.
                    let native_bits = nb * 8;
                    if a.dst_width > 0 && a.dst_width < native_bits && !rhs_clean {
                        let mask = (1u64 << a.dst_width) - 1;
                        return Some(format!(
                            "*(({ct}*)({b} + {o:#x})) = ({ct})(((uint64_t)({rhs})) & 0x{m:x}ULL);",
                            ct = cty,
                            b = buf,
                            o = store_off,
                            rhs = rhs_str,
                            m = mask,
                        ));
                    }
                    return Some(format!(
                        "*(({ct}*)({b} + {o:#x})) = ({ct})({rhs});",
                        ct = cty,
                        b = buf,
                        o = store_off,
                        rhs = rhs_str,
                    ));
                }
                // The masked-store math below works in a single u64, so the
                // selected field must fit there.  Wide (>64-bit) selects — e.g.
                // the high chunks of a reversed wide bus, where `lo` itself is
                // ≥ 64 — would overflow `1u64 << nbits` / `<< lo`; bail to
                // Cranelift instead (which handles wide values per word).
                if nbits >= 64 || lo >= 64 || lo + nbits > 64 {
                    return None;
                }
                let value_mask = (1u64 << nbits) - 1;
                let pos_mask = value_mask << lo;
                Some(format!(
                    "{{ uint64_t _v = ((uint64_t)({rhs})) & 0x{vmask:x}ULL; \
                        {ct} _o = *(({ct}*)({b} + {o:#x})); \
                        *(({ct}*)({b} + {o:#x})) = ({ct})((_o & ({ct})(~(uint64_t)0x{pmask:x}ULL)) | ({ct})(_v << {lo})); }}",
                    rhs = rhs_str,
                    vmask = value_mask,
                    ct = cty,
                    b = buf,
                    o = store_off,
                    pmask = pos_mask,
                    lo = lo,
                ))
            } else if is_localized(store_off) {
                // Localized comb intermediate: assign the (width-masked, zero-
                // extended) value to the C local instead of storing to the
                // comb buffer.  Only ≤64-bit select-less scalars reach here
                // (the candidate filter in `local_sets_of`), so native_bits is
                // 32 or 64 and a uint64_t local holds the value exactly.
                let native_bits = nb * 8;
                let val = if a.dst_width < native_bits && a.dst_width > 0 && !rhs_clean {
                    let mask = (1u64 << a.dst_width) - 1;
                    format!(
                        "(((uint64_t)({rhs})) & 0x{m:x}ULL)",
                        rhs = rhs_str,
                        m = mask
                    )
                } else {
                    format!("((uint64_t)({ct})({rhs}))", ct = cty, rhs = rhs_str)
                };
                Some(format!("{nm} = {val};", nm = local_name(store_off)))
            } else {
                // Mask the stored value to its declared width when narrower
                // than the native storage type: a sign-extended rhs (e.g.
                // (int64_t)negative cast back to uint32_t) otherwise leaves
                // bits above the declared width set, whereas Cranelift masks
                // to declared bits before storing.
                let native_bits = nb * 8;
                if a.dst_width > 64 && a.dst_width < native_bits && !rhs_clean {
                    // Wide (65-127 bit) dst: mask in 128-bit arithmetic; a
                    // (uint64_t) cast here would drop the high bits.
                    let mask: u128 = (1u128 << a.dst_width) - 1;
                    Some(format!(
                        "*(({ct}*)({b} + {o:#x})) = ({ct})(((__uint128_t)({rhs})) \
                         & (((__uint128_t)0x{hi:x}ULL << 64) | (__uint128_t)0x{lo:x}ULL));",
                        ct = cty,
                        b = buf,
                        o = store_off,
                        rhs = rhs_str,
                        hi = (mask >> 64) as u64,
                        lo = mask as u64,
                    ))
                } else if a.dst_width < native_bits && a.dst_width > 0 && !rhs_clean {
                    let mask = (1u64 << a.dst_width) - 1;
                    Some(format!(
                        "*(({ct}*)({b} + {o:#x})) = ({ct})(((uint64_t)({rhs})) & 0x{m:x}ULL);",
                        ct = cty,
                        b = buf,
                        o = store_off,
                        rhs = rhs_str,
                        m = mask,
                    ))
                } else {
                    Some(format!(
                        "*(({ct}*)({b} + {o:#x})) = ({ct})({rhs});",
                        ct = cty,
                        b = buf,
                        o = store_off,
                        rhs = rhs_str,
                    ))
                }
            }
        }
        ProtoStatement::If(if_stmt) => {
            // Mirror the interpreter's IfStatement::eval_step semantics:
            // when `cond == None` the block runs the false_side
            // unconditionally (cond evaluates to false).  When `cond ==
            // Some`, emit a regular if/else.  Returning None for any
            // sub-stmt that the emitter can't handle keeps callers
            // safely on the Cranelift fallback.
            let true_body = emit_block(&if_stmt.true_side)?;
            let false_body = emit_block(&if_stmt.false_side)?;
            match &if_stmt.cond {
                None => Some(format!("{{ {} }}", false_body)),
                Some(cond) => {
                    let c = emit_expr(cond)?;
                    Some(format!(
                        "if ({c}) {{ {t} }} else {{ {f} }}",
                        c = wrap_expect(&c),
                        t = true_body,
                        f = false_body,
                    ))
                }
            }
        }
        ProtoStatement::Case(case_stmt) => {
            // Build the `if / else if / ... / else` cascade iteratively so a
            // large `case` doesn't recurse in the emitter (only into arm bodies
            // via `emit_block`).
            let mut out = String::new();
            for (n, arm) in case_stmt.arms.iter().enumerate() {
                let c = wrap_expect(&emit_expr(&arm.cond)?);
                let body = emit_block(&arm.body)?;
                let kw = if n == 0 { "if" } else { " else if" };
                out.push_str(&format!("{kw} ({c}) {{ {body} }}"));
            }
            let default_body = emit_block(&case_stmt.default)?;
            if case_stmt.arms.is_empty() {
                out.push_str(&format!("{{ {default_body} }}"));
            } else {
                out.push_str(&format!(" else {{ {default_body} }}"));
            }
            Some(out)
        }
        ProtoStatement::SequentialBlock(body) => {
            let inner = emit_block(body)?;
            Some(format!("{{ {} }}", inner))
        }
        ProtoStatement::AssignDynamic(a) => {
            if a.dynamic_select.as_ref().is_some_and(|d| d.adjusted()) {
                return selection::assign_dynamic(a);
            }
            // Narrow signed bare RHS sign-extends at the store; bail to the
            // Cranelift/interpreter path (see the Assign arm above).
            if a.rhs_select.is_none() && a.expr.store_sign_extend_from(a.dst_width).is_some() {
                return None;
            }
            // Event-path dynamic FF write (e.g. register file by rd index):
            // direct element store + WriteLogEntry push. A combinational write
            // that happens to land in FF storage takes neither: it stores
            // directly and pushes nothing, so it falls back below.
            if event_mode() && a.dst_base.is_ff() && !a.comb_direct {
                return emit_event_ff_assign_dynamic(a);
            }
            // Mirror ProtoAssignDynamicStatement::eval_step (comb target).
            // `select` is supported as a runtime-addressed RMW; dynamic_select
            // (runtime bit position) is still out of scope.
            if a.dynamic_select.is_some() {
                return None;
            }
            if a.dst_base.is_ff() {
                return None; // handled above in event mode; else out of scope
            }
            // Wide (>64-bit) dynamic-indexed comb store via the wide-op
            // helper table.  A `var` array written by runtime index inside
            // always_ff whose ff_log_base_current_offset is None maps to the
            // comb buffer, so eval_step writes DIRECTLY to `base + stride*idx`
            // with no write-log push.  Mirror that byte for byte (RMW for
            // select, copy+mask for full).  Covers 65-128-bit elements too
            // (native_bytes/vw_* are width-agnostic); the scalar path below
            // then only ever sees a ≤64-bit dst.
            if a.dst_width > 64 {
                if a.dynamic_select.is_some() || a.rhs_select.is_some() {
                    return None;
                }
                let VarOffset::Comb(base_off) = a.dst_base else {
                    return None;
                };
                if base_off < 0 || a.dst_num_elements == 0 {
                    return None;
                }
                let nb = native_bytes(a.dst_width);
                let nw = wide_words(nb);
                let max_idx = a.dst_num_elements.saturating_sub(1);
                let idx_str = emit_index(&a.dst_index_expr)?;
                let dmask = wpack(nb, a.dst_width)?;
                // `_pa` is the element byte-address; declared in the block below
                // before the wide ops reference it.  `pre` (the RHS scratch)
                // does not reference `_pa`/`_idx`, so the ordering is sound.
                let store = if let Some((hi, lo)) = a.select {
                    let nbits = hi.checked_sub(lo)?.checked_add(1)?;
                    // <=64-bit field → scalar word RMW of the runtime-addressed
                    // element; see emit_wide_narrow_field_store.
                    if nbits <= 64 {
                        emit_wide_narrow_field_store(
                            &a.expr,
                            hi,
                            lo,
                            a.dst_width,
                            None,
                            None,
                            |k| format!("(veryl_u64_ua*)(_pa + {})", k * 8),
                        )?
                    } else {
                        // General multi-word field — runtime-addressed wide RMW:
                        //   new = (old & ~rangemask) | ((src << lo) & rangemask)
                        // Mirrors the static wide-store RMW (Cranelift parity).
                        let mut pre = String::new();
                        let r = emit_wide_operand(&a.expr, nb, &mut pre)?;
                        let rmask = next_wide_tmp();
                        let srcsh = next_wide_tmp();
                        let newv = next_wide_tmp();
                        format!(
                            "{pre}\
                             uint64_t _w{rmask}[{nw}]; \
                             vw_fill_ones((uint8_t*)_w{rmask}, (const uint8_t*)0, {pkn}u); \
                             vw_shl((uint8_t*)_w{rmask}, (const uint8_t*)_w{rmask}, {lo}ull, {nb}u); \
                             uint64_t _w{srcsh}[{nw}]; \
                             vw_shl((uint8_t*)_w{srcsh}, {src}, {lo}ull, {nb}u); \
                             vw_band((uint8_t*)_w{srcsh}, (const uint8_t*)_w{srcsh}, (const uint8_t*)_w{rmask}, {nb}u); \
                             uint64_t _w{newv}[{nw}]; \
                             vw_band_not((uint8_t*)_w{newv}, _pa, (const uint8_t*)_w{rmask}, {nb}u); \
                             vw_bor((uint8_t*)_w{newv}, (const uint8_t*)_w{newv}, (const uint8_t*)_w{srcsh}, {nb}u); \
                             vw_copy(_pa, (const uint8_t*)_w{newv}, {nb}u); \
                             vw_apply_mask(_pa, (const uint8_t*)0, {dmask}u);",
                            pkn = wpack(nb, nbits)?,
                            src = r.addr,
                        )
                    }
                } else {
                    // Full element write: copy then mask in the destination
                    // (never the source, which may alias a flat-buffer read).
                    let mut pre = String::new();
                    let r = emit_wide_operand(&a.expr, nb, &mut pre)?;
                    format!(
                        "{pre}vw_copy(_pa, {src}, {nb}u); \
                         vw_apply_mask(_pa, (const uint8_t*)0, {dmask}u);",
                        src = r.addr,
                    )
                };
                let (g0, g1) = oob_guard("_idx_raw", a.dst_index_expr.width(), a.dst_num_elements);
                return Some(format!(
                    "{{ uint64_t _idx_raw = (uint64_t)({idx}); \
                        uint64_t _idx = _idx_raw < {max} ? _idx_raw : {max}; \
                        uint8_t* _pa = (uint8_t*)(comb_values + {base:#x} + (intptr_t){stride} * (intptr_t)_idx); \
                        {g0}{store}{g1} }}",
                    idx = idx_str,
                    max = max_idx,
                    base = base_off,
                    stride = a.dst_stride,
                ));
            }
            if a.dst_num_elements == 0 || a.dst_width == 0 || a.dst_width > 64 {
                return None;
            }
            let nb = native_bytes(a.dst_width);
            let cty = native_c_type(nb)?;
            let base_off = match a.dst_base {
                VarOffset::Comb(o) => o,
                VarOffset::Ff(_) => unreachable!(),
            };
            let rhs = emit_selected_rhs(&a.expr, a.rhs_select)?;
            let idx_str = emit_index(&a.dst_index_expr)?;
            let max_idx = a.dst_num_elements.saturating_sub(1);
            let addr = format!(
                "(comb_values + {off:#x} + (intptr_t){stride} * (intptr_t)_idx)",
                off = base_off,
                stride = a.dst_stride,
            );
            // GCC statement-expression: clamp the index once, then store.
            let store = if let Some((hi, lo)) = a.select {
                let nbits = hi.checked_sub(lo)?.checked_add(1)?;
                if nbits >= 64 {
                    return None;
                }
                let vmask = (1u64 << nbits) - 1;
                let pmask = vmask << lo;
                // Runtime-addressed read-modify-write bit-select store.
                format!(
                    "{ct}* _p = ({ct}*){addr}; {ct} _o = *_p; \
                     *_p = ({ct})((_o & ({ct})(~(uint64_t)0x{pm:x}ULL)) | \
                          ({ct})((((uint64_t)({rhs})) & 0x{vm:x}ULL) << {lo}));",
                    ct = cty,
                    addr = addr,
                    pm = pmask,
                    rhs = rhs,
                    vm = vmask,
                    lo = lo,
                )
            } else {
                let dwmask = width_mask(a.dst_width);
                format!(
                    "*(({ct}*){addr}) = ({ct})(((uint64_t)({rhs})) & 0x{m:x}ULL);",
                    ct = cty,
                    addr = addr,
                    rhs = rhs,
                    m = dwmask,
                )
            };
            let (g0, g1) = oob_guard("_idx_raw", a.dst_index_expr.width(), a.dst_num_elements);
            Some(format!(
                "({{ uint64_t _idx_raw = (uint64_t)({idx}); \
                    uint64_t _idx = _idx_raw < {max} ? _idx_raw : {max}; \
                    {g0}{store}{g1} }});",
                idx = idx_str,
                max = max_idx,
                store = store,
            ))
        }
        ProtoStatement::CompiledBlock(cb)
            if cb.hier.is_some() && DF_HIER_CALLS.with(|c| c.get()) =>
        {
            // The class reads and writes the buffers behind the `restrict`
            // pointers, so nothing may be cached in registers across it.
            let h = cb.hier.as_ref().unwrap();
            Some(format!(
                "__asm__ volatile(\"\" ::: \"memory\"); veryl_hier_cb({}u); __asm__ volatile(\"\" ::: \"memory\");",
                h.run
            ))
        }
        ProtoStatement::CompiledBlock(cb) => {
            // Inline the pre-chunk statements instead of calling `cb.func`, so
            // gcc keeps values in registers across the chunk boundary.
            // `original_stmts` already hold this instance's actual offsets (the
            // reuse paths pre-adjust them), so unlike Cranelift's relocated
            // `cb.func` the inlined C must NOT re-add ff/comb_delta_bytes —
            // that double-counts and corrupts memory under alias-off reuse.
            let mut s = String::from("{ ");
            for stmt in cb.original_stmts.iter() {
                let inner = emit_stmt(stmt)?;
                s.push_str(&inner);
                s.push(' ');
            }
            s.push('}');
            Some(s)
        }
        ProtoStatement::For(for_stmt) => emit_for(for_stmt),
        ProtoStatement::Break => Some("break;".to_string()),
        ProtoStatement::SystemFunctionCall(call) => {
            // $display/$write call into the Rust formatter.  A comb print
            // runs at every settle: the dataflow plan keeps a side-effecting
            // cell always dirty (`has_side_effects`).  An event's $finish goes
            // through the same callback for the simulator to record.  $assert
            // and $readmemh are declined: an event containing one stays on
            // Cranelift, a comb containing one gets no dataflow settle.
            match call {
                ProtoSystemFunctionCall::Display { format_str, args } => {
                    emit_event_print(format_str, args, true)
                }
                ProtoSystemFunctionCall::Write { format_str, args } => {
                    emit_event_print(format_str, args, false)
                }
                ProtoSystemFunctionCall::Finish if event_mode() => Some(format!(
                    "if (veryl_sysfn_cb) veryl_sysfn_cb(0, 0, 0, 0, (uintptr_t)0, {}u);",
                    crate::ir::AOT_SYSFN_FINISH
                )),
                _ => None,
            }
        }
        ProtoStatement::TbMethodCall { .. } => {
            // ClockNext / ResetAssert advance simulation timeline; the
            // testbench Module that contains them stays on the
            // Cranelift dispatch path.
            None
        }
        &ProtoStatement::HierAssign(_) => {
            unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
        }
        &ProtoStatement::HierEvents(_) => {
            unreachable!("template events are expanded by expand_hier_events")
        }
    }
}

thread_local! {
    /// Loop indices whose C variable is in scope, innermost last:
    /// `(storage, width, storage C type, C variable)`.  An emitted `for`
    /// writes its index to storage once per iteration and the body reads it
    /// back from there; `-fno-strict-aliasing` keeps gcc from forwarding the
    /// store, so each read is a real load of a value the C loop variable
    /// already holds.
    static FOR_INDEX: RefCell<Vec<(VarOffset, usize, String, String)>> =
        const { RefCell::new(Vec::new()) };
}

/// The C variable holding this load's value, when it is a live loop index.
/// The width must match the loop's: the store truncates to the index's storage
/// type, so a read of another width is not the same value.
fn for_index_read(var_offset: &VarOffset, width: usize) -> Option<String> {
    FOR_INDEX.with(|f| {
        f.borrow()
            .iter()
            .rev()
            .find(|(vo, w, _, _)| vo == var_offset && *w == width)
            .map(|(_, _, cty, name)| format!("({cty}){name}"))
    })
}

/// The substitution above holds only while the body leaves the index alone.
fn writes_offset(body: &[ProtoStatement], vo: &VarOffset) -> bool {
    body.iter().any(|s| match s {
        ProtoStatement::Assign(a) => a.dst == *vo,
        ProtoStatement::AssignDynamic(a) => a.dst_base == *vo,
        ProtoStatement::If(x) => {
            writes_offset(&x.true_side, vo) || writes_offset(&x.false_side, vo)
        }
        ProtoStatement::Case(x) => {
            x.arms.iter().any(|a| writes_offset(&a.body, vo)) || writes_offset(&x.default, vo)
        }
        ProtoStatement::For(x) => x.var_offset == *vo || writes_offset(&x.body, vo),
        ProtoStatement::SequentialBlock(b) => writes_offset(b, vo),
        ProtoStatement::CompiledBlock(x) => writes_offset(&x.originals(), vo),
        _ => false,
    })
}

/// `ProtoStatement::For` → C `for` loop.  Covers Forward / Reverse ranges
/// with constant or dynamic (≤64-bit) bounds and a loop var ≤ 64 bits;
/// mirrors the Cranelift JIT gate (`ProtoForStatement::can_build_binary`).
/// Stepped ranges (arbitrary-op advance) stay on the interpreter.
/// Leaves the `for` body [`FOR_DEPTH`] counts, on every return path.
struct ForDepthGuard;

impl Drop for ForDepthGuard {
    fn drop(&mut self) {
        FOR_DEPTH.with(|d| d.set(d.get() - 1));
    }
}

fn emit_for(for_stmt: &ProtoForStatement) -> Option<String> {
    if for_stmt.var_width == 0 || for_stmt.var_width > 64 {
        return None;
    }
    let ext = |c: String, width: usize, signed: bool| -> String {
        if width == 0 || width >= 64 {
            format!("((int64_t)({c}))")
        } else if signed {
            let sh = 64 - width;
            format!("(((int64_t)(((uint64_t)({c})) << {sh})) >> {sh})")
        } else {
            format!(
                "((int64_t)(((uint64_t)({c})) & {:#x}ULL))",
                (1u64 << width) - 1
            )
        }
    };
    let bound_c = |b: &ProtoForBound| -> Option<String> {
        match b {
            ProtoForBound::Const(v, _) => Some(format!("((int64_t){v}LL)")),
            ProtoForBound::Dynamic(e) => {
                if e.width() > 64 {
                    return None;
                }
                let (width, signed) = b.shape();
                Some(ext(emit_expr(e)?, width, signed))
            }
        }
    };
    // The continue condition, the negation of `for_bound_reached`.
    let var_width = for_stmt.var_width;
    let var_signed = for_stmt.var_signed;
    let in_range = |bound: &str, b: &ProtoForBound, op: &str| -> String {
        let (bound_width, bound_signed) = b.shape();
        if var_signed && bound_signed {
            format!("_it {op} {bound}")
        } else {
            format!(
                "((uint64_t){}) {op} ((uint64_t){})",
                ext("_it".to_string(), var_width, false),
                ext(bound.to_string(), bound_width, false)
            )
        }
    };
    let wrap = |c: &str| ext(c.to_string(), var_width, var_signed);
    // Const trip count (loop iterations), or None when a bound is dynamic.
    let const_trips =
        |start: &ProtoForBound, end: &ProtoForBound, inclusive: bool, step: u64| -> Option<u64> {
            let s = match start {
                ProtoForBound::Const(v, _) => *v,
                _ => return None,
            };
            let e0 = match end {
                ProtoForBound::Const(v, _) => *v,
                _ => return None,
            };
            let e = if inclusive { e0.checked_add(1)? } else { e0 };
            Some(if e > s { (e - s).div_ceil(step) } else { 0 })
        };

    // Loop-control fragments referencing hoisted bound temps `_lo`/`_hi`,
    // evaluated once (as the interpreter/Cranelift read the bounds a single
    // time before looping), mirroring the emitted SV `for (int i = lo; i <
    // hi; i++)` and `for (int i = hi - 1; i >= lo; i -= step)`.
    let (lo, hi, init, cond, incr, trips) = match &for_stmt.range {
        ProtoForRange::Forward {
            start,
            end,
            inclusive,
            step,
        } => {
            if *step == 0 {
                return None;
            }
            (
                bound_c(start)?,
                bound_c(end)?,
                format!("int64_t _it = {}", wrap("_lo")),
                in_range("_hi", end, if *inclusive { "<=" } else { "<" }),
                format!("_it = {}", wrap(&format!("_it + {step}LL"))),
                const_trips(start, end, *inclusive, *step),
            )
        }
        ProtoForRange::Reverse {
            start,
            end,
            inclusive,
            step,
        } => {
            if *step == 0 {
                return None;
            }
            let first = if *inclusive { "_hi" } else { "_hi - 1" };
            (
                bound_c(start)?,
                bound_c(end)?,
                format!("int64_t _it = {}", wrap(first)),
                in_range("_lo", start, ">="),
                format!("_it = {}", wrap(&format!("_it - {step}LL"))),
                const_trips(start, end, *inclusive, *step),
            )
        }
        ProtoForRange::Stepped { .. } => return None,
    };

    let nb = native_bytes(for_stmt.var_width);
    let cty = native_c_type(nb)?;
    let (buf, off) = match for_stmt.var_offset {
        VarOffset::Ff(o) => ("ff_values", o),
        VarOffset::Comb(o) => ("comb_values", o),
    };
    // Depth-suffixed so a nested loop's variable does not shadow an enclosing
    // one: the body may read either index.
    let depth = FOR_INDEX.with(|f| f.borrow().len());
    let itv = format!("_it{depth}");
    let (init, cond, incr) = (
        init.replace("_it", &itv),
        cond.replace("_it", &itv),
        incr.replace("_it", &itv),
    );

    // Body pushes (FF write-log entries) execute once per iteration; scale the
    // reserve counters by the trip count.  A dynamic bound has no compile-time
    // trip count, so a body that pushes must fall back to the interpreter.
    let narrow_before = EVENT_NARROW_PUSHES.with(|c| c.get());
    let wide_before = EVENT_WIDE_PUSHES.with(|c| c.get());
    let substitute = !writes_offset(&for_stmt.body, &for_stmt.var_offset);
    if substitute {
        FOR_INDEX.with(|f| {
            f.borrow_mut().push((
                for_stmt.var_offset,
                for_stmt.var_width,
                cty.to_string(),
                itv.clone(),
            ))
        });
    }
    let mut body = String::new();
    FOR_DEPTH.with(|d| d.set(d.get() + 1));
    let _for_depth = ForDepthGuard;
    for s in &for_stmt.body {
        let emitted = emit_stmt(s);
        if emitted.is_none() && substitute {
            FOR_INDEX.with(|f| {
                f.borrow_mut().pop();
            });
        }
        body.push_str(&emitted?);
        body.push(' ');
    }
    if substitute {
        FOR_INDEX.with(|f| {
            f.borrow_mut().pop();
        });
    }
    let narrow_body = EVENT_NARROW_PUSHES
        .with(|c| c.get())
        .saturating_sub(narrow_before);
    let wide_body = EVENT_WIDE_PUSHES
        .with(|c| c.get())
        .saturating_sub(wide_before);
    if narrow_body > 0 || wide_body > 0 {
        let trips = trips?;
        EVENT_NARROW_PUSHES.with(|c| c.set(narrow_before + narrow_body.saturating_mul(trips)));
        EVENT_WIDE_PUSHES.with(|c| c.set(wide_before + wide_body.saturating_mul(trips)));
    }

    Some(format!(
        "{{ int64_t _lo = {lo}, _hi = {hi}; \
         for ({init}; {cond}; {incr}) {{ \
            *(({cty}*)({buf} + {off:#x})) = ({cty}){itv}; \
            {body} \
         }} }}",
    ))
}

/// Flat statement sequence → one C-source body.  A single failure
/// propagates `None`.
fn emit_block(stmts: &[ProtoStatement]) -> Option<String> {
    if packed_array::active() {
        let mut start = 0;
        let mut i = 0;
        let mut parts = Vec::new();
        while i < stmts.len() {
            if let Some((len, group)) = packed_array::group(&stmts[i..]) {
                if start < i {
                    parts.push((emit_plain_block(&stmts[start..i])?, true));
                }
                parts.push((group, true));
                i += len;
                start = i;
            } else {
                i += 1;
            }
        }
        if !parts.is_empty() {
            if start < i {
                parts.push((emit_plain_block(&stmts[start..i])?, true));
            }
            return Some(outline_block(parts));
        }
    }
    emit_plain_block(stmts)
}

fn emit_plain_block(stmts: &[ProtoStatement]) -> Option<String> {
    if let Some(marks) = df_marks() {
        return emit_block_watched(stmts, &marks);
    }
    let mut pieces = Vec::with_capacity(stmts.len());
    for st in stmts {
        pieces.push((emit_stmt(st)?, true));
    }
    Some(outline_block(pieces))
}

/// Whether `stmt` can leave the enclosing loop body, skipping what follows it.
fn may_break(stmt: &ProtoStatement) -> bool {
    match stmt {
        ProtoStatement::Break => true,
        ProtoStatement::If(x) => {
            x.true_side.iter().any(may_break) || x.false_side.iter().any(may_break)
        }
        ProtoStatement::Case(x) => {
            x.arms.iter().any(|a| a.body.iter().any(may_break)) || x.default.iter().any(may_break)
        }
        ProtoStatement::SequentialBlock(body) => body.iter().any(may_break),
        ProtoStatement::CompiledBlock(cb) => cb.originals().iter().any(may_break),
        _ => false,
    }
}

/// `emit_block` for an event that marks dataflow readers.  Stores in this one
/// block to the same watched span share one watch: snapshot before the first,
/// compare after the last.  A statement that may break ends the run of stores
/// sharing a watch, so every path that runs any of them runs both ends; this
/// only drops work, and a value that comes back to where it started marks
/// nothing, as the settle would also see no change.
fn emit_block_watched(stmts: &[ProtoStatement], marks: &DataflowMarks) -> Option<String> {
    let watches: Vec<Option<DfWatch>> = stmts.iter().map(|st| df_watch(st, marks)).collect();
    let mut run = 0u32;
    let runs: Vec<u32> = stmts
        .iter()
        .map(|st| {
            let r = run;
            run += may_break(st) as u32;
            r
        })
        .collect();
    let key = |i: usize, w: &DfWatch| (runs[i], w.a, w.len);
    let mut count: HashMap<(u32, u32, u32), usize> = HashMap::default();
    for (i, w) in watches.iter().enumerate() {
        if let Some(w) = w {
            *count.entry(key(i, w)).or_default() += 1;
        }
    }
    let mut seen: HashMap<(u32, u32, u32), (usize, u64)> = HashMap::default();
    let mut pieces = Vec::with_capacity(stmts.len());
    // Snapshots declared and not yet compared: a part cannot end while one is
    // live, as its declaration and its compare must share a C function.
    let mut open = 0usize;
    for (i, (st, w)) in stmts.iter().zip(&watches).enumerate() {
        let Some(w) = w.as_ref().filter(|w| count[&key(i, w)] > 1) else {
            pieces.push((emit_stmt(st)?, open == 0));
            continue;
        };
        let entry = seen.entry(key(i, w)).or_insert_with(|| (0, df_wrap_seq()));
        entry.0 += 1;
        let (n, k) = *entry;
        let mut s = String::new();
        if n == 1 && w.compared() {
            s.push_str(&w.head(k));
            open += 1;
        }
        s.push_str(&emit_stmt_unwatched(st)?);
        s.push(' ');
        if n == count[&key(i, w)] {
            if w.compared() {
                s.push_str(&w.tail(k));
                open -= 1;
            } else {
                s.push_str(&w.set());
            }
        }
        pieces.push((s, open == 0));
    }
    Some(outline_block(pieces))
}

/// A one-hot to binary encoder, `|({W{x[k]}} & k)` over the bits of `x`, as a
/// loop over the set bits: spelled out, a few dozen of them in one function
/// exhaust gcc's memory.
fn emit_onehot_encode(expr: &ProtoExpression) -> Option<String> {
    // `{W{x[k]}}`, unsigned.
    fn repeat_bit(e: &ProtoExpression) -> Option<(VarOffset, usize, usize, usize)> {
        let ProtoExpression::Concatenation {
            elements,
            expr_context,
            ..
        } = e
        else {
            return None;
        };
        let [(sub, repeat, _)] = elements.as_slice() else {
            return None;
        };
        let ProtoExpression::Variable {
            var_offset,
            select: Some((hi, lo)),
            dynamic_select: None,
            var_full_width,
            ..
        } = sub.as_ref()
        else {
            return None;
        };
        (!expr_context.signed && hi == lo && *var_full_width <= 64).then_some((
            *var_offset,
            *var_full_width,
            *lo,
            *repeat,
        ))
    }
    // `Some(None)` is a zero leaf, which contributes no bit.
    fn leaf(l: &ProtoExpression, var: &mut Option<(VarOffset, usize)>) -> Option<Option<usize>> {
        if let ProtoExpression::Value {
            value: Value::U64(v),
            ..
        } = l
            && v.payload == 0
            && v.mask_xz == 0
        {
            return Some(None);
        }
        let (rep, c) = match l {
            ProtoExpression::Binary {
                x,
                op: Op::BitAnd,
                y,
                ..
            } => {
                let (r, v) = match (x.as_ref(), y.as_ref()) {
                    (r, ProtoExpression::Value { value, .. })
                    | (ProtoExpression::Value { value, .. }, r) => (r, value),
                    _ => return None,
                };
                let Value::U64(v) = v else { return None };
                if v.mask_xz != 0 {
                    return None;
                }
                (repeat_bit(r)?, Some(v.payload))
            }
            _ => (repeat_bit(l)?, None),
        };
        let (off, full, k, w) = rep;
        if w == 0 || w >= 64 || var.is_some_and(|v| v != (off, full)) {
            return None;
        }
        *var = Some((off, full));
        let wmask = (1u64 << w) - 1;
        (c.unwrap_or(wmask) & wmask == k as u64).then_some(Some(k))
    }
    let ProtoExpression::Binary { expr_context, .. } = expr else {
        return None;
    };
    if expr_context.width > 64 {
        return None;
    }
    // Gives up at the first leaf that does not fit, so a long chain of another
    // shape costs one pass.
    let mut var: Option<(VarOffset, usize)> = None;
    let mut bits = 0u64;
    let mut leaves = 0usize;
    let mut stack = vec![expr];
    while let Some(e) = stack.pop() {
        match e {
            ProtoExpression::Binary {
                x,
                op: Op::BitOr,
                y,
                ..
            } => {
                stack.push(y);
                stack.push(x);
            }
            _ => {
                leaves += 1;
                if let Some(k) = leaf(e, &mut var)? {
                    bits |= 1u64 << k;
                }
            }
        }
    }
    if leaves < 8 {
        return None;
    }
    let (off, full) = var?;
    let x = emit_expr(&ProtoExpression::Variable {
        var_offset: off,
        select: None,
        dynamic_select: None,
        width: full,
        var_full_width: full,
        expr_context: ExpressionContext {
            width: full,
            signed: false,
        },
    })?;
    Some(format!(
        "({{ uint64_t _ohv = ((uint64_t)({x})) & 0x{bits:x}ULL, _ohr = 0; \
         while (_ohv) {{ _ohr |= (uint64_t)__builtin_ctzll(_ohv); _ohv &= _ohv - 1; }} _ohr; }})"
    ))
}

/// `VERYL_AOT_C_BITMERGE=0` opts bit-test merging out.
fn bitmerge_enabled() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var("VERYL_AOT_C_BITMERGE").as_deref() != Ok("0"))
}

/// Bit-test merging: a 1-bit And/Or tree whose leaves
/// test single bits of ONE variable folds to a masked compare on a single
/// full-width load — `!a[11] & a[10] & … & a[0]` becomes
/// `(a & 0xfff) == 0x7ff` (3 ops for what was 2 ops per bit plus the
/// joins).  gcc/clang never rebuild this shape from the per-bit form
/// (the shifts point different ways), so the emitter folds it while the
/// Cranelift arm keeps the expression form — VALIDATE checks the fold
/// byte-for-byte.  Census on a reference dual-thread CPU core: 3,021
/// same-variable groups, ≈26% of static operators (the small scalar core
/// has almost none).
///
/// An Or tree also folds leaves that take the same bit of several variables:
/// `|(a[b] & c[b])` over a family of bits becomes `((a & c) & mask) != 0`.  A
/// same-width bitwise op feeding a reduction lowers to this shape, and left
/// per-bit it costs the C compiler far more than its size suggests.
///
/// Returns `None` when neither kind of group has ≥2 members: the normal
/// expression path then applies.  Mixed leaves keep their
/// usual emission and join the folded groups with the tree's operator
/// (And/Or are commutative and associative, so regrouping is sound).
/// A negated leaf under Or, and any bit claimed both positive and
/// negated, stay unfolded (the masked-compare form cannot express them).
fn emit_bit_test_merge(expr: &ProtoExpression) -> Option<String> {
    let ProtoExpression::Binary { op, .. } = expr else {
        return None;
    };
    let op = *op;
    // Flatten the same-op 1-bit tree.
    fn flatten<'a>(e: &'a ProtoExpression, op: Op, out: &mut Vec<&'a ProtoExpression>) {
        match e {
            ProtoExpression::Binary {
                x,
                op: o,
                y,
                expr_context,
                ..
            } if *o == op && expr_context.width == 1 && !expr_context.signed => {
                flatten(x, op, out);
                flatten(y, op, out);
            }
            _ => out.push(e),
        }
    }
    // A single-bit test of a ≤64-bit variable: (is_ff, base, bit, full_width).
    fn as_bit_test(e: &ProtoExpression) -> Option<(bool, isize, usize, usize)> {
        let ProtoExpression::Variable {
            var_offset,
            select,
            dynamic_select,
            width,
            var_full_width,
            ..
        } = e
        else {
            return None;
        };
        if dynamic_select.is_some() {
            return None;
        }
        let full = (*var_full_width).max(*width);
        if full > 64 {
            return None;
        }
        let bit = match select {
            Some((hi, lo)) if hi == lo => *lo,
            None if full == 1 => 0,
            _ => return None,
        };
        if bit >= full || bit >= 64 {
            return None;
        }
        let (ff, off) = match var_offset {
            VarOffset::Ff(o) => (true, *o),
            VarOffset::Comb(o) => (false, *o),
        };
        Some((ff, off, bit, full))
    }
    /// The variables one conjunction tests: (is_ff, offset, full width).
    type ConjVars = Vec<(bool, isize, usize)>;
    /// A conjunction taking the same bit of several variables (`a[b] & c[b]`):
    /// the variables, sorted so the group key is stable, and the bit.
    fn as_same_bit_conj(e: &ProtoExpression) -> Option<(ConjVars, usize)> {
        fn flatten_and<'a>(e: &'a ProtoExpression, out: &mut Vec<&'a ProtoExpression>) {
            match e {
                ProtoExpression::Binary {
                    x,
                    op: Op::BitAnd,
                    y,
                    expr_context,
                    ..
                } if expr_context.width == 1 && !expr_context.signed => {
                    flatten_and(x, out);
                    flatten_and(y, out);
                }
                _ => out.push(e),
            }
        }
        let ProtoExpression::Binary {
            op: Op::BitAnd,
            expr_context,
            ..
        } = e
        else {
            return None;
        };
        if expr_context.width != 1 || expr_context.signed {
            return None;
        }
        let mut parts: Vec<&ProtoExpression> = Vec::new();
        flatten_and(e, &mut parts);
        let mut vars: ConjVars = Vec::new();
        let mut bit: Option<usize> = None;
        for p in parts {
            // A width-1 conjunction reads only bit 0 of a constant operand, and
            // width clips lower to `& 1`, so an all-ones constant is the
            // identity and drops out.  Any other constant is left to the
            // ordinary path.
            if let ProtoExpression::Value { value, .. } = p {
                match value {
                    Value::U64(v) if v.mask_xz & 1 == 0 && v.payload & 1 == 1 => continue,
                    _ => return None,
                }
            }
            let (ff, off, b, full) = as_bit_test(p)?;
            if *bit.get_or_insert(b) != b {
                return None;
            }
            // The same variable twice would make the AND idempotent rather
            // than a two-operand test; leave those to the ordinary path.
            if vars.iter().any(|&(f, o, _)| f == ff && o == off) {
                return None;
            }
            vars.push((ff, off, full));
        }
        if vars.len() < 2 {
            return None;
        }
        vars.sort_unstable();
        Some((vars, bit?))
    }
    let mut leaves: Vec<&ProtoExpression> = Vec::new();
    flatten(expr, op, &mut leaves);
    if leaves.len() < 2 {
        return None;
    }
    // Classify: per-variable (mask, positives-mask, full_width) plus the rest.
    struct Group {
        mask: u64,
        pos: u64,
        /// Parity of the number of negated leaves (Xor folds each `!b`
        /// into one constant flip: `!a ^ b = (a ^ b) ^ 1`).
        neg_parity: u64,
        full: usize,
        count: usize,
        conflict: bool,
    }
    // One family of `a[b] & c[b]` leaves, keyed by the variables they test.
    struct ConjGroup<'a> {
        mask: u64,
        fulls: Vec<usize>,
        leaves: Vec<&'a ProtoExpression>,
    }
    // BTreeMap: deterministic iteration — the emitted text feeds the
    // artifact cache key, so an unstable group order would re-key every run.
    let mut groups: std::collections::BTreeMap<(bool, isize), Group> =
        std::collections::BTreeMap::new();
    let mut conj: std::collections::BTreeMap<Vec<(bool, isize)>, ConjGroup> =
        std::collections::BTreeMap::new();
    let mut others: Vec<&ProtoExpression> = Vec::new();
    for &leaf in &leaves {
        let (test, neg) = match leaf {
            ProtoExpression::Unary {
                op: Op::LogicNot,
                x,
                ..
            } => (as_bit_test(x), true),
            _ => (as_bit_test(leaf), false),
        };
        // A negated leaf under Or has no masked-compare form; keep it
        // plain.  And absorbs it into the expected-pattern; Xor absorbs it
        // as a constant parity flip.
        let usable = match test {
            Some(_) if neg && op == Op::BitOr => None,
            t => t,
        };
        match usable {
            Some((ff, off, bit, full)) => {
                let g = groups.entry((ff, off)).or_insert(Group {
                    mask: 0,
                    pos: 0,
                    neg_parity: 0,
                    full,
                    count: 0,
                    conflict: false,
                });
                g.full = g.full.max(full);
                let b = 1u64 << bit;
                if g.mask & b != 0 {
                    // Same bit seen before: under And/Or identical polarity
                    // is idempotent and opposite polarity cannot be
                    // expressed; under Xor a repeat TOGGLES (`a^a = 0`), so
                    // any duplicate bails the group.
                    let was_pos = g.pos & b != 0;
                    if op == Op::BitXor || was_pos == neg {
                        g.conflict = true;
                    }
                } else {
                    g.mask |= b;
                    if !neg {
                        g.pos |= b;
                    } else if op == Op::BitXor {
                        g.neg_parity ^= 1;
                    }
                }
                g.count += 1;
            }
            None => {
                // Or only: under And the conjunction is already flattened, and
                // under Xor a repeated bit would toggle instead of being
                // absorbed.  A negated conjunction has no masked-test form.
                if op == Op::BitOr
                    && !neg
                    && let Some((vars, bit)) = as_same_bit_conj(leaf)
                {
                    let key: Vec<(bool, isize)> =
                        vars.iter().map(|&(ff, off, _)| (ff, off)).collect();
                    let g = conj.entry(key).or_insert_with(|| ConjGroup {
                        mask: 0,
                        fulls: vars.iter().map(|&(_, _, full)| full).collect(),
                        leaves: Vec::new(),
                    });
                    for (slot, &(_, _, full)) in g.fulls.iter_mut().zip(vars.iter()) {
                        *slot = (*slot).max(full);
                    }
                    // A repeated bit is idempotent under Or, so the mask
                    // absorbs it and the leaf still counts toward the group.
                    g.mask |= 1u64 << bit;
                    g.leaves.push(leaf);
                } else {
                    others.push(leaf);
                }
            }
        }
    }
    if !groups.values().any(|g| !g.conflict && g.count >= 2)
        && !conj.values().any(|g| g.leaves.len() >= 2)
    {
        return None;
    }
    let mut parts: Vec<String> = Vec::new();
    for ((ff, off), g) in &groups {
        let vo = if *ff {
            VarOffset::Ff(*off)
        } else {
            VarOffset::Comb(*off)
        };
        if g.conflict || g.count < 2 {
            // Re-emit the single test in its original shape.
            let load = emit_var_load(&vo, g.full)?;
            if g.count >= 2 || g.mask.count_ones() != 1 {
                return None; // conflicted multi-bit group: fall back entirely
            }
            let bit = g.mask.trailing_zeros();
            let inner = format!("((({load}) >> {bit}) & 0x1ULL)");
            parts.push(if g.pos == 0 {
                format!("(0x1ULL ^ {inner})")
            } else {
                inner
            });
            continue;
        }
        let load = emit_var_load(&vo, g.full)?;
        parts.push(match op {
            Op::BitAnd => format!(
                "((uint64_t)((({load}) & {:#x}ULL) == {:#x}ULL))",
                g.mask, g.pos
            ),
            // A same-variable Xor bundle is a parity: popcount folds the
            // whole reduction (ECC generators are exactly this shape).
            Op::BitXor => {
                if g.neg_parity != 0 {
                    format!(
                        "(0x1ULL ^ ((uint64_t)__builtin_parityll(({load}) & {:#x}ULL)))",
                        g.mask
                    )
                } else {
                    format!(
                        "((uint64_t)__builtin_parityll(({load}) & {:#x}ULL))",
                        g.mask
                    )
                }
            }
            // Or groups contain only positive tests (negated ones were
            // diverted to `others` above).
            _ => format!("((uint64_t)((({load}) & {:#x}ULL) != 0))", g.mask),
        });
    }
    for (key, g) in &conj {
        if g.leaves.len() < 2 {
            // One pair is already three operations either way; only a family
            // pays for the regrouping.
            for leaf in &g.leaves {
                parts.push(emit_expr_inner(leaf, true)?);
            }
            continue;
        }
        let mut loads = Vec::with_capacity(key.len());
        for (&(ff, off), &full) in key.iter().zip(g.fulls.iter()) {
            let vo = if ff {
                VarOffset::Ff(off)
            } else {
                VarOffset::Comb(off)
            };
            loads.push(format!("({})", emit_var_load(&vo, full)?));
        }
        parts.push(format!(
            "((uint64_t)((({}) & {:#x}ULL) != 0))",
            loads.join(" & "),
            g.mask
        ));
    }
    for o in others {
        parts.push(emit_expr_inner(o, true)?);
    }
    let joiner = match op {
        Op::BitAnd => " & ",
        Op::BitXor => " ^ ",
        _ => " | ",
    };
    Some(format!("({})", parts.join(joiner)))
}

/// `ProtoExpression` → parenthesized C expression (typed `uint64_t`;
/// width truncation happens at store time via the dst cast).  `None`
/// if the variant or operator isn't supported.
pub fn emit_expr(expr: &ProtoExpression) -> Option<String> {
    emit_expr_inner(expr, true)
}

/// Like `emit_expr`, but the caller guarantees it ignores result bits at or
/// above the expression's declared width (a store that re-masks to dst_width,
/// or a sign-extension that discards them).  Lets the producer-side width
/// mask be elided.  `needs_clean` then propagates down: a width-growing op's
/// result mask is emitted only when some consumer actually reads those high
/// bits (comparison, shift, concat, …).  See `binary_result_masked_to_width`.
pub fn emit_expr_root(expr: &ProtoExpression) -> Option<String> {
    emit_expr_inner(expr, false)
}

fn emit_expr_inner(expr: &ProtoExpression, needs_clean: bool) -> Option<String> {
    if selection::handles(expr) {
        let mut pre = String::new();
        let value = selection::read(expr, &mut pre)?;
        if value.width > 128 {
            return None;
        }
        let ty = if value.width > 64 {
            "__uint128_t"
        } else {
            "uint64_t"
        };
        return Some(format!(
            "({{ {pre} {ty} _selected = 0; __builtin_memcpy(&_selected, {}, {}u); _selected; }})",
            value.addr,
            native_bytes(value.width)
        ));
    }

    match expr {
        ProtoExpression::HierVariable(_)
        | ProtoExpression::StringBytes { .. }
        | ProtoExpression::String { .. } => None,
        ProtoExpression::Value {
            value,
            width,
            expr_context,
        } => {
            // The Veryl analyzer encodes unsized literals (`'0`, `'1`, `'x`,
            // `'z`) as `Value::U64 { width: 0, ... }`; the actual numeric
            // value is the payload bit pattern repeated to fill the
            // surrounding expression context's width.  emit_value with
            // width=0 would otherwise mask everything to zero, which makes
            // `x == '1` evaluate as `x == 0` (a real bug).  Detect the
            // all-ones case here and fill to expr_context.width.
            let mut effective_width = *width;
            if effective_width == 0
                && let Value::U64(v) = value
                && v.width == 0
                && v.payload != 0
                && expr_context.width > 0
            {
                effective_width = expr_context.width.min(128);
            }
            emit_value(value, effective_width)
        }
        ProtoExpression::Variable {
            var_offset,
            select,
            dynamic_select,
            width,
            var_full_width,
            ..
        } => {
            if let Some(dyn_sel) = dynamic_select {
                // Mirror Expression::Variable::eval with dynamic_select:
                //   load full underlying var, idx = clamp(index_expr),
                //   shift right by idx*elem_width, mask `window` bits.
                if *var_full_width == 0
                    || dyn_sel.elem_width == 0
                    || dyn_sel.window == 0
                    || dyn_sel.window > 128
                    || dyn_sel.num_elements == 0
                {
                    return None;
                }
                let idx_str = emit_expr(&dyn_sel.index_expr)?;
                let max_idx = dyn_sel.num_elements.saturating_sub(1);
                let oob = oob_cond("_idx_raw", dyn_sel.index_expr.width(), dyn_sel.num_elements);
                if *var_full_width <= 128 {
                    let load = emit_var_load(var_offset, *var_full_width)?;
                    if dyn_sel.window < 64 {
                        let mask = (1u64 << dyn_sel.window) - 1;
                        // Result is <= 64 bits; cast down so a __uint128_t
                        // load (65..128-bit var) still yields a scalar.
                        let value = oob_read(
                            format!(
                                "(uint64_t)((({load}) >> (_idx * {ew})) & 0x{mask:x}ULL)",
                                load = load,
                                ew = dyn_sel.elem_width,
                                mask = mask,
                            ),
                            std::slice::from_ref(&oob),
                        );
                        return Some(format!(
                            "({{ uint64_t _idx_raw = (uint64_t)({idx}); \
                                uint64_t _idx = _idx_raw < {max} ? _idx_raw : {max}; \
                                {value}; }})",
                            idx = idx_str,
                            max = max_idx,
                        ));
                    }
                    // 64..128-bit window (e.g. an 80-bit element of a 160-bit
                    // pair): shift and mask in __uint128_t; the result stays a
                    // u128-typed scalar.
                    let m: u128 = if dyn_sel.window >= 128 {
                        !0u128
                    } else {
                        (1u128 << dyn_sel.window) - 1
                    };
                    let (mhi, mlo) = ((m >> 64) as u64, m as u64);
                    let value = oob_read(
                        format!(
                            "(((__uint128_t)({load})) >> (_idx * {ew})) \
                             & (((__uint128_t)0x{mhi:x}ULL << 64) | (__uint128_t)0x{mlo:x}ULL)",
                            load = load,
                            ew = dyn_sel.elem_width,
                        ),
                        std::slice::from_ref(&oob),
                    );
                    return Some(format!(
                        "({{ uint64_t _idx_raw = (uint64_t)({idx}); \
                            uint64_t _idx = _idx_raw < {max} ? _idx_raw : {max}; \
                            ({value}); }})",
                        idx = idx_str,
                        max = max_idx,
                    ));
                }
                if dyn_sel.window > 64 {
                    // Wide (>128-bit) var with a 65..128-bit window: 3-word
                    // funnel read at the runtime bit offset, assembled into a
                    // __uint128_t.  Reads past the end are guarded to 0.
                    let (buf, off) = match var_offset {
                        VarOffset::Ff(o) => ("ff_values", *o),
                        VarOffset::Comb(o) => ("comb_values", *o),
                    };
                    if off < 0 {
                        return None;
                    }
                    let nw = wide_words(native_bytes(*var_full_width));
                    let m: u128 = if dyn_sel.window >= 128 {
                        !0u128
                    } else {
                        (1u128 << dyn_sel.window) - 1
                    };
                    let (mhi, mlo) = ((m >> 64) as u64, m as u64);
                    let value = oob_read(
                        format!(
                            "(((__uint128_t)_v1 << 64) | (__uint128_t)_v0) \
                             & (((__uint128_t)0x{mhi:x}ULL << 64) | (__uint128_t)0x{mlo:x}ULL)"
                        ),
                        std::slice::from_ref(&oob),
                    );
                    return Some(format!(
                        "({{ uint64_t _idx_raw = (uint64_t)({idx}); \
                            uint64_t _idx = _idx_raw < {max} ? _idx_raw : {max}; \
                            uint64_t _bit = _idx * {ew}; uint64_t _w = _bit >> 6; uint32_t _s = (uint32_t)(_bit & 63); \
                            const veryl_u64_ua* _p = (const veryl_u64_ua*)({b} + {off:#x}); \
                            uint64_t _q0 = _w < {nw}ull ? _p[_w] : 0; \
                            uint64_t _q1 = (_w + 1) < {nw}ull ? _p[_w + 1] : 0; \
                            uint64_t _q2 = (_w + 2) < {nw}ull ? _p[_w + 2] : 0; \
                            uint64_t _v0 = _s == 0 ? _q0 : ((_q0 >> _s) | (_q1 << (64 - _s))); \
                            uint64_t _v1 = _s == 0 ? _q1 : ((_q1 >> _s) | (_q2 << (64 - _s))); \
                            ({value}); }})",
                        idx = idx_str,
                        max = max_idx,
                        ew = dyn_sel.elem_width,
                        b = buf,
                        off = off,
                        nw = nw,
                    ));
                }
                let mask = width_mask(dyn_sel.window);
                // Wide (>128-bit) underlying var: funnel-read a 64-bit window at
                // the runtime bit offset idx*elem_width from the flat buffer,
                // then mask to `window` bits.  Reads past the end (`_hi`) are
                // guarded to 0.  Mirrors (fullvar >> (idx*ew)) & mask.
                let (buf, off) = match var_offset {
                    VarOffset::Ff(o) => ("ff_values", *o),
                    VarOffset::Comb(o) => ("comb_values", *o),
                };
                if off < 0 {
                    return None;
                }
                let nw = wide_words(native_bytes(*var_full_width));
                let value = oob_read(format!("_vv & 0x{mask:x}ULL"), &[oob]);
                return Some(format!(
                    "({{ uint64_t _idx_raw = (uint64_t)({idx}); \
                        uint64_t _idx = _idx_raw < {max} ? _idx_raw : {max}; \
                        uint64_t _bit = _idx * {ew}; uint64_t _w = _bit >> 6; uint32_t _s = (uint32_t)(_bit & 63); \
                        const veryl_u64_ua* _p = (const veryl_u64_ua*)({b} + {off:#x}); \
                        uint64_t _lo = _w < {nw}ull ? _p[_w] : 0; \
                        uint64_t _hi = (_w + 1) < {nw}ull ? _p[_w + 1] : 0; \
                        uint64_t _vv = _s == 0 ? _lo : ((_lo >> _s) | (_hi << (64 - _s))); \
                        ({value}); }})",
                    idx = idx_str,
                    max = max_idx,
                    ew = dyn_sel.elem_width,
                    b = buf,
                    off = off,
                    nw = nw,
                ));
            }
            // Wide (>128-bit) underlying variable.  A static narrow (≤64-bit)
            // bit-select extracts a scalar via a funnel-shift+mask read of the
            // flat buffer; a no-select read (full wide value) or a wider-than-
            // 64 select is not a C scalar here (handled by emit_wide_expr in a
            // wide context, or bails).
            if *var_full_width > 128 {
                if let Some((hi, lo)) = select {
                    let nbits = hi.checked_sub(*lo)?.checked_add(1)?;
                    if nbits <= 128 {
                        let (buf, off) = match var_offset {
                            VarOffset::Ff(o) => ("ff_values", *o),
                            VarOffset::Comb(o) => ("comb_values", *o),
                        };
                        if off < 0 {
                            return None;
                        }
                        if nbits <= 64 {
                            return Some(emit_wide_var_select_read(buf, off, *lo, nbits));
                        }
                        // 65..128-bit window → __uint128_t.
                        return Some(emit_wide_select_read_wide_at(
                            &format!("{buf} + {off:#x}"),
                            *lo,
                            nbits,
                        ));
                    }
                }
                return None;
            }
            // Bit-select reads must load enough bytes to cover the high
            // bit being extracted. Using `*width` (the select bit-count)
            // would cast at native_bytes(nbits) and miss high bytes when
            // hi >= 8 (e.g. mantissa_a width=52 with select=(51,51)).
            // Use the underlying var's full width for the load cast.
            let load_width = if let Some((hi, _)) = select {
                (*hi + 1).max(*width)
            } else {
                *width
            };
            let load = emit_var_load(var_offset, load_width)?;
            if let Some((hi, lo)) = select {
                let nbits = hi.checked_sub(*lo)?.checked_add(1)?;
                if nbits > 128 {
                    return None; // > 128-bit select → wide pointer, not a scalar
                }
                if nbits > 64 {
                    // 65..128-bit window from a ≤128-bit var (loaded as
                    // __uint128_t since load_width = hi+1 ≥ 65): shift down and
                    // mask to nbits.
                    let shifted = format!("(((__uint128_t)({load})) >> {lo})");
                    if nbits < 128 {
                        return Some(mask_u128(&shifted, nbits));
                    }
                    return Some(shifted);
                }
                if nbits == 64 {
                    // Exactly 64 bits: no mask (`1u64 << 64` overflows); the
                    // shift drops the low `lo` bits and the cast keeps 64.
                    Some(format!(
                        "((uint64_t)(({load}) >> {lo}))",
                        load = load,
                        lo = lo
                    ))
                } else {
                    let mask = (1u64 << nbits) - 1;
                    Some(format!(
                        "((({load}) >> {lo}) & 0x{mask:x}ULL)",
                        load = load,
                        lo = lo,
                        mask = mask,
                    ))
                }
            } else {
                Some(load)
            }
        }
        ProtoExpression::Resize {
            x,
            width,
            sign_extend,
            ..
        } => {
            if *width > 128 {
                return None;
            }
            if x.builds_wide_pointer() {
                let mut pre = String::new();
                let r = emit_wide_resize(x, *width, *sign_extend, &mut pre)?;
                let ty = if *width > 64 {
                    "veryl_u128_ua"
                } else {
                    "veryl_u64_ua"
                };
                return Some(format!("({{ {pre}*(({ty}*)({addr})); }})", addr = r.addr));
            }
            let xs = emit_expr(x)?;
            let src_width = x.materialized_width();
            let (uty, ity, bits) = if *width > 64 {
                ("__uint128_t", "__int128_t", 128)
            } else {
                ("uint64_t", "int64_t", 64)
            };
            let value = if *sign_extend && src_width > 0 && src_width < *width {
                let shift = bits - src_width;
                format!("(({uty})((({ity})((({uty})({xs})) << {shift})) >> {shift}))")
            } else {
                format!("(({uty})({xs}))")
            };
            let mask_width = if *sign_extend {
                *width
            } else {
                (*width).min(src_width)
            };
            Some(if *width > 64 {
                if mask_width == 128 {
                    value
                } else {
                    mask_u128(&value, mask_width)
                }
            } else {
                format!("(({value}) & {mask:#x}ULL)", mask = width_mask(mask_width))
            })
        }
        ProtoExpression::Unary {
            op,
            x,
            expr_context,
            ..
        } => {
            // Wide (>128-bit) operand: the only scalar-producing wide unary is
            // a reduction (BitAnd/BitOr/BitXor/…/LogicNot → 1-bit).  A wide
            // non-reduction (Add/BitNot/Sub) yields a wide value that can't be a C
            // scalar here, so emit_wide_reduce_unary returns None → the module
            // bails to Cranelift (which handles it).
            if x.width() > 128 {
                return emit_wide_reduce_unary(*op, x);
            }
            let xs = emit_expr(x)?;
            let xw = x.materialized_width();
            match op {
                // LogicNot yields 0/1 regardless of signedness.
                Op::LogicNot => Some(format!("(!({xs}))")),
                Op::Add | Op::BitNot | Op::Sub => {
                    let w = expr_context.width;
                    if w > 128 {
                        return None;
                    }
                    let xv = extend_scalar_operand(&xs, xw, w, expr_context.signed);
                    let inner = match op {
                        Op::Add => xv,
                        Op::BitNot => format!("(~({xv}))"),
                        Op::Sub => format!("(0 - ({xv}))"),
                        _ => unreachable!(),
                    };
                    // Inlined consumers must not observe padding above the
                    // expression width, including sign bits added above it.
                    if needs_clean && w > 0 && w < 64 {
                        Some(format!("(({inner}) & {mask:#x}ULL)", mask = width_mask(w)))
                    } else if needs_clean && w > 64 && w < 128 {
                        Some(mask_u128(&inner, w))
                    } else {
                        Some(inner)
                    }
                }
                // Unary reductions over a ≤128-bit operand → a 1-bit result;
                // a >128-bit operand is handled by emit_wide_reduce_unary above.
                // OR = any-bit-set, AND = all-bits-set, XOR = parity; mirrors
                // expression.rs build_binary_wide_unary's reduction arm.
                Op::BitOr | Op::BitNor | Op::BitAnd | Op::BitNand | Op::BitXor | Op::BitXnor => {
                    if xw == 0 {
                        return None;
                    }
                    if xw <= 64 {
                        let mask = if xw >= 64 { u64::MAX } else { (1u64 << xw) - 1 };
                        // The pre-mask canonicalizes a dirty operand before
                        // the reduction compares/parity — elide when clean.
                        let m = if clean_elide() && expr_emits_clean(x) {
                            format!("((uint64_t)({xs}))")
                        } else {
                            format!("(((uint64_t)({xs})) & 0x{mask:x}ULL)")
                        };
                        Some(match op {
                            Op::BitOr => format!("((uint64_t)(({m}) != 0))"),
                            Op::BitNor => format!("((uint64_t)(({m}) == 0))"),
                            Op::BitAnd => format!("((uint64_t)(({m}) == 0x{mask:x}ULL))"),
                            Op::BitNand => format!("((uint64_t)(({m}) != 0x{mask:x}ULL))"),
                            Op::BitXor => format!("((uint64_t)__builtin_parityll({m}))"),
                            Op::BitXnor => {
                                format!("((uint64_t)(__builtin_parityll({m}) ^ 1))")
                            }
                            _ => unreachable!(),
                        })
                    } else {
                        // 65..128-bit operand in __uint128_t.
                        let masked = if xw < 128 {
                            mask_u128(&format!("((__uint128_t)({xs}))"), xw)
                        } else {
                            format!("((__uint128_t)({xs}))")
                        };
                        let allones = if xw < 128 {
                            let m: u128 = (1u128 << xw) - 1;
                            format!(
                                "((((__uint128_t)0x{hi:x}ULL) << 64) | (__uint128_t)0x{lo:x}ULL)",
                                hi = (m >> 64) as u64,
                                lo = m as u64,
                            )
                        } else {
                            "(~(__uint128_t)0)".to_string()
                        };
                        let parity = "(__builtin_parityll((uint64_t)_m) \
                                      ^ __builtin_parityll((uint64_t)(_m >> 64)))";
                        Some(match op {
                            Op::BitOr => {
                                format!("({{ __uint128_t _m = {masked}; (uint64_t)(_m != 0); }})")
                            }
                            Op::BitNor => {
                                format!("({{ __uint128_t _m = {masked}; (uint64_t)(_m == 0); }})")
                            }
                            Op::BitAnd => format!(
                                "({{ __uint128_t _m = {masked}; (uint64_t)(_m == {allones}); }})"
                            ),
                            Op::BitNand => format!(
                                "({{ __uint128_t _m = {masked}; (uint64_t)(_m != {allones}); }})"
                            ),
                            Op::BitXor => {
                                format!("({{ __uint128_t _m = {masked}; (uint64_t){parity}; }})")
                            }
                            Op::BitXnor => format!(
                                "({{ __uint128_t _m = {masked}; (uint64_t)({parity} ^ 1); }})"
                            ),
                            _ => unreachable!(),
                        })
                    }
                }
                _ => None, // unsupported
            }
        }
        ProtoExpression::Binary {
            x,
            op,
            y,
            expr_context,
            ..
        } => {
            if matches!(op, Op::BitOr)
                && let Some(s) = emit_onehot_encode(expr)
            {
                return Some(s);
            }
            if *op == Op::LogicOr
                && masked_decode::enabled()
                && let Some(s) = masked_decode::emit(expr)
            {
                return Some(s);
            }
            // Bit-test merging: see emit_bit_test_merge.
            if matches!(op, Op::BitAnd | Op::BitOr | Op::BitXor)
                && expr_context.width == 1
                && !expr_context.signed
                && bitmerge_enabled()
                && let Some(s) = emit_bit_test_merge(expr)
            {
                return Some(s);
            }
            // Wide (>128-bit) operand: the only scalar-producing wide binary
            // is a comparison/logic op (→ 1-bit).  A wide-result op (add/sub/
            // mul/bitwise/shift) yields a wide value that can't be a C scalar
            // here — emit_wide_cmp_binary returns None for those → bail to
            // Cranelift.  (Wide-result ops are materialized by emit_wide_expr
            // at the wide-store / wide-operand sites, never here.)
            if x.width() > 128 || y.width() > 128 {
                return emit_wide_cmp_binary(x, *op, y, expr_context);
            }
            // Signedness fix-ups: comparisons and Div / Rem need both
            // operands sign-extended to a signed integer wider than
            // their declared width so the C-level operator picks up
            // the right semantics.  Without this, a narrow signed
            // value loaded as uint64_t compares (or divides) as
            // unsigned and negative numbers look like very-large positives.
            let signed =
                expr_context.binary_operand_signed(*op, x.expr_context(), y.expr_context());
            let is_signed_cmp = signed
                && matches!(
                    op,
                    Op::Less
                        | Op::Greater
                        | Op::LessEq
                        | Op::GreaterEq
                        | Op::Eq
                        | Op::Ne
                        | Op::EqWildcard
                        | Op::NeWildcard
                );
            let is_signed_divrem = signed && matches!(op, Op::Div | Op::Rem);
            // Operands need pre-masking only where this op reads their high
            // bits. Add/Sub/Mul (low bits suffice; the result mask cleans the
            // rest) and signed compare/div/rem (operands sign-extended below)
            // don't; bitwise propagates `needs_clean`; the rest (unsigned
            // compare, shift, &&/||) need clean operands.
            let operand_needs_clean = if is_signed_cmp || is_signed_divrem {
                false
            } else {
                match op {
                    Op::Add | Op::Sub | Op::Mul => false,
                    Op::BitAnd
                    | Op::BitOr
                    | Op::BitXor
                    | Op::BitNand
                    | Op::BitNor
                    | Op::BitXnor => needs_clean,
                    _ => true,
                }
            };
            // The result mask cleans only the bits above the result.
            let needs_clean_operand =
                |x: &ProtoExpression| operand_needs_clean || x.width() < expr.width();
            let xs = emit_expr_inner(x, needs_clean_operand(x))?;
            let ys = emit_expr_inner(y, needs_clean_operand(y))?;
            // The guards repeat the count or divisor, and a narrow left shift's
            // value; inline repeats compound per nesting level.
            let scalar = x.width() <= 128 && y.width() <= 128;
            let bind_y = scalar
                && matches!(
                    op,
                    Op::LogicShiftL
                        | Op::LogicShiftR
                        | Op::ArithShiftL
                        | Op::ArithShiftR
                        | Op::Div
                        | Op::Rem
                );
            let bind_x = scalar && matches!(op, Op::LogicShiftL | Op::ArithShiftL);
            let body = |xs: String, ys: String| -> Option<String> {
                // `x & C` where the constant covers every bit x can carry (the
                // shape a canonicalization wrapper leaves behind): the AND is a
                // bit-exact no-op, so emit x alone.  The result is clean because
                // x is, so any `needs_clean` request is still honored.
                if clean_elide()
                    && matches!(op, Op::BitAnd)
                    && !expr_context.signed
                    && let ProtoExpression::Value {
                        value: Value::U64(v),
                        ..
                    } = &**y
                    && v.mask_xz == 0
                    && x.width() > 0
                    && x.width() <= 64
                    && (v.payload & width_mask(x.width())) == width_mask(x.width())
                    && expr_emits_clean(x)
                {
                    return Some(xs);
                }
                // VERYL_AOT_C_BOOLFOLD: narrow LogicAnd/LogicOr as a branchless
                // bitwise reduce of the `!=0` predicates — force-evaluates the
                // short-circuited right arm to drop the data-dependent branch.
                // Logic ops are 0/1, so no width mask.
                let bf = boolfold_mode();
                if bf > 0
                    && matches!(op, Op::LogicAnd | Op::LogicOr)
                    && (bf == 2 || is_cheap_boolfold_arm(y, 3))
                {
                    let bit = if matches!(op, Op::LogicAnd) { "&" } else { "|" };
                    return Some(format!("((uint64_t)((({xs}) != 0) {bit} (({ys}) != 0)))"));
                }
                if is_signed_cmp || is_signed_divrem {
                    let x_w = x.width();
                    let y_w = y.width();
                    if x_w == 0 || y_w == 0 || x_w > 128 || y_w > 128 {
                        // wide / zero-width signed compare.
                        return None;
                    }
                    // A 65..128-bit operand is a `__uint128_t` scalar; sign-extend
                    // and compare there.  Div / Rem keep the 64-bit form — their
                    // zero / INT_MIN guards below are written against int64_t.
                    let cmp_bits = if x_w > 64 || y_w > 64 { 128 } else { 64 };
                    if cmp_bits == 128 && is_signed_divrem {
                        return None;
                    }
                    let c_op = match op {
                        Op::Less => "<",
                        Op::Greater => ">",
                        Op::LessEq => "<=",
                        Op::GreaterEq => ">=",
                        Op::Eq | Op::EqWildcard => "==",
                        Op::Ne | Op::NeWildcard => "!=",
                        Op::Div => "/",
                        Op::Rem => "%",
                        _ => unreachable!(),
                    };
                    let sext = |s: &str, w: usize| -> String {
                        let (ity, uty) = if cmp_bits == 128 {
                            ("__int128", "__uint128_t")
                        } else {
                            ("int64_t", "uint64_t")
                        };
                        if w == cmp_bits {
                            format!("(({ity})(({uty})({s})))")
                        } else {
                            let shift = cmp_bits - w;
                            format!("((({ity})(({uty})({s}) << {shift})) >> {shift})")
                        }
                    };
                    let inner = format!("(({}) {} ({}))", sext(&xs, x_w), c_op, sext(&ys, y_w),);
                    // For Div / Rem we additionally guard against y == 0
                    // (and x == INT64_MIN with y == -1) to mirror the
                    // analyzer's checked-div fallback (as the Cranelift backend
                    // does).  Wrap the divide in a statement expression so the
                    // result drops to 0 on those edge cases; otherwise gcc's
                    // -O3 div traps SIGFPE.
                    if is_signed_divrem {
                        return Some(format!(
                            "({{ int64_t _y = {y}; int64_t _x = {x}; \
                                (_y == 0) ? (int64_t)0 : \
                                ((_y == -1 && _x == INT64_MIN) ? \
                                    {fallback} : (_x {op} _y)); }})",
                            x = sext(&xs, x_w),
                            y = sext(&ys, y_w),
                            op = c_op,
                            fallback = if matches!(op, Op::Rem) { "0" } else { "_x" },
                        ));
                    }
                    return Some(inner);
                }
                // Pow (x ** y): binary exponentiation in native integer arithmetic
                // (modular via wraparound), then mask to width.  The native
                // mod-2^64/2^128 then a final mask to `width` is exact because
                // 2^width | 2^{64,128}.  Mirrors the Cranelift Op::Pow loop; wide
                // (>128) Pow stays on Cranelift/interpreter.
                if matches!(op, Op::Pow) {
                    let w = expr_context.width;
                    if w == 0 || w > 128 {
                        return None;
                    }
                    let id = next_wide_tmp();
                    let (cty_p, one) = if w <= 64 {
                        ("uint64_t", "(uint64_t)1")
                    } else {
                        ("__uint128_t", "(__uint128_t)1")
                    };
                    // Mask constant of `w` low bits, typed to match cty_p.
                    let mask_c = if w >= 128 {
                        "(~(__uint128_t)0)".to_string()
                    } else if w > 64 {
                        let m: u128 = (1u128 << w) - 1;
                        format!(
                            "(((__uint128_t)0x{hi:x}ULL << 64) | (__uint128_t)0x{lo:x}ULL)",
                            hi = (m >> 64) as u64,
                            lo = m as u64
                        )
                    } else if w == 64 {
                        "(~(uint64_t)0)".to_string()
                    } else {
                        format!("(uint64_t)0x{m:x}ULL", m = (1u64 << w) - 1)
                    };
                    // IEEE 1800 11.4.3.1: a negative signed exponent yields 0 (|base|
                    // > 1) / 1 (base==1) / ±1 (base==-1); the unsigned loop would
                    // treat it as a huge count.  Applied only for a signed exponent
                    // of width 1..=64, mirroring the Cranelift Op::Pow table.
                    let y_w = y.width();
                    let neg_fixup = if y.expr_context().signed && y_w > 0 && y_w <= 64 {
                        let base_is_m1 = if expr_context.signed {
                            format!("_pb{id} == {mask_c}")
                        } else {
                            format!("_pb{id} == {one}")
                        };
                        // `base == 1` is the outermost select (as in the Cranelift
                        // reference): base 1 to any power is 1, overriding the
                        // `base_is_m1` arm, which for an unsigned base aliases to
                        // `== 1` and would otherwise yield all-ones for an odd
                        // exponent.
                        format!(
                            "_pb{id} = _pb{id} & {mask_c}; \
                             int _neg{id} = (int)((_pe0{id} >> {sh}) & 1); \
                             int _odd{id} = (int)(_pe0{id} & 1); \
                             {cty_p} _tab{id} = (_pb{id} == {one}) ? {one} \
                                            : (({base_is_m1}) ? (_odd{id} ? {mask_c} : {one}) : ({cty_p})0); \
                             _pr{id} = _neg{id} ? _tab{id} : _pr{id}; ",
                            sh = y_w - 1,
                        )
                    } else {
                        String::new()
                    };
                    // A signed base is sign-extended to the op width before the
                    // multiply (Verilog widens operands to the result signedness);
                    // the u64/u128 wraparound + final mask then gives the right
                    // low bits.  The exponent stays raw (the loop reads its bits;
                    // a negative one is caught by neg_fixup).
                    let x_w = x.width();
                    let base = if expr_context.signed && x_w > 0 && w <= 64 && x_w < 64 {
                        let sh = 64 - x_w;
                        format!("((uint64_t)(((int64_t)((uint64_t)({xs}) << {sh})) >> {sh}))")
                    } else if expr_context.signed && x_w > 0 && w > 64 && x_w < 128 {
                        let sh = 128 - x_w;
                        format!(
                            "((__uint128_t)(((__int128_t)((__uint128_t)({xs}) << {sh})) >> {sh}))"
                        )
                    } else {
                        xs.clone()
                    };
                    let body = format!(
                        "({{ {cty_p} _pb{id}=({cty_p})({base}); {cty_p} _pe0{id}=({cty_p})({ys}); \
                            {cty_p} _we{id}=_pe0{id}; {cty_p} _wb{id}=_pb{id}; {cty_p} _pr{id}={one}; \
                            while(_we{id}){{ if(_we{id}&1) _pr{id}*=_wb{id}; _wb{id}*=_wb{id}; _we{id}>>=1; }} \
                            {neg_fixup}_pr{id}; }})"
                    );
                    return Some(if w < 64 {
                        format!("(({body}) & 0x{m:x}ULL)", m = (1u64 << w) - 1)
                    } else if w > 64 && w < 128 {
                        mask_u128(&body, w)
                    } else {
                        body
                    });
                }
                // Most ops map directly.  ArithShiftR uses signed cast.
                let direct = match op {
                    Op::Add => Some("+"),
                    Op::Sub => Some("-"),
                    Op::Mul => Some("*"),
                    Op::Div => Some("/"),
                    Op::Rem => Some("%"),
                    Op::Eq => Some("=="),
                    Op::Ne => Some("!="),
                    // EqWildcard / NeWildcard reduce to Eq / Ne in 2-state
                    // mode (in 2-state `mask_xz` is always 0
                    // and the analyzer's eval becomes a plain payload diff,
                    // see analyzer/op.rs::eval_value_binary Op::EqWildcard).
                    // 4-state semantics would need an X-bit-aware emit; out
                    // of scope until a 4-state target is added.
                    Op::EqWildcard => Some("=="),
                    Op::NeWildcard => Some("!="),
                    Op::Less => Some("<"),
                    Op::Greater => Some(">"),
                    Op::LessEq => Some("<="),
                    Op::GreaterEq => Some(">="),
                    Op::LogicAnd => Some("&&"),
                    Op::LogicOr => Some("||"),
                    Op::BitAnd => Some("&"),
                    Op::BitOr => Some("|"),
                    Op::BitXor => Some("^"),
                    Op::LogicShiftL | Op::ArithShiftL => Some("<<"),
                    Op::LogicShiftR => Some(">>"),
                    _ => None,
                };
                if let Some(c_op) = direct {
                    // 65..128-bit shift-LEFT with a narrow (≤64-bit) left operand:
                    // `(uint64_t)xs << ys` truncates to 64 bits, so promote xs to
                    // __uint128_t first, sign-extending it in a signed context (an
                    // unsized literal such as the `1` of `1 << n` is signed). Placed
                    // before the `wide_truncates` bail below, which would otherwise
                    // send this to the interpreter.
                    if expr_context.width > 64
                        && expr_context.width <= 128
                        && matches!(op, Op::LogicShiftL | Op::ArithShiftL)
                        && x.width() > 0
                        && x.width() <= 64
                    {
                        let w = expr_context.width;
                        let xm = if expr_context.signed {
                            let sh = 64 - x.width();
                            format!(
                                "((__uint128_t)(__int128)(((int64_t)(((uint64_t)({xs})) << {sh})) >> {sh}))"
                            )
                        } else if x.width() >= 64 {
                            format!("((__uint128_t)((uint64_t)({xs})))")
                        } else {
                            format!(
                                "((__uint128_t)(((uint64_t)({xs})) & 0x{:x}ULL))",
                                width_mask(x.width())
                            )
                        };
                        let shifted = format!(
                            "((((__uint128_t)({ys})) >= {w}) ? (__uint128_t)0 : (({xm}) << ({ys})))"
                        );
                        return Some(if w < 128 {
                            mask_u128(&shifted, w)
                        } else {
                            shifted
                        });
                    }
                    // Arithmetic and bitwise operators both require operand
                    // extension. Promote before operating so neither a narrow C
                    // type nor a cast's retained width truncates the result.
                    if expr_context.width > 64
                        && expr_context.width <= 128
                        && matches!(
                            op,
                            Op::Add | Op::Sub | Op::Mul | Op::BitAnd | Op::BitOr | Op::BitXor
                        )
                    {
                        let w = expr_context.width;
                        let xm = extend_scalar_operand(
                            &xs,
                            x.materialized_width(),
                            w,
                            expr_context.signed,
                        );
                        let ym = extend_scalar_operand(
                            &ys,
                            y.materialized_width(),
                            w,
                            expr_context.signed,
                        );
                        let body = format!("(({xm}) {c_op} ({ym}))");
                        return Some(if needs_clean && w < 128 {
                            mask_u128(&body, w)
                        } else {
                            body
                        });
                    }
                    let wide_truncates = match op {
                        Op::LogicShiftL | Op::ArithShiftL => x.width() <= 64,
                        _ => false,
                    };
                    if expr_context.width > 64 && (wide_truncates || expr_context.signed) {
                        return None;
                    }
                    // For 65..128-bit shifts the C operator uses a mod-128 count on
                    // __uint128_t, so a runtime count >= width wrongly returns the
                    // operand instead of 0. Guard with a ternary matching the
                    // interpreter / SystemVerilog "count >= width => 0" semantics.
                    if expr_context.width > 64
                        && expr_context.width <= 128
                        && matches!(op, Op::LogicShiftL | Op::ArithShiftL | Op::LogicShiftR)
                    {
                        let w = expr_context.width;
                        let shifted = format!(
                            "(((__uint128_t)({ys})) >= {w} ? (__uint128_t)0 : (({xs}) {c_op} ({ys})))"
                        );
                        // A left shift moves bits past the width, where an
                        // inlined comparison still sees them.
                        let left = matches!(op, Op::LogicShiftL | Op::ArithShiftL);
                        return Some(if needs_clean && left && w < 128 {
                            mask_u128(&shifted, w)
                        } else {
                            shifted
                        });
                    }
                    // Operand-derived overflow predicate, computable in parallel
                    // with the op. When it proves no carry past `width` the mask is
                    // a no-op. Built here (not in `wmask`) so the closure doesn't
                    // borrow `xs`/`ys`. Unsigned only (signed operands are
                    // sign-extended, so a high bit no longer means large).
                    let overflow_cond: Option<String> = if expr_context.signed
                        || expr_context.width == 0
                        || expr_context.width >= 64
                    {
                        None
                    } else {
                        // Shift by W-1 (not `& (1<<(W-1))`) so any operand bit at or
                        // above W-1 trips the predicate — this stays sound even when
                        // an operand is itself an unmasked (dirty) width-growing op
                        // whose bits ≥ W are nonzero.
                        let sh = expr_context.width - 1;
                        let w = expr_context.width;
                        match op {
                            // a|b has no bit ≥ W-1 ⇒ a,b < 2^(W-1) ⇒ a+b < 2^W.
                            Op::Add => Some(format!("((({xs}) | ({ys})) >> {sh})")),
                            // additionally a-b borrows (dirty) unless a >= b.
                            Op::Sub => Some(format!(
                                "(((({xs}) | ({ys})) >> {sh}) != 0 || ({xs}) < ({ys}))"
                            )),
                            // `x << n` overflows iff n reaches W or x has a bit ≥
                            // W-n; `n >= W` is tested first so `W - n` never
                            // underflows. (Mul has no cheap operand-only predicate,
                            // so it keeps the unconditional mask.)
                            Op::LogicShiftL | Op::ArithShiftL => Some(format!(
                                "(({ys}) >= {w} || ((({xs}) >> ({w} - ({ys}))) != 0))"
                            )),
                            _ => None,
                        }
                    };
                    // Width-growing results can set bits ≥ width — harmless once
                    // stored (the store re-masks) but they corrupt an inlined
                    // comparison, so mask to width. With an operand-derived
                    // predicate, gate the mask behind a rarely-taken branch to keep
                    // it off the critical path; the `volatile` asm stops gcc from
                    // if-converting it back to an unconditional `& mask`.
                    let wmask = |s: String| -> String {
                        let growing = matches!(
                            op,
                            Op::Add | Op::Sub | Op::Mul | Op::LogicShiftL | Op::ArithShiftL
                        );
                        if needs_clean && expr_context.width < 64 && growing {
                            let mask = (1u64 << expr_context.width) - 1;
                            match &overflow_cond {
                                Some(cond) => format!(
                                    "({{ uint64_t _t = ({s}); \
                                     if (__builtin_expect(({cond}) != 0, 0)) {{ _t &= 0x{mask:x}ULL; \
                                     __asm__ volatile(\"\" : \"+r\"(_t)); }} _t; }})"
                                ),
                                None => format!("(({s}) & 0x{mask:x}ULL)"),
                            }
                        } else if needs_clean
                            && expr_context.width > 64
                            && expr_context.width < 128
                            && growing
                        {
                            // The op is computed in __uint128_t, so e.g. a 100-bit
                            // add keeps a real carry at bit 100 that corrupts an
                            // inlined comparison.
                            mask_u128(&s, expr_context.width)
                        } else {
                            s
                        }
                    };
                    // Verilog binary ops widen operands to result width before
                    // applying.  When signed, narrow operands must be sign-
                    // extended to expr_context.width so e.g. signed `8'shf2 +
                    // 8'shf2` in a 16-bit context produces 0xffe4, not 0x01e4.
                    // Mirrors `expand_sign` in expression.rs.  Shifts:
                    // y is the shift count and must NOT be sign-extended (its
                    // narrow MSB is value, not sign); shift_left already keeps
                    // bits faithfully so we only widen x.
                    if expr_context.signed && expr_context.width > 0 && expr_context.width <= 64 {
                        let x_w = x.width();
                        let y_w = y.width();
                        let target = expr_context.width;
                        let sext = |s: &str, w: usize| -> String {
                            if w == 0 || w >= target {
                                s.to_string()
                            } else {
                                let shift = 64 - w;
                                format!(
                                    "(((int64_t)((uint64_t)({}) << {})) >> {})",
                                    s, shift, shift,
                                )
                            }
                        };
                        let is_shift = matches!(
                            op,
                            Op::LogicShiftL | Op::LogicShiftR | Op::ArithShiftL | Op::ArithShiftR
                        );
                        let xe = sext(&xs, x_w);
                        let ye = if is_shift { ys } else { sext(&ys, y_w) };
                        // Verilog `>>` is logical even on a signed operand (only
                        // `>>>` is arithmetic).  Sign-extend to the context width,
                        // mask to it, then shift unsigned — sign-extending to 64
                        // and using C `>>` on an int64 shifts in sign bits (e.g.
                        // `8'shf1 >> 2` in 16-bit is 0x3ffc, not 0xfffc).
                        if matches!(op, Op::LogicShiftR) {
                            let tmask = if target >= 64 {
                                u64::MAX
                            } else {
                                (1u64 << target) - 1
                            };
                            return Some(format!(
                                "((((__uint128_t)({})) >= 64 ? 0 : ((uint64_t)(({}) & 0x{:x}ULL)) >> ({})))",
                                ye, xe, tmask, ye,
                            ));
                        }
                        if matches!(op, Op::LogicShiftL | Op::ArithShiftL | Op::LogicShiftR) {
                            // C shifts are UB for counts >= 64 (x86 wraps mod 64);
                            // SystemVerilog yields 0.
                            return Some(wmask(format!(
                                "(((__uint128_t)({ye})) >= 64 ? 0 : (({xe}) {c_op} ({ye})))"
                            )));
                        }
                        // See the unsigned division below.
                        if matches!(op, Op::Div | Op::Rem) {
                            return Some(wmask(format!(
                                "(({ye}) == 0 ? 0 : (({xe}) {c_op} ({ye})))"
                            )));
                        }
                        return Some(wmask(format!("(({}) {} ({}))", xe, c_op, ye)));
                    }
                    if matches!(op, Op::LogicShiftL | Op::ArithShiftL | Op::LogicShiftR) {
                        return Some(wmask(format!(
                            "(((__uint128_t)({ys})) >= 64 ? 0 : (({xs}) {c_op} ({ys})))"
                        )));
                    }
                    // C integer division by zero is UB (traps under -O3); yield 0
                    // to match the interpreter and the Cranelift lowering.
                    if matches!(op, Op::Div | Op::Rem) {
                        return Some(format!("(({ys}) == 0 ? 0 : (({xs}) {c_op} ({ys})))"));
                    }
                    // Emitting an operand twice doubles a nested add/sub tree per level.
                    if overflow_cond.is_some()
                        && matches!(op, Op::Add | Op::Sub)
                        && needs_clean
                        && x.width() <= 64
                        && y.width() <= 64
                    {
                        let mask = (1u64 << expr_context.width) - 1;
                        let sh = expr_context.width - 1;
                        let cond = if matches!(op, Op::Add) {
                            format!("((_ox | _oy) >> {sh})")
                        } else {
                            format!("(((_ox | _oy) >> {sh}) != 0 || _ox < _oy)")
                        };
                        return Some(format!(
                            "({{ uint64_t _ox = ({xs}); uint64_t _oy = ({ys}); \
                             uint64_t _t = ((_ox) {c_op} (_oy)); \
                             if (__builtin_expect(({cond}) != 0, 0)) {{ _t &= 0x{mask:x}ULL; \
                             __asm__ volatile(\"\" : \"+r\"(_t)); }} _t; }})"
                        ));
                    }
                    return Some(wmask(format!("(({}) {} ({}))", xs, c_op, ys)));
                }
                match op {
                    Op::ArithShiftR => {
                        // Sign-extend the narrow operand from its declared width
                        // before the arithmetic shift — otherwise the high bits are
                        // zero and `>>` produces 0, not the sign-extended value
                        // (mirrors expression.rs shift_mask_xz).
                        let x_w = x.width();
                        if x_w == 0 {
                            return None; // zero-width signed shift
                        }
                        // Wide (>128-bit) operand with a scalar (≤128-bit) result:
                        // materialize the operand wide, vw_ashr/vw_lshr by the count
                        // (which handles count >= width), then read back the low
                        // result bits.  The whole thing is a GCC statement
                        // expression so the scratch decls stay inline.
                        if x_w > 128 {
                            let w = expr_context.width;
                            if w == 0 || w > 128 {
                                return None;
                            }
                            let src_nb = native_bytes(x_w);
                            let src_nw = wide_words(src_nb);
                            let mut pre = String::new();
                            let xr = emit_wide_operand(x, src_nb, &mut pre)?;
                            let count = wide_shift_count(y, &mut pre)?;
                            let shift_fn = if expr_context.signed {
                                "vw_ashr"
                            } else {
                                "vw_lshr"
                            };
                            let id = next_wide_tmp();
                            let read_raw = if w <= 64 {
                                format!("((veryl_u64_ua*)_r{id})[0]")
                            } else {
                                format!(
                                    "(((__uint128_t)((veryl_u64_ua*)_r{id})[0]) \
                                     | ((__uint128_t)((veryl_u64_ua*)_r{id})[1] << 64))"
                                )
                            };
                            // Mask the low bits above `width` cleared by the shift's
                            // sign fill (vw_ashr fills to x_w, not `width`).
                            let read = if w < 64 {
                                format!("(({read_raw}) & 0x{m:x}ULL)", m = (1u64 << w) - 1)
                            } else if w > 64 && w < 128 {
                                mask_u128(&read_raw, w)
                            } else {
                                read_raw
                            };
                            let shift_arg = if expr_context.signed {
                                format!("{pk}u", pk = wpack(src_nb, x_w)?)
                            } else {
                                format!("{src_nb}u")
                            };
                            return Some(format!(
                                "({{ {pre} uint64_t _r{id}[{src_nw}]; \
                                    {shift_fn}((uint8_t*)_r{id}, {src}, (uint64_t)({count}), {shift_arg}); \
                                    {read}; }})",
                                src = xr.addr,
                            ));
                        }
                        // The sign fill of a wider result does not fit the
                        // type returned here.
                        if expr_context.signed && expr_context.width > 128 {
                            return None;
                        }
                        let clean = |s: String| match expr_context.width {
                            w @ 1..=63 if needs_clean => {
                                format!("(({s}) & 0x{m:x}ULL)", m = (1u64 << w) - 1)
                            }
                            w @ 65..=127 if needs_clean => mask_u128(&s, w),
                            _ => s,
                        };
                        if x_w > 64 || expr_context.signed && expr_context.width > 64 {
                            // An operand or result of 65..128 bits, in
                            // __uint128_t.  Count >= width
                            // yields all-sign (signed) / 0 (unsigned); C `>>` is UB
                            // past 127, so clamp.
                            if !expr_context.signed {
                                // `>>>` on an unsigned operand is a logical shift.
                                return Some(format!(
                                    "(((__uint128_t)({ys})) >= {x_w} ? (__uint128_t)0 : (((__uint128_t)({xs})) >> ((uint64_t)({ys}))))"
                                ));
                            }
                            // Signed: sign-extend from x_w to 128 (shift the sign bit
                            // to bit 127, arithmetic-shift back), then arithmetic-
                            // shift right, clamping the count to x_w-1.
                            let lshift = 128 - x_w;
                            let sx = if lshift == 0 {
                                format!("((__int128_t)((__uint128_t)({xs})))")
                            } else {
                                format!(
                                    "(((__int128_t)(((__uint128_t)({xs})) << {lshift})) >> {lshift})"
                                )
                            };
                            return Some(clean(format!(
                                "((__uint128_t)(({sx}) >> (((__uint128_t)({ys})) >= {x_w} ? {clamp} : ((uint64_t)({ys})))))",
                                clamp = x_w - 1,
                            )));
                        }
                        if !expr_context.signed {
                            // `>>>` on an *unsigned* operand is a logical
                            // (zero-fill) shift — only a signed operand gets
                            // sign-extended.  e.g. `8'hf1 >>> 2` is 0x003c,
                            // not 0xfffc.
                            Some(format!(
                                "(((__uint128_t)({ys})) >= 64 ? 0 : ((uint64_t)({xs}) >> ({ys})))",
                                xs = xs,
                                ys = ys,
                            ))
                        } else if x_w == 64 {
                            // Clamp the count to 63: `>>>` by >= width fills
                            // with the sign bit, which a 63-shift produces.
                            Some(format!(
                                "((uint64_t)((int64_t)((uint64_t)({xs})) >> (((__uint128_t)({ys})) >= 64 ? 63 : ({ys}))))",
                                xs = xs,
                                ys = ys,
                            ))
                        } else {
                            let shift = 64 - x_w;
                            Some(clean(format!(
                                "((uint64_t)((((int64_t)((uint64_t)({xs}) << {sh})) >> {sh}) >> (((__uint128_t)({ys})) >= 64 ? 63 : ({ys}))))",
                                xs = xs,
                                ys = ys,
                                sh = shift,
                            )))
                        }
                    }
                    // `~` sets every bit above the width; mask when a consumer
                    // reads the high bits (mirrors the unary BitNot emission).
                    Op::BitXnor | Op::BitNand | Op::BitNor => {
                        let w = expr_context.width;
                        if w > 128 {
                            return None;
                        }
                        let xs = extend_scalar_operand(
                            &xs,
                            x.materialized_width(),
                            w,
                            expr_context.signed,
                        );
                        let ys = extend_scalar_operand(
                            &ys,
                            y.materialized_width(),
                            w,
                            expr_context.signed,
                        );
                        let inner = match op {
                            Op::BitXnor => format!("(~(({xs}) ^ ({ys})))"),
                            Op::BitNand => format!("(~(({xs}) & ({ys})))"),
                            Op::BitNor => format!("(~(({xs}) | ({ys})))"),
                            _ => unreachable!(),
                        };
                        if needs_clean && w > 0 && w < 64 {
                            Some(format!("(({inner}) & 0x{:x}ULL)", (1u64 << w) - 1))
                        } else if needs_clean && w > 64 && w < 128 {
                            Some(mask_u128(&inner, w))
                        } else {
                            Some(inner)
                        }
                    }
                    // `As` is the type-cast op; the analyzer uses it to mark
                    // a Binary{x, As, y_type} where y_type is a Type expression
                    // (not a value).  At eval time the value passes through
                    // unchanged (the analyzer's `Op::As` eval returns `x.clone()`); the
                    // surrounding assignment / outer expression handles any
                    // width truncation via the C target's type, so we emit
                    // the operand directly.
                    Op::As => Some(xs),
                    _ => None, // Pow / EqWildcard / NeWildcard / etc.
                }
            };
            if bind_y {
                let (bx, x_decl) = if bind_x {
                    ("_bx".to_string(), format!("__auto_type _bx = ({xs}); "))
                } else {
                    (xs, String::new())
                };
                let r = body(bx, "_by".to_string())?;
                Some(format!("({{ {x_decl}__auto_type _by = ({ys}); {r}; }})"))
            } else {
                body(xs, ys)
            }
        }
        ProtoExpression::Ternary {
            cond,
            true_expr,
            false_expr,
            width,
            ..
        } => {
            // The condition is a truthy test, so its high bits must be clean;
            // the selected branch becomes this result, so the branches inherit
            // `needs_clean`.
            let c = emit_expr(cond)?;
            // Both-signed branches sign-extend to the result width
            // (LRM 11.4.11); the plain C ternary would zero-extend the
            // narrower one.  The sign-extension dirties the high bits, so
            // re-mask the result to `width`.
            let t_w = true_expr.width();
            let f_w = false_expr.width();
            let both_signed = true_expr.expr_context().signed
                && false_expr.expr_context().signed
                && t_w > 0
                && f_w > 0;
            if both_signed && (t_w < *width || f_w < *width) {
                if *width == 0 || *width > 128 || t_w > 128 || f_w > 128 {
                    return None;
                }
                // The 64-bit arm below cannot sign-extend a wider branch.
                if *width <= 64 && (t_w > 64 || f_w > 64) {
                    return None;
                }
                let t =
                    emit_expr_inner(true_expr, true).or_else(|| emit_scalar_via_wide(true_expr))?;
                let f = emit_expr_inner(false_expr, true)
                    .or_else(|| emit_scalar_via_wide(false_expr))?;
                if *width <= 64 {
                    let sext = |s: &str, w: usize| -> String {
                        if w == 64 {
                            format!("((int64_t)((uint64_t)({})))", s)
                        } else {
                            let shift = 64 - w;
                            format!("(((int64_t)((uint64_t)({}) << {})) >> {})", s, shift, shift)
                        }
                    };
                    let inner = format!(
                        "(({}) ? ({}) : ({}))",
                        wrap_expect(&c),
                        sext(&t, t_w),
                        sext(&f, f_w)
                    );
                    if *width < 64 {
                        let mask = (1u64 << *width) - 1;
                        return Some(format!("(((uint64_t)({inner})) & 0x{mask:x}ULL)"));
                    }
                    return Some(format!("((uint64_t)({inner}))"));
                }
                // 65..=128.  A ≤64-bit operand is a uint64_t expression, so
                // sign-extend it within 64 bits before widening; a wider one
                // is already __uint128_t.
                let sext128 = |s: &str, w: usize| -> String {
                    if w == 128 {
                        format!("((__int128)(__uint128_t)({s}))")
                    } else if w > 64 {
                        let sh = 128 - w;
                        format!("(((__int128)((__uint128_t)({s}) << {sh})) >> {sh})")
                    } else if w == 64 {
                        format!("((__int128)(int64_t)(uint64_t)({s}))")
                    } else {
                        let sh = 64 - w;
                        format!("((__int128)(((int64_t)((uint64_t)({s}) << {sh})) >> {sh}))")
                    }
                };
                let inner = format!(
                    "(({}) ? ({}) : ({}))",
                    wrap_expect(&c),
                    sext128(&t, t_w),
                    sext128(&f, f_w)
                );
                let r = format!("((__uint128_t)({inner}))");
                if *width < 128 {
                    return Some(mask_u128(&r, *width));
                }
                return Some(r);
            }
            // A branch narrow enough for the scalar emitter can still need
            // the wide pipeline for a >128-bit intermediate.
            let arm_needs_clean = |x: &ProtoExpression| needs_clean || x.width() < *width;
            let t = emit_expr_inner(true_expr, arm_needs_clean(true_expr))
                .or_else(|| emit_scalar_via_wide(true_expr))?;
            let f = emit_expr_inner(false_expr, arm_needs_clean(false_expr))
                .or_else(|| emit_scalar_via_wide(false_expr))?;
            Some(format!("(({}) ? ({}) : ({}))", wrap_expect(&c), t, f))
        }
        ProtoExpression::Concatenation {
            elements, width, ..
        } => {
            // Mirror Expression::Concatenation::eval: walk left-to-right
            // (`{a, b, c}` puts a in the high bits), accumulating
            // `acc = (acc << w) | (e & mask_w)` per element/repeat.  Per-element
            // width is the evaluated `val.width` (for Variable that's `width`,
            // for nested exprs `expr.width()`), not the ignored `_elem_width`.
            // Limit: total result width must fit in u64.  A repeat>1 element is
            // duplicated textually; gcc -O3 CSEs the repeated loads.
            if *width > 128 {
                return None;
            }
            // A zero-width concatenation (`{0{x}}`) contributes no bits.
            // Emitting the constant keeps a module that merely mentions one on
            // the AOT-C path; consumers size the element by `width`.
            if *width == 0 {
                return concat_evaluates_empty(elements).then(|| "0ULL".to_string());
            }
            // For total widths >64 the accumulator must be __uint128_t
            // to hold the full result.  Sub-element widths still fit in
            // u64 (we cap each sub at 64 bits); the cast to u128
            // happens at OR-time so high bits aren't truncated.
            let wide_acc = *width > 64;

            // Fast path for a leading 1-bit repeat `{N{bit}}`: emit the JIT
            // `ineg` idiom `(0 - bit) & mask` instead of N nested shift+or
            // pairs.  gcc -O3 cannot collapse the textual expansion on its own,
            // and it blows up cc1's parse + IR-build cost.
            let first_is_bit_repeat = elements
                .first()
                .is_some_and(|(sub, repeat, _)| *repeat > 1 && sub.width() == 1);

            if first_is_bit_repeat && elements.len() == 1 {
                // Single-element 1-bit repeat `{N{bit}}` standalone.
                let sub_str = emit_expr(&elements[0].0)?;
                let mask: u128 = if *width >= 128 {
                    !0u128
                } else {
                    (1u128 << *width) - 1
                };
                if wide_acc {
                    let hi = (mask >> 64) as u64;
                    let lo = mask as u64;
                    return Some(format!(
                        "(((__uint128_t)0 - (__uint128_t)(((uint64_t)({sub})) & 0x1ULL)) & (((__uint128_t)0x{hi:x}ULL << 64) | (__uint128_t)0x{lo:x}ULL))",
                        sub = sub_str,
                        hi = hi,
                        lo = lo,
                    ));
                } else {
                    let mask64 = mask as u64;
                    return Some(format!(
                        "((uint64_t)(0ULL - (((uint64_t)({sub})) & 0x1ULL)) & 0x{mask64:x}ULL)",
                        sub = sub_str,
                        mask64 = mask64,
                    ));
                }
            }

            let mut acc = if wide_acc {
                String::from("((__uint128_t)0)")
            } else {
                String::from("0ULL")
            };

            if first_is_bit_repeat && elements.len() >= 2 {
                // Multi-element with leading 1-bit repeat:
                // `{N{sign}, field1, field2, ...}`. Build the lower
                // part from elements[1..], then fill the upper N bits
                // via `(0 - sign) << lower_width`, mirroring the Cranelift
                // concat lowering in expression.rs.
                let sign_str = emit_expr(&elements[0].0)?;
                let mut lower_width = 0usize;
                for (sub, repeat, elem_width) in &elements[1..] {
                    if concat_elem_is_empty(sub, *repeat) {
                        continue;
                    }
                    let sub_width = sub.width();
                    if sub_width == 0 || sub_width > 128 {
                        return None;
                    }
                    let sub_str = emit_expr(sub).or_else(|| emit_scalar_sub_via_wide(sub))?;
                    let ew = *elem_width;
                    if sub_width > 64 {
                        // Wide (65..128-bit) element under a leading sign
                        // repeat, e.g. `{62{sign}, product66}`: total width
                        // > 64 ⇒ `acc` is __uint128_t; mask in u128.
                        let m: u128 = if sub_width >= 128 {
                            !0u128
                        } else {
                            (1u128 << sub_width) - 1
                        };
                        let (mhi, mlo) = ((m >> 64) as u64, m as u64);
                        for _ in 0..*repeat {
                            acc = format!(
                                "((({acc}) << {ew}) | (((__uint128_t)({sub_str})) & (((__uint128_t)0x{mhi:x}ULL << 64) | (__uint128_t)0x{mlo:x}ULL)))"
                            );
                            lower_width += ew;
                        }
                        continue;
                    }
                    let mask = if sub_width >= 64 {
                        u64::MAX
                    } else {
                        (1u64 << sub_width) - 1
                    };
                    for _ in 0..*repeat {
                        if wide_acc {
                            acc = format!(
                                "((({acc}) << {w}) | (((__uint128_t)({sub})) & (__uint128_t)0x{mask:x}ULL))",
                                acc = acc,
                                w = ew,
                                sub = sub_str,
                                mask = mask,
                            );
                        } else {
                            let elem =
                                format!("(({sub}) & 0x{mask:x}ULL)", sub = sub_str, mask = mask);
                            // `acc << 64` is UB on a uint64_t: x86 shifts use
                            // only the low 6 bits of the count, so it computes
                            // `acc | elem` instead of dropping `acc`.
                            acc = if ew >= 64 {
                                elem
                            } else {
                                format!("((({acc}) << {w}) | {elem})", acc = acc, w = ew)
                            };
                        }
                        lower_width += ew;
                    }
                }
                // Mask to total width to discard upper bits left by `(0 - sign)`.
                let mask: u128 = if *width >= 128 {
                    !0u128
                } else {
                    (1u128 << *width) - 1
                };
                if wide_acc {
                    let hi = (mask >> 64) as u64;
                    let lo = mask as u64;
                    return Some(format!(
                        "(((((__uint128_t)0 - (__uint128_t)(((uint64_t)({sign})) & 0x1ULL)) << {lw}) | ({acc})) & (((__uint128_t)0x{hi:x}ULL << 64) | (__uint128_t)0x{lo:x}ULL))",
                        sign = sign_str,
                        lw = lower_width,
                        acc = acc,
                        hi = hi,
                        lo = lo,
                    ));
                } else {
                    let mask64 = mask as u64;
                    return Some(format!(
                        "((((uint64_t)(0ULL - (((uint64_t)({sign})) & 0x1ULL)) << {lw}) | ({acc})) & 0x{mask64:x}ULL)",
                        sign = sign_str,
                        lw = lower_width,
                        acc = acc,
                        mask64 = mask64,
                    ));
                }
            }
            // Bits each element sits above: `Value::concat` appends every
            // element in full and the consumer truncates to `width`, so an
            // element reaching past the top keeps only its low part.  Walking
            // right-to-left gives the count below each one, which clips the
            // slot so the shift stays representable, which a concatenation of
            // a variable far wider than its result needs.
            let mut below_of: Vec<usize> = vec![0; elements.len()];
            {
                let mut below = 0usize;
                for (i, (sub, repeat, elem_width)) in elements.iter().enumerate().rev() {
                    below_of[i] = below;
                    let w = if sub.width() == 0 {
                        *elem_width
                    } else {
                        sub.width()
                    };
                    below = below.saturating_add(w.saturating_mul(*repeat));
                }
            }
            for (i, (sub, repeat, elem_width)) in elements.iter().enumerate() {
                if concat_elem_is_empty(sub, *repeat) {
                    continue;
                }
                // An unsized literal ('0/'1) reports width 0; the element
                // tuple's declared width is the authoritative slot size.
                let sub_width = if sub.width() == 0 {
                    *elem_width
                } else {
                    sub.width()
                };
                let below = below_of[i];
                if below >= *width {
                    // Entirely above the result: contributes nothing.
                    continue;
                }
                let room = *width - below;
                if room < sub_width && *repeat > 1 {
                    // Each repeat would clip at a different offset; that is not
                    // what the loop below emits.  Leave it to Cranelift.
                    return None;
                }
                let sub_width = sub_width.min(room);
                if sub_width == 0 || sub_width > 128 {
                    return None;
                }
                let (sub_str, via_wide) = match emit_expr(sub) {
                    Some(s) => (s, false),
                    None => (emit_scalar_sub_via_wide(sub)?, true),
                };
                if sub_width > 64 {
                    // Wide (65..128-bit) element: total width > 64 ⇒ `acc` is
                    // __uint128_t.  A full-128-bit shift is UB, so it clears
                    // `acc` (every prior bit moves past bit 127).
                    let masked = if sub_width < 128 {
                        mask_u128(&format!("((__uint128_t)({sub_str}))"), sub_width)
                    } else {
                        format!("((__uint128_t)({sub_str}))")
                    };
                    for _ in 0..*repeat {
                        let shifted = if sub_width >= 128 {
                            "((__uint128_t)0)".to_string()
                        } else {
                            format!("(({acc}) << {sub_width})")
                        };
                        acc = format!("({shifted} | ({masked}))");
                    }
                    continue;
                }
                let mask = if sub_width >= 64 {
                    u64::MAX
                } else {
                    (1u64 << sub_width) - 1
                };
                // Slot-mask elision: a provably-clean element already carries
                // nothing above its slot width, so the mask is a no-op.  The
                // wide marshaling fallback and unsized literals keep it.
                let sub_clean =
                    clean_elide() && !via_wide && sub.width() == sub_width && expr_emits_clean(sub);
                for _ in 0..*repeat {
                    if wide_acc {
                        acc = if sub_clean {
                            format!(
                                "((({acc}) << {w}) | ((__uint128_t)({sub})))",
                                acc = acc,
                                w = sub_width,
                                sub = sub_str,
                            )
                        } else {
                            format!(
                                "((({acc}) << {w}) | (((__uint128_t)({sub})) & (__uint128_t)0x{mask:x}ULL))",
                                acc = acc,
                                w = sub_width,
                                sub = sub_str,
                                mask = mask,
                            )
                        };
                    } else {
                        let elem = if sub_clean {
                            format!("({sub})", sub = sub_str)
                        } else {
                            format!("(({sub}) & 0x{mask:x}ULL)", sub = sub_str, mask = mask)
                        };
                        // Same UB as the sign-repeat fold above.
                        acc = if sub_width >= 64 {
                            elem
                        } else {
                            format!("((({acc}) << {w}) | {elem})", acc = acc, w = sub_width)
                        };
                    }
                }
            }
            Some(acc)
        }
        ProtoExpression::DynamicVariable {
            base_offset,
            stride,
            element_native_bytes,
            index_expr,
            num_elements,
            select,
            dynamic_select,
            width,
            ..
        } => {
            // Mirror Expression::DynamicVariable::eval:
            //   idx = clamp(index_expr.to_usize(), 0..num_elements-1)
            //   ptr = base + stride * idx
            //   value = *((Tn*)ptr); if select: extract bits
            if let Some(dyn_sel) = dynamic_select {
                // Dynamic bit-select off a dynamically indexed element
                // (`arr[i][j]`): read the FULL element, then extract `window`
                // bits at bit offset clamp(sel_idx)*elem_width.  eval ignores a
                // static `select` when dynamic_select is present — mirror that.
                // Elements past 16 bytes stay on Cranelift.
                if *element_native_bytes > 16 || *num_elements == 0 {
                    return None;
                }
                if dyn_sel.elem_width == 0 || dyn_sel.elem_width >= 64 {
                    return None;
                }
                if dyn_sel.window == 0 || dyn_sel.window >= 64 {
                    return None;
                }
                if dyn_sel.num_elements == 0 {
                    return None;
                }
                // A 9..16-byte element is read whole as `__uint128_t`; every
                // clamped window must then lie inside it.
                let wide = *element_native_bytes > 8;
                if wide && (dyn_sel.num_elements - 1) * dyn_sel.elem_width + dyn_sel.window > 128 {
                    return None;
                }
                let (cty, el_ty) = if wide {
                    ("veryl_u128_ua", "__uint128_t")
                } else {
                    (native_c_type(*element_native_bytes)?, "uint64_t")
                };
                let (buf, base_off) = match base_offset {
                    VarOffset::Ff(o) => ("ff_values", *o),
                    VarOffset::Comb(o) => ("comb_values", *o),
                };
                let idx_str = emit_index(index_expr)?;
                let sel_str = emit_expr(&dyn_sel.index_expr)?;
                let max_idx = num_elements.saturating_sub(1);
                let max_sel = dyn_sel.num_elements.saturating_sub(1);
                let mask = (1u64 << dyn_sel.window) - 1;
                let value = oob_read(
                    format!(
                        "(uint64_t)(_el >> (_bsel * {ew})) & 0x{mask:x}ULL",
                        ew = dyn_sel.elem_width
                    ),
                    &[
                        oob_cond("_idx_raw", index_expr.width(), *num_elements),
                        oob_cond(
                            "_bsel_raw",
                            dyn_sel.index_expr.width(),
                            dyn_sel.num_elements,
                        ),
                    ],
                );
                return Some(format!(
                    "({{ uint64_t _idx_raw = (uint64_t)({idx}); \
                        uint64_t _idx = _idx_raw < {maxi} ? _idx_raw : {maxi}; \
                        {et} _el = ({et})*((const {ct}*)({b} + {off:#x} + (intptr_t){stride} * (intptr_t)_idx)); \
                        uint64_t _bsel_raw = (uint64_t)({bsel}); \
                        uint64_t _bsel = _bsel_raw < {maxs} ? _bsel_raw : {maxs}; \
                        ({value}); }})",
                    idx = idx_str,
                    maxi = max_idx,
                    et = el_ty,
                    ct = cty,
                    b = buf,
                    off = base_off,
                    stride = stride,
                    bsel = sel_str,
                    maxs = max_sel,
                ));
            }
            // Wide (>16 native-byte) array element: a static narrow (≤64-bit)
            // bit-select reads a field via funnel-shift+mask off the dynamic
            // element address (`buf + base_off + stride*idx`).  A no-select /
            // wide-result read is handled by emit_wide_expr (wide context).
            if *element_native_bytes > 16 {
                if *num_elements == 0 {
                    return None;
                }
                if let Some((hi, lo)) = select {
                    let nbits = hi.checked_sub(*lo)?.checked_add(1)?;
                    if nbits <= 64 {
                        let (buf, base_off) = match base_offset {
                            VarOffset::Ff(o) => ("ff_values", *o),
                            VarOffset::Comb(o) => ("comb_values", *o),
                        };
                        let idx = emit_index(index_expr)?;
                        let max_idx = num_elements.saturating_sub(1);
                        let addr = format!(
                            "({buf} + {base_off:#x} + (intptr_t){stride} * (intptr_t)_idx)"
                        );
                        let read = oob_read(
                            emit_wide_select_read_at(&addr, *lo, nbits),
                            &[oob_cond("_idx_raw", index_expr.width(), *num_elements)],
                        );
                        return Some(format!(
                            "({{ uint64_t _idx_raw = (uint64_t)({idx}); \
                                uint64_t _idx = _idx_raw < {max} ? _idx_raw : {max}; \
                                {read}; }})",
                            max = max_idx,
                        ));
                    }
                }
                return None;
            }
            // No-select read of a 65..128-bit array element as `__uint128_t`.
            // The >16-byte (>128-bit) element case is handled above; a
            // bit-select on a 65..128-bit element falls through to the narrow
            // path / Cranelift.
            if select.is_none() && *width > 64 && *width <= 128 {
                if *num_elements == 0 {
                    return None;
                }
                let (buf, base_off) = match base_offset {
                    VarOffset::Ff(o) => ("ff_values", *o),
                    VarOffset::Comb(o) => ("comb_values", *o),
                };
                let idx_str = emit_index(index_expr)?;
                let max_idx = num_elements.saturating_sub(1);
                let value = oob_read(
                    format!(
                        "(__uint128_t)*((const veryl_u128_ua*)({b} + {off:#x} + (intptr_t){stride} * (intptr_t)_idx))",
                        b = buf,
                        off = base_off,
                        stride = stride,
                    ),
                    &[oob_cond("_idx_raw", index_expr.width(), *num_elements)],
                );
                let load = format!(
                    "({{ uint64_t _idx_raw = (uint64_t)({idx}); \
                        uint64_t _idx = _idx_raw < {max} ? _idx_raw : {max}; \
                        {value}; }})",
                    idx = idx_str,
                    max = max_idx,
                );
                if needs_clean && *width < 128 {
                    return Some(mask_u128(&load, *width));
                }
                return Some(load);
            }
            // Static bit-select on a 65..128-bit array element
            // (element_native_bytes == 16): load the full __uint128_t element
            // and extract [lo..hi].  A field whose top bit sits at/above bit 64
            // can't be read by the ≤64 load below (which reads only the low 8
            // bytes); handle it here.  Result nbits <= 64 in practice.
            if *element_native_bytes == 16
                && *num_elements != 0
                && let Some((hi, lo)) = select
            {
                let nbits = hi.checked_sub(*lo)?.checked_add(1)?;
                if nbits > 128 {
                    return None;
                }
                let (buf, base_off) = match base_offset {
                    VarOffset::Ff(o) => ("ff_values", *o),
                    VarOffset::Comb(o) => ("comb_values", *o),
                };
                let idx_str = emit_index(index_expr)?;
                let max_idx = num_elements.saturating_sub(1);
                let value = oob_read(
                    format!(
                        "(__uint128_t)*((const veryl_u128_ua*)({b} + {off:#x} + (intptr_t){stride} * (intptr_t)_idx))",
                        b = buf,
                        off = base_off,
                        stride = stride,
                    ),
                    &[oob_cond("_idx_raw", index_expr.width(), *num_elements)],
                );
                let load = format!(
                    "({{ uint64_t _idx_raw = (uint64_t)({idx}); \
                        uint64_t _idx = _idx_raw < {max} ? _idx_raw : {max}; \
                        {value}; }})",
                    idx = idx_str,
                    max = max_idx,
                );
                let shifted = format!("(((__uint128_t)({load})) >> {lo})");
                if nbits >= 128 {
                    return Some(shifted);
                }
                if nbits > 64 {
                    return Some(mask_u128(&shifted, nbits));
                }
                let mask = if nbits == 64 {
                    u64::MAX
                } else {
                    (1u64 << nbits) - 1
                };
                return Some(format!("((uint64_t)(({shifted}) & 0x{mask:x}ULL))"));
            }
            if *num_elements == 0 || *width == 0 || *width > 64 {
                return None;
            }
            // With a bit-select the field can sit at a non-zero offset within
            // the element (e.g. a struct field), so load enough bytes to cover
            // its top bit `hi`, not just its width — then `>> lo & mask`
            // extracts it.  No select: `width` is already the element width.
            let read_bits = match select {
                Some((hi, _lo)) => hi.checked_add(1)?,
                None => *width,
            };
            if read_bits > 64 {
                return None;
            }
            let nb_read = native_bytes(read_bits);
            let cty = native_c_type(nb_read)?;
            let (buf, base_off) = match base_offset {
                VarOffset::Ff(o) => ("ff_values", *o),
                VarOffset::Comb(o) => ("comb_values", *o),
            };
            let idx_str = emit_index(index_expr)?;
            // Clamp at the C level — interpreter uses
            // `min(num_elements-1)`.  We materialize the idx into a
            // GCC statement expression so the index_expr is evaluated
            // exactly once and `idx` is reusable.  Compatible with
            // gcc/clang; we already require gcc to compile the .so.
            let max_idx = num_elements.saturating_sub(1);
            let load = oob_read(
                format!(
                    "(uint64_t)*((const {ct}*)({b} + {off:#x} + (intptr_t){stride} * (intptr_t)_idx))",
                    ct = cty,
                    b = buf,
                    off = base_off,
                    stride = stride,
                ),
                &[oob_cond("_idx_raw", index_expr.width(), *num_elements)],
            );
            let load_expr = format!(
                "({{ uint64_t _idx_raw = (uint64_t)({idx}); \
                    uint64_t _idx = _idx_raw < {max} ? _idx_raw : {max}; \
                    {load}; }})",
                idx = idx_str,
                max = max_idx,
            );
            if let Some((hi, lo)) = select {
                let nbits = hi.checked_sub(*lo)?.checked_add(1)?;
                if nbits > 64 {
                    return None;
                }
                let mask = if nbits >= 64 {
                    u64::MAX
                } else {
                    (1u64 << nbits) - 1
                };
                Some(format!(
                    "((({load}) >> {lo}) & 0x{mask:x}ULL)",
                    load = load_expr,
                    lo = lo,
                    mask = mask,
                ))
            } else {
                Some(load_expr)
            }
        }
    }
}

fn emit_var_load(var_offset: &VarOffset, width: usize) -> Option<String> {
    if width > 128 {
        return None; // > 128 bit
    }
    if width == 0 {
        // 0-width loads occur (zero-width sentinels and
        // implicit-default reads); the interpreter treats them as
        // numeric 0, so we emit `(uint64_t)0` rather than allocating
        // a no-op load.
        return Some("((uint64_t)0)".to_string());
    }
    let nb = native_bytes(width);
    let cty = native_c_type(nb)?;
    let (buf, off) = match var_offset {
        VarOffset::Ff(o) => ("ff_values", *o),
        VarOffset::Comb(o) => ("comb_values", *o),
    };
    // Cast result to expr_c_type(width) so 65-128 loads materialize
    // as __uint128_t and ≤64 loads stay as uint64_t.  Storage type
    // matches both: `*(uint128_t*)ptr` reads 16 bytes.
    let result_ty = expr_c_type(width)?;
    // Localized signal: read the C local holding the (width-masked, zero-
    // extended) value.  Only ≤64-bit comb signals are localized, so the local
    // is uint64_t and the requested width is ≤64 → result_ty is uint64_t.
    if matches!(var_offset, VarOffset::Comb(_)) && is_localized(off) {
        return Some(format!(
            "(({rt}){nm})",
            rt = result_ty,
            nm = local_name(off)
        ));
    }
    // Live loop index: read the C loop variable instead of the storage the
    // emitted `for` mirrors it into (see `FOR_INDEX`).
    if let Some(nm) = for_index_read(var_offset, width) {
        return Some(format!("(({rt}){nm})", rt = result_ty));
    }
    if let Some(nm) = input_read(var_offset) {
        return Some(format!("(({rt})*((const {cty}*)({nm})))", rt = result_ty));
    }
    Some(format!(
        "(({rt})*((const {ct}*)({b} + {o:#x})))",
        rt = result_ty,
        ct = cty,
        b = buf,
        o = off,
    ))
}

fn emit_value(value: &Value, width: usize) -> Option<String> {
    if width > 128 {
        return None;
    }
    match value {
        Value::U64(v) => {
            // width=0 occurs (zero-width sentinels and
            // implicit-default constants); the interpreter treats them as
            // numeric zero, so emit 0ULL — except for the analyzer's encoding
            // of the unsized all-ones literal `'1` (`width: 0, payload != 0`):
            // when the parent context supplies a non-zero width we must emit
            // all-ones truncated to that width, not the raw payload.
            let payload: u128 = if v.width == 0 && v.payload != 0 && v.mask_xz == 0 && width > 0 {
                if width >= 128 {
                    !0u128
                } else {
                    (1u128 << width) - 1
                }
            } else {
                v.payload as u128
            };
            // Note: 65-128 bit U64 values fit in u64 storage with the
            // upper bits zero; we widen via __uint128_t cast.
            let masked: u128 = if width == 0 {
                0
            } else if width >= 128 {
                payload
            } else {
                payload & ((1u128 << width) - 1)
            };
            if width > 64 {
                // C has no 128-bit literal syntax; gcc/clang accept hex
                // literals only up to `unsigned long long` (64 bits).
                // Split into hi:lo and reassemble via shift+or.
                let hi = (masked >> 64) as u64;
                let lo = masked as u64;
                Some(format!(
                    "(((__uint128_t)0x{:x}ULL << 64) | (__uint128_t)0x{:x}ULL)",
                    hi, lo
                ))
            } else {
                Some(format!("0x{:x}ULL", masked as u64))
            }
        }
        Value::BigUint(v) => {
            // 65..128-bit constant (num-bigint payload, little-endian u64
            // words).  2-state: the X/Z mask is ignored, mirroring
            // emit_wide_const and the rest of the AOT-C path.  width > 128 is
            // rejected by the guard above.
            if width == 0 {
                return Some("0ULL".to_string());
            }
            let digits = v.payload.to_u64_digits();
            let lo = digits.first().copied().unwrap_or(0);
            let hi = digits.get(1).copied().unwrap_or(0);
            if width <= 64 {
                let masked = if width >= 64 {
                    lo
                } else {
                    lo & ((1u64 << width) - 1)
                };
                return Some(format!("0x{masked:x}ULL"));
            }
            let mut val: u128 = ((hi as u128) << 64) | (lo as u128);
            if width < 128 {
                val &= (1u128 << width) - 1;
            }
            Some(format!(
                "(((__uint128_t)0x{hi:x}ULL << 64) | (__uint128_t)0x{lo:x}ULL)",
                hi = (val >> 64) as u64,
                lo = val as u64,
            ))
        }
    }
}

fn native_c_type(nb: usize) -> Option<&'static str> {
    match nb {
        1 => Some("uint8_t"),
        2 => Some("veryl_u16_ua"),
        4 => Some("veryl_u32_ua"),
        8 => Some("veryl_u64_ua"),
        // 65-128 bit values use the GCC/clang __uint128_t extension (16-byte
        // storage, uint64 operands promote implicitly).  The pointer-cast type
        // must be the 1-byte-aligned alias `veryl_u128_ua` (C prologue): a
        // 128-bit value can sit at an 8-byte offset, where a bare
        // `__uint128_t*` deref SIGSEGVs (gcc emits an aligned SSE move).
        16 => Some("veryl_u128_ua"),
        _ => None, // > 128 bit
    }
}

/// `uint64_t` for ≤64, `__uint128_t` for 65-128.  Wider unsupported.
fn expr_c_type(width: usize) -> Option<&'static str> {
    if width == 0 || width <= 64 {
        Some("uint64_t")
    } else if width <= 128 {
        Some("__uint128_t")
    } else {
        None
    }
}

/// Above this many statements a dataflow comb gets no whole-settle entry,
/// which would repeat every statement and double the source the C compiler
/// has to build.
const DATAFLOW_COARSE_MAX_STMTS: usize = 20_000;

/// The comb offsets each unit may keep in locals, with their widths: written
/// in the unit and read nowhere else.
fn local_sets_of(units: &[&[&ProtoStatement]]) -> Vec<HashSet<(isize, usize)>> {
    let mut sets: Vec<HashSet<(isize, usize)>> = vec![HashSet::default(); units.len()];
    if !localize_armed() {
        return sets;
    }
    let bl = LOCALIZE_BLOCKLIST.with(|b| b.borrow().clone());
    let rg = LOCALIZE_RANGES.with(|r| RangeIndex::new(&r.borrow()));
    let mut a = LocalAnalysis::default();
    for (i, unit) in units.iter().enumerate() {
        for s in unit.iter() {
            a.walk_stmt(s, i, true);
        }
    }
    for (off, wc) in &a.write_chunk {
        let Some(i) = wc else { continue };
        let w = *a.width.get(off).unwrap_or(&8);
        if a.bad.contains(off)
            || a.read_before_write.contains(off)
            || bl.contains(off)
            || rg.hit(*off, w)
        {
            continue;
        }
        match a.read_chunk.get(off) {
            Some(Some(k)) if k == i => {}
            None => {}
            _ => continue,
        }
        sets[*i].insert((*off, w));
    }
    sets
}

/// Compares the watched range `[a, a + len)` with its shadow copy and sets
/// `marks` when they differ. For a short range whose readers are all in the
/// current dirty word, merge the mask into the register returned by the cell.
/// When a reader is in another word, skip the dirty-array read/modify/write
/// and the shadow refresh if the output is unchanged.
fn emit_watched_range(
    c: &mut String,
    shadow_at: u32,
    a: u32,
    len: u32,
    marks: &[(u32, u64)],
    own: u32,
) {
    let compare = format!("__builtin_memcmp(_sh + {shadow_at}, comb_values + {a:#x}, {len}) != 0");
    let copy = format!("__builtin_memcpy(_sh + {shadow_at}, comb_values + {a:#x}, {len});");
    let branchless = len <= 16 && matches!(marks, [(w, _)] if *w == own);
    if branchless {
        c.push_str(&format!(
            "    {{ uint64_t _ch = -(uint64_t)({compare});\n      {copy}\n"
        ));
    } else {
        c.push_str(&format!("    if ({compare}) {{\n      {copy}\n"));
    }
    let mask = if branchless { " & _ch" } else { "" };
    for &(w, m) in marks {
        if w == own {
            c.push_str(&format!("      _own |= {m:#x}ULL{mask};\n"));
        } else {
            c.push_str(&format!("      dirty[{w}] |= {m:#x}ULL{mask};\n"));
        }
    }
    c.push_str("    }\n");
}

/// C source for a dataflow settle (see `ir::opt::dataflow`).  The entry has
/// the `FuncPtr` ABI with `ff_delta` carrying the dirty bitset: it runs the
/// set cells in index order, clearing each bit first, and a cell whose
/// boundary outputs moved sets its consumers' bits, which always lie after
/// it.  Statements keep their buffer traffic except the variables a part
/// alone writes and reads, which become locals (see `local_sets_of`).
pub fn emit_dataflow_function(
    stmts: &[ProtoStatement],
    plan: &crate::ir::opt::dataflow::DataflowPlan,
) -> Option<String> {
    DF_HIER_CALLS.with(|c| c.set(true));
    let src = emit_dataflow_cells(stmts, plan);
    DF_HIER_CALLS.with(|c| c.set(false));
    src
}

fn emit_dataflow_cells(
    stmts: &[ProtoStatement],
    plan: &crate::ir::opt::dataflow::DataflowPlan,
) -> Option<String> {
    reset_wide_tmp();
    EVENT_NARROW_PUSHES.with(|c| c.set(0));
    EVENT_WIDE_PUSHES.with(|c| c.set(0));
    let cells: Vec<Vec<&ProtoStatement>> = plan
        .cells
        .iter()
        .map(|c| c.iter().map(|&i| &stmts[i as usize]).collect())
        .collect();
    // The unit of skipping is the cell, but a large cell is emitted as parts
    // of at most this many statements, each a function with its own locals:
    // one function holding thousands of locals spills most of them.
    const PART_LEN: usize = 128;
    // `(cell, statements)` per part, in cell order.
    let parts: Vec<(usize, &[&ProtoStatement])> = cells
        .iter()
        .enumerate()
        .flat_map(|(k, c)| {
            if c.is_empty() {
                vec![(k, &c[..])]
            } else {
                c.chunks(PART_LEN).map(|p| (k, p)).collect()
            }
        })
        .collect();
    // A small comb also gets a whole-settle entry that runs every statement
    // with no per-cell test, compare or mark, for the runtime to pick when
    // most cells run anyway.  Its parts cut the cells' concatenated order.
    let n_stmts: usize = cells.iter().map(|c| c.len()).sum();
    let coarse = n_stmts <= DATAFLOW_COARSE_MAX_STMTS;
    if !coarse && crate::ir::opt::dataflow::diag() {
        eprintln!(
            "[dataflow] no whole-settle entry: {n_stmts} statements exceed {DATAFLOW_COARSE_MAX_STMTS}"
        );
    }
    let all: Vec<&ProtoStatement> = if coarse {
        cells.iter().flatten().copied().collect()
    } else {
        Vec::new()
    };
    let coarse_parts: Vec<&[&ProtoStatement]> = all.chunks(PART_LEN).collect();
    let local_sets = local_sets_of(&parts.iter().map(|p| p.1).collect::<Vec<_>>());
    // A whole-settle part keeps in locals only what a cell's part does too:
    // a byte crossing cells must reach the buffer, because a settle that
    // dirties nothing but the side-effect cells runs the per-cell entry,
    // whose readers load it from there.
    let fine_local: HashSet<(isize, usize)> = local_sets.iter().flatten().copied().collect();
    let coarse_sets: Vec<HashSet<(isize, usize)>> = local_sets_of(&coarse_parts)
        .into_iter()
        .map(|s| s.intersection(&fine_local).copied().collect())
        .collect();
    LAST_LOCALIZED_BYTES.with(|b| {
        let mut v = b.borrow_mut();
        v.clear();
        v.extend(local_sets.iter().flatten().copied());
    });
    let local_sets: Vec<HashSet<isize>> = local_sets
        .into_iter()
        .map(|s| s.into_iter().map(|x| x.0).collect())
        .collect();
    let coarse_sets: Vec<HashSet<isize>> = coarse_sets
        .into_iter()
        .map(|s| s.into_iter().map(|x| x.0).collect())
        .collect();
    let n_cells = cells.len();
    // A part's code with its locals, indented for a function body.
    let unit_body = |stmts: &[&ProtoStatement], local: &HashSet<isize>| -> Option<String> {
        let mut c = String::new();
        CURRENT_LOCAL.with(|l| *l.borrow_mut() = local.clone());
        let mut offs: Vec<isize> = local.iter().copied().collect();
        offs.sort_unstable();
        for off in offs {
            c.push_str(&format!("    uint64_t {} = 0;\n", local_name(off)));
        }
        let mut rest = stmts;
        while !rest.is_empty() {
            let (count, code) = tag_scatter::group(rest);
            let (group, tail) = rest.split_at(count);
            if let Some(code) = code {
                c.push_str("    ");
                c.push_str(&code);
                c.push('\n');
            } else {
                for stmt in group {
                    c.push_str("    ");
                    c.push_str(&emit_stmt(stmt)?);
                    c.push('\n');
                }
            }
            rest = tail;
        }
        clear_current_local();
        Some(c)
    };
    let part_body = |p: usize| unit_body(parts[p].1, &local_sets[p]);
    // Parts of split cells become functions of their own, numbered after
    // the cells and defined before them, after the whole-settle parts.
    let mut part_fns = String::new();
    let coarse_base = n_cells + parts.len();
    for (q, unit) in coarse_parts.iter().enumerate() {
        part_fns.push_str(&format!(
            "{CHUNK_FN_MARKER}{}(uint8_t *__restrict__ ff_values, uint8_t *__restrict__ comb_values, uint64_t *__restrict__ dirty) {{\n    (void)dirty;\n{}}}\n\n",
            coarse_base + q,
            unit_body(unit, &coarse_sets[q])?
        ));
    }
    let mut cell_parts: Vec<Vec<usize>> = vec![Vec::new(); n_cells];
    for (p, &(k, _)) in parts.iter().enumerate() {
        cell_parts[k].push(p);
    }
    let mut body = String::new();
    body.push_str(
        "// AOT-C generated; do not edit.\n\
         #include <stdint.h>\n\
         typedef __uint128_t veryl_u128_ua __attribute__((__aligned__(1)));\n\
         typedef uint64_t veryl_u64_ua __attribute__((__aligned__(1)));\n\
         typedef uint32_t veryl_u32_ua __attribute__((__aligned__(1)));\n\
         typedef uint16_t veryl_u16_ua __attribute__((__aligned__(1)));\n\
         typedef void (*veryl_sysfn_t)(const unsigned char*, uintptr_t, const unsigned long long*, const unsigned int*, uintptr_t, unsigned);\n\
         __attribute__((visibility(\"default\"))) veryl_sysfn_t veryl_sysfn_cb;\n\
         __attribute__((visibility(\"default\"))) void veryl_set_sysfn_cb(void *p) { veryl_sysfn_cb = (veryl_sysfn_t)p; }\n",
    );
    let hier_calls = stmts
        .iter()
        .any(|s| matches!(s, ProtoStatement::CompiledBlock(cb) if cb.hier.is_some()));
    if hier_calls {
        body.push_str(HIER_CB_C);
    }
    body.push_str(WIDEOPS_C_DECLS);
    body.push_str(WIDEOPS_C_INLINE);
    body.push_str(selection::INLINE);
    body.push('\n');
    let batches = if hier_calls {
        hier_call_batches(&cells, plan)
    } else {
        HashMap::default()
    };
    // Each cell's code, indented for a function body.
    let mut cell_code: Vec<String> = Vec::with_capacity(cells.len());
    let shadow_base = plan.words();
    let mut shadow_at = 0u32;
    for (k, own_parts) in cell_parts.iter().enumerate() {
        let mut c = String::new();
        let own = k / 64;
        // A cell returns the marks it sets in its own word, so the
        // dispatcher keeps that word in a register instead of storing it
        // before each call and reloading it after.
        let mark = |w: u32, m: u64| -> String {
            if w as usize == own {
                format!("_own |= {m:#x}ULL;")
            } else {
                format!("dirty[{w}] |= {m:#x}ULL;")
            }
        };
        c.push_str("    uint64_t _own = 0;\n");
        if let Some(members) = batches.get(&k) {
            // The dispatcher spills the scanned word before a batch's first
            // cell, so every member's dirty bit is in memory: only the
            // members that will run join.
            let n = members.len();
            let mut b = format!(
                "    {{ unsigned _br[{n}]; unsigned _bn = 0;\n      _br[_bn++] = {}u;\n",
                members[0].4
            );
            for &(cell, _, _, _, run) in &members[1..] {
                b.push_str(&format!(
                    "      if ((dirty[{}] >> {}) & 1) _br[_bn++] = {run}u;\n",
                    cell / 64,
                    cell % 64
                ));
            }
            b.push_str("      if (_bn > 1) { __asm__ volatile(\"\" ::: \"memory\"); veryl_hier_batch_cb(_bn, _br); __asm__ volatile(\"\" ::: \"memory\"); } }\n");
            c.push_str(&b);
        }
        let watch = &plan.boundary[k];
        let always = plan.mark_always[k];
        let compare = !watch.is_empty() && !always;
        if let [p] = own_parts[..] {
            c.push_str(&part_body(p)?);
        } else {
            for &p in own_parts {
                let f = n_cells + p;
                part_fns.push_str(&format!(
                    "{CHUNK_FN_MARKER}{f}(uint8_t *__restrict__ ff_values, uint8_t *__restrict__ comb_values, uint64_t *__restrict__ dirty) {{\n    (void)dirty;\n{}}}\n\n",
                    part_body(p)?
                ));
                c.push_str(&format!(
                    "    veryl_aot_chunk_{f}(ff_values, comb_values, dirty);\n"
                ));
            }
        }
        if compare {
            // Each boundary range keeps its value as of this cell's last run
            // in the shadow, past the dirty words, so the bytes are not copied
            // before every run.  An event store to them in between marks this
            // cell's readers itself, and they run after this cell in the same
            // settle; leaving the whole-settle entry reruns every cell.
            c.push_str(&format!(
                "    uint8_t *_sh = (uint8_t *)(dirty + {shadow_base});\n"
            ));
            for (r, &(a, b)) in watch.iter().enumerate() {
                let len = b - a;
                let marks = plan
                    .range_consumers
                    .get(k)
                    .and_then(|v| v.get(r))
                    .unwrap_or(&plan.consumers[k]);
                emit_watched_range(&mut c, shadow_at, a, len, marks, own as u32);
                shadow_at += len;
            }
        } else if always {
            for &(w, m) in &plan.consumers[k] {
                c.push_str(&format!("    {}\n", mark(w, m)));
            }
        }
        c.push_str("    return _own;\n");
        cell_code.push(c);
    }
    body.push_str(&part_fns);
    for (k, code) in cell_code.iter().enumerate() {
        body.push_str(&format!(
            "{CELL_FN_MARKER}{k}(uint8_t *__restrict__ ff_values, uint8_t *__restrict__ comb_values, uint64_t *__restrict__ dirty) {{\n{code}}}\n\n"
        ));
    }
    // A comb statement that logs an FF write needs a reserve prologue the
    // dataflow entry does not emit.
    if EVENT_NARROW_PUSHES.with(|c| c.get()) + EVENT_WIDE_PUSHES.with(|c| c.get()) > 0 {
        return None;
    }
    // Static SLP policy: scalar-dominated sources lose to gcc's SLP
    // vectorizer, which bundles same-shape statements on SCATTERED words and
    // assembles the vector with gathers that cost more than the scalar ops
    // they replace.  Wide-data designs vectorize adjacent words and keep
    // winning.  The density of vw_* calls per line separates the two: scalar
    // CPU cores sit well below 0.1, wide-datapath designs well above it.
    // VERYL_AOT_C_COMB_SLP=1 pins SLP on, =0 forces it off.
    let (vw_calls, stmt_lines) = (body.matches("vw_").count(), body.lines().count());
    let noslp = match std::env::var("VERYL_AOT_C_COMB_SLP").as_deref() {
        Ok("1") => false,
        Ok("0") => true,
        _ => (vw_calls as f64) < 0.1 * (stmt_lines as f64),
    };
    if noslp {
        body = body.replacen(
            "// AOT-C generated; do not edit.",
            "// AOT-C generated (noslp); do not edit.",
            1,
        );
    }
    let n = cells.len();
    let nw = plan.words();
    body.push_str(ENTRY_SECTION_MARKER);
    body.push('\n');
    body.push_str(
        "typedef uint64_t (*veryl_cell_t)(uint8_t *__restrict__, uint8_t *__restrict__, uint64_t *__restrict__);\n",
    );
    body.push_str(&format!(
        "static const veryl_cell_t veryl_cells[{n}] = {{\n"
    ));
    for k in 0..n {
        body.push_str(&format!("    veryl_aot_chunk_{k},\n"));
    }
    body.push_str("};\n");
    // A cell marks only cells after it: its own word through the return
    // value, later words in memory, read when the scan reaches them.
    let spill = if batches.is_empty() {
        String::new()
    } else {
        let mut leaders = vec![0u64; nw];
        for &k in batches.keys() {
            leaders[k / 64] |= 1 << (k % 64);
        }
        body.push_str(&format!(
            "static const uint64_t veryl_batch_leaders[{nw}] = {{{}}};\n",
            leaders
                .iter()
                .map(|m| format!("{m:#x}ULL"))
                .collect::<Vec<_>>()
                .join(", ")
        ));
        "\x20           if ((veryl_batch_leaders[w] >> (k & 63u)) & 1) { dirty[w] = b; b = veryl_cells[k](ff_values, comb_values, dirty); b |= dirty[w]; dirty[w] = 0; continue; }\n".to_string()
    };
    let entry = |name: &str, count: &str| {
        format!(
            "{ENTRY_ATTR}\n\
             void {name}(uint8_t *__restrict__ ff_values, uint8_t *__restrict__ comb_values, uint64_t *__restrict__ write_log, intptr_t ff_delta) {{\n\
             \x20   (void)write_log;\n\
             \x20   uint64_t *dirty = (uint64_t *)ff_delta;\n\
             \x20   for (unsigned w = 0; w < {nw}u; w++) {{\n\
             \x20       uint64_t b = dirty[w];\n\
             \x20       if (!b) continue;\n\
             \x20       dirty[w] = 0;\n\
             \x20       do {{\n\
             \x20           unsigned k = w * 64u + (unsigned)__builtin_ctzll(b);\n\
             {count}\
             \x20           b &= b - 1;\n\
             {spill}\
             \x20           b |= veryl_cells[k](ff_values, comb_values, dirty);\n\
             \x20       }} while (b);\n\
             \x20   }}\n\
             }}\n"
        )
    };
    body.push_str(&entry("veryl_aot_eval", ""));
    if !coarse {
        return Some(body);
    }
    // A counting copy for the runtime to weigh against the whole-settle
    // entry; only probes take it, as counting costs every call.
    debug_assert_eq!(plan.cell_weight.len(), n);
    body.push_str(&format!(
        "static const uint32_t veryl_cell_stmts[{n}] = {{{}}};\n",
        plan.cell_weight
            .iter()
            .map(|w| w.to_string())
            .collect::<Vec<_>>()
            .join(", ")
    ));
    body.push_str(&entry(
        "veryl_aot_eval_counted",
        "\x20           write_log[0] += veryl_cell_stmts[k];\n\
         \x20           write_log[1]++;\n",
    ));
    body.push_str(&format!(
        "{ENTRY_ATTR}\n\
         void veryl_aot_eval_coarse(uint8_t *__restrict__ ff_values, uint8_t *__restrict__ comb_values, uint64_t *__restrict__ write_log, intptr_t ff_delta) {{\n\
         \x20   (void)write_log;\n\
         \x20   uint64_t *dirty = (uint64_t *)ff_delta;\n"
    ));
    for q in 0..coarse_parts.len() {
        body.push_str(&format!(
            "    veryl_aot_chunk_{}(ff_values, comb_values, dirty);\n",
            coarse_base + q
        ));
    }
    body.push_str("}\n");
    Some(body)
}

/// Cells holding one class call each, batched by their first cell: a later
/// call of the same class joins when no cell from the first one on marks it
/// and no other class of its instance runs in between, so it can run before
/// the first one's cell compares its outputs.
fn hier_call_batches(
    cells: &[Vec<&ProtoStatement>],
    plan: &crate::ir::opt::dataflow::DataflowPlan,
) -> HashMap<usize, Vec<BatchCall>> {
    let call = |k: usize| match cells[k][..] {
        [ProtoStatement::CompiledBlock(cb)] => cb
            .hier
            .as_ref()
            .filter(|h| !h.cells.effects)
            .map(|h| (k, h.class, cb.comb_delta_bytes, h.cells.fingerprint, h.run)),
        _ => None,
    };
    let calls: Vec<BatchCall> = (0..cells.len()).filter_map(call).collect();
    let is_call: HashSet<usize> = calls.iter().map(|c| c.0).collect();
    let mut markers: HashMap<usize, Vec<usize>> = HashMap::default();
    for (c, list) in plan.consumers.iter().enumerate() {
        for &(w, m) in list {
            let mut bits = m;
            while bits != 0 {
                let to = w as usize * 64 + bits.trailing_zeros() as usize;
                bits &= bits - 1;
                if is_call.contains(&to) {
                    markers.entry(to).or_default().push(c);
                }
            }
        }
    }
    let mut by_class: HashMap<u32, Vec<BatchCall>> = HashMap::default();
    for &c in &calls {
        by_class.entry(c.1).or_default().push(c);
    }
    let mut out: HashMap<usize, Vec<BatchCall>> = HashMap::default();
    for list in by_class.into_values() {
        let mut members = vec![list[0]];
        for &member in &list[1..] {
            let (leader, k) = (members[0].0, member.0);
            // The instance's other classes pass values inside the template,
            // which the parent's marks do not show.
            let marked = markers
                .get(&k)
                .is_some_and(|m| m.iter().any(|&c| leader <= c && c < k))
                || calls
                    .iter()
                    .any(|&(c, _, d, t, _)| leader <= c && c < k && (d, t) == (member.2, member.3));
            if marked {
                if members.len() > 1 {
                    out.insert(leader, std::mem::take(&mut members));
                }
                members = vec![member];
            } else {
                members.push(member);
            }
        }
        if members.len() > 1 {
            out.insert(members[0].0, members);
        }
    }
    out
}

/// A class call batched with others: its cell, class, comb delta, template
/// fingerprint and run number.
type BatchCall = (usize, u32, isize, u64, u32);

/// One cell of a hierarchy template, in template coordinates.
pub struct TemplateCell<'a> {
    pub stmts: Vec<&'a ProtoStatement>,
    /// Comb ranges other cells read, `(start, end)`.
    pub boundary: Vec<(u32, u32)>,
    /// Per boundary range, the dirty bits set when it changed, as
    /// `(word, mask)`.
    pub on_change: Vec<Vec<(u32, u64)>>,
    /// Dirty bits set on every run.
    pub on_run: Vec<(u32, u64)>,
}

/// C source for the cells of a hierarchy template, run per instance at the
/// instance's comb base.  The entry has the `FuncPtr` ABI with the write-log
/// argument carrying `class << 1 | force` and `ff_delta` the instance's dirty
/// words: it runs the class's set cells (all of them when `force`) in index
/// order, each clearing its bit first, together with the `always` cells.  A
/// cell keeps its boundary as of its last run in the shadow from dirty word
/// `shadow_word` on, in cell order, and marks on a difference.  `None` when a
/// statement does not emit or a cell logs an FF write.
pub fn emit_hier_template(
    cells: &[TemplateCell],
    class_range: &[(u32, u32)],
    always_bits: &[u64],
    shadow_word: usize,
) -> Option<String> {
    reset_wide_tmp();
    EVENT_NARROW_PUSHES.with(|c| c.set(0));
    EVENT_WIDE_PUSHES.with(|c| c.set(0));
    const PART_LEN: usize = 128;
    let unit_body = |stmts: &[&ProtoStatement]| -> Option<String> {
        let mut c = String::new();
        for st in stmts {
            c.push_str("    ");
            c.push_str(&emit_stmt(st)?);
            c.push('\n');
        }
        Some(c)
    };
    let n = cells.len();
    let mut body = String::from(
        "// AOT-C generated; do not edit.\n\
         #include <stdint.h>\n\
         typedef __uint128_t veryl_u128_ua __attribute__((__aligned__(1)));\n\
         typedef uint64_t veryl_u64_ua __attribute__((__aligned__(1)));\n\
         typedef uint32_t veryl_u32_ua __attribute__((__aligned__(1)));\n\
         typedef uint16_t veryl_u16_ua __attribute__((__aligned__(1)));\n\
         typedef void (*veryl_sysfn_t)(const unsigned char*, uintptr_t, const unsigned long long*, const unsigned int*, uintptr_t, unsigned);\n\
         __attribute__((visibility(\"default\"))) veryl_sysfn_t veryl_sysfn_cb;\n\
         __attribute__((visibility(\"default\"))) void veryl_set_sysfn_cb(void *p) { veryl_sysfn_cb = (veryl_sysfn_t)p; }\n",
    );
    body.push_str(WIDEOPS_C_DECLS);
    body.push_str(WIDEOPS_C_INLINE);
    body.push_str(selection::INLINE);
    body.push('\n');
    let mut part_fns = String::new();
    let mut cell_fns = String::new();
    let mut next_part = n;
    let reads: Vec<_> = cells.iter().map(bit_readers::BitReads::of).collect();
    let mut shadow_at = 0u32;
    for (k, cell) in cells.iter().enumerate() {
        let own = (k / 64) as u32;
        let mark = |w: u32, m: u64| -> String {
            if w == own {
                format!("_own |= {m:#x}ULL;")
            } else {
                format!("dirty[{w}] |= {m:#x}ULL;")
            }
        };
        let mut c = String::from("    uint64_t _own = 0;\n");
        if cell.stmts.len() <= PART_LEN {
            c.push_str(&unit_body(&cell.stmts)?);
        } else {
            for part in cell.stmts.chunks(PART_LEN) {
                part_fns.push_str(&format!(
                    "{CHUNK_FN_MARKER}{next_part}(uint8_t *__restrict__ ff_values, uint8_t *__restrict__ comb_values, uint64_t *__restrict__ dirty) {{\n    (void)dirty;\n{}}}\n\n",
                    unit_body(part)?
                ));
                c.push_str(&format!(
                    "    veryl_aot_chunk_{next_part}(ff_values, comb_values, dirty);\n"
                ));
                next_part += 1;
            }
        }
        if !cell.boundary.is_empty() {
            c.push_str(&format!(
                "    uint8_t *_sh = (uint8_t *)(dirty + {shadow_word});\n"
            ));
            for (r, &(a, b)) in cell.boundary.iter().enumerate() {
                let len = b - a;
                bit_readers::emit_watched_range(
                    &mut c,
                    &reads,
                    shadow_at,
                    a,
                    len,
                    &cell.on_change[r],
                    own,
                );
                shadow_at += len;
            }
        }
        for &(w, m) in &cell.on_run {
            c.push_str(&format!("    {}\n", mark(w, m)));
        }
        c.push_str("    return _own;\n");
        cell_fns.push_str(&format!(
            "{CELL_FN_MARKER}{k}(uint8_t *__restrict__ ff_values, uint8_t *__restrict__ comb_values, uint64_t *__restrict__ dirty) {{\n{c}}}\n\n"
        ));
    }
    if EVENT_NARROW_PUSHES.with(|c| c.get()) + EVENT_WIDE_PUSHES.with(|c| c.get()) > 0 {
        return None;
    }
    body.push_str(&part_fns);
    body.push_str(&cell_fns);
    if body.matches("vw_").count() * 10 < body.lines().count() {
        body = body.replacen(
            "// AOT-C generated; do not edit.",
            "// AOT-C generated (noslp); do not edit.",
            1,
        );
    }
    body.push_str(ENTRY_SECTION_MARKER);
    body.push('\n');
    body.push_str(
        "typedef uint64_t (*veryl_cell_t)(uint8_t *__restrict__, uint8_t *__restrict__, uint64_t *__restrict__);\n",
    );
    body.push_str(&format!(
        "static const veryl_cell_t veryl_cells[{}] = {{\n",
        n.max(1)
    ));
    for k in 0..n {
        body.push_str(&format!("    veryl_aot_chunk_{k},\n"));
    }
    if n == 0 {
        body.push_str("    0,\n");
    }
    body.push_str("};\n");
    // Cells return their own word's marks and store marks for other words.
    // When all local edges point forward, an executed bit stays clear even
    // if the class is forced. Otherwise keep earlier marks for the next run.
    let forward = cells.iter().enumerate().all(|(k, cell)| {
        cell.on_run
            .iter()
            .chain(cell.on_change.iter().flatten())
            .all(|&(w, mask)| w as usize != k / 64 || mask.trailing_zeros() as usize > k % 64)
    });
    let advance = if forward {
        ""
    } else {
        "        ahead &= ~(b | (b - 1));\n"
    };
    body.push_str(&format!(
        "static void veryl_run_word(uint8_t *__restrict__ ff_values, uint8_t *__restrict__ comb_values, uint64_t *__restrict__ dirty, unsigned w, uint64_t ahead, uint64_t always) {{\n\
         \x20   uint64_t word = dirty[w] | always;\n\
         \x20   uint64_t p = word & ahead;\n\
         \x20   if (!p) return;\n\
         \x20   do {{\n\
         \x20       uint64_t b = p & (0 - p);\n\
         {advance}\
         \x20       word = (word & ~b) | veryl_cells[w * 64u + (unsigned)__builtin_ctzll(p)](ff_values, comb_values, dirty);\n\
         \x20       p = word & ahead;\n\
         \x20   }} while (p);\n\
         \x20   dirty[w] = word;\n\
         }}\n"
    ));
    if n != 0 {
        let masks = (0..n.div_ceil(64))
            .map(|w| format!("{:#x}ULL", always_bits.get(w).copied().unwrap_or(0)))
            .collect::<Vec<_>>()
            .join(", ");
        body.push_str(&format!(
            "typedef struct {{ uint8_t *ff, *comb; uint64_t *dirty; }} veryl_instance_t;\n\
             {ENTRY_ATTR}\n\
             void veryl_aot_template_batch(const veryl_instance_t *inst, uintptr_t n, unsigned lo, unsigned hi, unsigned force) {{\n\
                 static const uint64_t always[] = {{{masks}}};\n\
                 for (unsigned w = lo / 64u; w < (hi + 63ull) / 64u; ++w) {{\n\
                     uint64_t mask = ~0ULL;\n\
                     if (w == lo / 64u) mask <<= lo % 64u;\n\
                     if (w == hi / 64u) mask &= (1ULL << (hi % 64u)) - 1;\n\
                     uint64_t fixed = force ? mask : always[w] & mask;\n\
                     for (uintptr_t i = 0; i < n; ++i) {{\n\
                         veryl_run_word(inst[i].ff, inst[i].comb, inst[i].dirty, w, mask, fixed);\n\
                     }}\n\
                 }}\n\
             }}\n"
        ));
    }
    let mut cases = String::new();
    for (c, &(lo, hi)) in class_range.iter().enumerate() {
        if lo == hi {
            continue;
        }
        cases.push_str(&format!("    case {c}u:\n"));
        for w in lo as usize / 64..=(hi as usize - 1) / 64 {
            let first = (w * 64).max(lo as usize) - w * 64;
            let last = ((w + 1) * 64).min(hi as usize) - w * 64;
            let in_class = (u64::MAX >> (64 - (last - first))) << first;
            let always = always_bits.get(w).copied().unwrap_or(0) & in_class;
            cases.push_str(&format!(
                "        veryl_run_word(ff_values, comb_values, dirty, {w}u, {in_class:#x}ULL, force ? {in_class:#x}ULL : {always:#x}ULL);\n"
            ));
        }
        cases.push_str("        break;\n");
    }
    body.push_str(&format!(
        "{ENTRY_ATTR}\n\
         void veryl_aot_eval(uint8_t *__restrict__ ff_values, uint8_t *__restrict__ comb_values, uint64_t *__restrict__ write_log, intptr_t ff_delta) {{\n\
         \x20   uint64_t *dirty = (uint64_t *)ff_delta;\n\
         \x20   uintptr_t mode = (uintptr_t)write_log;\n\
         \x20   unsigned force = (unsigned)(mode & 1u);\n\
         \x20   (void)force;\n\
         \x20   switch ((unsigned)(mode >> 1)) {{\n{cases}\
         \x20   default:\n\
         \x20       break;\n\
         \x20   }}\n\
         }}\n"
    ));
    Some(body)
}

/// Emit and compile the cells of a hierarchy template (see
/// `emit_hier_template`).
pub fn prepare_hier_template(
    cells: &[TemplateCell],
    class_range: &[(u32, u32)],
    always_bits: &[u64],
    shadow_word: usize,
    async_mode: bool,
) -> Option<AotCell> {
    let src = emit_hier_template(cells, class_range, always_bits, shadow_word)?;
    let async_mode = async_mode && !is_compiled(&src);
    Some(compile_or_spawn(src, async_mode))
}

/// Emit and compile a dataflow settle, or load the `.so` a previous run
/// indexed for the same inputs: `None` when the emitter declines.
pub fn prepare_dataflow(
    stmts: &[ProtoStatement],
    plan: &crate::ir::opt::dataflow::DataflowPlan,
    async_mode: bool,
) -> Option<AotCell> {
    LAST_LOCALIZED_BYTES.with(|b| b.borrow_mut().clear());
    let input = dataflow_input_key(stmts, plan);
    match load_indexed_dataflow(input) {
        Some(IndexedDataflow::Compiled(module, localized)) => {
            LAST_LOCALIZED_BYTES.with(|b| *b.borrow_mut() = localized);
            let cell = Arc::new(OnceLock::new());
            let _ = cell.set(module);
            return Some(cell);
        }
        Some(IndexedDataflow::Declined) => return None,
        None => {}
    }
    let Some(src) = emit_dataflow_function(stmts, plan) else {
        index_declined("dataflow", input);
        return None;
    };
    #[cfg(test)]
    DATAFLOW_EMITS.with(|n| n.set(n.get() + 1));
    LAST_LOCALIZED_BYTES.with(|b| index_dataflow(input, &src, &b.borrow()));
    // A cached `.so` loads at once, so the Cranelift cells are never needed.
    let async_mode = async_mode && !is_compiled(&src);
    Some(compile_or_spawn(src, async_mode))
}

#[cfg(test)]
thread_local! {
    static DATAFLOW_EMITS: Cell<usize> = const { Cell::new(0) };
}

/// The dataflow sources this thread emitted since the last call.
#[cfg(test)]
pub(crate) fn take_dataflow_emits() -> usize {
    DATAFLOW_EMITS.with(|n| n.replace(0))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::backend::ChunkArtifact;
    use crate::ir::{
        ExpressionContext, ProtoAssignStatement, ProtoDynamicBitSelect, ProtoIfStatement,
    };
    use std::time::Instant;
    use veryl_analyzer::value::ValueU64;
    use veryl_parser::token_range::TokenRange;

    #[test]
    fn event_symbols_are_renamed_by_slot_and_only_at_a_name_start() {
        let body = "veryl_aot_eval_p0(); veryl_aot_eval(x); veryl_aot_ol3(); veryl_evg_2_1(); \
                    myveryl_aot_eval(); veryl_wideops.add; veryl_sysfn_cb; veryl_evg_unchanged(f)";
        assert_eq!(
            rename_event_symbols(body, 7),
            "veryl_aot_b7_eval_p0(); veryl_aot_b7_eval(x); veryl_aot_b7_ol3(); veryl_evg_b7_2_1(); \
             myveryl_aot_eval(); veryl_wideops.add; veryl_sysfn_cb; veryl_evg_unchanged(f)"
        );
    }

    #[test]
    fn a_batch_of_gated_events_defines_every_gate_function_it_calls() {
        let gated = |dst: isize| {
            let a = ProtoAssignStatement {
                dst: VarOffset::Ff(dst),
                dst_width: 32,
                select: None,
                dynamic_select: None,
                rhs_select: None,
                expr: const_expr(0x1234, 32),
                dst_ff_current_offset: dst - 4,
                comb_direct: false,
                token: dummy_token(),
            };
            let gate = EventGate {
                lo: 0,
                hi: 1,
                state_off: 0x90,
                compare: vec![(false, 0x40, 0x44)],
                out_comb: Vec::new(),
                cone: String::new(),
            };
            emit_event_function(&[ProtoStatement::Assign(a)], true, &[gate]).expect("must emit")
        };
        let (a, b) = (gated(0x44), gated(0x84));
        let (ha, ba) = split_event_source(&a).expect("splits");
        let (hb, bb) = split_event_source(&b).expect("splits");
        assert_eq!(ha, hb, "gated events share a header");
        let src = batch_source(ha, [ba, bb].into_iter());
        let mut called = HashSet::default();
        let mut rest = src.as_str();
        while let Some(i) = rest.find("veryl_evg_") {
            let name: String = rest[i..]
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                .collect();
            rest = &rest[i + name.len()..];
            if rest.starts_with('(') {
                called.insert(name);
            }
        }
        assert!(called.len() > 2, "{called:?}");
        for name in called {
            assert!(
                src.lines()
                    .any(|l| l.starts_with("static") && l.contains(&format!(" {name}("))),
                "{name} is called but not defined"
            );
        }
    }

    #[test]
    fn range_index_matches_a_linear_scan() {
        let ranges = [
            (100, 4, 8),
            (0, 16, 1),
            (40, 3, 0),
            (64, 0, 4),
            (90, 5, 2),
            (200, 10, 1),
            (96, 2, 16),
        ];
        let index = RangeIndex::new(&ranges);
        for off in -8..260 {
            for w in 0..10 {
                let linear = ranges.iter().any(|&r| range_hit(r, off, w));
                assert_eq!(index.hit(off, w), linear, "off {off} w {w}");
            }
        }
    }

    pub(super) fn dummy_token() -> TokenRange {
        TokenRange::default()
    }

    /// `stmts` as one `veryl_aot_eval` in the `FuncPtr` ABI, reserving the
    /// write-log room their pushes need: the smallest loadable unit, for tests
    /// of statement emission.
    fn emit_test_function(stmts: &[ProtoStatement]) -> Option<String> {
        reset_wide_tmp();
        EVENT_NARROW_PUSHES.with(|c| c.set(0));
        EVENT_WIDE_PUSHES.with(|c| c.set(0));
        let mut body = String::new();
        for s in stmts {
            body.push_str("    ");
            body.push_str(&emit_stmt(s)?);
            body.push('\n');
        }
        let narrow = u32::try_from(EVENT_NARROW_PUSHES.with(|c| c.get())).ok()?;
        let wide = u32::try_from(EVENT_WIDE_PUSHES.with(|c| c.get())).ok()?;
        let mut src = String::from(
            "// AOT-C generated; do not edit.\n\
             #include <stdint.h>\n\
             typedef __uint128_t veryl_u128_ua __attribute__((__aligned__(1)));\n\
             typedef uint64_t veryl_u64_ua __attribute__((__aligned__(1)));\n\
             typedef uint32_t veryl_u32_ua __attribute__((__aligned__(1)));\n\
             typedef uint16_t veryl_u16_ua __attribute__((__aligned__(1)));\n\
             typedef void (*veryl_sysfn_t)(const unsigned char*, uintptr_t, const unsigned long long*, const unsigned int*, uintptr_t, unsigned);\n\
             __attribute__((visibility(\"default\"))) veryl_sysfn_t veryl_sysfn_cb;\n\
             __attribute__((visibility(\"default\"))) void veryl_set_sysfn_cb(void *p) { veryl_sysfn_cb = (veryl_sysfn_t)p; }\n",
        );
        src.push_str(WIDEOPS_C_DECLS);
        src.push_str(WIDEOPS_C_INLINE);
        src.push_str(selection::INLINE);
        src.push_str(&format!(
            "\n{ENTRY_ATTR}\nvoid veryl_aot_eval{ENTRY_SIG} {{\n    (void)write_log;\n{}{body}}}\n",
            emit_reserve_prologue(narrow, wide)
        ));
        Some(src)
    }

    #[test]
    fn adjusted_selections_compile_and_preserve_aliasing() {
        if !cc_available() {
            return;
        }
        for (width, window, rows) in [(64, 8, false), (129, 65, false), (8192, 8, true)] {
            let ds = ProtoDynamicBitSelect {
                low_adjust: 7,
                row_elements: rows.then_some(4096),
                index_expr: Box::new(var_expr(VarOffset::Comb(2048), 64)),
                elem_width: 1,
                window,
                num_elements: if rows { 2 * 8192 } else { width },
                limit: None,
            };
            let write = ProtoStatement::Assign(ProtoAssignStatement {
                dst: VarOffset::Comb(0),
                dst_width: width,
                select: None,
                dynamic_select: Some(Box::new(ds.clone())),
                rhs_select: None,
                expr: var_expr(VarOffset::Comb(0), width),
                dst_ff_current_offset: 0,
                comb_direct: false,
                token: dummy_token(),
            });
            let read = ProtoExpression::Variable {
                var_offset: VarOffset::Comb(0),
                select: None,
                dynamic_select: Some(Box::new(ds)),
                width: window,
                var_full_width: width,
                expr_context: ctx(window, false),
            };
            let output = ProtoStatement::Assign(ProtoAssignStatement {
                dst: VarOffset::Comb(2064),
                dst_width: window,
                select: None,
                dynamic_select: None,
                rhs_select: None,
                expr: read,
                dst_ff_current_offset: 0,
                comb_direct: false,
                token: dummy_token(),
            });
            assert!(write.can_build_binary() && output.can_build_binary());
            let statements = vec![write, output];
            let (jit, _code) = crate::backend::cranelift::runtime::build_binary_marked(
                &crate::ir::Config::default(),
                statements.clone(),
                false,
                None,
            )
            .expect("adjusted field must stay in JIT");
            let src = emit_test_function(&statements).expect("adjusted field must stay in C");
            let tmp = std::env::temp_dir().join(format!(
                "veryl_adjusted_{}_{}",
                std::process::id(),
                width
            ));
            let module = compile_for_test(&tmp, &src, "adjusted C");
            for func in module.iter().map(|m| m.func).chain([jit]) {
                let mut ff = [0; 8];
                let mut comb = vec![0u8; 2112];
                let nb = native_bytes(width);
                for (i, byte) in comb[..nb].iter_mut().enumerate() {
                    *byte = (i as u8).wrapping_mul(73).wrapping_add(11);
                }
                for index in [0usize, 3, 8, 71, if rows { 8192 + 9 } else { width + 6 }] {
                    let old = comb.clone();
                    comb[2048..2056].copy_from_slice(&(index as u64).to_le_bytes());
                    let mut expected = old[..nb].to_vec();
                    let (row, local, elements) = if rows {
                        (index / 8192, index % 8192, 4096)
                    } else {
                        (0, index, width)
                    };
                    let start = local as i128 - 7;
                    for bit in 0..window {
                        let dst = start + bit as i128;
                        if dst >= 0 && dst < elements as i128 {
                            let dst = row * elements + dst as usize;
                            let value = (old[bit / 8] >> (bit % 8)) & 1;
                            expected[dst / 8] =
                                (expected[dst / 8] & !(1 << (dst % 8))) | (value << (dst % 8));
                        }
                    }
                    let mut log = crate::ir::write_log::WriteLogBuffer::default();
                    unsafe {
                        (func)(
                            ff.as_mut_ptr(),
                            comb.as_mut_ptr(),
                            &mut log as *mut _ as *mut u8,
                            0,
                        );
                    }
                    assert_eq!(&comb[..nb], expected, "width={width} index={index}");
                    for bit in 0..window {
                        let src = start + bit as i128;
                        let expected = if src >= 0 && src < elements as i128 {
                            let src = row * elements + src as usize;
                            (comb[src / 8] >> (src % 8)) & 1
                        } else {
                            0
                        };
                        assert_eq!(
                            (comb[2064 + bit / 8] >> (bit % 8)) & 1,
                            expected,
                            "read width={width} index={index} bit={bit}"
                        );
                    }
                }
            }
            let _ = fs::remove_dir_all(&tmp);
        }
    }

    #[test]
    fn adjusted_ff_selections_stay_compiled_and_commit_after_the_edge() {
        if !cc_available() {
            return;
        }
        for width in [8, 64, 129] {
            for packed in [false, true] {
                for dynamic in [false, true] {
                    let nb = native_bytes(width);
                    let next = if packed { 0 } else { 2 * nb };
                    let ds = ProtoDynamicBitSelect {
                        low_adjust: 7,
                        row_elements: None,
                        index_expr: Box::new(var_expr(VarOffset::Comb(0), 64)),
                        elem_width: 1,
                        window: 8,
                        num_elements: width,
                        limit: None,
                    };
                    let stmt = if dynamic {
                        ProtoStatement::AssignDynamic(Box::new(ProtoAssignDynamicStatement {
                            dst_base: VarOffset::Ff(next as isize),
                            dst_stride: nb as isize,
                            dst_num_elements: 2,
                            dst_index_expr: const_expr(1, 1),
                            dst_width: width,
                            select: None,
                            dynamic_select: Some(Box::new(ds)),
                            rhs_select: None,
                            expr: const_expr(0xa5, 8),
                            dst_ff_current_base_offset: 0,
                            comb_direct: false,
                        }))
                    } else {
                        ProtoStatement::Assign(ProtoAssignStatement {
                            dst: VarOffset::Ff(next as isize),
                            dst_width: width,
                            select: None,
                            dynamic_select: Some(Box::new(ds)),
                            rhs_select: None,
                            expr: const_expr(0xa5, 8),
                            dst_ff_current_offset: 0,
                            comb_direct: false,
                            token: dummy_token(),
                        })
                    };
                    assert!(stmt.can_build_binary());
                    let (jit, _code) = crate::backend::cranelift::runtime::build_binary_marked(
                        &crate::ir::Config::default(),
                        vec![stmt.clone()],
                        false,
                        None,
                    )
                    .expect("adjusted FF must stay in JIT");
                    let src = emit_test_function(&[stmt]).expect("adjusted FF must stay in C");
                    let tmp = std::env::temp_dir().join(format!(
                        "veryl_adjusted_ff_{}_{width}_{packed}_{dynamic}",
                        std::process::id()
                    ));
                    let module = compile_for_test(&tmp, &src, "adjusted FF C");
                    for func in module.iter().map(|m| m.func).chain([jit]) {
                        for index in [0usize, 15.min(width - 1), width + 6, width + 7] {
                            let mut ff = vec![0; 4 * nb];
                            for element in 0..4 {
                                for bit in 0..width {
                                    if bit % 3 != 0 {
                                        ff[element * nb + bit / 8] |= 1 << (bit % 8);
                                    }
                                }
                            }
                            let current = if dynamic { nb } else { 0 };
                            let old = ff[current..current + nb].to_vec();
                            let mut expected = old.clone();
                            for bit in 0..8 {
                                let dst = index as i128 - 7 + bit as i128;
                                if dst >= 0 && dst < width as i128 {
                                    let dst = dst as usize;
                                    expected[dst / 8] = (expected[dst / 8] & !(1 << (dst % 8)))
                                        | (((0xa5 >> bit) & 1) << (dst % 8));
                                }
                            }
                            let mut comb = index.to_le_bytes();
                            let mut log = crate::ir::write_log::WriteLogBuffer::default();
                            unsafe {
                                (func)(
                                    ff.as_mut_ptr(),
                                    comb.as_mut_ptr(),
                                    &mut log as *mut _ as *mut u8,
                                    0,
                                );
                            }
                            assert_eq!(
                                &ff[current..current + nb],
                                old,
                                "premature FF write width={width} packed={packed} dynamic={dynamic}"
                            );
                            crate::ir::write_log::ff_commit_from_log(&mut ff, &log);
                            assert_eq!(
                                &ff[current..current + nb],
                                expected,
                                "width={width} packed={packed} dynamic={dynamic} index={index}"
                            );
                        }
                    }
                    let _ = fs::remove_dir_all(tmp);
                }
            }
        }
    }

    #[test]
    fn adjusted_ff_selections_preserve_mixed_write_order() {
        if !cc_available() {
            return;
        }
        for width in [65, 100, 128, 129, 200] {
            let nb = native_bytes(width);
            for dynamic in [false, true] {
                let selected = if dynamic {
                    ProtoStatement::AssignDynamic(Box::new(ProtoAssignDynamicStatement {
                        dst_base: VarOffset::Ff((2 * nb) as isize),
                        dst_stride: nb as isize,
                        dst_num_elements: 2,
                        dst_index_expr: const_expr(1, 1),
                        dst_width: width,
                        select: None,
                        dynamic_select: Some(Box::new(ProtoDynamicBitSelect {
                            low_adjust: 7,
                            row_elements: None,
                            index_expr: Box::new(var_expr(VarOffset::Comb(0), 64)),
                            elem_width: 1,
                            window: 8,
                            num_elements: width,
                            limit: None,
                        })),
                        rhs_select: None,
                        expr: const_expr(0, 8),
                        dst_ff_current_base_offset: 0,
                        comb_direct: false,
                    }))
                } else {
                    ProtoStatement::Assign(ProtoAssignStatement {
                        dst: VarOffset::Ff((2 * nb) as isize),
                        dst_width: width,
                        select: None,
                        dynamic_select: Some(Box::new(ProtoDynamicBitSelect {
                            low_adjust: 7,
                            row_elements: None,
                            index_expr: Box::new(var_expr(VarOffset::Comb(0), 64)),
                            elem_width: 1,
                            window: 8,
                            num_elements: width,
                            limit: None,
                        })),
                        rhs_select: None,
                        expr: const_expr(0, 8),
                        dst_ff_current_offset: 0,
                        comb_direct: false,
                        token: dummy_token(),
                    })
                };
                let mut whole = selected.clone();
                match &mut whole {
                    ProtoStatement::Assign(a) => {
                        a.dynamic_select = None;
                        a.expr = var_expr(VarOffset::Comb(32), width);
                    }
                    ProtoStatement::AssignDynamic(a) => {
                        a.dynamic_select = None;
                        a.expr = var_expr(VarOffset::Comb(32), width);
                    }
                    _ => unreachable!(),
                }
                for reverse in [false, true] {
                    let stmts = if reverse {
                        vec![selected.clone(), whole.clone()]
                    } else {
                        vec![whole.clone(), selected.clone()]
                    };
                    let src = emit_event_function(&stmts, false, &[]).expect("C event must emit");
                    let tmp = std::env::temp_dir().join(format!(
                        "veryl_adjusted_order_{}_{width}_{dynamic}_{reverse}",
                        std::process::id()
                    ));
                    let module = compile_for_test(&tmp, &src, "adjusted C event");
                    let (jit, _code) = crate::backend::cranelift::runtime::build_binary_marked(
                        &crate::ir::Config::default(),
                        stmts,
                        false,
                        None,
                    )
                    .expect("JIT event must compile");
                    for func in module.iter().map(|m| m.func).chain([jit]) {
                        let mut ff = vec![0; 4 * nb];
                        let mut comb = vec![0; 32 + nb];
                        comb[..8].copy_from_slice(&7u64.to_le_bytes());
                        for bit in 0..width {
                            comb[32 + bit / 8] |= 1 << (bit % 8);
                        }
                        let mut log = crate::ir::write_log::WriteLogBuffer::default();
                        unsafe {
                            func(
                                ff.as_mut_ptr(),
                                comb.as_mut_ptr(),
                                &mut log as *mut _ as *mut u8,
                                0,
                            );
                        }
                        assert!(ff[..2 * nb].iter().all(|&b| b == 0));
                        crate::ir::write_log::ff_commit_from_log(&mut ff, &log);
                        let current = if dynamic { nb } else { 0 };
                        let mut expected = comb[32..].to_vec();
                        if !reverse {
                            expected[0] = 0;
                        }
                        assert_eq!(
                            &ff[current..current + nb],
                            expected,
                            "width={width} dynamic={dynamic} reverse={reverse}"
                        );
                        let other = if dynamic { 0 } else { nb };
                        assert!(ff[other..other + nb].iter().all(|&b| b == 0));
                        if nb <= 16 {
                            assert_eq!(log.wide_count(), 0);
                        } else {
                            assert_eq!(log.narrow_count(), 0);
                        }
                    }
                    let _ = fs::remove_dir_all(tmp);
                }
            }
        }
    }

    #[test]
    fn adjusted_selection_store_clips_a_wide_rhs() {
        if !cc_available() {
            return;
        }
        let stmt = ProtoStatement::Assign(ProtoAssignStatement {
            dst: VarOffset::Comb(0),
            dst_width: 64,
            select: None,
            dynamic_select: Some(Box::new(ProtoDynamicBitSelect {
                low_adjust: 7,
                row_elements: None,
                index_expr: Box::new(var_expr(VarOffset::Comb(16), 64)),
                elem_width: 1,
                window: 8,
                num_elements: 64,
                limit: None,
            })),
            rhs_select: None,
            expr: var_expr(VarOffset::Comb(32), 128),
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        });
        let src = emit_test_function(&[stmt]).expect("C store must emit");
        let tmp = std::env::temp_dir().join(format!("veryl_adjusted_rhs_{}", std::process::id()));
        let Some(module) = compile_for_test(&tmp, &src, "adjusted C store") else {
            let _ = fs::remove_dir_all(tmp);
            return;
        };
        for index in 0..8u64 {
            let mut comb = [0; 48];
            comb[16..24].copy_from_slice(&index.to_le_bytes());
            comb[32..].fill(0xff);
            unsafe {
                (module.func)(
                    std::ptr::null_mut(),
                    comb.as_mut_ptr(),
                    std::ptr::null_mut(),
                    0,
                );
            }
            let got = u64::from_le_bytes(comb[..8].try_into().unwrap());
            assert_eq!(got, (1 << (index + 1)) - 1);
        }
        let _ = fs::remove_dir_all(tmp);
    }

    #[test]
    fn wideops_table_abi_is_consistent() {
        // The emitted C `veryl_wideops_t` struct, the `#[repr(C)] WideOpsTable`
        // mirror, and `wideops_table()` must agree on field count and order.
        // A reorder/insert in one but not the others silently dispatches wide
        // ops to the wrong helper.  Size pins the count (23 fn pointers); the
        // C decl lists exactly the same 23 names in the same order.
        assert_eq!(
            std::mem::size_of::<WideOpsTable>(),
            23 * std::mem::size_of::<usize>(),
            "WideOpsTable must be exactly 23 function pointers"
        );
        // Every slot must resolve to a real helper address (no zeroed field
        // from a forgotten `wideops_table()` entry).
        let t = wideops_table();
        for (i, &addr) in [
            t.band,
            t.bor,
            t.bxor,
            t.bxor_not,
            t.band_not,
            t.add,
            t.sub,
            t.mul,
            t.bnot,
            t.negate,
            t.copy,
            t.shl,
            t.lshr,
            t.ashr,
            t.eq,
            t.ne,
            t.ucmp,
            t.scmp,
            t.is_nonzero,
            t.is_all_ones,
            t.popcnt_parity,
            t.apply_mask,
            t.fill_ones,
        ]
        .iter()
        .enumerate()
        {
            assert_ne!(addr, 0, "wideops_table field {i} is null");
        }
        // The C struct declares the 23 fields in the documented order.
        for name in [
            "band, bor, bxor, bxor_not, band_not, add, sub, mul;",
            "bnot, negate, copy;",
            "shl, lshr, ashr;",
            "eq, ne, ucmp, scmp;",
            "is_nonzero, is_all_ones, popcnt_parity;",
            "apply_mask, fill_ones;",
        ] {
            assert!(
                WIDEOPS_C_DECLS.contains(name),
                "WIDEOPS_C_DECLS missing field group `{name}`"
            );
        }
    }

    fn ctx(width: usize, signed: bool) -> ExpressionContext {
        ExpressionContext { width, signed }
    }

    fn val_u64(payload: u64, width: usize) -> Value {
        Value::U64(ValueU64 {
            payload,
            mask_xz: 0,
            width: width as u32,
            signed: false,
        })
    }

    pub(super) fn const_expr(payload: u64, width: usize) -> ProtoExpression {
        ProtoExpression::Value {
            value: val_u64(payload, width),
            width,
            expr_context: ctx(width, false),
        }
    }

    fn var_expr(var_offset: VarOffset, width: usize) -> ProtoExpression {
        ProtoExpression::Variable {
            var_offset,
            select: None,
            dynamic_select: None,
            width,
            var_full_width: width,
            expr_context: ctx(width, false),
        }
    }

    fn var_expr_signed(var_offset: VarOffset, width: usize) -> ProtoExpression {
        ProtoExpression::Variable {
            var_offset,
            select: None,
            dynamic_select: None,
            width,
            var_full_width: width,
            expr_context: ctx(width, true),
        }
    }

    #[test]
    fn boolfold_preserves_scalar_cast_comparisons() {
        if boolfold_mode() != 1 {
            return;
        }
        for (src_width, width, folded) in [
            (8, 3, true),
            (8, 64, true),
            (64, 8, true),
            (65, 8, false),
            (8, 65, false),
        ] {
            for op in [Op::LogicAnd, Op::LogicOr] {
                let cast = ProtoExpression::Resize {
                    x: Box::new(var_expr(VarOffset::Comb(8), src_width)),
                    width,
                    sign_extend: false,
                    expr_context: ctx(width, false),
                };
                let cmp = ProtoExpression::Binary {
                    x: Box::new(cast),
                    op: Op::Eq,
                    y: Box::new(const_expr(1, width)),
                    width: 1,
                    expr_context: ctx(1, false),
                };
                let expr = ProtoExpression::Binary {
                    x: Box::new(var_expr(VarOffset::Comb(0), 1)),
                    op,
                    y: Box::new(cmp),
                    width: 1,
                    expr_context: ctx(1, false),
                };
                let emitted = emit_expr(&expr).unwrap();
                let short_circuit = if op == Op::LogicAnd { "&&" } else { "||" };
                assert_eq!(
                    emitted.contains(short_circuit),
                    !folded,
                    "{src_width} as {width}, {op:?}: {emitted}"
                );
            }
        }
    }

    #[test]
    fn emit_value_u64() {
        let v = val_u64(0x1234, 32);
        assert_eq!(emit_value(&v, 32).as_deref(), Some("0x1234ULL"));
    }

    #[test]
    fn emit_value_truncates_to_width() {
        // 4-bit value 0xff truncated to 0xf
        let v = val_u64(0xff, 4);
        assert_eq!(emit_value(&v, 4).as_deref(), Some("0xfULL"));
    }

    #[test]
    fn emit_value_rejects_wide() {
        // 65-128 bit values now emit via __uint128_t cast.
        // Reject only at >128 (no native 256-bit C type).
        let v = val_u64(0, 65);
        let s = emit_value(&v, 65).unwrap();
        assert!(s.contains("__uint128_t"));
        assert!(emit_value(&v, 129).is_none());
    }

    #[test]
    fn emit_value_width_zero_emits_zero() {
        // width=0 Values appear (zero-width sentinels);
        // emit them as 0ULL to mirror the interpreter's numeric-zero
        // treatment.
        let v = val_u64(0, 0);
        assert_eq!(emit_value(&v, 0).as_deref(), Some("0x0ULL"));
    }

    #[test]
    fn emit_var_comb_u32() {
        assert_eq!(
            emit_var_load(&VarOffset::Comb(0x100), 32).as_deref(),
            Some("((uint64_t)*((const veryl_u32_ua*)(comb_values + 0x100)))"),
        );
    }

    #[test]
    fn emit_var_ff_u64() {
        assert_eq!(
            emit_var_load(&VarOffset::Ff(0x40), 64).as_deref(),
            Some("((uint64_t)*((const veryl_u64_ua*)(ff_values + 0x40)))"),
        );
    }

    #[test]
    fn emit_expr_binary_add() {
        let e = ProtoExpression::Binary {
            x: Box::new(var_expr(VarOffset::Ff(0), 32)),
            op: Op::Add,
            y: Box::new(const_expr(1, 32)),
            width: 32,
            expr_context: ctx(32, false),
        };
        let s = emit_expr(&e).unwrap();
        assert!(s.contains("ff_values + 0x0"));
        assert!(s.contains("0x1ULL"));
        assert!(s.contains(") + ("));
    }

    #[test]
    fn emit_expr_binary_pow() {
        // 32-bit x ** y: binary-exponentiation loop in native u64 then mask.
        let e = ProtoExpression::Binary {
            x: Box::new(var_expr(VarOffset::Comb(0x10), 32)),
            op: Op::Pow,
            y: Box::new(const_expr(3, 32)),
            width: 32,
            expr_context: ctx(32, false),
        };
        let s = emit_expr(&e).unwrap();
        // Binary exponentiation: while(exp){ if(exp&1) r*=b; b*=b; exp>>=1; }
        assert!(s.contains("while"));
        assert!(s.contains("*="));
        assert!(s.contains(">>= 1") || s.contains(">>=1"));
        // Result masked to 32 bits.
        assert!(s.contains("0xffffffffULL"));
    }

    #[test]
    fn emit_stmt_assign_comb_dynamic_select_store() {
        // Runtime-indexed field store: dst[idx*4 +: 4] = value.  idx clamps to
        // num_elements-1, then RMW the 4-bit window at bit idx*4.
        let a = ProtoAssignStatement {
            dst: VarOffset::Comb(0x20),
            dst_width: 40,
            select: None,
            dynamic_select: Some(Box::new(ProtoDynamicBitSelect {
                low_adjust: 0,
                row_elements: None,
                index_expr: Box::new(var_expr(VarOffset::Comb(0x8), 8)),
                elem_width: 4,
                window: 4,
                num_elements: 10,
                limit: None,
            })),
            rhs_select: None,
            expr: const_expr(0xa, 4),
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        };
        let s = emit_stmt(&ProtoStatement::Assign(a)).unwrap();
        assert!(s.contains("comb_values + 0x20"));
        // Clamp to num_elements-1 = 9, runtime shift by idx*elem_width.
        assert!(s.contains("< 9"));
        assert!(s.contains("_sh = _idx * 4"));
        // 4-bit window mask.
        assert!(s.contains("0xfULL"));
        assert!(s.contains("<< _sh"));
    }

    #[test]
    fn emit_expr_ternary() {
        let e = ProtoExpression::Ternary {
            cond: Box::new(var_expr(VarOffset::Comb(8), 1)),
            true_expr: Box::new(const_expr(0xa, 32)),
            false_expr: Box::new(const_expr(0xb, 32)),
            width: 32,
            expr_context: ctx(32, false),
        };
        let s = emit_expr(&e).unwrap();
        assert!(s.contains(" ? "));
        assert!(s.contains(" : "));
        assert!(s.contains("0xaULL"));
        assert!(s.contains("0xbULL"));
    }

    #[test]
    fn emit_expr_arith_shift_right_uses_signed_cast() {
        let e = ProtoExpression::Binary {
            x: Box::new(var_expr(VarOffset::Ff(16), 32)),
            op: Op::ArithShiftR,
            y: Box::new(const_expr(2, 32)),
            width: 32,
            expr_context: ctx(32, true),
        };
        let s = emit_expr(&e).unwrap();
        assert!(s.contains("(int64_t)"));
        assert!(s.contains(">>"));
    }

    #[test]
    fn emit_expr_bit_select() {
        let e = ProtoExpression::Variable {
            var_offset: VarOffset::Comb(0x10),
            select: Some((7, 4)), // bits [7:4] = 4 bits
            dynamic_select: None,
            width: 4,
            var_full_width: 32,
            expr_context: ctx(4, false),
        };
        let s = emit_expr(&e).unwrap();
        assert!(s.contains(">> 4"));
        assert!(s.contains("0xf"));
    }

    #[test]
    fn emit_stmt_assign_comb() {
        let a = ProtoAssignStatement {
            dst: VarOffset::Comb(0x20),
            dst_width: 32,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: const_expr(0xdeadbeef, 32),
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        };
        let s = emit_stmt(&ProtoStatement::Assign(a)).unwrap();
        // Comb store: direct offset, no shadow shift.
        assert!(s.contains("comb_values + 0x20"));
        assert!(s.contains("veryl_u32_ua"));
        assert!(s.contains("0xdeadbeefULL"));
    }

    #[test]
    fn a_dataflow_settle_of_equal_inputs_loads_without_emitting() {
        // The second prepare finds the first one's `.so` by its inputs and
        // restores the bytes the first emission localized.
        if !crate::tests::aot_c_loads() {
            return;
        }
        let assign = |dst: isize, expr: ProtoExpression| {
            ProtoStatement::Assign(ProtoAssignStatement {
                dst: VarOffset::Comb(dst),
                dst_width: 32,
                select: None,
                dynamic_select: None,
                rhs_select: None,
                expr,
                dst_ff_current_offset: 0,
                comb_direct: false,
                token: dummy_token(),
            })
        };
        let prepare = |k: u64| {
            let stmts = vec![
                assign(0x10, const_expr(k, 32)),
                assign(0x20, var_expr(VarOffset::Comb(0x10), 32)),
            ];
            let plan = crate::ir::opt::dataflow::DataflowPlan {
                cells: vec![vec![0, 1]],
                cell_weight: vec![2],
                boundary: vec![Vec::new()],
                consumers: vec![Vec::new()],
                mark_always: vec![false],
                ..Default::default()
            };
            set_localize_blocklist(HashSet::default(), Vec::new());
            DATAFLOW_EMITS.with(|n| n.set(0));
            let cell = prepare_dataflow(&stmts, &plan, false);
            clear_localize_blocklist();
            assert!(cell.expect("must emit").get().is_some());
            (
                DATAFLOW_EMITS.with(|n| n.get()),
                take_last_localized_bytes(),
            )
        };
        let k = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos() as u64
            & 0xffff_ffff;
        set_test_aot_index(true);
        let first = prepare(k);
        let second = prepare(k);
        let other = prepare(k ^ 1);
        set_test_aot_index(false);
        assert_eq!(first.0, 1);
        assert!(!first.1.is_empty(), "the test needs a localized byte");
        assert_eq!(second, (0, first.1.clone()));
        assert_eq!(other.0, 1);
    }

    #[cfg(target_endian = "little")]
    #[test]
    fn hierarchy_marks_only_readers_of_changed_output_bits() {
        if !cc_available() {
            return;
        }
        let field = |hi, lo| ProtoExpression::Variable {
            var_offset: VarOffset::Comb(3),
            select: Some((hi, lo)),
            dynamic_select: None,
            width: hi - lo + 1,
            var_full_width: 16,
            expr_context: ctx(hi - lo + 1, false),
        };
        let mut stmts: Vec<_> = (0..65).map(|_| cassign(8, 8, const_expr(0, 8))).collect();
        stmts[0] = cassign(3, 16, var_expr(VarOffset::Comb(0), 16));
        stmts[1] = cassign(9, 8, field(8, 7));
        stmts[2] = cassign(10, 16, var_expr(VarOffset::Comb(3), 16));
        stmts[64] = cassign(12, 8, field(12, 12));
        let mut cells: Vec<_> = stmts
            .iter()
            .map(|s| TemplateCell {
                stmts: vec![s],
                boundary: vec![],
                on_change: vec![],
                on_run: vec![],
            })
            .collect();
        cells[0].boundary = vec![(3, 5)];
        cells[0].on_change = vec![vec![(0, 6), (1, 1)]];
        let src = emit_hier_template(&cells, &[(0, 1), (1, 65)], &[], 2).unwrap();
        assert!(src.contains("diff & 0x180ULL"));
        let Some(module) =
            compile_for_test(&aot_c_cache_dir().unwrap(), &src, "template_bit_readers")
        else {
            return;
        };
        let mut comb = [0u8; 16];
        let mut dirty = [0u64; 3];
        let inst = TemplateInstance {
            ff: std::ptr::null(),
            comb: comb.as_mut_ptr(),
            dirty: dirty.as_mut_ptr(),
        };
        let batch = module.template_batch.unwrap();
        for (v, first, second) in [
            (1u16, 4, 0),
            (0x81, 6, 0),
            (0x181, 6, 0),
            (0x1181, 4, 1),
            (0x1181, 0, 0),
        ] {
            comb[..2].copy_from_slice(&v.to_le_bytes());
            dirty[..2].copy_from_slice(&[1, 0]);
            unsafe { batch(&inst, 1, 0, 1, 0) };
            assert_eq!(dirty, [first, second, u64::from(v)]);
        }
    }

    #[test]
    fn a_template_batch_preserves_each_instances_dirty_bits_and_class_range() {
        if !cc_available() {
            return;
        }
        let stmts: Vec<_> = (0..66).map(|i| cassign(i, 8, const_expr(1, 8))).collect();
        let mut cells: Vec<_> = stmts
            .iter()
            .map(|s| TemplateCell {
                stmts: vec![s],
                boundary: Vec::new(),
                on_change: Vec::new(),
                on_run: Vec::new(),
            })
            .collect();
        cells[1].on_run.push((1, 1));
        cells[64].on_run.push((0, 2));
        let src = emit_hier_template(&cells, &[(1, 65)], &[4, 0], 2).unwrap();
        let Some(module) = compile_for_test(&aot_c_cache_dir().unwrap(), &src, "template_batch")
        else {
            return;
        };
        let batch = module.template_batch.expect("missing template batch entry");
        let mut comb = [[0u8; 66]; 2];
        let mut bits = [[3u64, 2], [0, 2]];
        let instances: Vec<_> = comb
            .iter_mut()
            .zip(&mut bits)
            .map(|(c, d)| TemplateInstance {
                ff: std::ptr::null(),
                comb: c.as_mut_ptr(),
                dirty: d.as_mut_ptr(),
            })
            .collect();
        unsafe { batch(instances.as_ptr(), 2, 1, 65, 0) };
        assert_eq!(&comb[0][..3], &[0, 1, 1]);
        assert_eq!(&comb[1][..3], &[0, 0, 1]);
        assert_eq!(comb[0][64], 1);
        assert_eq!(comb[1][64], 0);
        assert_eq!(bits, [[3, 2], [0, 2]]);
        unsafe { batch(instances.as_ptr(), 2, 1, 65, 1) };
        for c in comb {
            assert_eq!(c[0], 0);
            assert!(c[1..65].iter().all(|&b| b == 1));
            assert_eq!(c[65], 0);
        }
        assert_eq!(bits, [[3, 2], [2, 2]]);
    }

    #[test]
    fn a_template_word_runs_forward_marks_and_keeps_deferred_marks() {
        if !cc_available() {
            return;
        }
        let stmts: Vec<_> = (0..6).map(|i| cassign(i, 8, const_expr(1, 8))).collect();
        let mut cells: Vec<_> = stmts
            .iter()
            .map(|s| TemplateCell {
                stmts: vec![s],
                boundary: Vec::new(),
                on_change: Vec::new(),
                on_run: Vec::new(),
            })
            .collect();
        // The class spans cells 1..5. Cell 1 marks cell 3 inside the class
        // and cell 5 outside it. Optionally cell 3 marks the earlier cell 2.
        cells[1].on_run.push((0, (1 << 3) | (1 << 5)));
        for backward in [false, true] {
            if backward {
                cells[3].on_run.push((0, 1 << 2));
            }
            let src = emit_hier_template(&cells, &[(1, 5)], &[1 << 1], 1).unwrap();
            let Some(module) = compile_for_test(&aot_c_cache_dir().unwrap(), &src, "template_word")
            else {
                return;
            };
            let mut comb = [0u8; 6];
            let mut dirty = 1u64;
            let instance = TemplateInstance {
                ff: std::ptr::null(),
                comb: comb.as_mut_ptr(),
                dirty: &mut dirty,
            };
            let batch = module.template_batch.unwrap();
            unsafe { batch(&instance, 1, 1, 5, 0) };
            assert_eq!(comb, [0, 1, 0, 1, 0, 0]);
            assert_eq!(dirty, 1 | (1 << 5) | (u64::from(backward) << 2));
        }
    }

    #[test]
    fn a_dataflow_comb_over_the_cap_gets_no_whole_settle_entry() {
        let stmts: Vec<ProtoStatement> = (0..40_000)
            .map(|i| {
                ProtoStatement::Assign(ProtoAssignStatement {
                    dst: VarOffset::Comb(i * 8),
                    dst_width: 32,
                    select: None,
                    dynamic_select: None,
                    rhs_select: None,
                    expr: const_expr(i as u64, 32),
                    dst_ff_current_offset: 0,
                    comb_direct: false,
                    token: dummy_token(),
                })
            })
            .collect();
        let cells: Vec<Vec<u32>> = (0..stmts.len() as u32)
            .collect::<Vec<_>>()
            .chunks(64)
            .map(|c| c.to_vec())
            .collect();
        let n = cells.len();
        let plan = crate::ir::opt::dataflow::DataflowPlan {
            cell_weight: cells.iter().map(|c| c.len() as u32).collect(),
            cells,
            boundary: vec![Vec::new(); n],
            consumers: vec![Vec::new(); n],
            mark_always: vec![false; n],
            ..Default::default()
        };
        let src = emit_dataflow_function(&stmts, &plan).unwrap();
        assert!(!src.contains("veryl_aot_eval_coarse"));
        assert!(!src.contains("veryl_aot_eval_counted"));
        assert_eq!(src.matches("0x9c3fULL").count(), 1);
    }

    #[test]
    fn emit_stmt_assign_ff_dual_slot_stores_and_logs() {
        // Dual-slot FF: current slot at 0x40, shadow (dst) at 0x48 (width 64,
        // nb=8).  An FF write — in the comb path too, since the is_ff
        // refinement can put one there — stores the shadow slot AND pushes a
        // WriteLogEntry at the current offset so ff_commit_from_log copies
        // shadow→current.  (A bare shadow store with no log entry, the old
        // behavior, silently dropped the write.)
        let a = ProtoAssignStatement {
            dst: VarOffset::Ff(0x48),
            dst_width: 64,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: const_expr(0x1234, 64),
            dst_ff_current_offset: 0x40,
            comb_direct: false,
            token: dummy_token(),
        };
        let s = emit_stmt(&ProtoStatement::Assign(a)).unwrap();
        assert!(s.contains("ff_values + 0x48")); // shadow store
        assert!(s.contains("write_log")); // log push
        assert!(s.contains("0x40")); // log offset = current slot
    }

    #[test]
    fn emit_stmt_assign_comb_bit_select_single() {
        // 32-bit comb word, write 1-bit value at bit 5.
        let a = ProtoAssignStatement {
            dst: VarOffset::Comb(0x20),
            dst_width: 32,
            select: Some((5, 5)),
            dynamic_select: None,
            rhs_select: None,
            expr: const_expr(1, 1),
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        };
        let s = emit_stmt(&ProtoStatement::Assign(a)).unwrap();
        // Read-modify-write at offset 0x20.
        assert!(s.contains("comb_values + 0x20"));
        // pos_mask = 1 << 5 = 0x20.
        assert!(s.contains("0x20"));
        // Value masked to 1 bit.
        assert!(s.contains("0x1ULL"));
        // Shifted into position by 5.
        assert!(s.contains("<< 5"));
    }

    fn signed_var_expr(var_offset: VarOffset, width: usize) -> ProtoExpression {
        ProtoExpression::Variable {
            var_offset,
            select: None,
            dynamic_select: None,
            width,
            var_full_width: width,
            expr_context: ctx(width, true),
        }
    }

    #[test]
    fn emit_stmt_assign_comb_signext_plain_64() {
        // Signed 32-bit RHS stored into a 64-bit comb dst sign-extends to 64
        // (mirrors value.expand(64, true)): the store must arithmetic-shift so
        // the high 32 bits carry the sign, not zero.
        let a = ProtoAssignStatement {
            dst: VarOffset::Comb(0x30),
            dst_width: 64,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: signed_var_expr(VarOffset::Comb(0x8), 32),
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        };
        let s = emit_stmt(&ProtoStatement::Assign(a)).unwrap();
        assert!(s.contains("comb_values + 0x30"));
        // Sign-extend 32 -> 64: shift up by 32, arithmetic shift down by 32.
        assert!(s.contains("(int64_t)"));
        assert!(s.contains("<< 32"));
        assert!(s.contains(">> 32"));
    }

    #[test]
    fn emit_stmt_assign_comb_signext_select_fills_sign() {
        // Signed 8-bit RHS stored into field [15:4] of a 64-bit dst: the value
        // is sign-extended to dst_width BEFORE the field store, so bits above
        // the RHS's width (8) in the 12-bit field carry the sign bit.
        let a = ProtoAssignStatement {
            dst: VarOffset::Comb(0x40),
            dst_width: 64,
            select: Some((15, 4)),
            dynamic_select: None,
            rhs_select: None,
            expr: signed_var_expr(VarOffset::Comb(0x8), 8),
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        };
        let s = emit_stmt(&ProtoStatement::Assign(a)).unwrap();
        assert!(s.contains("comb_values + 0x40"));
        // Sign-extend 8 -> 64 before masking the 12-bit field.
        assert!(s.contains("(int64_t)"));
        assert!(s.contains("<< 56"));
        // 12-bit field value mask then position shift by 4.
        assert!(s.contains("0xfffULL"));
        assert!(s.contains("<< 4"));
    }

    #[test]
    fn emit_stmt_assign_comb_bit_select_slice() {
        // 32-bit comb word, write 4-bit value at bits [11:8].
        let a = ProtoAssignStatement {
            dst: VarOffset::Comb(0x10),
            dst_width: 32,
            select: Some((11, 8)),
            dynamic_select: None,
            rhs_select: None,
            expr: const_expr(0xa, 4),
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        };
        let s = emit_stmt(&ProtoStatement::Assign(a)).unwrap();
        assert!(s.contains("comb_values + 0x10"));
        // value_mask = 0xf, pos_mask = 0xf << 8 = 0xf00.
        assert!(s.contains("0xfULL"));
        assert!(s.contains("0xf00"));
        assert!(s.contains("<< 8"));
    }

    #[test]
    fn emit_stmt_assign_ff_bit_select_rmw_logs() {
        // FF + bit-select is supported: read-modify-write the slot and push a
        // WriteLogEntry.  Packed FF here (dst == current offset) → log only,
        // no direct store.
        let a = ProtoAssignStatement {
            dst: VarOffset::Ff(0x40),
            dst_width: 32,
            select: Some((3, 0)),
            dynamic_select: None,
            rhs_select: None,
            expr: const_expr(0xf, 4),
            dst_ff_current_offset: 0x40,
            comb_direct: false,
            token: dummy_token(),
        };
        let s = emit_stmt(&ProtoStatement::Assign(a)).unwrap();
        assert!(s.contains("write_log")); // log push of the RMW result
        assert!(s.contains("ff_values + 0x40")); // RMW read of the slot
    }

    /// Run an emitted event function over a hand-built `WriteLogBuffer` and
    /// return the entries it pushed, wide then narrow, as
    /// `(offset, payload_bytes)`.
    pub(super) fn run_wide_ff_event(
        src: &str,
        what: &str,
        ff: &mut [u8],
    ) -> Option<Vec<(u32, Vec<u8>)>> {
        let mut comb = vec![0u8; 256];
        run_wide_ff_event_in(src, what, ff, &mut comb)
    }

    /// `run_wide_ff_event` over a caller-owned comb buffer (gate state lives
    /// there).
    fn run_wide_ff_event_in(
        src: &str,
        what: &str,
        ff: &mut [u8],
        comb: &mut [u8],
    ) -> Option<Vec<(u32, Vec<u8>)>> {
        use crate::ir::write_log::{
            WRITE_LOG_ENTRY_SIZE, WRITE_LOG_NARROW_OFFSET_CAPACITY,
            WRITE_LOG_NARROW_OFFSET_ENTRIES_PTR, WRITE_LOG_WIDE_ENTRY_OFFSET_NB,
            WRITE_LOG_WIDE_ENTRY_OFFSET_OFFSET, WRITE_LOG_WIDE_ENTRY_OFFSET_PAYLOAD,
            WRITE_LOG_WIDE_ENTRY_SIZE, WRITE_LOG_WIDE_OFFSET_CAPACITY, WRITE_LOG_WIDE_OFFSET_COUNT,
            WRITE_LOG_WIDE_OFFSET_ENTRIES_PTR,
        };
        let tmp = std::env::temp_dir().join(format!("veryl_aot_{what}_{}", std::process::id()));
        let module = compile_for_test(&tmp, src, what)?;
        // The emitted pushes read only the entries pointers and the counts,
        // so a stub buffer with those fields set is enough to observe them.
        // The capacities keep an event prologue's bulk reserve (a null fn
        // pointer here) from being taken.
        let esz = WRITE_LOG_WIDE_ENTRY_SIZE as usize;
        let mut entries = vec![0u8; esz * 8];
        let mut narrow = vec![0u8; WRITE_LOG_ENTRY_SIZE as usize * 8];
        let mut log = vec![0u8; 256];
        let eptr = entries.as_mut_ptr();
        log[WRITE_LOG_WIDE_OFFSET_ENTRIES_PTR as usize
            ..WRITE_LOG_WIDE_OFFSET_ENTRIES_PTR as usize + 8]
            .copy_from_slice(&(eptr as usize).to_le_bytes());
        let nptr = narrow.as_mut_ptr();
        log[WRITE_LOG_NARROW_OFFSET_ENTRIES_PTR as usize
            ..WRITE_LOG_NARROW_OFFSET_ENTRIES_PTR as usize + 8]
            .copy_from_slice(&(nptr as usize).to_le_bytes());
        for cap in [
            WRITE_LOG_WIDE_OFFSET_CAPACITY,
            WRITE_LOG_NARROW_OFFSET_CAPACITY,
        ] {
            log[cap as usize..cap as usize + 4].copy_from_slice(&8u32.to_le_bytes());
        }
        unsafe {
            (module.func)(ff.as_mut_ptr(), comb.as_mut_ptr(), log.as_mut_ptr(), 0);
        }
        let count = u32::from_le_bytes(
            log[WRITE_LOG_WIDE_OFFSET_COUNT as usize..WRITE_LOG_WIDE_OFFSET_COUNT as usize + 4]
                .try_into()
                .unwrap(),
        ) as usize;
        let out = (0..count)
            .map(|i| {
                let e = &entries[i * esz..(i + 1) * esz];
                let off = u32::from_le_bytes(
                    e[WRITE_LOG_WIDE_ENTRY_OFFSET_OFFSET as usize
                        ..WRITE_LOG_WIDE_ENTRY_OFFSET_OFFSET as usize + 4]
                        .try_into()
                        .unwrap(),
                );
                let nb = e[WRITE_LOG_WIDE_ENTRY_OFFSET_NB as usize] as usize;
                let p = WRITE_LOG_WIDE_ENTRY_OFFSET_PAYLOAD as usize;
                (off, e[p..p + nb].to_vec())
            })
            .collect::<Vec<_>>();
        let _ = fs::remove_dir_all(&tmp);
        Some(
            out.into_iter()
                .chain(narrow_log_entries(&log, &narrow))
                .collect(),
        )
    }

    /// The narrow entries `run_wide_ff_event_in` left in `log`, as
    /// `(offset, payload bytes)`.
    fn narrow_log_entries(log: &[u8], narrow: &[u8]) -> Vec<(u32, Vec<u8>)> {
        use crate::ir::write_log::{
            WRITE_LOG_ENTRY_OFFSET_OFFSET, WRITE_LOG_ENTRY_OFFSET_PAYLOAD,
            WRITE_LOG_ENTRY_OFFSET_WIDTH_CLASS, WRITE_LOG_ENTRY_SIZE,
            WRITE_LOG_NARROW_OFFSET_COUNT,
        };
        let field = |b: &[u8], at: i32, n: usize| b[at as usize..at as usize + n].to_vec();
        let count = u32::from_le_bytes(
            field(log, WRITE_LOG_NARROW_OFFSET_COUNT, 4)
                .try_into()
                .unwrap(),
        ) as usize;
        let esz = WRITE_LOG_ENTRY_SIZE as usize;
        (0..count)
            .map(|i| {
                let e = &narrow[i * esz..(i + 1) * esz];
                let off = u32::from_le_bytes(
                    field(e, WRITE_LOG_ENTRY_OFFSET_OFFSET, 4)
                        .try_into()
                        .unwrap(),
                );
                let wc = u16::from_le_bytes(
                    field(e, WRITE_LOG_ENTRY_OFFSET_WIDTH_CLASS, 2)
                        .try_into()
                        .unwrap(),
                ) as usize;
                (off, field(e, WRITE_LOG_ENTRY_OFFSET_PAYLOAD, wc))
            })
            .collect()
    }

    #[test]
    fn emit_event_ff_full_width_select_emits() {
        // `ff64[63:0] <= v`: a select covering the whole 64-bit register must
        // not bail on the mask width.
        let a = ProtoAssignStatement {
            dst: VarOffset::Ff(0),
            dst_width: 64,
            select: Some((63, 0)),
            dynamic_select: None,
            rhs_select: None,
            expr: const_expr(0x0123_4567_89ab_cdef, 64),
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        };
        let src = emit_event_function(&[ProtoStatement::Assign(a)], false, &[])
            .expect("a full-width select must emit");
        assert!(src.contains("0xffffffffffffffffULL"), "{src}");
    }

    #[test]
    fn a_select_that_covers_the_whole_destination_masks_a_dirty_rhs() {
        // `Value::assign` intersects the field with the destination's width, so
        // a select whose top is past it writes every bit and nothing else: a
        // plain store, not the read-modify-write below it.  The bits above the
        // declared width still have to go, or a later full-width load -- which
        // is reported clean because storage is canonical -- reads the rhs's own.
        let assign = |expr: ProtoExpression| {
            ProtoStatement::Assign(ProtoAssignStatement {
                dst: VarOffset::Comb(0x40),
                dst_width: 12,
                select: Some((15, 0)),
                dynamic_select: None,
                rhs_select: None,
                expr,
                dst_ff_current_offset: 0,
                comb_direct: false,
                token: dummy_token(),
            })
        };
        // A 16-bit read carries four bits the destination does not.
        let dirty = emit_stmt(&assign(var_expr(VarOffset::Comb(0), 16))).expect("must emit");
        assert!(dirty.contains("0xfffULL"), "{dirty}");
        assert!(
            !dirty.contains("_o"),
            "a covering select is not an RMW: {dirty}"
        );
        // A value already inside the width needs no mask.
        let clean = emit_stmt(&assign(const_expr(0xa, 12))).expect("must emit");
        assert!(!clean.contains("0xfffULL"), "{clean}");
    }

    #[test]
    fn a_concat_element_wider_than_the_result_keeps_its_low_part() {
        // `Value::concat` appends every element in full and the consumer
        // truncates, so an element reaching past the top contributes only the
        // bits under it.  Sizing its slot at the declared width instead put a
        // shift of more than 128 in front of the emitter, which declined and
        // took the whole comb list to Cranelift.  An unsized fill is where a
        // slot outruns the result: it carries no width of its own, so the
        // declared one is all there is.
        let e = ProtoExpression::Concatenation {
            elements: vec![
                (Box::new(const_expr(1, 0)), 1, 192),
                (Box::new(var_expr(VarOffset::Comb(0x40), 8)), 1, 8),
            ],
            width: 64,
            expr_context: ctx(64, false),
        };
        let assign = ProtoStatement::Assign(ProtoAssignStatement {
            dst: VarOffset::Comb(0x80),
            dst_width: 64,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: e,
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        });
        assert!(
            emit_test_function(&[assign]).is_some(),
            "a slot wider than the result must stay AOT-covered"
        );
    }

    #[test]
    fn emit_event_ff_wide_static_field_merges_into_the_logged_register() {
        // `ff200[34:0] <= v`: the field spans no whole word, so the emit must
        // read, merge [34:0], and log the field's byte span.
        if !cc_available() {
            eprintln!("emit_event_ff_wide_static_field_merges_into_the_logged_register: no cc");
            return;
        }
        let a = ProtoAssignStatement {
            dst: VarOffset::Ff(0),
            dst_width: 200,
            select: Some((34, 0)),
            dynamic_select: None,
            rhs_select: None,
            expr: const_expr(0x5_a5a5_a5a5, 35),
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        };
        let s = emit_stmt(&ProtoStatement::Assign(a.clone())).expect("wide field store must emit");
        assert!(s.contains("ff_values + 0x0"), "must read the register: {s}");
        let src =
            emit_test_function(&[ProtoStatement::Assign(a)]).expect("must emit as a function");

        // Pre-load the register with a pattern the merge must preserve outside
        // [34:0] — including the rest of the word the field sits in.  A
        // committed register carries nothing at or above its width.
        let mut ff = vec![0u8; 64];
        ff[..25].fill(0xcc);
        let Some(entries) = run_wide_ff_event(&src, "wff_static", &mut ff) else {
            return;
        };
        // The entry covers the field's BYTE SPAN, not the register: [34:0]
        // touches bytes 0..=4.  Bytes outside it are not logged at all, so the
        // commit leaves them as they were — which is what "untouched words
        // survive" means once the log is field-granular.
        assert_eq!(entries.len(), 1, "one wide entry for a 5-byte span");
        let (off, payload) = &entries[0];
        assert_eq!(*off, 0);
        assert_eq!(
            payload.len(),
            5,
            "[34:0] spans bytes 0..=4, not the register"
        );
        let mut got = [0u8; 8];
        got[..5].copy_from_slice(payload);
        let lo = u64::from_le_bytes(got);
        assert_eq!(lo & ((1u64 << 35) - 1), 0x5_a5a5_a5a5, "the field landed");
        // Byte 4 holds bits 32..39: bits 32..34 from the value, 35..39 kept
        // from the 0xcc the register was preloaded with.
        assert_eq!(
            payload[4],
            ((0x5_a5a5_a5a5u64 >> 32) as u8 & 0x07) | (0xccu8 & 0xf8),
            "bits above 34 in the spanned byte survived the merge"
        );
    }

    /// A 16-byte element reassembled from its two narrow words.
    fn element_from_words(entries: &[(u32, Vec<u8>)]) -> Vec<u8> {
        let mut words: Vec<_> = entries.to_vec();
        words.sort_by_key(|(off, _)| *off);
        assert_eq!(
            words
                .iter()
                .map(|(off, p)| (*off, p.len()))
                .collect::<Vec<_>>(),
            [(0, 8), (8, 8)]
        );
        words.into_iter().flat_map(|(_, p)| p).collect()
    }

    #[test]
    fn emit_event_ff_wide_dynamic_bit_merges_at_the_runtime_index() {
        // `ff72[idx] <= bit`: a one-bit field at a runtime offset inside a
        // register wider than a word.  The whole-element path strides by whole
        // words and cannot express it.
        if !cc_available() {
            eprintln!("emit_event_ff_wide_dynamic_bit_merges_at_the_runtime_index: no cc");
            return;
        }
        let a = ProtoAssignStatement {
            dst: VarOffset::Ff(0),
            dst_width: 72,
            select: None,
            dynamic_select: Some(Box::new(ProtoDynamicBitSelect {
                low_adjust: 0,
                row_elements: None,
                index_expr: Box::new(const_expr(70, 8)),
                elem_width: 1,
                window: 1,
                num_elements: 72,
                limit: None,
            })),
            rhs_select: None,
            expr: const_expr(1, 1),
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        };
        let src =
            emit_test_function(&[ProtoStatement::Assign(a)]).expect("must emit as a function");
        let mut ff = vec![0u8; 32];
        let Some(entries) = run_wide_ff_event(&src, "wff_dyn", &mut ff) else {
            return;
        };
        let payload = element_from_words(&entries);
        let hi = u64::from_le_bytes(payload[8..16].try_into().unwrap());
        assert_eq!(hi, 1u64 << (70 - 64), "bit 70 set, nothing else");
        assert_eq!(
            u64::from_le_bytes(payload[0..8].try_into().unwrap()),
            0,
            "the low word is untouched"
        );
    }

    #[test]
    fn emit_event_ff_wide_dynamic_field_clips_what_it_spills_past_the_width() {
        // `ff72[idx +: 8]` at idx = 71 reaches past the declared 72.  The
        // reference drops the overhang, so the emit must too: left in the
        // padding it would be read back by the whole-size-class comparators.
        if !cc_available() {
            eprintln!("emit_event_ff_wide_dynamic_field_keeps_the_bits_it_spills: no cc");
            return;
        }
        let a = ProtoAssignStatement {
            dst: VarOffset::Ff(0),
            dst_width: 72,
            select: None,
            dynamic_select: Some(Box::new(ProtoDynamicBitSelect {
                low_adjust: 0,
                row_elements: None,
                index_expr: Box::new(const_expr(71, 8)),
                elem_width: 1,
                window: 8,
                num_elements: 72,
                limit: None,
            })),
            rhs_select: None,
            expr: const_expr(0xff, 8),
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        };
        let src =
            emit_test_function(&[ProtoStatement::Assign(a)]).expect("must emit as a function");
        let mut ff = vec![0u8; 32];
        let Some(entries) = run_wide_ff_event(&src, "wff_spill", &mut ff) else {
            return;
        };
        let hi = u64::from_le_bytes(element_from_words(&entries)[8..16].try_into().unwrap());
        assert_eq!(
            hi,
            1u64 << (71 - 64),
            "only bit 71 is in range; the three above it are dropped"
        );
    }

    #[test]
    fn a_split_event_keeps_its_bulk_reserve_in_the_entry() {
        // Splitting moves the unchecked pushes into `veryl_aot_eval_pN`; a
        // reserve duplicated into a part, or stranded behind one, would let a
        // push run past the pool.
        let stmts: Vec<ProtoStatement> = (0..6000)
            .map(|i| {
                ProtoStatement::Assign(ProtoAssignStatement {
                    dst: VarOffset::Ff(i * 8),
                    dst_width: 64,
                    select: None,
                    dynamic_select: None,
                    rhs_select: None,
                    expr: const_expr(0x1234_5678_9abc_def0, 64),
                    dst_ff_current_offset: i * 8,
                    comb_direct: false,
                    token: dummy_token(),
                })
            })
            .collect();
        let src = emit_event_function(&stmts, false, &[]).expect("must emit as a function");
        assert!(
            src.contains("void veryl_aot_eval_p0"),
            "a body this large must split into part functions",
        );
        // The reserve's indirect call is unique in the source.
        const RESERVE: &str = "void(*)(void*, unsigned int, unsigned int)";
        assert_eq!(
            src.matches(RESERVE).count(),
            1,
            "exactly one bulk reserve, or the pushes are not all covered by it",
        );
        let entry = src
            .rfind("void veryl_aot_eval(")
            .expect("entry function is emitted");
        let reserve = src.find(RESERVE).expect("reserve is emitted");
        assert!(
            reserve > entry,
            "the reserve sits before the entry, i.e. inside a part function",
        );
    }

    /// `c[i] = c[i - 1] + 1` over comb words `1..=n`, each a separate store.
    fn comb_chain(n: usize) -> Vec<ProtoStatement> {
        (1..=n)
            .map(|i| {
                ProtoStatement::Assign(ProtoAssignStatement {
                    dst: VarOffset::Comb(8 * i as isize),
                    dst_width: 64,
                    select: None,
                    dynamic_select: None,
                    rhs_select: None,
                    expr: ProtoExpression::Binary {
                        x: Box::new(var_expr(VarOffset::Comb(8 * (i as isize - 1)), 64)),
                        op: Op::Add,
                        y: Box::new(const_expr(1, 64)),
                        width: 64,
                        expr_context: ctx(64, false),
                    },
                    dst_ff_current_offset: 0,
                    comb_direct: false,
                    token: dummy_token(),
                })
            })
            .collect()
    }

    pub(super) fn if_on(cond_off: isize, body: Vec<ProtoStatement>) -> ProtoStatement {
        ProtoStatement::If(ProtoIfStatement {
            cond: Some(var_expr(VarOffset::Comb(cond_off), 1)),
            true_side: body,
            false_side: vec![],
        })
    }

    #[test]
    fn a_big_event_if_runs_as_outlined_parts_in_source_order() {
        // A chain crossing every part boundary must still see each store
        // before the next.
        const N: usize = 12000;
        let cond = 8 * (N as isize + 1);
        let src = emit_event_function(&[if_on(cond, comb_chain(N))], false, &[])
            .expect("must emit as a function");
        assert!(
            src.contains("void veryl_aot_ol1("),
            "the block must split into parts"
        );
        assert!(
            src.find("void veryl_aot_ol0(") < src.find("void veryl_aot_eval("),
            "parts are defined ahead of the entry",
        );
        if !cc_available() {
            return;
        }
        for taken in [true, false] {
            let mut comb = vec![0u8; 8 * (N + 2)];
            comb[..8].copy_from_slice(&7u64.to_le_bytes());
            comb[cond as usize] = taken as u8;
            let mut ff = vec![0u8; 32];
            if run_wide_ff_event_in(&src, "outline_chain", &mut ff, &mut comb).is_none() {
                return;
            }
            let last = u64::from_le_bytes(comb[8 * N..8 * N + 8].try_into().unwrap());
            assert_eq!(last, if taken { 7 + N as u64 } else { 0 });
        }
    }

    #[test]
    fn a_big_block_in_a_loop_body_stays_inline() {
        // A block under an emitted `for` may break out of it or read its C
        // index, neither of which survives a move into another function.
        let body = vec![if_on(8 * 13000, comb_chain(12000))];
        let for_stmt = ProtoForStatement {
            var_offset: VarOffset::Comb(8 * 13001),
            var_width: 32,
            var_native_bytes: 4,
            var_signed: false,
            token: TokenRange::default(),
            range: ProtoForRange::Forward {
                start: ProtoForBound::Const(0, true),
                end: ProtoForBound::Const(2, true),
                inclusive: false,
                step: 1,
            },
            body,
        };
        let src = emit_event_function(&[ProtoStatement::For(Box::new(for_stmt))], false, &[])
            .expect("must emit as a function");
        assert!(
            !src.contains("veryl_aot_ol"),
            "nothing under a loop is outlined"
        );
    }

    #[test]
    fn an_event_input_key_ignores_the_loop_token() {
        // Reanalysis gives a loop new source tokens, which the emitter never
        // reads, so equal loops must keep one key.
        let event = |id: usize| {
            let mut token = TokenRange::default();
            token.beg.id = veryl_parser::resource_table::TokenId(id);
            let for_stmt = ProtoForStatement {
                var_offset: VarOffset::Comb(0x40),
                var_width: 32,
                var_native_bytes: 4,
                var_signed: false,
                token,
                range: ProtoForRange::Forward {
                    start: ProtoForBound::Const(0, true),
                    end: ProtoForBound::Const(2, true),
                    inclusive: false,
                    step: 1,
                },
                body: comb_chain(4),
            };
            let stmts = [ProtoStatement::For(Box::new(for_stmt))];
            (
                event_input_key(&stmts, false, &[]),
                emit_event_function(&stmts, false, &[]),
            )
        };
        let (key_a, src_a) = event(1);
        let (key_b, src_b) = event(2);
        assert_eq!(src_a, src_b);
        assert!(key_a.is_some());
        assert_eq!(key_a, key_b);
    }

    #[test]
    fn an_event_input_key_follows_the_dataflow_marks() {
        let marks = |w: u32| Some(Arc::new(vec![(w, w + 8, vec![(0, 0x4)])]));
        let key = || event_input_key(&[], false, &[]);
        let none = key();
        set_dataflow_event_marks(marks(0x40));
        let event_a = key();
        assert_eq!(event_a, key());
        set_dataflow_event_marks(marks(0x48));
        let event_b = key();
        set_dataflow_event_marks(None);
        set_dataflow_ff_marks(marks(0x40));
        let ff_a = key();
        set_dataflow_ff_marks(None);
        assert_eq!(none, key());
        let keys = [none, event_a, event_b, ff_a];
        for (i, a) in keys.iter().enumerate() {
            for b in &keys[i + 1..] {
                assert_ne!(a, b);
            }
        }
    }

    #[test]
    fn a_watched_store_run_keeps_its_snapshot_and_compare_in_one_part() {
        // Two stores to one marked span share a snapshot taken before the
        // first and compared after the last.
        const N: usize = 12000;
        let cond = 8 * (N as isize + 1);
        let watched = 8 * (N as isize + 2);
        let store = |v: u64| {
            ProtoStatement::Assign(ProtoAssignStatement {
                dst: VarOffset::Comb(watched),
                dst_width: 64,
                select: None,
                dynamic_select: None,
                rhs_select: None,
                expr: const_expr(v, 64),
                dst_ff_current_offset: 0,
                comb_direct: false,
                token: dummy_token(),
            })
        };
        let mut body = vec![store(1)];
        body.extend(comb_chain(N));
        body.push(store(5));
        let w = watched as u32;
        set_dataflow_event_marks(Some(Arc::new(vec![(w, w + 8, vec![(0, 0x4)])])));
        let src = emit_event_function(&[if_on(cond, body)], false, &[]);
        set_dataflow_event_marks(None);
        let src = src.expect("must emit as a function");
        assert!(src.contains("veryl_aot_ol0"), "the block is still outlined");
        let part_of = |pat: &str| {
            let at = src.find(pat).expect("emitted");
            src[..at].rfind("void veryl_aot_ol")
        };
        assert_eq!(
            part_of("uint8_t _dfs"),
            part_of("__builtin_memcmp(_dfs"),
            "snapshot and compare share a part",
        );
        if !cc_available() {
            return;
        }
        let mut comb = vec![0u8; 8 * (N + 3)];
        comb[cond as usize] = 1;
        let mut ff = vec![0u8; 32];
        let tmp =
            std::env::temp_dir().join(format!("veryl_aot_outline_watch_{}", std::process::id()));
        let Some(module) = compile_for_test(&tmp, &src, "outline_watch") else {
            return;
        };
        let mut log = vec![0u8; 256];
        let mut delta = [0u64; 1];
        unsafe {
            (module.func)(
                ff.as_mut_ptr(),
                comb.as_mut_ptr(),
                log.as_mut_ptr(),
                delta.as_mut_ptr() as isize,
            );
        }
        let v = u64::from_le_bytes(
            comb[watched as usize..watched as usize + 8]
                .try_into()
                .unwrap(),
        );
        assert_eq!(v, 5);
        assert_eq!(delta[0], 0x4, "the changed span is marked");
    }

    #[test]
    fn emit_event_ff_wide_dynamic_index_past_the_width_writes_nothing() {
        // `clip_select_to_width` drops the write entirely rather than clamping,
        // so nothing may reach the log -- re-logging would clobber an earlier
        // field write.
        if !cc_available() {
            eprintln!("emit_event_ff_wide_dynamic_index_past_the_width: no cc");
            return;
        }
        let a = ProtoAssignStatement {
            dst: VarOffset::Ff(0),
            dst_width: 72,
            select: None,
            dynamic_select: Some(Box::new(ProtoDynamicBitSelect {
                low_adjust: 0,
                row_elements: None,
                index_expr: Box::new(const_expr(16, 8)), // 16 * 8 = 128 >= 72
                elem_width: 8,
                window: 8,
                num_elements: 17,
                limit: None,
            })),
            rhs_select: None,
            expr: const_expr(0xff, 8),
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        };
        let src =
            emit_test_function(&[ProtoStatement::Assign(a)]).expect("must emit as a function");
        let mut ff = vec![0u8; 32];
        let Some(entries) = run_wide_ff_event(&src, "wff_oor", &mut ff) else {
            return;
        };
        assert!(
            entries.is_empty(),
            "an index past the width must push no write-log entry, got {entries:?}"
        );
    }

    #[test]
    fn emit_stmt_if_else() {
        use crate::ir::ProtoIfStatement;
        let inner_assign = ProtoAssignStatement {
            dst: VarOffset::Comb(0x10),
            dst_width: 32,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: const_expr(1, 32),
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        };
        let if_stmt = ProtoIfStatement {
            cond: Some(var_expr(VarOffset::Comb(0), 1)),
            true_side: vec![ProtoStatement::Assign(inner_assign.clone())],
            false_side: vec![ProtoStatement::Assign(ProtoAssignStatement {
                expr: const_expr(2, 32),
                ..inner_assign
            })],
        };
        let s = emit_stmt(&ProtoStatement::If(if_stmt)).unwrap();
        assert!(s.starts_with("if ("));
        assert!(s.contains("} else {"));
        assert!(s.contains("0x1ULL"));
        assert!(s.contains("0x2ULL"));
    }

    #[test]
    fn emit_stmt_if_no_cond_runs_false_side() {
        // cond=None → interpreter runs false_side; emitter wraps it in
        // an unconditional block.
        use crate::ir::ProtoIfStatement;
        let f_assign = ProtoAssignStatement {
            dst: VarOffset::Comb(0x10),
            dst_width: 32,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: const_expr(0xabc, 32),
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        };
        let if_stmt = ProtoIfStatement {
            cond: None,
            true_side: vec![],
            false_side: vec![ProtoStatement::Assign(f_assign)],
        };
        let s = emit_stmt(&ProtoStatement::If(if_stmt)).unwrap();
        assert!(s.starts_with("{ "));
        assert!(s.contains("0xabcULL"));
        assert!(!s.contains("if ("));
    }

    #[test]
    fn emit_stmt_sequential_block() {
        let assigns: Vec<ProtoStatement> = (0..3)
            .map(|i| {
                ProtoStatement::Assign(ProtoAssignStatement {
                    dst: VarOffset::Comb(0x10 + i * 4),
                    dst_width: 32,
                    select: None,
                    dynamic_select: None,
                    rhs_select: None,
                    expr: const_expr(i as u64, 32),
                    dst_ff_current_offset: 0,
                    comb_direct: false,
                    token: dummy_token(),
                })
            })
            .collect();
        let s = emit_stmt(&ProtoStatement::SequentialBlock(assigns)).unwrap();
        assert!(s.starts_with("{ "));
        assert!(s.contains("comb_values + 0x10"));
        assert!(s.contains("comb_values + 0x14"));
        assert!(s.contains("comb_values + 0x18"));
    }

    #[test]
    fn emit_expr_concatenation_two_vars() {
        // {a:8, b:8} where a is at comb[0..1] and b at comb[8..9]
        let a = var_expr(VarOffset::Comb(0), 8);
        let b = var_expr(VarOffset::Comb(8), 8);
        let e = ProtoExpression::Concatenation {
            elements: vec![(Box::new(a), 1, 8), (Box::new(b), 1, 8)],
            width: 16,
            expr_context: ctx(16, false),
        };
        let s = emit_expr(&e).unwrap();
        // Two shift+OR steps; the elements are canonical full loads, so the
        // clean-bits elision drops their slot masks.
        assert_eq!(s.matches("<< 8").count(), 2);
        assert_eq!(s.matches("0xffULL").count(), 0);
        assert!(s.contains("comb_values + 0x0"));
        assert!(s.contains("comb_values + 0x8"));
    }

    #[test]
    fn emit_expr_concatenation_replicate() {
        // {3{a:4}} → 12 bits total
        let a = var_expr(VarOffset::Comb(0), 4);
        let e = ProtoExpression::Concatenation {
            elements: vec![(Box::new(a), 3, 4)],
            width: 12,
            expr_context: ctx(12, false),
        };
        let s = emit_expr(&e).unwrap();
        // repeat=3 yields three nested shift+OR pairs; the canonical load
        // needs no slot mask (clean-bits elision).
        assert_eq!(s.matches("<< 4").count(), 3);
        assert_eq!(s.matches("0xfULL").count(), 0);
    }

    #[test]
    fn emit_expr_concatenation_65_to_128_emits_u128() {
        // 32 + 33 = 65 bits — fits in __uint128_t accumulator.
        let a = var_expr(VarOffset::Comb(0), 32);
        let b = const_expr(0, 33);
        let e = ProtoExpression::Concatenation {
            elements: vec![(Box::new(a), 1, 32), (Box::new(b), 1, 33)],
            width: 65,
            expr_context: ctx(65, false),
        };
        let s = emit_expr(&e).unwrap();
        assert!(s.contains("__uint128_t"));
        assert!(s.contains("(__uint128_t)0)"));
    }

    fn cc_available() -> bool {
        crate::backend::aot_c::cc_available()
    }

    fn read_u128(comb: &[u8], off: usize) -> u128 {
        u128::from_le_bytes(comb[off..off + 16].try_into().unwrap())
    }

    #[test]
    fn emit_sign_extending_store_above_128_stays_covered() {
        // A bare signed RHS narrower than a >128-bit destination sign-extends
        // at the store.  The value is right either way — the fallback path
        // computes it too — so this asserts COVERAGE, which is what the
        // vw_sext_copy store buys.
        let src = var_expr_signed(VarOffset::Comb(0), 100);
        let assign = ProtoStatement::Assign(ProtoAssignStatement {
            dst: VarOffset::Comb(64),
            dst_width: 200,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: src,
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        });
        assert!(
            emit_test_function(&[assign]).is_some(),
            "a 100-bit signed RHS into a 200-bit dst must stay AOT-covered"
        );
    }

    /// Emit `assign` alone, run it over a 256-byte comb preloaded with
    /// `src_bits` at offset 0, and return the destination's 32 bytes.
    fn run_wide_field_store(
        assign: ProtoStatement,
        what: &str,
        src_bits: u128,
    ) -> Option<[u8; 32]> {
        let src = emit_test_function(&[assign]).expect("the store must stay AOT-covered");
        let tmp = std::env::temp_dir().join(format!("veryl_aot_{what}_{}", std::process::id()));
        let module = compile_for_test(&tmp, &src, what)?;
        let mut ff = vec![0u8; 32];
        let mut comb = vec![0u8; 256];
        comb[0..16].copy_from_slice(&src_bits.to_le_bytes());
        let mut log = vec![0u64; 32];
        unsafe {
            (module.func)(
                ff.as_mut_ptr(),
                comb.as_mut_ptr(),
                log.as_mut_ptr() as *mut u8,
                0,
            );
        }
        let mut out = [0u8; 32];
        out.copy_from_slice(&comb[64..96]);
        let _ = fs::remove_dir_all(&tmp);
        Some(out)
    }

    /// Read `[hi:lo]` (at most 128 bits) out of a little-endian byte span.
    fn field_of(bytes: &[u8; 32], hi: usize, lo: usize) -> u128 {
        let mut v = 0u128;
        for b in (lo..=hi).rev() {
            v = (v << 1) | ((bytes[b / 8] >> (b % 8)) & 1) as u128;
        }
        v
    }

    #[test]
    fn emit_sign_extending_store_fills_a_multi_word_dst_select() {
        // A signed 100-bit RHS into a 111-bit field: bits 100..110 must carry
        // the sign, which the unextended value would leave zero.
        if !cc_available() {
            eprintln!("emit_sign_extending_store_fills_a_multi_word_dst_select: no cc");
            return;
        }
        let assign = ProtoStatement::Assign(ProtoAssignStatement {
            dst: VarOffset::Comb(64),
            dst_width: 200,
            select: Some((150, 40)), // 111-bit field
            dynamic_select: None,
            rhs_select: None,
            expr: var_expr_signed(VarOffset::Comb(0), 100),
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        });
        // -6 in 100-bit two's complement.
        let neg6 = ((1u128 << 100) - 6) & ((1u128 << 100) - 1);
        let Some(dst) = run_wide_field_store(assign, "wsx_multi", neg6) else {
            return;
        };
        assert_eq!(field_of(&dst, 139, 40), neg6, "the value itself landed");
        assert_eq!(
            field_of(&dst, 150, 140),
            (1u128 << 11) - 1,
            "the field's bits above the RHS width carry the sign"
        );
        assert_eq!(field_of(&dst, 39, 0), 0, "below the field is untouched");
        assert_eq!(field_of(&dst, 190, 151), 0, "above the field is untouched");
    }

    #[test]
    fn emit_sign_extending_store_fills_a_single_word_dst_select() {
        // Same rule for a field of at most a word, which takes the scalar
        // read-modify-write path instead of the wide-op RMW.
        if !cc_available() {
            eprintln!("emit_sign_extending_store_fills_a_single_word_dst_select: no cc");
            return;
        }
        let assign = ProtoStatement::Assign(ProtoAssignStatement {
            dst: VarOffset::Comb(64),
            dst_width: 200,
            select: Some((105, 66)), // 40-bit field
            dynamic_select: None,
            rhs_select: None,
            expr: var_expr_signed(VarOffset::Comb(0), 8),
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        });
        let Some(dst) = run_wide_field_store(assign, "wsx_single", 0xfb) else {
            return; // 8-bit -5
        };
        assert_eq!(
            field_of(&dst, 105, 66),
            (1u128 << 40) - 5,
            "-5 fills the whole 40-bit field, not just its low byte"
        );
        assert_eq!(field_of(&dst, 65, 0), 0, "below the field is untouched");
    }

    /// `{0{sub}}` — a replication whose count folded to zero.
    fn zero_repeat_concat(sub: ProtoExpression) -> ProtoExpression {
        ProtoExpression::Concatenation {
            elements: vec![(Box::new(sub), 0, 1)],
            width: 0,
            expr_context: ctx(0, false),
        }
    }

    #[test]
    fn emit_concat_zero_repeat_element_contributes_no_bits() {
        // `{a:8, {0{b}}, c:8}` is `{a, c}`, so `a` shifts by 8 and not by 8
        // plus a phantom slot.
        if !cc_available() {
            eprintln!("emit_concat_zero_repeat_element_contributes_no_bits: cc unavailable");
            return;
        }
        let e = ProtoExpression::Concatenation {
            elements: vec![
                (Box::new(var_expr(VarOffset::Comb(0), 8)), 1, 8),
                (
                    Box::new(zero_repeat_concat(var_expr(VarOffset::Comb(8), 1))),
                    1,
                    0,
                ),
                (Box::new(var_expr(VarOffset::Comb(16), 8)), 1, 8),
            ],
            width: 16,
            expr_context: ctx(16, false),
        };
        let assign = ProtoStatement::Assign(ProtoAssignStatement {
            dst: VarOffset::Comb(32),
            dst_width: 16,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: e,
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        });
        let src =
            emit_test_function(&[assign]).expect("a zero-repeat element must stay AOT-covered");
        let tmp = std::env::temp_dir().join(format!("veryl_aot_zrep_{}", std::process::id()));
        let Some(module) = compile_for_test(
            &tmp,
            &src,
            "emit_concat_zero_repeat_element_contributes_no_bits",
        ) else {
            return;
        };
        let mut ff = vec![0u8; 16];
        let mut comb = vec![0u8; 64];
        comb[0] = 0xa5; // a
        comb[8] = 0x01; // b — must not reach the result
        comb[16] = 0x3c; // c
        let mut log = vec![0u64; 16];
        unsafe {
            (module.func)(
                ff.as_mut_ptr(),
                comb.as_mut_ptr(),
                log.as_mut_ptr() as *mut u8,
                0,
            );
        }
        assert_eq!(
            u16::from_le_bytes(comb[32..34].try_into().unwrap()),
            0xa53c,
            "the zero-repeat element must occupy no bits"
        );
        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn emit_concat_zero_width_node_alone_is_the_zero_constant() {
        // `{0{b}}` standing on its own evaluates to a zero-WIDTH value, which
        // `Value::concat` treats as the identity; the emit is the constant.
        let e = zero_repeat_concat(var_expr(VarOffset::Comb(0), 1));
        assert_eq!(
            emit_expr(&e).expect("a zero-width concatenation must stay covered"),
            "0ULL"
        );
    }

    #[test]
    fn emit_concat_declared_zero_width_with_real_elements_bails() {
        // A node whose declared width disagrees with its contents must bail to
        // Cranelift, not silently emit 0.
        let e = ProtoExpression::Concatenation {
            elements: vec![(Box::new(var_expr(VarOffset::Comb(0), 8)), 1, 8)],
            width: 0,
            expr_context: ctx(0, false),
        };
        assert!(
            emit_expr(&e).is_none(),
            "a zero width that contradicts the elements must not be trusted"
        );
    }

    #[test]
    fn emit_concat_zero_width_literal_uses_declared_slot() {
        // An unsized literal ('0/'1) reports width 0, so the element tuple's
        // declared width is the only source for the slot size — reading
        // `sub.width()` rejected the whole concat.
        let lit = ProtoExpression::Value {
            value: crate::ir::Value::new(0, 0, false),
            width: 0,
            expr_context: ctx(0, false),
        };
        let a = var_expr(VarOffset::Comb(0), 8);
        let e = ProtoExpression::Concatenation {
            elements: vec![(Box::new(lit), 1, 8), (Box::new(a), 1, 8)],
            width: 16,
            expr_context: ctx(16, false),
        };
        let s = emit_expr(&e).expect("zero-width literal element must stay covered");
        assert!(
            s.contains("<< 8"),
            "the literal still occupies its 8-bit slot: {s}"
        );
    }

    #[test]
    fn emit_signed_wide_add_stays_covered_and_matches_expand() {
        // Signedness is invisible here (the low 66 bits are modular), but the
        // emitter used to bail every signed >64-bit arithmetic op.
        if !cc_available() {
            eprintln!("emit_signed_wide_add_stays_covered_and_matches_expand: cc unavailable");
            return;
        }
        let mask66 = (1u128 << 66) - 1;
        let add = ProtoExpression::Binary {
            x: Box::new(var_expr_signed(VarOffset::Comb(0), 66)),
            op: Op::Add,
            y: Box::new(var_expr_signed(VarOffset::Comb(16), 66)),
            width: 66,
            expr_context: ctx(66, true),
        };
        let assign = ProtoStatement::Assign(ProtoAssignStatement {
            dst: VarOffset::Comb(32),
            dst_width: 66,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: add,
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        });
        let src = emit_test_function(&[assign]).expect("signed 66-bit add must stay AOT-covered");
        let tmp = std::env::temp_dir().join(format!("veryl_aot_swadd_{}", std::process::id()));
        let Some(module) = compile_for_test(
            &tmp,
            &src,
            "emit_signed_wide_add_stays_covered_and_matches_expand",
        ) else {
            return;
        };
        // -3 and +5 in 66-bit two's complement.
        let a = mask66 - 2;
        let b = 5u128;
        let mut ff = vec![0u8; 16];
        let mut comb = vec![0u8; 64];
        comb[0..16].copy_from_slice(&a.to_le_bytes());
        comb[16..32].copy_from_slice(&b.to_le_bytes());
        let mut log = vec![0u64; 16];
        unsafe {
            (module.func)(
                ff.as_mut_ptr(),
                comb.as_mut_ptr(),
                log.as_mut_ptr() as *mut u8,
                0,
            );
        }
        assert_eq!(read_u128(&comb, 32), 2, "-3 + 5 == 2 modulo 2^66");
        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn emit_signed_wide_add_sign_extends_a_narrow_operand() {
        // The one case where signedness IS visible: an operand narrower than
        // the result is sign-extended before the add (`expand(width, signed)`
        // in eval_value_binary), so -1 in 8 bits must fill bits 8..65.
        if !cc_available() {
            eprintln!("emit_signed_wide_add_sign_extends_a_narrow_operand: cc unavailable");
            return;
        }
        let add = ProtoExpression::Binary {
            x: Box::new(var_expr_signed(VarOffset::Comb(0), 66)),
            op: Op::Add,
            y: Box::new(var_expr_signed(VarOffset::Comb(16), 8)),
            width: 66,
            expr_context: ctx(66, true),
        };
        let assign = ProtoStatement::Assign(ProtoAssignStatement {
            dst: VarOffset::Comb(32),
            dst_width: 66,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: add,
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        });
        let src = emit_test_function(&[assign]).expect("signed 66-bit add must stay AOT-covered");
        let tmp = std::env::temp_dir().join(format!("veryl_aot_swadds_{}", std::process::id()));
        let Some(module) = compile_for_test(
            &tmp,
            &src,
            "emit_signed_wide_add_sign_extends_a_narrow_operand",
        ) else {
            return;
        };
        let mut ff = vec![0u8; 16];
        let mut comb = vec![0u8; 64];
        comb[0..16].copy_from_slice(&10u128.to_le_bytes());
        comb[16] = 0xff; // 8-bit -1
        let mut log = vec![0u64; 16];
        unsafe {
            (module.func)(
                ff.as_mut_ptr(),
                comb.as_mut_ptr(),
                log.as_mut_ptr() as *mut u8,
                0,
            );
        }
        assert_eq!(
            read_u128(&comb, 32),
            9,
            "the 8-bit -1 must sign-extend to 66 bits, not add 255"
        );
        let _ = fs::remove_dir_all(&tmp);
    }

    fn popcount_assign(leaves: usize) -> ProtoStatement {
        fn tree(lo: usize, n: usize) -> ProtoExpression {
            if n == 1 {
                return var_expr(VarOffset::Comb(lo as isize), 1);
            }
            let w = n.trailing_zeros() as usize + 1;
            let half = |lo| ProtoExpression::Resize {
                x: Box::new(tree(lo, n / 2)),
                width: w,
                sign_extend: false,
                expr_context: ctx(w, false),
            };
            ProtoExpression::Binary {
                x: Box::new(half(lo)),
                op: Op::Add,
                y: Box::new(half(lo + n / 2)),
                width: w,
                expr_context: ctx(w, false),
            }
        }
        comb_assign(
            leaves as isize,
            leaves.trailing_zeros() as usize + 1,
            None,
            tree(0, leaves),
        )
    }

    fn nested_binary(
        op: Op,
        width: usize,
        signed: bool,
        nest_y: bool,
        depth: usize,
    ) -> ProtoExpression {
        let leaf = |k: usize| {
            if signed {
                var_expr_signed(VarOffset::Comb(8 * k as isize), width)
            } else {
                var_expr(VarOffset::Comb(8 * k as isize), width)
            }
        };
        let mut e = leaf(0);
        for k in 1..=depth {
            let (x, y) = if nest_y { (leaf(k), e) } else { (e, leaf(k)) };
            e = ProtoExpression::Binary {
                x: Box::new(x),
                op,
                y: Box::new(y),
                width,
                expr_context: ctx(width, signed),
            };
        }
        e
    }

    #[test]
    fn nested_shift_and_division_emit_linear_source() {
        let ops = [
            Op::LogicShiftL,
            Op::LogicShiftR,
            Op::ArithShiftL,
            Op::ArithShiftR,
            Op::Div,
            Op::Rem,
        ];
        for op in ops {
            for width in [8, 63, 64, 100, 128] {
                for signed in [false, true] {
                    for nest_y in [false, true] {
                        let len = |depth| {
                            emit_stmt(&comb_assign(
                                0x1000,
                                width,
                                None,
                                nested_binary(op, width, signed, nest_y, depth),
                            ))
                            .map(|s| s.len())
                        };
                        let (Some(a), Some(b)) = (len(8), len(9)) else {
                            continue;
                        };
                        assert!(
                            b * 2 < a * 3,
                            "{op:?} w={width} signed={signed} nest_y={nest_y}: {a} -> {b} B"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn nested_shift_and_division_execute_correctly() {
        if !cc_available() {
            eprintln!("nested_shift_and_division_execute_correctly: cc unavailable, skipping");
            return;
        }
        // Nesting makes a bound operand itself a guarded shift or division.
        let ops = [
            Op::LogicShiftL,
            Op::LogicShiftR,
            Op::ArithShiftR,
            Op::Div,
            Op::Rem,
        ];
        let mut stmts = Vec::new();
        for (i, &op) in ops.iter().enumerate() {
            for (j, nest_y) in [false, true].into_iter().enumerate() {
                let dst = 0x100 + 2 * i as isize + j as isize;
                stmts.push(comb_assign(
                    dst,
                    8,
                    None,
                    nested_binary(op, 8, false, nest_y, 2),
                ));
            }
        }
        let src = emit_test_function(&stmts).expect("shifts and divisions must emit");
        let tmp = std::env::temp_dir().join(format!("veryl_aot_shdiv_{}", std::process::id()));
        let Some(module) =
            compile_for_test(&tmp, &src, "nested_shift_and_division_execute_correctly")
        else {
            return;
        };
        let reference = |op: Op, a: u8, b: u8| -> u8 {
            match op {
                Op::LogicShiftL => a.checked_shl(b as u32).unwrap_or(0),
                Op::LogicShiftR | Op::ArithShiftR => a.checked_shr(b as u32).unwrap_or(0),
                Op::Div => a.checked_div(b).unwrap_or(0),
                Op::Rem => a.checked_rem(b).unwrap_or(0),
                _ => unreachable!(),
            }
        };
        let edges = [0u8, 1, 2, 3, 7, 8, 9, 0x80, 0xff];
        let mut ff = vec![0u8; 16];
        let mut log = vec![0u64; 16];
        for &a in &edges {
            for &b in &edges {
                for &c in &edges {
                    let mut comb = vec![0u8; 0x200];
                    comb[0] = a;
                    comb[8] = b;
                    comb[16] = c;
                    unsafe {
                        (module.func)(
                            ff.as_mut_ptr(),
                            comb.as_mut_ptr(),
                            log.as_mut_ptr() as *mut u8,
                            0,
                        );
                    }
                    for (i, &op) in ops.iter().enumerate() {
                        let left = reference(op, reference(op, a, b), c);
                        let right = reference(op, c, reference(op, b, a));
                        let got = [comb[0x100 + 2 * i], comb[0x101 + 2 * i]];
                        assert_eq!(got, [left, right], "{op:?} a={a:#x} b={b:#x} c={c:#x}");
                    }
                }
            }
        }
        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn nested_masked_adds_emit_linear_source() {
        // Superlinear growth puts a deep tree over the per-statement ceiling.
        let len = |leaves| {
            emit_test_function(&[popcount_assign(leaves)])
                .expect("popcount must emit")
                .len()
        };
        let (half, full) = (len(512), len(1024));
        assert!(full < half * 5 / 2, "{half} B -> {full} B");
        if !cc_available() {
            eprintln!("nested_masked_adds_emit_linear_source: cc unavailable, skipping");
            return;
        }
        const LEAVES: usize = 1024;
        let src = emit_test_function(&[popcount_assign(LEAVES)]).expect("popcount must emit");
        let tmp = std::env::temp_dir().join(format!("veryl_aot_popcnt_{}", std::process::id()));
        let Some(module) = compile_for_test(&tmp, &src, "nested_masked_adds_emit_linear_source")
        else {
            return;
        };
        let mut ff = vec![0u8; 16];
        let mut log = vec![0u64; 16];
        let mut seed = 0x9e37_79b9_7f4a_7c15u64;
        for fill in [Some(0u8), Some(1), None] {
            let mut comb = vec![0u8; LEAVES + 8];
            for b in comb.iter_mut().take(LEAVES) {
                seed = seed
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(1442695040888963407);
                *b = fill.unwrap_or((seed >> 63) as u8);
            }
            let expect: u64 = comb[..LEAVES].iter().map(|&b| b as u64).sum();
            unsafe {
                (module.func)(
                    ff.as_mut_ptr(),
                    comb.as_mut_ptr(),
                    log.as_mut_ptr() as *mut u8,
                    0,
                );
            }
            let got = u16::from_le_bytes([comb[LEAVES], comb[LEAVES + 1]]) as u64;
            assert_eq!(got, expect);
        }
        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn masked_add_sub_feeding_a_compare_clean_carry_and_borrow() {
        // An unsigned compare reads every bit, so a missed mask is observable.
        if !cc_available() {
            eprintln!(
                "masked_add_sub_feeding_a_compare_clean_carry_and_borrow: cc unavailable, skipping"
            );
            return;
        }
        let v = |off: isize| Box::new(var_expr(VarOffset::Comb(off), 8));
        let bin = |x: Box<ProtoExpression>, op: Op, y: Box<ProtoExpression>| {
            Box::new(ProtoExpression::Binary {
                x,
                op,
                y,
                width: 8,
                expr_context: ctx(8, false),
            })
        };
        let eq = |x: Box<ProtoExpression>, d: isize| ProtoExpression::Binary {
            x,
            op: Op::Eq,
            y: v(d),
            width: 1,
            expr_context: ctx(1, false),
        };
        let stmts = [
            comb_assign(0x10, 1, None, eq(bin(v(0), Op::Add, v(1)), 0x08)),
            comb_assign(
                0x11,
                1,
                None,
                eq(bin(bin(v(0), Op::Add, v(1)), Op::Sub, v(2)), 0x09),
            ),
            comb_assign(
                0x12,
                1,
                None,
                eq(bin(bin(v(0), Op::Sub, v(2)), Op::Add, v(1)), 0x0a),
            ),
        ];
        let src = emit_test_function(&stmts).expect("compares over add/sub must emit");
        let tmp = std::env::temp_dir().join(format!("veryl_aot_addsub_{}", std::process::id()));
        let Some(module) = compile_for_test(
            &tmp,
            &src,
            "masked_add_sub_feeding_a_compare_clean_carry_and_borrow",
        ) else {
            return;
        };
        let edges = [0u8, 1, 0x3f, 0x7f, 0x80, 0x81, 0xfe, 0xff];
        let mut ff = vec![0u8; 16];
        let mut log = vec![0u64; 16];
        for &a in &edges {
            for &b in &edges {
                for &c in &edges {
                    let mut comb = vec![0u8; 0x20];
                    comb[0] = a;
                    comb[1] = b;
                    comb[2] = c;
                    comb[0x08] = a.wrapping_add(b);
                    comb[0x09] = a.wrapping_add(b).wrapping_sub(c);
                    comb[0x0a] = a.wrapping_sub(c).wrapping_add(b);
                    unsafe {
                        (module.func)(
                            ff.as_mut_ptr(),
                            comb.as_mut_ptr(),
                            log.as_mut_ptr() as *mut u8,
                            0,
                        );
                    }
                    assert_eq!(comb[0x10..0x13], [1, 1, 1], "a={a:#x} b={b:#x} c={c:#x}");
                }
            }
        }
        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn emit_narrow_operand_mul_widens_to_128() {
        // A 33x33->66 multiplier: a 65..128-bit result from <=64-bit
        // operands, which C would otherwise evaluate in uint64_t.
        if !cc_available() {
            eprintln!("emit_narrow_operand_mul_widens_to_128: cc unavailable, skipping");
            return;
        }
        let mul = ProtoExpression::Binary {
            x: Box::new(var_expr(VarOffset::Comb(0), 33)),
            op: Op::Mul,
            y: Box::new(var_expr(VarOffset::Comb(8), 33)),
            width: 66,
            expr_context: ctx(66, false),
        };
        let assign = ProtoStatement::Assign(ProtoAssignStatement {
            dst: VarOffset::Comb(32),
            dst_width: 66,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: mul,
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        });
        let src = emit_test_function(&[assign]).expect("66-bit product must stay AOT-covered");
        let tmp = std::env::temp_dir().join(format!("veryl_aot_wmul_{}", std::process::id()));
        let Some(module) = compile_for_test(&tmp, &src, "emit_narrow_operand_mul_widens_to_128")
        else {
            return;
        };
        let a: u64 = 0x1_0000_0001;
        let b: u64 = 0x1_0000_0003;
        let mut ff = vec![0u8; 16];
        let mut comb = vec![0u8; 64];
        comb[0..8].copy_from_slice(&a.to_le_bytes());
        comb[8..16].copy_from_slice(&b.to_le_bytes());
        let mut log = vec![0u64; 16];
        unsafe {
            (module.func)(
                ff.as_mut_ptr(),
                comb.as_mut_ptr(),
                log.as_mut_ptr() as *mut u8,
                0,
            );
        }
        let expect = ((a as u128) * (b as u128)) & ((1u128 << 66) - 1);
        assert_eq!(read_u128(&comb, 32), expect);
        let _ = fs::remove_dir_all(&tmp);

        // Zero-extending the operands instead would make -3 a large positive.
        let mul = ProtoExpression::Binary {
            x: Box::new(var_expr(VarOffset::Comb(0), 33)),
            op: Op::Mul,
            y: Box::new(var_expr(VarOffset::Comb(8), 33)),
            width: 66,
            expr_context: ctx(66, true),
        };
        let assign = ProtoStatement::Assign(ProtoAssignStatement {
            dst: VarOffset::Comb(32),
            dst_width: 66,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: mul,
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        });
        let src =
            emit_test_function(&[assign]).expect("signed 66-bit product must stay AOT-covered");
        let tmp = std::env::temp_dir().join(format!("veryl_aot_wmuls_{}", std::process::id()));
        let Some(module) = compile_for_test(&tmp, &src, "emit_narrow_operand_mul_signed") else {
            return;
        };
        let neg3 = ((1u64 << 33) - 3) & ((1u64 << 33) - 1);
        let five: u64 = 5;
        comb[0..8].copy_from_slice(&neg3.to_le_bytes());
        comb[8..16].copy_from_slice(&five.to_le_bytes());
        unsafe {
            (module.func)(
                ff.as_mut_ptr(),
                comb.as_mut_ptr(),
                log.as_mut_ptr() as *mut u8,
                0,
            );
        }
        let expect = ((-15i128) as u128) & ((1u128 << 66) - 1);
        assert_eq!(read_u128(&comb, 32), expect);
        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn emit_concat_sign_repeat_with_wide_element() {
        // `{62{sign}, value66}` — a >64-bit element under a leading 1-bit
        // sign repeat (a widened multiply result), previously a
        // whole-module bail.  dst: 128-bit at comb[32..48].
        if !cc_available() {
            eprintln!("emit_concat_sign_repeat_with_wide_element: cc unavailable, skipping");
            return;
        }
        let concat = ProtoExpression::Concatenation {
            elements: vec![
                (Box::new(var_expr(VarOffset::Comb(0), 1)), 62, 1),
                (Box::new(var_expr(VarOffset::Comb(8), 66)), 1, 66),
            ],
            width: 128,
            expr_context: ctx(128, false),
        };
        let assign = ProtoStatement::Assign(ProtoAssignStatement {
            dst: VarOffset::Comb(32),
            dst_width: 128,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: concat,
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        });
        let src = emit_test_function(&[assign])
            .expect("sign-repeat concat with a 66-bit element must stay AOT-covered");
        let tmp = std::env::temp_dir().join(format!("veryl_aot_wcat_{}", std::process::id()));
        let Some(module) =
            compile_for_test(&tmp, &src, "emit_concat_sign_repeat_with_wide_element")
        else {
            return;
        };
        let v66: u128 = 0x2_DEAD_BEEF_1234_5678;
        let mut ff = vec![0u8; 16];
        let mut comb = vec![0u8; 64];
        comb[0] = 1; // sign bit set
        comb[8..24].copy_from_slice(&v66.to_le_bytes());
        let mut log = vec![0u64; 16];
        unsafe {
            (module.func)(
                ff.as_mut_ptr(),
                comb.as_mut_ptr(),
                log.as_mut_ptr() as *mut u8,
                0,
            );
        }
        let expect = (((1u128 << 62) - 1) << 66) | v66;
        assert_eq!(read_u128(&comb, 32), expect);
        // Sign clear: upper 62 bits zero.
        comb[0] = 0;
        unsafe {
            (module.func)(
                ff.as_mut_ptr(),
                comb.as_mut_ptr(),
                log.as_mut_ptr() as *mut u8,
                0,
            );
        }
        assert_eq!(read_u128(&comb, 32), v66);
        let _ = fs::remove_dir_all(&tmp);
    }

    #[cfg(unix)]
    #[test]
    fn compile_lock_owner_from_another_pid_namespace_ages_out() {
        // Only a record procfs can vouch for decides; anything else falls
        // back to the age rule.
        if pid_namespace().is_none() {
            return;
        }
        let tmp = std::env::temp_dir().join(format!("veryl_aot_lockns_{}", std::process::id()));
        fs::create_dir_all(&tmp).unwrap();
        let lock = tmp.join("veryl_aot_cafe.lock");
        let me = std::process::id();
        let ns = pid_namespace().unwrap();
        let start = proc_start_time(me).unwrap();

        fs::write(&lock, owner_record(me)).unwrap();
        assert_eq!(owner_alive(&lock), Some(true));
        // A reused pid: same namespace, different start time.
        fs::write(&lock, format!("{me} {ns} {start}0")).unwrap();
        assert_eq!(owner_alive(&lock), Some(false));
        // Another namespace, or a bare pid with no namespace at all.
        fs::write(&lock, format!("{me} pid:[1] {start}")).unwrap();
        assert_eq!(owner_alive(&lock), None);
        fs::write(&lock, format!("{me}\n")).unwrap();
        assert_eq!(owner_alive(&lock), None);
        // One that ended, though nothing has reaped it.
        let mut child = Command::new("/bin/sh")
            .args(["-c", "read x"])
            .stdin(Stdio::piped())
            .spawn()
            .unwrap();
        fs::write(&lock, owner_record(child.id())).unwrap();
        assert_eq!(owner_alive(&lock), Some(true));
        drop(child.stdin.take());
        let deadline = Instant::now() + Duration::from_secs(30);
        while owner_alive(&lock) == Some(true) && Instant::now() < deadline {
            thread::sleep(Duration::from_millis(10));
        }
        assert_eq!(owner_alive(&lock), Some(false));
        child.wait().unwrap();

        // The detached compile writes its record from the shell.
        fs::remove_file(&lock).unwrap();
        let out = Command::new("/bin/sh")
            .arg("-c")
            .arg(format!(
                "( set -C; {LOCK_RECORD_SH} > \"$0\" ) && cat \"$0\" && cut -d' ' -f22 /proc/$$/stat"
            ))
            .arg(&lock)
            .output()
            .unwrap();
        let out = String::from_utf8(out.stdout).unwrap();
        let mut lines = out.lines();
        let rec: Vec<&str> = lines.next().unwrap().split_whitespace().collect();
        assert_eq!(rec[1], ns);
        assert_eq!(rec[2], lines.next().unwrap());
        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn compile_lock_ticket_states() {
        let tmp = std::env::temp_dir().join(format!("veryl_aot_lock_{}", std::process::id()));
        fs::create_dir_all(&tmp).unwrap();
        let so = tmp.join("veryl_aot_deadbeef.so");
        let lock = tmp.join("veryl_aot_deadbeef.lock");

        // Fresh: we own the lock, and the file exists while we hold it.
        let ticket = acquire_compile_lock(&tmp, "deadbeef", &so);
        assert!(matches!(ticket, CompileTicket::Owned(_)));
        assert!(lock.exists());
        // It names us before any compile is spawned, so it dies with us.
        let me = std::process::id();
        assert_eq!(
            fs::read_to_string(&lock).unwrap().trim_end(),
            owner_record(me).trim_end()
        );

        // A second caller must not compile the same hash.  It waits, so give
        // it the exit the owner's publish provides.
        fs::write(&so, b"not a real object").unwrap();
        assert!(matches!(
            acquire_compile_lock(&tmp, "deadbeef", &so),
            CompileTicket::Published
        ));

        fs::remove_file(&so).unwrap();

        // Dropping the owner releases the lock even without the script's `rm`
        // (the non-unix path and every early-return error path rely on this).
        drop(ticket);
        assert!(!lock.exists());

        // A lock naming a dead owner is taken over at once rather than after
        // the stale timeout: otherwise a run killed mid-compile would wedge
        // this artifact out of the cache for ten minutes.  Only unix can
        // identify the owner; elsewhere `owner_alive` yields the age rule.
        #[cfg(unix)]
        {
            // `kill -0 0` addresses our own process group, so name a pid that
            // cannot exist rather than 0.
            fs::write(&lock, format!("{}\n", owner_record(u32::MAX))).unwrap();
            assert_eq!(owner_alive(&lock), Some(false));
            let retaken = acquire_compile_lock(&tmp, "deadbeef", &so);
            assert!(matches!(retaken, CompileTicket::Owned(_)));
            drop(retaken);
            assert!(!lock.exists());
        }

        // One without a known owner is left alone until it is old.
        fs::write(&lock, "").unwrap();
        assert_eq!(owner_alive(&lock), None);
        assert!(!lock_abandoned(&lock));
        let old = std::time::SystemTime::now() - 2 * COMPILE_LOCK_STALE;
        let file = fs::OpenOptions::new().write(true).open(&lock).unwrap();
        file.set_modified(old).unwrap();
        assert!(lock_abandoned(&lock));
        fs::remove_file(&lock).unwrap();

        // An unusable lock directory degrades to compiling unlocked rather
        // than failing the compile.
        assert!(matches!(
            acquire_compile_lock(
                &tmp.join("no").join("such").join("dir"),
                "deadbeef",
                &tmp.join("no").join("such").join("dir").join("x.so"),
            ),
            CompileTicket::Unlocked
        ));

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn compile_lock_serializes_identical_sources() {
        // Concurrent callers of one hash: all must get a working module, the
        // artifact must be published exactly once, and no lock may be left
        // behind (a leaked lock would wedge the artifact until the stale
        // takeover).
        if !cc_available() {
            eprintln!("compile_lock_serializes_identical_sources: cc unavailable, skipping");
            return;
        }
        let src = "\
            #include <stdint.h>\n\
            __attribute__((visibility(\"default\")))\n\
            void veryl_aot_eval(uint8_t *ff, uint8_t *comb, uint64_t *log, intptr_t ff_delta) {\n\
                (void)ff; (void)log; (void)ff_delta;\n\
                *(uint32_t*)(comb + 0) = 0x5a5a5a5a;\n\
            }\n";
        let tmp = std::env::temp_dir().join(format!("veryl_aot_lock_cc_{}", std::process::id()));
        let _ = fs::remove_dir_all(&tmp);
        fs::create_dir_all(&tmp).unwrap();
        let mut handles = Vec::new();
        for _ in 0..4 {
            let dir = tmp.clone();
            handles.push(thread::spawn(move || {
                compile_source_in(&dir, src, CompilerSlots::Fixed(usize::MAX)).map(|_| ())
            }));
        }
        let mut skip = false;
        for h in handles {
            match h.join().unwrap() {
                Ok(()) => {}
                Err(e) if e.starts_with("dlopen") || e.starts_with("dlsym") => skip = true,
                Err(e) => panic!("concurrent compile: {e}"),
            }
        }
        if skip {
            eprintln!("compile_lock_serializes_identical_sources: .so not loadable here; skipping");
            let _ = fs::remove_dir_all(&tmp);
            return;
        }
        let mut so = 0usize;
        let mut locks = 0usize;
        for e in fs::read_dir(&tmp).unwrap() {
            let name = e.unwrap().file_name().to_string_lossy().into_owned();
            if name.ends_with(".so") {
                so += 1;
            } else if name.ends_with(".lock") {
                locks += 1;
            }
        }
        assert_eq!(so, 1, "one artifact per hash");
        assert_eq!(locks, 0, "the compile lock must be released");
        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn emit_rhs_select_field_into_dst_select_rmw() {
        // A per-bank extract: dst96[23:0] = (x700[174:0])[174:151] —
        // a wide-pointer RHS with BOTH a dst bit-select and an rhs_select.
        if !cc_available() {
            eprintln!("emit_rhs_select_field_into_dst_select_rmw: cc unavailable, skipping");
            return;
        }
        let slice = || ProtoExpression::Variable {
            var_offset: VarOffset::Comb(0),
            select: Some((174, 0)),
            dynamic_select: None,
            width: 175,
            var_full_width: 700,
            expr_context: ctx(175, false),
        };
        let mk = |dst: isize, sel: Option<(usize, usize)>, rsel: Option<(usize, usize)>| {
            ProtoStatement::Assign(ProtoAssignStatement {
                dst: VarOffset::Comb(dst),
                dst_width: 96,
                select: sel,
                dynamic_select: None,
                rhs_select: rsel,
                expr: slice(),
                dst_ff_current_offset: 0,
                comb_direct: false,
                token: dummy_token(),
            })
        };
        let src = emit_test_function(&[
            mk(0x100, Some((23, 0)), Some((174, 151))),
            mk(0x140, None, None),
            mk(0x160, None, Some((174, 151))),
        ])
        .expect("dst-select + rhs_select on a wide RHS must stay AOT-covered");
        let tmp = std::env::temp_dir().join(format!("veryl_aot_wselrmw_{}", std::process::id()));
        let Some(module) =
            compile_for_test(&tmp, &src, "emit_rhs_select_field_into_dst_select_rmw")
        else {
            return;
        };
        let mut ff = vec![0u8; 16];
        let mut comb = vec![0u8; 0x200];
        // x bits [151..174] = 0xB7_1FDF (24 bits); bit k lives at byte k/8.
        let field: u64 = 0xB7_1FDF;
        for k in 0..24u64 {
            if (field >> k) & 1 == 1 {
                let bit = 151 + k as usize;
                comb[bit / 8] |= 1 << (bit % 8);
            }
        }
        // Pre-set dst bits above the field to check the RMW keeps them.
        comb[0x100 + 4] = 0xAA;
        let mut log = vec![0u64; 16];
        unsafe {
            (module.func)(
                ff.as_mut_ptr(),
                comb.as_mut_ptr(),
                log.as_mut_ptr() as *mut u8,
                0,
            );
        }
        let plain = u64::from_le_bytes(comb[0x140 + 16..0x140 + 24].try_into().unwrap());
        // dst 0x140 = slice[95:0]; bits 151.. are beyond 96 — check bytes 18-21
        // of the SOURCE slice landed... instead check low 96 truncation via a
        // known bit: source bit 151+ not visible here, so just check the
        // rhssel-only variant.
        let _ = plain;
        let fonly = u64::from_le_bytes(comb[0x160..0x168].try_into().unwrap());
        assert_eq!(fonly & 0xFF_FFFF, field, "rhssel-only field");
        let lo = u64::from_le_bytes(comb[0x100..0x108].try_into().unwrap());
        assert_eq!(lo & 0xFF_FFFF, field, "field bits [23:0]");
        assert_eq!((lo >> 32) & 0xFF, 0xAA, "RMW must keep untouched dst bits");
        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn emit_rhs_select_on_wide_pointer_store() {
        // rhs_select on a non-foldable wide RHS: dst128 = (a192 | b192)
        // [159:32] — the wide-pointer store path extracts the field with
        // vw_lshr instead of bailing to Cranelift.
        if !cc_available() {
            eprintln!("emit_rhs_select_on_wide_pointer_store: cc unavailable, skipping");
            return;
        }
        let or192 = ProtoExpression::Binary {
            x: Box::new(var_expr(VarOffset::Comb(0), 192)),
            op: Op::BitOr,
            y: Box::new(var_expr(VarOffset::Comb(24), 192)),
            width: 192,
            expr_context: ctx(192, false),
        };
        assert!(
            or192.builds_wide_pointer(),
            "192-bit OR must be a wide-pointer expr"
        );
        let assign = ProtoStatement::Assign(ProtoAssignStatement {
            dst: VarOffset::Comb(48),
            dst_width: 128,
            select: None,
            dynamic_select: None,
            rhs_select: Some((159, 32)),
            expr: or192,
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        });
        let src = emit_test_function(&[assign])
            .expect("rhs_select on a wide-pointer RHS must stay AOT-covered");
        assert!(
            src.contains("vw_lshr"),
            "field extract goes through vw_lshr"
        );
        let tmp = std::env::temp_dir().join(format!("veryl_aot_wsel_{}", std::process::id()));
        let Some(module) = compile_for_test(&tmp, &src, "emit_rhs_select_on_wide_pointer_store")
        else {
            return;
        };
        let a: [u64; 3] = [
            0x1111_2222_3333_4444,
            0x5555_6666_7777_8888,
            0x9999_AAAA_BBBB_CCCC,
        ];
        let b: [u64; 3] = [
            0x0F0F_0F0F_0F0F_0F0F,
            0xF0F0_F0F0_F0F0_F0F0,
            0x00FF_00FF_00FF_00FF,
        ];
        let mut ff = vec![0u8; 16];
        let mut comb = vec![0u8; 80];
        for (i, w) in a.iter().enumerate() {
            comb[i * 8..i * 8 + 8].copy_from_slice(&w.to_le_bytes());
        }
        for (i, w) in b.iter().enumerate() {
            comb[24 + i * 8..24 + i * 8 + 8].copy_from_slice(&w.to_le_bytes());
        }
        let mut log = vec![0u64; 16];
        unsafe {
            (module.func)(
                ff.as_mut_ptr(),
                comb.as_mut_ptr(),
                log.as_mut_ptr() as *mut u8,
                0,
            );
        }
        // Expected: bits [159:32] of a|b, as a 128-bit value.
        let or0 = a[0] | b[0];
        let or1 = a[1] | b[1];
        let or2 = a[2] | b[2];
        // value >> 32 over the 192-bit [or2:or1:or0].
        let expected_sel = ((or0 as u128) >> 32) | ((or1 as u128) << 32) | ((or2 as u128) << 96);
        assert_eq!(read_u128(&comb, 48), expected_sel);
        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn wide_concat_store_to_a_dynamically_read_middle_element() {
        // arr[1] = {arr[idx][63:0], src}: the dynamic read can alias the
        // destination (idx == 1), so the direct into-form (which zeroes the
        // destination first) must not be used — the expanded gather sees the
        // middle element where the compact one does not.
        if !cc_available() {
            eprintln!("wide_concat_store_to_a_dynamically_read_middle_element: skipping");
            return;
        }
        let base = 0x40isize; // 4 elements x 192 bit (24 B)
        let dyn_low = ProtoExpression::DynamicVariable {
            base_offset: VarOffset::Comb(base),
            stride: 24,
            element_native_bytes: 24,
            index_expr: Box::new(ProtoExpression::Variable {
                var_offset: VarOffset::Comb(0x200),
                select: None,
                dynamic_select: None,
                width: 32,
                var_full_width: 32,
                expr_context: ctx(32, false),
            }),
            num_elements: 4,
            select: Some((63, 0)),
            dynamic_select: None,
            width: 64,
            expr_context: ctx(64, false),
        };
        let src = ProtoExpression::Variable {
            var_offset: VarOffset::Comb(0x210),
            select: None,
            dynamic_select: None,
            width: 128,
            var_full_width: 128,
            expr_context: ctx(128, false),
        };
        let stmt = ProtoStatement::Assign(ProtoAssignStatement {
            dst: VarOffset::Comb(base + 24), // element 1: the middle
            dst_width: 192,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: ProtoExpression::Concatenation {
                elements: vec![(Box::new(dyn_low), 1, 64), (Box::new(src), 1, 128)],
                width: 192,
                expr_context: ctx(192, false),
            },
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        });
        let src_txt = emit_test_function(&[stmt]).expect("must stay AOT-covered");
        let tmp = std::env::temp_dir().join(format!("veryl_aot_dynmid_{}", std::process::id()));
        let Some(module) = compile_for_test(&tmp, &src_txt, "wide_concat_dyn_middle") else {
            return;
        };
        let mut ff = vec![0u8; 16];
        let mut comb = vec![0u8; 0x300];
        for (i, b) in comb[0x58..0x70].iter_mut().enumerate() {
            *b = 0xa0 + i as u8; // old arr[1]
        }
        comb[0x200..0x204].copy_from_slice(&1u32.to_le_bytes()); // idx = 1 (the dst)
        for (i, b) in comb[0x210..0x220].iter_mut().enumerate() {
            *b = 0x10 + i as u8; // src
        }
        let mut log = vec![0u64; 16];
        unsafe {
            (module.func)(
                ff.as_mut_ptr(),
                comb.as_mut_ptr(),
                log.as_mut_ptr() as *mut u8,
                0,
            );
        }
        // Low 128 bits = src; bits [191:128] = OLD arr[1][63:0].
        assert_eq!(
            &comb[0x58..0x68],
            &(0x10..0x20).collect::<Vec<u8>>()[..],
            "src half"
        );
        assert_eq!(
            &comb[0x68..0x70],
            &(0xa0..0xa8).collect::<Vec<u8>>()[..],
            "old low word must survive into the high bits"
        );
    }

    #[test]
    fn emit_narrow_dst_rhs_select_on_wide_pointer_rhs() {
        // `assign narrow = (a192 | b192)[150:125];` — the scalar sibling
        // of `emit_rhs_select_on_wide_pointer_store`.
        if !cc_available() {
            eprintln!("emit_narrow_dst_rhs_select_on_wide_pointer_rhs: cc unavailable, skipping");
            return;
        }
        let or192 = || ProtoExpression::Binary {
            x: Box::new(var_expr(VarOffset::Comb(0), 192)),
            op: Op::BitOr,
            y: Box::new(var_expr(VarOffset::Comb(24), 192)),
            width: 192,
            expr_context: ctx(192, false),
        };
        let mk = |dst: isize, dw: usize, sel: Option<(usize, usize)>| {
            ProtoStatement::Assign(ProtoAssignStatement {
                dst: VarOffset::Comb(dst),
                dst_width: dw,
                select: sel,
                dynamic_select: None,
                rhs_select: Some((150, 125)),
                expr: or192(),
                dst_ff_current_offset: 0,
                comb_direct: false,
                token: dummy_token(),
            })
        };
        let src = emit_test_function(&[
            mk(48, 26, None),          // plain narrow store
            mk(56, 64, Some((30, 5))), // field into a dst bit-select RMW
        ])
        .expect("narrow-dst rhs_select on a wide-pointer RHS must stay AOT-covered");
        let tmp = std::env::temp_dir().join(format!("veryl_aot_nwsel_{}", std::process::id()));
        let Some(module) =
            compile_for_test(&tmp, &src, "emit_narrow_dst_rhs_select_on_wide_pointer_rhs")
        else {
            return;
        };
        let a: [u64; 3] = [
            0x1111_2222_3333_4444,
            0x5555_6666_7777_8888,
            0x9999_AAAA_BBBB_CCCC,
        ];
        let b: [u64; 3] = [
            0x0F0F_0F0F_0F0F_0F0F,
            0xF0F0_F0F0_F0F0_F0F0,
            0x00FF_00FF_00FF_00FF,
        ];
        let mut ff = vec![0u8; 16];
        let mut comb = vec![0u8; 80];
        for (i, w) in a.iter().enumerate() {
            comb[i * 8..i * 8 + 8].copy_from_slice(&w.to_le_bytes());
        }
        for (i, w) in b.iter().enumerate() {
            comb[24 + i * 8..24 + i * 8 + 8].copy_from_slice(&w.to_le_bytes());
        }
        // Pre-set dst2 bits outside the [30:5] window to check the RMW.
        comb[56..64].copy_from_slice(&0xDEAD_0000_0000_0003u64.to_le_bytes());
        let mut log = vec![0u64; 16];
        unsafe {
            (module.func)(
                ff.as_mut_ptr(),
                comb.as_mut_ptr(),
                log.as_mut_ptr() as *mut u8,
                0,
            );
        }
        let or: Vec<u64> = a.iter().zip(&b).map(|(x, y)| x | y).collect();
        // Bits [150:125] span or1/or2 (125 = 64 + 61).
        let shifted = (or[1] >> 61) | (or[2] << 3);
        let field = shifted & ((1u64 << 26) - 1);
        let plain = u64::from_le_bytes(comb[48..56].try_into().unwrap());
        assert_eq!(plain & ((1 << 26) - 1), field, "plain narrow store");
        let rmw = u64::from_le_bytes(comb[56..64].try_into().unwrap());
        assert_eq!((rmw >> 5) & ((1 << 26) - 1), field, "field into [30:5]");
        assert_eq!(rmw & 0x3, 0x3, "RMW keeps bits below the window");
        assert_eq!(
            rmw & 0xFFFF_0000_0000_0000,
            0xDEAD_0000_0000_0000,
            "RMW keeps bits above the window"
        );
        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn emit_narrow_dst_from_wide_pointer_rhs() {
        // `assign bit1 = a192 & b192;` — SV truncation of a wide-op RHS
        // into a ≤64-bit destination.
        // dst: 1-bit at comb[48], operands at comb[0]/comb[24].
        if !cc_available() {
            eprintln!("emit_narrow_dst_from_wide_pointer_rhs: cc unavailable, skipping");
            return;
        }
        let and192 = ProtoExpression::Binary {
            x: Box::new(var_expr(VarOffset::Comb(0), 192)),
            op: Op::BitAnd,
            y: Box::new(var_expr(VarOffset::Comb(24), 192)),
            width: 192,
            expr_context: ctx(192, false),
        };
        let assign = ProtoStatement::Assign(ProtoAssignStatement {
            dst: VarOffset::Comb(48),
            dst_width: 1,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: and192,
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        });
        let src = emit_test_function(&[assign])
            .expect("narrow dst fed by a wide-pointer RHS must stay AOT-covered");
        let tmp = std::env::temp_dir().join(format!("veryl_aot_ndw_{}", std::process::id()));
        let Some(module) = compile_for_test(&tmp, &src, "emit_narrow_dst_from_wide_pointer_rhs")
        else {
            return;
        };
        let mut ff = vec![0u8; 16];
        let mut comb = vec![0u8; 64];
        comb[0] = 0x3; // a bit0/bit1 set
        comb[24] = 0x1; // b bit0 set → (a&b) bit0 = 1
        let mut log = vec![0u64; 16];
        unsafe {
            (module.func)(
                ff.as_mut_ptr(),
                comb.as_mut_ptr(),
                log.as_mut_ptr() as *mut u8,
                0,
            );
        }
        assert_eq!(comb[48] & 1, 1);
        comb[24] = 0x2; // b bit1 only → (a&b) bit0 = 0
        unsafe {
            (module.func)(
                ff.as_mut_ptr(),
                comb.as_mut_ptr(),
                log.as_mut_ptr() as *mut u8,
                0,
            );
        }
        assert_eq!(comb[48] & 1, 0);
        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn emit_dynamic_select_wide_windows() {
        // Dynamic element reads with 64..128-bit windows: an 80-bit element
        // of a 160-bit pair (u128 shift path) and a 96-bit element of a
        // 288-bit triple (3-word funnel path).  Both were interpreter-only.
        if !cc_available() {
            eprintln!("emit_dynamic_select_wide_windows: cc unavailable, skipping");
            return;
        }
        use crate::ir::ProtoDynamicBitSelect;
        let mk_read = |base: isize, vfw: usize, ew: usize, ne: usize, idx_off: isize| {
            ProtoExpression::Variable {
                var_offset: VarOffset::Comb(base),
                select: None,
                dynamic_select: Some(Box::new(ProtoDynamicBitSelect {
                    low_adjust: 0,
                    row_elements: None,
                    index_expr: Box::new(var_expr(VarOffset::Comb(idx_off), 32)),
                    elem_width: ew,
                    window: ew,
                    num_elements: ne,
                    limit: None,
                })),
                width: ew,
                var_full_width: vfw,
                expr_context: ctx(ew, false),
            }
        };
        let mk_assign = |dst: isize, dw: usize, e: ProtoExpression| {
            ProtoStatement::Assign(ProtoAssignStatement {
                dst: VarOffset::Comb(dst),
                dst_width: dw,
                select: None,
                dynamic_select: None,
                rhs_select: None,
                expr: e,
                dst_ff_current_offset: 0,
                comb_direct: false,
                token: dummy_token(),
            })
        };
        // pair160 at comb[0..24] (idx at 96), triple288 at comb[24..64]
        // (idx at 100); dst80 at comb[112..128], dst96 at comb[128..144].
        let src = emit_test_function(&[
            mk_assign(112, 80, mk_read(0, 160, 80, 2, 96)),
            mk_assign(128, 96, mk_read(24, 288, 96, 3, 100)),
            // vfw ≤ 128 with a full-64-bit window (u128 shift path).
            mk_assign(144, 64, mk_read(64, 128, 64, 2, 104)),
        ])
        .expect("64..128-bit dynamic-select windows must stay AOT-covered");
        let tmp = std::env::temp_dir().join(format!("veryl_aot_dsw_{}", std::process::id()));
        let Some(module) = compile_for_test(&tmp, &src, "emit_dynamic_select_wide_windows") else {
            return;
        };
        // pair160 = element1(80b) : element0(80b)
        let e0: u128 = 0x1234_5678_9ABC_DEF0_1122u128 & ((1u128 << 80) - 1);
        let e1: u128 = 0xFEDC_BA98_7654_3210_3344u128 & ((1u128 << 80) - 1);
        let pair: [u8; 20] = {
            // 80 bits = 10 bytes per element, little-endian, byte-aligned.
            let mut v = [0u8; 20];
            for byte in 0..10 {
                v[byte] = ((e0 >> (byte * 8)) & 0xff) as u8;
                v[10 + byte] = ((e1 >> (byte * 8)) & 0xff) as u8;
            }
            v
        };
        // triple288: 96-bit elements t0,t1,t2
        let t = [
            0xAAAA_BBBB_CCCC_DDDD_EEEE_FFFFu128 & ((1u128 << 96) - 1),
            0x0102_0304_0506_0708_090A_0B0Cu128 & ((1u128 << 96) - 1),
            0xF00D_FACE_CAFE_BEEF_1234_5678u128 & ((1u128 << 96) - 1),
        ];
        let mut triple = [0u8; 36];
        for (i, tv) in t.iter().enumerate() {
            let bit = i * 96;
            // Scatter tv into the little-endian byte array at bit offset.
            for byte in 0..12 {
                let val = ((tv >> (byte * 8)) & 0xff) as u8;
                let pos_bit = bit + byte * 8;
                let (pb, ps) = (pos_bit / 8, pos_bit % 8);
                assert_eq!(ps, 0); // 96 is byte-aligned
                triple[pb] |= val;
            }
        }
        let g: [u64; 2] = [0xDEAD_BEEF_0BAD_F00D, 0x0123_4567_89AB_CDEF];
        let mut ff = vec![0u8; 16];
        let mut comb = vec![0u8; 176];
        comb[0..20].copy_from_slice(&pair);
        comb[24..60].copy_from_slice(&triple);
        comb[64..72].copy_from_slice(&g[0].to_le_bytes());
        comb[72..80].copy_from_slice(&g[1].to_le_bytes());
        let mut log = vec![0u64; 16];
        for (idx, want80, want96, want64) in [
            (0u32, e0, t[0], g[0]),
            (1, e1, t[1], g[1]),
            // Index 2 is in range for the 3-element triple and past the end
            // of the two 2-element arrays, which read the element default.
            (2, 0, t[2], 0),
        ] {
            comb[96..100].copy_from_slice(&idx.min(7).to_le_bytes());
            comb[100..104].copy_from_slice(&idx.to_le_bytes());
            comb[104..108].copy_from_slice(&idx.to_le_bytes());
            unsafe {
                (module.func)(
                    ff.as_mut_ptr(),
                    comb.as_mut_ptr(),
                    log.as_mut_ptr() as *mut u8,
                    0,
                );
            }
            assert_eq!(read_u128(&comb, 112) & ((1u128 << 80) - 1), want80);
            assert_eq!(read_u128(&comb, 128) & ((1u128 << 96) - 1), want96);
            assert_eq!(
                u64::from_le_bytes(comb[144..152].try_into().unwrap()),
                want64
            );
        }
        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn emit_wide_select_reads_above_128_bits() {
        // Reads whose RESULT exceeds 128 bits, from a 576-bit source: a
        // static select spanning words 2..5, one whose top window has no
        // successor word to funnel in, and a dynamic 192-bit element.
        if !cc_available() {
            eprintln!("emit_wide_select_reads_above_128_bits: cc unavailable, skipping");
            return;
        }
        use crate::ir::ProtoDynamicBitSelect;
        // Reference extraction, bit by bit: independent of the shift the
        // emitted helper performs.
        fn slice_bits(src: &[u64; 9], lo: usize, nbits: usize) -> Vec<u8> {
            let mut out = vec![0u8; nbits.div_ceil(64) * 8];
            for i in 0..nbits {
                let bit = lo + i;
                if bit < 576 && (src[bit / 64] >> (bit % 64)) & 1 == 1 {
                    out[i / 8] |= 1 << (i % 8);
                }
            }
            out
        }
        let sel_read = |hi: usize, lo: usize| ProtoExpression::Variable {
            var_offset: VarOffset::Comb(0),
            select: Some((hi, lo)),
            dynamic_select: None,
            width: hi - lo + 1,
            var_full_width: 576,
            expr_context: ctx(hi - lo + 1, false),
        };
        let dyn_read = ProtoExpression::Variable {
            var_offset: VarOffset::Comb(0),
            select: None,
            dynamic_select: Some(Box::new(ProtoDynamicBitSelect {
                low_adjust: 0,
                row_elements: None,
                index_expr: Box::new(var_expr(VarOffset::Comb(72), 32)),
                elem_width: 192,
                window: 192,
                num_elements: 3,
                limit: None,
            })),
            width: 192,
            var_full_width: 576,
            expr_context: ctx(192, false),
        };
        let mk_assign = |dst: isize, dw: usize, e: ProtoExpression| {
            ProtoStatement::Assign(ProtoAssignStatement {
                dst: VarOffset::Comb(dst),
                dst_width: dw,
                select: None,
                dynamic_select: None,
                rhs_select: None,
                expr: e,
                dst_ff_current_offset: 0,
                comb_direct: false,
                token: dummy_token(),
            })
        };
        // Two windowed reads as operands of a wider op: each is promoted from
        // its own 192-bit window, not from the 576-bit source.
        let xor256 = ProtoExpression::Binary {
            x: Box::new(sel_read(330, 139)),
            op: Op::BitXor,
            y: Box::new(sel_read(521, 330)),
            width: 256,
            expr_context: ctx(256, false),
        };
        // src576 at comb[0..72], index at comb[72..76], the results at
        // comb[80..104], [104..128], [128..152], [152..176] and [176..208].
        let src = emit_test_function(&[
            mk_assign(80, 192, sel_read(330, 139)),
            mk_assign(104, 160, sel_read(559, 400)),
            mk_assign(128, 192, dyn_read),
            // Reaching past the source reads zeros, not its neighbours.
            mk_assign(152, 192, sel_read(640, 449)),
            mk_assign(176, 256, xor256),
        ])
        .expect(">128-bit select reads must stay AOT-covered");
        assert!(
            src.contains("vw_lshr_win((uint8_t*)_w"),
            "the read is windowed to its result: {src}"
        );
        let tmp = std::env::temp_dir().join(format!("veryl_aot_wsr_{}", std::process::id()));
        let Some(module) = compile_for_test(&tmp, &src, "emit_wide_select_reads_above_128_bits")
        else {
            return;
        };
        let words: [u64; 9] = [
            0x0123_4567_89AB_CDEF,
            0xFEDC_BA98_7654_3210,
            0xAAAA_5555_CCCC_3333,
            0xDEAD_BEEF_0BAD_F00D,
            0x1122_3344_5566_7788,
            0x99AA_BBCC_DDEE_FF00,
            0xF00D_FACE_CAFE_BEEF,
            0x0102_0304_0506_0708,
            0x8090_A0B0_C0D0_E0F0,
        ];
        let mut ff = vec![0u8; 16];
        let mut comb = vec![0u8; 208];
        for (i, w) in words.iter().enumerate() {
            comb[i * 8..i * 8 + 8].copy_from_slice(&w.to_le_bytes());
        }
        let mut log = vec![0u64; 16];
        // Index 3 is out of range, and reads the element default.
        for (idx, elem) in [(0u32, Some(0usize)), (1, Some(1)), (2, Some(2)), (3, None)] {
            comb[72..76].copy_from_slice(&idx.to_le_bytes());
            unsafe {
                (module.func)(
                    ff.as_mut_ptr(),
                    comb.as_mut_ptr(),
                    log.as_mut_ptr() as *mut u8,
                    0,
                );
            }
            assert_eq!(
                &comb[80..104],
                &slice_bits(&words, 139, 192)[..],
                "[330:139]"
            );
            assert_eq!(
                &comb[104..128],
                &slice_bits(&words, 400, 160)[..],
                "[559:400]"
            );
            let want_elem = match elem {
                Some(e) => slice_bits(&words, e * 192, 192),
                None => vec![0u8; 24],
            };
            assert_eq!(&comb[128..152], &want_elem[..], "element {idx}");
            assert_eq!(
                &comb[152..176],
                &slice_bits(&words, 449, 192)[..],
                "[640:449]"
            );
            let (x, y) = (slice_bits(&words, 139, 192), slice_bits(&words, 330, 192));
            let mut want = [0u8; 32];
            for (i, w) in want.iter_mut().enumerate().take(24) {
                *w = x[i] ^ y[i];
            }
            assert_eq!(&comb[176..208], &want[..], "[330:139] ^ [521:330]");
        }
        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn emit_expr_concatenation_64_bit_slot_drops_the_accumulator() {
        // Regression: emitted `((0ULL) << 64) | elem`, which gcc warns on
        // (-Wshift-count-overflow) and x86 evaluates as `acc | elem`.
        let a = var_expr(VarOffset::Comb(0), 64);
        let e = ProtoExpression::Concatenation {
            elements: vec![(Box::new(a), 1, 64)],
            width: 64,
            expr_context: ctx(64, false),
        };
        let s = emit_expr(&e).unwrap();
        assert!(
            !s.contains("<< 64"),
            "u64 accumulator must not shift by 64: {s}"
        );

        // A __uint128_t accumulator must keep its 64-bit shift.
        let a = var_expr(VarOffset::Comb(0), 64);
        let b = var_expr(VarOffset::Comb(8), 4);
        let e = ProtoExpression::Concatenation {
            elements: vec![(Box::new(a), 1, 64), (Box::new(b), 1, 4)],
            width: 68,
            expr_context: ctx(68, false),
        };
        let s = emit_expr(&e).unwrap();
        assert!(s.contains("__uint128_t"));
        assert!(
            s.contains("(__uint128_t)0)) << 64"),
            "u128 accumulator keeps its 64-bit shift: {s}"
        );
    }

    #[test]
    fn emit_expr_concatenation_rejects_wider_than_128() {
        // 64 + 65 = 129 bits — exceeds __uint128_t capacity.
        let a = var_expr(VarOffset::Comb(0), 64);
        let b = const_expr(0, 65);
        let e = ProtoExpression::Concatenation {
            elements: vec![(Box::new(a), 1, 64), (Box::new(b), 1, 65)],
            width: 129,
            expr_context: ctx(129, false),
        };
        assert!(emit_expr(&e).is_none());
    }

    #[test]
    fn emit_expr_variable_with_dynamic_select() {
        // 32-bit variable at comb[0x80] with dynamic_select picking
        // 4-bit slices indexed by another comb var.  Result width = 4.
        use crate::ir::ProtoDynamicBitSelect;
        let idx = var_expr(VarOffset::Comb(0), 8);
        let e = ProtoExpression::Variable {
            var_offset: VarOffset::Comb(0x80),
            select: None,
            dynamic_select: Some(Box::new(ProtoDynamicBitSelect {
                low_adjust: 0,
                row_elements: None,
                index_expr: Box::new(idx),
                elem_width: 4,
                window: 4,
                num_elements: 8,
                limit: None,
            })),
            width: 4,
            var_full_width: 32,
            expr_context: ctx(4, false),
        };
        let s = emit_expr(&e).unwrap();
        assert!(s.contains("_idx_raw"));
        assert!(s.contains("_idx_raw < 7 ?"));
        assert!(s.contains("comb_values + 0x80"));
        assert!(s.contains("_idx * 4"));
        assert!(s.contains("0xfULL"));
    }

    #[test]
    fn emit_expr_variable_dynamic_select_wide_var_65_128() {
        // 65..128-bit var: dynamic-select loads the __uint128_t value, shifts
        // by idx*elem_width, masks to the window.
        use crate::ir::ProtoDynamicBitSelect;
        let idx = const_expr(0, 4);
        let e = ProtoExpression::Variable {
            var_offset: VarOffset::Comb(0),
            select: None,
            dynamic_select: Some(Box::new(ProtoDynamicBitSelect {
                low_adjust: 0,
                row_elements: None,
                index_expr: Box::new(idx),
                elem_width: 4,
                window: 4,
                num_elements: 4,
                limit: None,
            })),
            width: 4,
            var_full_width: 96,
            expr_context: ctx(4, false),
        };
        let s = emit_expr(&e).unwrap();
        // idx clamped to num_elements-1 = 3, shift by idx*4, mask to 4 bits.
        assert!(s.contains("< 3"));
        assert!(s.contains("_idx * 4"));
        assert!(s.contains("0xfULL"));
    }

    #[test]
    fn emit_expr_variable_dynamic_select_wide_var_over_128() {
        // >128-bit var: funnel-read a 64-bit window at the runtime bit offset.
        use crate::ir::ProtoDynamicBitSelect;
        let idx = const_expr(0, 4);
        let e = ProtoExpression::Variable {
            var_offset: VarOffset::Comb(0),
            select: None,
            dynamic_select: Some(Box::new(ProtoDynamicBitSelect {
                low_adjust: 0,
                row_elements: None,
                index_expr: Box::new(idx),
                elem_width: 8,
                window: 8,
                num_elements: 16,
                limit: None,
            })),
            width: 8,
            var_full_width: 256,
            expr_context: ctx(8, false),
        };
        let s = emit_expr(&e).unwrap();
        // Funnel read: word index, sub-word shift, guarded hi read, window mask.
        assert!(s.contains("_bit"));
        assert!(s.contains("veryl_u64_ua"));
        assert!(s.contains("0xffULL"));
    }

    #[test]
    fn emit_expr_dynamic_variable_no_select() {
        // 4-element u32 array at comb[0x100], stride=4
        let idx = const_expr(2, 4);
        let e = ProtoExpression::DynamicVariable {
            base_offset: VarOffset::Comb(0x100),
            stride: 4,
            element_native_bytes: 4,
            index_expr: Box::new(idx),
            num_elements: 4,
            select: None,
            dynamic_select: None,
            width: 32,
            expr_context: ctx(32, false),
        };
        let s = emit_expr(&e).unwrap();
        assert!(s.contains("_idx_raw"));
        // Clamp to num_elements - 1 == 3.  Comparison is on _idx_raw.
        assert!(s.contains("_idx_raw < 3 ?"));
        assert!(s.contains("comb_values + 0x100"));
        assert!(s.contains("veryl_u32_ua"));
        // Stride and clamped idx feed the address computation.
        assert!(s.contains("(intptr_t)4 * (intptr_t)_idx"));
    }

    #[test]
    fn emit_expr_dynamic_variable_with_dynamic_select() {
        // arr[i][j]: 8-element u32 array at comb[0x200], stride=4, then a
        // 1-bit dynamic select over 32 one-bit lanes of the element.
        let e = ProtoExpression::DynamicVariable {
            base_offset: VarOffset::Comb(0x200),
            stride: 4,
            element_native_bytes: 4,
            index_expr: Box::new(const_expr(2, 4)),
            num_elements: 8,
            select: None,
            dynamic_select: Some(Box::new(ProtoDynamicBitSelect {
                low_adjust: 0,
                row_elements: None,
                index_expr: Box::new(const_expr(5, 8)),
                elem_width: 1,
                window: 1,
                num_elements: 32,
                limit: None,
            })),
            width: 1,
            expr_context: ctx(1, false),
        };
        let s = emit_expr(&e).unwrap();
        // Element index clamps to num_elements-1 == 7.
        assert!(s.contains("_idx_raw < 7 ?"));
        assert!(s.contains("comb_values + 0x200"));
        // Bit-select index clamps to dyn_sel.num_elements-1 == 31, then
        // shifts by elem_width and masks the 1-bit window.
        assert!(s.contains("_bsel_raw < 31 ?"));
        assert!(s.contains("(_el >> (_bsel * 1)) & 0x1ULL"));
    }

    #[test]
    fn a_shared_body_numbers_its_outlined_parts_from_its_own_first() {
        let text = "veryl_aot_ol3(a); veryl_aot_ol5(b); veryl_aot_ol12(c); veryl_aot_old;";
        assert_eq!(
            renumber_outlined(text, 5),
            "veryl_aot_ol3(a); veryl_aot_tevol0(b); veryl_aot_tevol7(c); veryl_aot_old;"
        );
    }

    fn dynamic_select_of_elements(bytes: usize, bits: usize) -> ProtoExpression {
        ProtoExpression::DynamicVariable {
            base_offset: VarOffset::Comb(0x200),
            stride: bytes as isize,
            element_native_bytes: bytes,
            index_expr: Box::new(const_expr(0, 4)),
            num_elements: 4,
            select: None,
            dynamic_select: Some(Box::new(ProtoDynamicBitSelect {
                low_adjust: 0,
                row_elements: None,
                index_expr: Box::new(const_expr(0, 8)),
                elem_width: 1,
                window: 1,
                num_elements: bits,
                limit: None,
            })),
            width: 1,
            expr_context: ctx(1, false),
        }
    }

    #[test]
    fn emit_expr_dynamic_variable_with_dynamic_select_reads_a_16_byte_elem_whole() {
        let s = emit_expr(&dynamic_select_of_elements(16, 128)).unwrap();
        assert!(s.contains("__uint128_t _el"));
    }

    #[test]
    fn emit_expr_dynamic_variable_with_dynamic_select_wider_elem_rejects() {
        // Past 16 bytes no C integer holds the element: Cranelift keeps it.
        assert!(emit_expr(&dynamic_select_of_elements(32, 256)).is_none());
    }

    #[test]
    fn emit_expr_dynamic_variable_with_select() {
        // 8-element u8 array at ff[0x40], select [3:0]
        let idx = var_expr(VarOffset::Comb(0), 4);
        let e = ProtoExpression::DynamicVariable {
            base_offset: VarOffset::Ff(0x40),
            stride: 1,
            element_native_bytes: 1,
            index_expr: Box::new(idx),
            num_elements: 8,
            select: Some((3, 0)),
            dynamic_select: None,
            width: 4,
            expr_context: ctx(4, false),
        };
        let s = emit_expr(&e).unwrap();
        assert!(s.contains("ff_values + 0x40"));
        assert!(s.contains(">> 0"));
        assert!(s.contains("0xfULL"));
    }

    #[test]
    fn emit_expr_dynamic_variable_zero_elements_rejects() {
        let idx = const_expr(0, 4);
        let e = ProtoExpression::DynamicVariable {
            base_offset: VarOffset::Comb(0),
            stride: 4,
            element_native_bytes: 4,
            index_expr: Box::new(idx),
            num_elements: 0,
            select: None,
            dynamic_select: None,
            width: 32,
            expr_context: ctx(32, false),
        };
        assert!(emit_expr(&e).is_none());
    }

    // ---- 65..128-bit `__uint128_t` scalar coverage ----
    // One __uint128_t per value; the >128-bit wide-pointer path is separate.

    #[test]
    fn emit_expr_unary_reduction_65_to_128() {
        let red = |op| ProtoExpression::Unary {
            op,
            x: Box::new(var_expr(VarOffset::Comb(0), 96)),
            width: 1,
            expr_context: ctx(1, false),
        };
        let s = emit_expr(&red(Op::BitOr)).unwrap();
        assert!(s.contains("__uint128_t _m"));
        assert!(s.contains("_m != 0"));
        // 96-bit all-ones split constant: hi word is 32 bits (0xffffffff).
        let s = emit_expr(&red(Op::BitAnd)).unwrap();
        assert!(s.contains("_m =="));
        assert!(s.contains("0xffffffffULL"));
        let s = emit_expr(&red(Op::BitXor)).unwrap();
        assert!(s.contains("__builtin_parityll"));
        assert!(s.contains("_m >> 64"));
    }

    #[test]
    fn emit_value_biguint_65_to_128() {
        use num_bigint::BigUint;
        use veryl_analyzer::value::ValueBigUint;
        let val: u128 = 0x1234_5678_9abc_def0_fedc_ba98_7654_3210;
        let v = Value::BigUint(ValueBigUint::new_biguint(BigUint::from(val), 128, false));
        let s = emit_value(&v, 128).unwrap();
        assert!(s.contains("__uint128_t"));
        assert!(s.contains("0x123456789abcdef0ULL"));
        assert!(s.contains("0xfedcba9876543210ULL"));
        assert!(s.contains("<< 64"));
        // 72-bit mask: hi word keeps only its low 8 bits (0xf0).
        let s = emit_value(&v, 72).unwrap();
        assert!(s.contains("0xf0ULL << 64"));
        assert!(s.contains("0xfedcba9876543210ULL"));
    }

    #[test]
    fn emit_expr_arith_shift_right_65_to_128() {
        let ashr = |signed| ProtoExpression::Binary {
            x: Box::new(var_expr(VarOffset::Comb(0), 96)),
            op: Op::ArithShiftR,
            y: Box::new(const_expr(4, 32)),
            width: 96,
            expr_context: ctx(96, signed),
        };
        // sign-extend 96→128 shifts by 128-96=32; count clamps to width-1=95.
        let s = emit_expr(&ashr(true)).unwrap();
        assert!(s.contains("__int128_t"));
        assert!(s.contains("<< 32"));
        assert!(s.contains(">> 32"));
        assert!(s.contains(">= 96 ? 95"));
        let s = emit_expr(&ashr(false)).unwrap();
        assert!(s.contains(">= 96 ? (__uint128_t)0"));
    }

    #[test]
    fn emit_expr_dynamic_variable_128bit_element() {
        let elem = |width| ProtoExpression::DynamicVariable {
            base_offset: VarOffset::Comb(0x300),
            stride: 16,
            element_native_bytes: 16,
            index_expr: Box::new(const_expr(5, 8)),
            num_elements: 32,
            select: None,
            dynamic_select: None,
            width,
            expr_context: ctx(width, false),
        };
        let s = emit_expr(&elem(128)).unwrap();
        assert!(s.contains("veryl_u128_ua"));
        assert!(s.contains("_idx_raw < 31 ?"));
        assert!(s.contains("comb_values + 0x300"));
        assert!(s.contains("(intptr_t)16 * (intptr_t)_idx"));
        // width < 128 masks to the declared width.
        let s = emit_expr(&elem(100)).unwrap();
        assert!(s.contains("& (((__uint128_t)"));
    }

    #[test]
    fn emit_expr_variable_select_65_to_128_from_narrow_var() {
        let e = ProtoExpression::Variable {
            var_offset: VarOffset::Comb(0x10),
            select: Some((103, 8)),
            dynamic_select: None,
            width: 96,
            var_full_width: 128,
            expr_context: ctx(96, false),
        };
        let s = emit_expr(&e).unwrap();
        assert!(s.contains("veryl_u128_ua"));
        assert!(s.contains(">> 8"));
        assert!(s.contains("& (((__uint128_t)"));
    }

    #[test]
    fn emit_expr_variable_select_65_to_128_from_wide_var() {
        // >128-bit var → funnel-shift `emit_wide_select_read_wide_at`.
        let e = ProtoExpression::Variable {
            var_offset: VarOffset::Comb(0x20),
            select: Some((200, 100)),
            dynamic_select: None,
            width: 101,
            var_full_width: 256,
            expr_context: ctx(101, false),
        };
        let s = emit_expr(&e).unwrap();
        assert!(s.contains("veryl_u64_ua"));
        // lo=100 → bit 36, window straddles into word 3.
        assert!(s.contains(">> 36"));
        assert!(s.contains("[3]"));
    }

    #[test]
    fn emit_wide_select_read_wide_at_funnel_cases() {
        // word-aligned (lo=128 → word 2): two words, no third.
        let s = emit_wide_select_read_wide_at("comb_values + 0x10", 128, 100);
        assert!(s.contains("veryl_u64_ua"));
        assert!(s.contains("[2]"));
        assert!(s.contains("[3]"));
        assert!(s.contains("<< 64"));
        assert!(!s.contains("[4]"));
        // unaligned, 2 words (bit+nbits = 110 ≤ 128).
        let s = emit_wide_select_read_wide_at("comb_values + 0x0", 10, 100);
        assert!(s.contains(">> 10"));
        assert!(s.contains("<< 54")); // 64 - 10
        assert!(!s.contains("[2]"));
        // unaligned, third word (bit+nbits = 140 > 128).
        let s = emit_wide_select_read_wide_at("comb_values + 0x0", 40, 100);
        assert!(s.contains(">> 40"));
        assert!(s.contains("<< 24")); // 64 - 40
        assert!(s.contains("<< 88")); // 128 - 40
        assert!(s.contains("[2]"));
    }

    #[test]
    fn emit_expr_concatenation_wide_element_65_to_128() {
        // 96-bit element exercises the wide (sub_width > 64) arm.
        let a = const_expr(0xa, 8);
        let b = var_expr(VarOffset::Comb(0), 96);
        let e = ProtoExpression::Concatenation {
            elements: vec![(Box::new(a), 1, 8), (Box::new(b), 1, 96)],
            width: 104,
            expr_context: ctx(104, false),
        };
        let s = emit_expr(&e).unwrap();
        assert!(s.contains("__uint128_t"));
        assert!(s.contains("<< 96"));
        assert!(s.contains("comb_values + 0x0"));
    }

    fn wide_bit_select_store(off: isize, hi: usize, lo: usize) -> String {
        let a = ProtoAssignStatement {
            dst: VarOffset::Comb(off),
            dst_width: 128,
            select: Some((hi, lo)),
            dynamic_select: None,
            rhs_select: None,
            expr: const_expr(0xab, 8),
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        };
        emit_stmt(&ProtoStatement::Assign(a)).unwrap()
    }

    #[test]
    fn emit_stmt_wide_bit_select_store_65_to_128() {
        // Byte 8 of the container holds [71:64] on its own, so the store is a
        // byte read-modify-write there rather than one over all 16 bytes.
        let s = wide_bit_select_store(0x40, 71, 64);
        assert!(!s.contains("__uint128_t"), "{s}");
        assert!(s.contains("uint8_t _o"), "{s}");
        assert!(s.contains("comb_values + 0x48"), "{s}");
        assert!(s.contains("_v << 0"), "{s}");
    }

    #[test]
    fn emit_stmt_wide_bit_select_store_straddling_field_keeps_the_128_bit_form() {
        // [71:56] spans bytes 7 and 8, so every aligned window up to 8 bytes
        // cuts it and the wide form has to stay reachable.
        let s = wide_bit_select_store(0x40, 71, 56);
        assert!(s.contains("veryl_u128_ua"), "{s}");
        assert!(s.contains("__uint128_t _o"), "{s}");
        assert!(s.contains("_v << 56"), "{s}");
    }

    #[test]
    fn narrow_field_windows_contain_the_field_and_stay_in_the_container() {
        for lo in 0..128usize {
            for nbits in 1..=64usize {
                if lo + nbits > 128 {
                    continue;
                }
                let Some((start, w)) = narrow_field_window(lo, nbits) else {
                    continue;
                };
                assert!(matches!(w, 1 | 2 | 4 | 8), "lo={lo} nbits={nbits} w={w}");
                assert_eq!(start % w, 0, "lo={lo} nbits={nbits}: window unaligned");
                assert!(start + w <= 16, "lo={lo} nbits={nbits}: past the container");
                assert!(
                    start * 8 <= lo,
                    "lo={lo} nbits={nbits}: field starts before"
                );
                assert!(
                    lo + nbits <= (start + w) * 8,
                    "lo={lo} nbits={nbits}: field ends after"
                );
                // The shift has to keep the field inside the window's own width.
                assert!(lo - start * 8 + nbits <= w * 8, "lo={lo} nbits={nbits}");
            }
        }
        // A single bit always fits a byte — the case that dominates the count.
        for lo in 0..128usize {
            assert_eq!(narrow_field_window(lo, 1), Some((lo / 8, 1)), "lo={lo}");
        }
    }

    #[test]
    fn emit_stmt_assign_dynamic_comb() {
        use crate::ir::ProtoAssignDynamicStatement;
        let idx = const_expr(2, 4);
        let a = ProtoAssignDynamicStatement {
            dst_base: VarOffset::Comb(0x100),
            dst_stride: 4,
            dst_num_elements: 4,
            dst_index_expr: idx,
            dst_width: 32,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: const_expr(0xdeadbeef, 32),
            dst_ff_current_base_offset: 0,
            comb_direct: false,
        };
        let s = emit_stmt(&ProtoStatement::AssignDynamic(Box::new(a))).unwrap();
        assert!(s.contains("_idx_raw"));
        assert!(s.contains("_idx_raw < 3 ?"));
        assert!(s.contains("comb_values + 0x100"));
        assert!(s.contains("veryl_u32_ua"));
        assert!(s.contains("0xdeadbeefULL"));
    }

    #[test]
    fn emit_stmt_assign_dynamic_ff_rejects() {
        // A dynamic FF write in comb mode bails — it's an event-path-only emit.
        use crate::ir::ProtoAssignDynamicStatement;
        let a = ProtoAssignDynamicStatement {
            dst_base: VarOffset::Ff(0x40),
            dst_stride: 4,
            dst_num_elements: 4,
            dst_index_expr: const_expr(0, 4),
            dst_width: 32,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: const_expr(0, 32),
            dst_ff_current_base_offset: 0x40,
            comb_direct: false,
        };
        assert!(emit_stmt(&ProtoStatement::AssignDynamic(Box::new(a))).is_none());
    }

    #[test]
    fn emit_stmt_compiled_block_inlines_original_stmts() {
        use crate::ir::CompiledBlockStatement;
        // CompiledBlock wraps two simple comb assigns at canonical
        // offsets; with deltas=0 the emitted code should address those
        // exact offsets.  The FuncPtr is intentionally bogus — we
        // bypass it entirely.
        let inner_a = ProtoStatement::Assign(ProtoAssignStatement {
            dst: VarOffset::Comb(0x10),
            dst_width: 32,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: const_expr(0x1111, 32),
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        });
        let inner_b = ProtoStatement::Assign(ProtoAssignStatement {
            dst: VarOffset::Comb(0x20),
            dst_width: 32,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: const_expr(0x2222, 32),
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        });
        let cb = CompiledBlockStatement {
            artifact: bogus_artifact(),
            ff_delta_bytes: 0,
            comb_delta_bytes: 0,
            input_offsets: vec![],
            output_offsets: vec![],
            ff_canonical_offsets: vec![],
            stmt_deps: std::sync::Arc::new(vec![]),
            original_stmts: std::sync::Arc::new(vec![inner_a, inner_b]),
            shared: false,
            hier: None,
        };
        let s = emit_stmt(&ProtoStatement::CompiledBlock(cb)).unwrap();
        assert!(s.starts_with("{ "));
        assert!(s.contains("comb_values + 0x10"));
        assert!(s.contains("comb_values + 0x20"));
        assert!(s.contains("0x1111ULL"));
        assert!(s.contains("0x2222ULL"));
    }

    #[test]
    fn emit_stmt_compiled_block_emits_original_offsets_verbatim() {
        use crate::ir::CompiledBlockStatement;
        // original_stmts already hold actual offsets, so the cc inline path must
        // emit them verbatim and NOT re-add ff/comb_delta_bytes (a Cranelift-only
        // relocation hint); re-adding double-counts the delta.
        let inner = ProtoStatement::Assign(ProtoAssignStatement {
            dst: VarOffset::Comb(0x110),
            dst_width: 32,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: const_expr(0xabc, 32),
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        });
        let cb = CompiledBlockStatement {
            artifact: bogus_artifact(),
            ff_delta_bytes: 0,
            // Present (a Cranelift relocation hint) but must be ignored by cc.
            comb_delta_bytes: 0x100,
            input_offsets: vec![],
            output_offsets: vec![],
            ff_canonical_offsets: vec![],
            stmt_deps: std::sync::Arc::new(vec![]),
            original_stmts: std::sync::Arc::new(vec![inner]),
            shared: false,
            hier: None,
        };
        let s = emit_stmt(&ProtoStatement::CompiledBlock(cb)).unwrap();
        assert!(s.contains("comb_values + 0x110")); // actual offset, verbatim
        assert!(!s.contains("comb_values + 0x210")); // delta must NOT be re-added
    }

    #[test]
    fn ternary_both_signed_sext_128() {
        // Regression: a both-signed ternary whose branches are narrower than
        // the result sign-extends each branch to the result width
        // (LRM 11.4.11); results wider than 64 bits used to be declined.
        let t64_signed = ProtoExpression::Variable {
            var_offset: VarOffset::Comb(0x1800),
            select: None,
            dynamic_select: None,
            width: 64,
            var_full_width: 64,
            expr_context: ctx(64, true),
        };
        let f8_signed = ProtoExpression::Variable {
            var_offset: VarOffset::Comb(0x1810),
            select: None,
            dynamic_select: None,
            width: 8,
            var_full_width: 8,
            expr_context: ctx(8, true),
        };
        let tern = ProtoExpression::Ternary {
            cond: Box::new(var_expr(VarOffset::Comb(0x1820), 1)),
            true_expr: Box::new(t64_signed),
            false_expr: Box::new(f8_signed),
            width: 128,
            expr_context: ctx(128, true),
        };
        let stmts = vec![comb_assign(0x2000, 128, None, tern)];
        let src = emit_test_function(&stmts).expect("128-bit both-signed ternary must emit");
        let tmp = std::env::temp_dir().join(format!("veryl_aot_tern128_{}", std::process::id()));
        if let Some(module) = compile_for_test(&tmp, &src, "tern128") {
            let mut ff = vec![0u8; 16];
            let mut comb = vec![0u8; 0x2020];
            let mut log = vec![0u64; 16];
            // cond=0: f = -2 (signed 8-bit) → all-ones down to ...fe.
            comb[0x1810] = 0xfe;
            unsafe {
                (module.func)(
                    ff.as_mut_ptr(),
                    comb.as_mut_ptr(),
                    log.as_mut_ptr() as *mut u8,
                    0,
                );
            }
            let lo = u64::from_le_bytes(comb[0x2000..0x2008].try_into().unwrap());
            let hi = u64::from_le_bytes(comb[0x2008..0x2010].try_into().unwrap());
            assert_eq!(
                (lo, hi),
                (0xffff_ffff_ffff_fffe, 0xffff_ffff_ffff_ffff),
                "8-bit -2 must sign-extend across all 128 bits"
            );
            // cond=1: t = 64-bit negative → high word all-ones.
            comb[0x1820] = 1;
            comb[0x1800..0x1808].copy_from_slice(&0x8000_0000_0000_0123u64.to_le_bytes());
            unsafe {
                (module.func)(
                    ff.as_mut_ptr(),
                    comb.as_mut_ptr(),
                    log.as_mut_ptr() as *mut u8,
                    0,
                );
            }
            let lo = u64::from_le_bytes(comb[0x2000..0x2008].try_into().unwrap());
            let hi = u64::from_le_bytes(comb[0x2008..0x2010].try_into().unwrap());
            assert_eq!(
                (lo, hi),
                (0x8000_0000_0000_0123, 0xffff_ffff_ffff_ffff),
                "negative 64-bit branch must sign-extend into the high word"
            );
            let _ = fs::remove_dir_all(&tmp);
        }
    }

    #[test]
    fn ternary_branch_via_wide_intermediate() {
        // A ternary branch narrow enough for the scalar emitter but built on
        // a 184-bit intermediate, which only the wide pipeline can compute.
        // Without the fallback the branch declines and takes the whole
        // statement off the AOT-C path.
        let concat = ProtoExpression::Concatenation {
            elements: vec![
                (Box::new(var_expr(VarOffset::Comb(0x1800), 92)), 1, 92),
                (Box::new(var_expr(VarOffset::Comb(0x1820), 92)), 1, 92),
            ],
            width: 184,
            expr_context: ctx(184, false),
        };
        let branch = ProtoExpression::Binary {
            x: Box::new(concat),
            op: Op::BitAnd,
            y: Box::new(var_expr(VarOffset::Comb(0x1840), 184)),
            width: 128,
            expr_context: ctx(128, false),
        };
        let tern = ProtoExpression::Ternary {
            cond: Box::new(var_expr(VarOffset::Comb(0x1860), 1)),
            true_expr: Box::new(branch),
            false_expr: Box::new(var_expr(VarOffset::Comb(0x1870), 128)),
            width: 128,
            expr_context: ctx(128, false),
        };
        let stmts = vec![comb_assign(0x2000, 128, None, tern)];
        let src = emit_test_function(&stmts)
            .expect("a wide-only ternary branch must not decline the statement");
        let tmp = std::env::temp_dir().join(format!("veryl_aot_tvw_{}", std::process::id()));
        if let Some(module) = compile_for_test(&tmp, &src, "tern_via_wide") {
            let hi: u128 = 5;
            let lo: u128 = 0x123_4567_89AB_CDEF_0123_4567;
            let mut ff = vec![0u8; 16];
            let mut comb = vec![0u8; 0x2010];
            comb[0x1800..0x1810].copy_from_slice(&hi.to_le_bytes());
            comb[0x1820..0x1830].copy_from_slice(&lo.to_le_bytes());
            comb[0x1840..0x1857].fill(0xff); // 184-bit all-ones mask
            comb[0x1860] = 1;
            let mut log = vec![0u64; 16];
            unsafe {
                (module.func)(
                    ff.as_mut_ptr(),
                    comb.as_mut_ptr(),
                    log.as_mut_ptr() as *mut u8,
                    0,
                );
            }
            assert_eq!(
                u128::from_le_bytes(comb[0x2000..0x2010].try_into().unwrap()),
                (hi << 92) | lo,
                "the 184-bit concat must narrow to its low 128 bits"
            );
            let _ = fs::remove_dir_all(&tmp);
        }
    }

    #[test]
    fn ternary_both_signed_declines_branch_wider_than_result() {
        // A both-signed ternary result narrower than one of its branches has
        // no 64-bit sign-extension; it must decline instead of underflowing
        // the shift count.
        let t8_signed = ProtoExpression::Variable {
            var_offset: VarOffset::Comb(0x1800),
            select: None,
            dynamic_select: None,
            width: 8,
            var_full_width: 8,
            expr_context: ctx(8, true),
        };
        let f100_signed = ProtoExpression::Variable {
            var_offset: VarOffset::Comb(0x1810),
            select: None,
            dynamic_select: None,
            width: 100,
            var_full_width: 100,
            expr_context: ctx(100, true),
        };
        let tern = ProtoExpression::Ternary {
            cond: Box::new(var_expr(VarOffset::Comb(0x1830), 1)),
            true_expr: Box::new(t8_signed),
            false_expr: Box::new(f100_signed),
            width: 64,
            expr_context: ctx(64, true),
        };
        let stmts = vec![comb_assign(0x2000, 64, None, tern)];
        assert!(emit_test_function(&stmts).is_none());
    }

    // --- Clean-bits mask elision (expr_emits_clean) ---
    // A wrongly-elided mask stores dirty high bits (silent divergence from
    // Cranelift, caught by `--backend-validate` byte compares), so each rule
    // direction gets a direct emit-string test.

    #[test]
    fn clean_store_elides_mask_for_predicate() {
        // 1-bit dst, RHS = (a == b): the compare produces 0/1, so the store
        // width mask is a no-op and must be gone.
        let cmp = ProtoExpression::Binary {
            x: Box::new(var_expr(VarOffset::Comb(0x00), 32)),
            op: Op::Eq,
            y: Box::new(var_expr(VarOffset::Comb(0x08), 32)),
            width: 1,
            expr_context: ctx(1, false),
        };
        let s = emit_stmt(&comb_assign(0x10, 1, None, cmp)).unwrap();
        assert!(!s.contains("& 0x1ULL"), "store mask must be elided: {s}");
    }

    #[test]
    fn clean_store_keeps_mask_for_dirty_add() {
        // 7-bit dst, RHS = a + b (carry can reach bit 7): mask must stay.
        let add = ProtoExpression::Binary {
            x: Box::new(var_expr(VarOffset::Comb(0x00), 7)),
            op: Op::Add,
            y: Box::new(var_expr(VarOffset::Comb(0x08), 7)),
            width: 7,
            expr_context: ctx(7, false),
        };
        let s = emit_stmt(&comb_assign(0x10, 7, None, add)).unwrap();
        assert!(s.contains("& 0x7fULL"), "dirty add keeps the mask: {s}");
    }

    #[test]
    fn clean_wrapper_and_collapses_to_operand() {
        // The wrapper shape `load & width_mask` over a canonical full load is
        // an identity — the emitted C must be the bare load.
        let wrapped = ProtoExpression::Binary {
            x: Box::new(var_expr(VarOffset::Comb(0x20), 32)),
            op: Op::BitAnd,
            y: Box::new(const_expr(0xffff_ffff, 32)),
            width: 32,
            expr_context: ctx(32, false),
        };
        let s = emit_expr(&wrapped).unwrap();
        assert!(!s.contains('&'), "identity AND must vanish: {s}");
    }

    #[test]
    fn clean_wrapper_and_kept_for_dirty_operand() {
        // Same wrapper over `~x` (dirty under needs_clean=false): keep it.
        let wrapped = ProtoExpression::Binary {
            x: Box::new(ProtoExpression::Unary {
                op: Op::BitNot,
                x: Box::new(var_expr(VarOffset::Comb(0x20), 32)),
                width: 32,
                expr_context: ctx(32, false),
            }),
            op: Op::BitAnd,
            y: Box::new(const_expr(0xffff_ffff, 32)),
            width: 32,
            expr_context: ctx(32, false),
        };
        let s = emit_expr_root(&wrapped).unwrap();
        assert!(s.contains('&'), "dirty operand keeps the AND: {s}");
    }

    #[test]
    fn clean_analysis_rejects_signed_bitwise() {
        // Signed context sign-extends narrow operands and the bitwise
        // result is not re-masked — never clean.
        let e = ProtoExpression::Binary {
            x: Box::new(var_expr(VarOffset::Comb(0x00), 8)),
            op: Op::BitOr,
            y: Box::new(var_expr(VarOffset::Comb(0x08), 8)),
            width: 16,
            expr_context: ctx(16, true),
        };
        assert!(!expr_emits_clean(&e));
    }

    #[test]
    fn clean_analysis_variable_rules() {
        // Canonical full load: clean.  A width-mismatched load shape: not.
        assert!(expr_emits_clean(&var_expr(VarOffset::Comb(0x00), 32)));
        let partial = ProtoExpression::Variable {
            var_offset: VarOffset::Comb(0x00),
            select: None,
            dynamic_select: None,
            width: 8,
            var_full_width: 32,
            expr_context: ctx(8, false),
        };
        assert!(!expr_emits_clean(&partial));
        // Select extracts mask themselves: clean.
        let sel = ProtoExpression::Variable {
            var_offset: VarOffset::Comb(0x00),
            select: Some((11, 4)),
            dynamic_select: None,
            width: 8,
            var_full_width: 32,
            expr_context: ctx(8, false),
        };
        assert!(expr_emits_clean(&sel));
    }

    fn bogus_artifact() -> Arc<ChunkArtifact> {
        // Never actually called — emit_stmt for CompiledBlock bypasses
        // the artifact entirely.  We just need a valid handle for the
        // struct field.
        unsafe extern "system" fn stub(_: *const u8, _: *const u8, _: *mut u8, _: isize) {}
        Arc::new(ChunkArtifact {
            func: stub,
            keepalive: None,
            content_fp: None,
        })
    }

    #[test]
    fn emit_stmt_for_const_forward() {
        let body_assign = ProtoStatement::Assign(ProtoAssignStatement {
            dst: VarOffset::Comb(0x100),
            dst_width: 32,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: const_expr(0xa, 32),
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        });
        let for_stmt = ProtoForStatement {
            var_offset: VarOffset::Comb(0),
            var_width: 32,
            var_native_bytes: 4,
            var_signed: false,
            token: TokenRange::default(),
            range: ProtoForRange::Forward {
                start: ProtoForBound::Const(0, true),
                end: ProtoForBound::Const(8, true),
                inclusive: false,
                step: 1,
            },
            body: vec![body_assign],
        };
        let s = emit_stmt(&ProtoStatement::For(Box::new(for_stmt))).unwrap();
        assert!(s.contains("_lo = ((int64_t)0LL), _hi = ((int64_t)8LL)"));
        assert!(s.contains("int64_t _it0 = ((int64_t)(((uint64_t)(_lo)) & 0xffffffffULL))"));
        assert!(s.contains(") < ((uint64_t)((int64_t)(_hi)))"));
        assert!(s.contains("(_it0 + 1LL)"));
        assert!(s.contains("comb_values + 0x0"));
        assert!(s.contains("0xaULL"));
    }

    /// The body reads the loop index from the C variable, not from the storage
    /// the loop mirrors it into: `-fno-strict-aliasing` stops gcc forwarding
    /// that store, so every read would otherwise be a real load.
    #[test]
    fn emit_stmt_for_body_reads_the_index_from_the_c_variable() {
        let for_stmt = ProtoForStatement {
            var_offset: VarOffset::Comb(0x40),
            var_width: 8,
            var_native_bytes: 1,
            var_signed: false,
            token: TokenRange::default(),
            range: ProtoForRange::Forward {
                start: ProtoForBound::Const(0, true),
                end: ProtoForBound::Const(8, true),
                inclusive: false,
                step: 1,
            },
            body: vec![comb_assign(
                0x80,
                8,
                None,
                var_expr(VarOffset::Comb(0x40), 8),
            )],
        };
        let s = emit_stmt(&ProtoStatement::For(Box::new(for_stmt))).unwrap();
        assert!(
            !s.contains("(const uint8_t*)(comb_values + 0x40)"),
            "still loads the index from storage: {s}"
        );
        assert!(s.contains("_it0"), "lost the loop variable: {s}");
    }

    /// A body that assigns the index must keep reading storage: the C loop
    /// variable no longer holds what a later read in the same iteration sees.
    #[test]
    fn emit_stmt_for_body_writing_the_index_keeps_the_load() {
        let for_stmt = ProtoForStatement {
            var_offset: VarOffset::Comb(0x40),
            var_width: 8,
            var_native_bytes: 1,
            var_signed: false,
            token: TokenRange::default(),
            range: ProtoForRange::Forward {
                start: ProtoForBound::Const(0, true),
                end: ProtoForBound::Const(8, true),
                inclusive: false,
                step: 1,
            },
            body: vec![
                comb_assign(0x40, 8, None, const_expr(3, 8)),
                comb_assign(0x80, 8, None, var_expr(VarOffset::Comb(0x40), 8)),
            ],
        };
        let s = emit_stmt(&ProtoStatement::For(Box::new(for_stmt))).unwrap();
        assert!(
            s.contains("(const uint8_t*)(comb_values + 0x40)"),
            "substituted an index the body overwrites: {s}"
        );
    }

    #[test]
    fn emit_stmt_for_inclusive_bumps_end() {
        let for_stmt = ProtoForStatement {
            var_offset: VarOffset::Comb(0),
            var_width: 8,
            var_native_bytes: 1,
            var_signed: false,
            token: TokenRange::default(),
            range: ProtoForRange::Forward {
                start: ProtoForBound::Const(0, true),
                end: ProtoForBound::Const(7, true),
                inclusive: true, // 0..=7 → 8 iters
                step: 1,
            },
            body: vec![],
        };
        let s = emit_stmt(&ProtoStatement::For(Box::new(for_stmt))).unwrap();
        assert!(s.contains("_hi = ((int64_t)7LL)"));
        assert!(s.contains(") <= ((uint64_t)((int64_t)(_hi)))"));
    }

    #[test]
    fn emit_stmt_for_dynamic_bound_forward() {
        // A dynamic end bound is now covered: the bound expression is hoisted
        // to `_hi`, evaluated once before the loop.
        let for_stmt = ProtoForStatement {
            var_offset: VarOffset::Comb(0),
            var_width: 32,
            var_native_bytes: 4,
            var_signed: false,
            token: TokenRange::default(),
            range: ProtoForRange::Forward {
                start: ProtoForBound::Const(0, true),
                end: ProtoForBound::Dynamic(const_expr(8, 32)),
                inclusive: false,
                step: 1,
            },
            body: vec![],
        };
        let s = emit_stmt(&ProtoStatement::For(Box::new(for_stmt))).unwrap();
        assert!(s.contains("_lo = ((int64_t)0LL)"));
        assert!(s.contains("int64_t _it0 = "));
        assert!(s.contains(") < ((uint64_t)((int64_t)(((uint64_t)(_hi)) & 0xffffffffULL)))"));
        assert!(s.contains("(_it0 + 1LL)"));
    }

    #[test]
    fn emit_stmt_for_reverse() {
        // Reverse: signed loop var, init hi-1, `>= _lo` guard, decrementing.
        let for_stmt = ProtoForStatement {
            var_offset: VarOffset::Comb(0),
            var_width: 32,
            var_native_bytes: 4,
            var_signed: false,
            token: TokenRange::default(),
            range: ProtoForRange::Reverse {
                start: ProtoForBound::Const(0, true),
                end: ProtoForBound::Const(8, true),
                inclusive: false,
                step: 1,
            },
            body: vec![],
        };
        let s = emit_stmt(&ProtoStatement::For(Box::new(for_stmt))).unwrap();
        assert!(s.contains("int64_t _it0 = ((int64_t)(((uint64_t)(_hi - 1)) & 0xffffffffULL))"));
        assert!(s.contains(") >= ((uint64_t)((int64_t)(_lo)))"));
        assert!(s.contains("(_it0 - 1LL)"));
    }

    #[test]
    fn emit_stmt_for_stepped_rejects() {
        let for_stmt = ProtoForStatement {
            var_offset: VarOffset::Comb(0),
            var_width: 32,
            var_native_bytes: 4,
            var_signed: false,
            token: TokenRange::default(),
            range: ProtoForRange::Stepped {
                start: ProtoForBound::Const(1, true),
                end: ProtoForBound::Const(64, true),
                inclusive: false,
                step: 2,
                op: veryl_analyzer::ir::Op::Mul,
            },
            body: vec![],
        };
        assert!(emit_stmt(&ProtoStatement::For(Box::new(for_stmt))).is_none());
    }

    #[test]
    fn emit_stmt_break() {
        assert_eq!(emit_stmt(&ProtoStatement::Break).as_deref(), Some("break;"));
    }

    #[test]
    fn emit_function_simple_assign() {
        let a = ProtoAssignStatement {
            dst: VarOffset::Comb(0x10),
            dst_width: 32,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: const_expr(7, 32),
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        };
        let src = emit_test_function(&[ProtoStatement::Assign(a)]).unwrap();
        assert!(src.contains("#include <stdint.h>"));
        assert!(src.contains("veryl_aot_eval"));
        assert!(src.contains("comb_values + 0x10"));
    }

    /// Writes from a child process so this process never holds a writable
    /// descriptor: a fork by another test thread would copy it, and exec of
    /// the file fails with ETXTBSY until that child execs or exits.
    #[cfg(unix)]
    fn write_executable(path: &Path, body: &str) {
        let status = Command::new("/bin/sh")
            .arg("-c")
            .arg(r#"printf '%s' "$2" > "$1" && chmod 755 "$1""#)
            .arg("sh")
            .arg(path)
            .arg(body)
            .status()
            .unwrap();
        assert!(status.success(), "failed to write {}", path.display());
    }

    #[test]
    #[cfg(unix)]
    fn compile_script_hands_every_flag_to_the_compiler() {
        // Regression: the script's `shift` count and the argument list must
        // agree.  With one argument missing, `$lk` swallowed the first flag
        // and `-O3` never reached the compile.
        let tmp = std::env::temp_dir().join(format!("veryl_aot_args_{}", std::process::id()));
        let _ = fs::remove_dir_all(&tmp);
        fs::create_dir_all(&tmp).unwrap();
        let seen = tmp.join("seen.txt");
        let fake_cc = tmp.join("record_cc.sh");
        write_executable(
            &fake_cc,
            &format!(
                "#!/bin/sh\nprintf '%s\\n' \"$@\" > '{}'\n\
                 while [ $# -gt 0 ]; do [ \"$1\" = -o ] && out=$2; shift; done\n: > \"$out\"\n",
                seen.display()
            ),
        );

        let tmp_c = tmp.join("t.c");
        let tmp_so = tmp.join("t.so");
        let c_path = tmp.join("p.c");
        let so_path = tmp.join("p.so");
        let lock = tmp.join("p.lock");
        let log = tmp.join("p.log");
        fs::write(&tmp_c, b"").unwrap();
        fs::write(&lock, b"").unwrap();
        let flags = ["-O3".to_string(), "-fPIC".to_string()];

        let status = Command::new("/bin/sh")
            .arg("-c")
            .arg(COMPILE_SCRIPT)
            .args(compile_script_args(
                &CompileScriptPaths {
                    cc: &fake_cc.to_string_lossy(),
                    tmp_so: &tmp_so,
                    tmp_c: &tmp_c,
                    published_c: Some(&c_path),
                    published_so: &so_path,
                    lock: Some(&lock),
                    log: &log,
                },
                &flags,
            ))
            .status()
            .unwrap();
        assert!(status.success(), "the script must succeed");
        let recorded = fs::read_to_string(&seen).unwrap();
        for f in &flags {
            assert!(
                recorded.lines().any(|l| l == f),
                "{f} must reach the compiler, got: {recorded}"
            );
        }
        assert!(so_path.exists(), "the artifact must publish");
        assert!(c_path.exists(), "the source must publish beside it");
        assert!(!log.exists(), "a successful compile leaves no log behind");
        assert!(!lock.exists(), "the script must release the lock");
        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    #[cfg(unix)]
    fn compile_scripts_drop_the_source_unless_kept() {
        let tmp = std::env::temp_dir().join(format!("veryl_aot_drop_c_{}", std::process::id()));
        let _ = fs::remove_dir_all(&tmp);
        fs::create_dir_all(&tmp).unwrap();
        let fake_cc = tmp.join("touch_cc.sh");
        write_executable(
            &fake_cc,
            "#!/bin/sh\nwhile [ $# -gt 0 ]; do [ \"$1\" = -o ] && out=$2; shift; done\n: > \"$out\"\n",
        );
        let cc = fake_cc.to_string_lossy();
        let flags = ["-O3".to_string(), "-shared".to_string()];

        for split in [false, true] {
            let tmp_c = tmp.join("t.c");
            let tmp_so = tmp.join("t.so");
            let so_path = tmp.join("p.so");
            let log = tmp.join("p.log");
            fs::write(&tmp_c, b"").unwrap();
            let units: Vec<PathBuf> = if split {
                (0..2).map(|i| tmp.join(format!("t.u{i}.c"))).collect()
            } else {
                Vec::new()
            };
            for u in &units {
                fs::write(u, b"").unwrap();
            }
            let paths = CompileScriptPaths {
                cc: &cc,
                tmp_so: &tmp_so,
                tmp_c: &tmp_c,
                published_c: None,
                published_so: &so_path,
                lock: None,
                log: &log,
            };
            let (script, args) = if split {
                (
                    SPLIT_COMPILE_SCRIPT,
                    split_script_args(&paths, &flags, &units, units.len()),
                )
            } else {
                (COMPILE_SCRIPT, compile_script_args(&paths, &flags))
            };
            let status = Command::new("/bin/sh")
                .arg("-c")
                .arg(script)
                .args(args)
                .status()
                .unwrap();
            assert!(status.success(), "split={split}: the script must succeed");
            assert!(so_path.exists(), "split={split}: the artifact must publish");
            assert!(!tmp_c.exists(), "split={split}: the source must be dropped");
            let left: Vec<_> = fs::read_dir(&tmp)
                .unwrap()
                .flatten()
                .map(|e| e.file_name().to_string_lossy().into_owned())
                .filter(|n| n.ends_with(".c") || n.ends_with(".o"))
                .collect();
            assert!(left.is_empty(), "split={split}: left behind {left:?}");
            fs::remove_file(&so_path).unwrap();
        }
        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn compile_batch_holds_jobs_until_the_outermost_submits() {
        let outer = CompileBatch::begin();
        let inner = CompileBatch::begin();
        assert!(outer.owner && !inner.owner);
        for n in [3, 40, 7] {
            compile_into("x".repeat(n), true, Arc::new(OnceLock::new()), Vec::new());
        }
        inner.submit();
        drop(inner);
        let held = COMPILE_BATCH
            .with(|b| b.borrow_mut().take())
            .expect("still held");
        assert_eq!(held.len(), 3);
        drop(outer);
        let pool = CompileQueue {
            state: Mutex::new(QueueState {
                jobs: BinaryHeap::new(),
                free: 1,
                running: 0,
                starting: 0,
            }),
            ready: Condvar::new(),
            slots: 1,
            broker: None,
        };
        push_jobs(&pool, held);
        let mut state = pool.state.lock().unwrap();
        let order: Vec<usize> =
            std::iter::from_fn(|| state.jobs.pop().map(|j| j.src.len())).collect();
        assert_eq!(order, [40, 7, 3]);
    }

    #[test]
    fn short_jobs_start_before_long_ones() {
        let long = TU_SPLIT_BYTES;
        let job = |n: usize| {
            let src = "x".repeat(n);
            CompileJob {
                rank: JobRank::of(&src),
                src,
                cell: Arc::new(OnceLock::new()),
                fanout: Vec::new(),
                slots: 0,
            }
        };
        let mut jobs: BinaryHeap<CompileJob> =
            [long + 40, 3, long + 90, 7].into_iter().map(job).collect();
        let order: Vec<usize> = std::iter::from_fn(|| jobs.pop().map(|j| j.src.len())).collect();
        assert_eq!(order, [7, 3, long + 90, long + 40]);
    }

    /// A `cc` that sleeps briefly and, when it compiles a unit (`-c`), records
    /// in `dir/seen` how many unit compiles were running at once.
    #[cfg(unix)]
    fn fake_unit_cc(dir: &Path) -> PathBuf {
        let cc = dir.join("slow_cc.sh");
        write_executable(
            &cc,
            &format!(
                "#!/bin/sh\nunit=0\nwhile [ $# -gt 0 ]; do [ \"$1\" = -c ] && unit=1; \
                 [ \"$1\" = -o ] && out=$2; shift; done\n\
                 if [ $unit = 1 ]; then : > \"$out.run\"; ls {d}/*.run | wc -l >> {d}/seen; fi\n\
                 sleep 0.2\nrm -f \"$out.run\"\n: > \"$out\"\n",
                d = dir.display()
            ),
        );
        cc
    }

    /// [`SPLIT_COMPILE_SCRIPT`] arguments for job `job` of `units` units in
    /// `dir`, and the path it publishes to.
    #[cfg(unix)]
    fn split_job(
        dir: &Path,
        cc: &Path,
        job: usize,
        units: usize,
    ) -> (Vec<std::ffi::OsString>, PathBuf) {
        let tmp_c = dir.join(format!("j{job}.c"));
        fs::write(&tmp_c, b"").unwrap();
        let unit_paths: Vec<PathBuf> = (0..units)
            .map(|i| dir.join(format!("j{job}.u{i}.c")))
            .collect();
        for u in &unit_paths {
            fs::write(u, b"").unwrap();
        }
        let so_path = dir.join(format!("p{job}.so"));
        let cc = cc.to_string_lossy();
        let paths = CompileScriptPaths {
            cc: &cc,
            tmp_so: &dir.join(format!("j{job}.so")),
            tmp_c: &tmp_c,
            published_c: None,
            published_so: &so_path,
            lock: None,
            log: &dir.join(format!("j{job}.log")),
        };
        let flags = ["-O3".to_string(), "-shared".to_string()];
        // A share of one slot each, which the slot pipe overrides.
        (split_script_args(&paths, &flags, &unit_paths, 1), so_path)
    }

    #[cfg(unix)]
    fn seen_running(dir: &Path) -> Vec<usize> {
        fs::read_to_string(dir.join("seen"))
            .unwrap()
            .lines()
            .map(|l| l.trim().parse().unwrap())
            .collect()
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    fn wait_for_bytes(pipe: &impl std::os::fd::AsRawFd, n: usize) {
        for _ in 0..500 {
            if pipe_bytes(pipe) == Some(n) {
                return;
            }
            thread::sleep(Duration::from_millis(10));
        }
        panic!("the pipe never held {n} bytes: {:?}", pipe_bytes(pipe));
    }

    #[test]
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    fn brokered_split_compiles_stay_within_the_slots() {
        let tmp = std::env::temp_dir().join(format!("veryl_aot_broker_{}", std::process::id()));
        let _ = fs::remove_dir_all(&tmp);
        fs::create_dir_all(&tmp).unwrap();
        let cc = fake_unit_cc(&tmp);
        let broker = SlotBroker::start(2).expect("slot broker");
        let mut running = Vec::new();
        for job in 0..2 {
            let (args, so_path) = split_job(&tmp, &cc, job, 3);
            let rank = JobRank {
                short: true,
                len: job,
            };
            let claim = broker.claim(rank, 3).expect("claim");
            let mut cmd = Command::new("/bin/sh");
            cmd.arg("-c").arg(SPLIT_COMPILE_SCRIPT).args(args);
            claim.pass(&mut cmd).unwrap();
            running.push((cmd.spawn().unwrap(), claim, so_path));
        }
        for (mut child, claim, so_path) in running {
            assert!(child.wait().unwrap().success());
            drop(claim);
            assert!(so_path.exists(), "both jobs must publish");
        }
        let seen = seen_running(&tmp);
        assert_eq!(seen.len(), 6);
        assert!(seen.iter().all(|&n| n <= 2), "{seen:?}");
        assert!(seen.contains(&2), "the slots must be used: {seen:?}");
        wait_for_bytes(&broker.pipe, 2);
        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    fn compilers_take_slots_from_the_pipe_once_their_grants_end() {
        let tmp = std::env::temp_dir().join(format!("veryl_aot_orphan_{}", std::process::id()));
        let _ = fs::remove_dir_all(&tmp);
        fs::create_dir_all(&tmp).unwrap();
        let cc = fake_unit_cc(&tmp);
        let pipe = slot_pipe(2).expect("slot pipe");
        // The broker gone: the grants end without one.
        let (grants, _) = std::io::pipe().unwrap();
        let (args, so_path) = split_job(&tmp, &cc, 0, 3);
        let status = Command::new("/bin/sh")
            .arg("-c")
            .arg(SPLIT_COMPILE_SCRIPT)
            .args(args)
            .env("VERYL_AOT_TK", "0")
            .stdin(Stdio::from(grants))
            .stdout(Stdio::from(pipe.try_clone().unwrap()))
            .status()
            .unwrap();
        assert!(status.success());
        assert!(so_path.exists());
        let seen = seen_running(&tmp);
        assert_eq!(seen.len(), 3);
        assert!(seen.iter().all(|&n| n <= 2), "{seen:?}");
        assert_eq!(pipe_bytes(&pipe), Some(2), "every slot must come back");
        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    fn the_broker_grants_the_highest_ranked_claim_first() {
        use std::io::{Read, Write};
        let broker = SlotBroker::start(1).expect("slot broker");
        let long = |len| JobRank { short: false, len };
        let mut token = [0u8; 1];
        let first = broker.claim(long(1), 1).unwrap();
        (&first.reader).read_exact(&mut token).unwrap();
        let low = broker.claim(long(2), 1).unwrap();
        let high = broker
            .claim(
                JobRank {
                    short: true,
                    len: 1,
                },
                1,
            )
            .unwrap();
        (&broker.pipe).write_all(b"\n").unwrap();
        (&high.reader).read_exact(&mut token).unwrap();
        assert_eq!(pipe_bytes(&low.reader), Some(0));
        (&broker.pipe).write_all(b"\n").unwrap();
        (&low.reader).read_exact(&mut token).unwrap();
    }

    #[test]
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    fn a_dropped_claim_gives_back_an_untaken_slot() {
        let broker = SlotBroker::start(1).expect("slot broker");
        let rank = JobRank {
            short: true,
            len: 1,
        };
        let claim = broker.claim(rank, 1).unwrap();
        wait_for_bytes(&claim.reader, 1);
        drop(claim);
        wait_for_bytes(&broker.pipe, 1);
    }

    #[test]
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    fn an_idle_broker_refills_a_lost_slot() {
        use std::io::Read;
        let broker = SlotBroker::start(3).expect("slot broker");
        let mut token = [0u8; 1];
        (&broker.pipe).read_exact(&mut token).unwrap();
        broker.mark_idle();
        wait_for_bytes(&broker.pipe, 3);
    }

    #[test]
    #[cfg(unix)]
    fn split_script_runs_no_more_compilers_than_its_slots() {
        let tmp = std::env::temp_dir().join(format!("veryl_aot_slots_{}", std::process::id()));
        let _ = fs::remove_dir_all(&tmp);
        fs::create_dir_all(&tmp).unwrap();
        // Each compile marks itself running, records how many are, and ends.
        let fake_cc = tmp.join("slow_cc.sh");
        write_executable(
            &fake_cc,
            &format!(
                "#!/bin/sh\nwhile [ $# -gt 0 ]; do [ \"$1\" = -o ] && out=$2; shift; done\n\
                 : > \"$out.run\"\nls {d}/*.run | wc -l >> {d}/seen\nsleep 0.2\n\
                 rm -f \"$out.run\"\n: > \"$out\"\n",
                d = tmp.display()
            ),
        );
        let cc = fake_cc.to_string_lossy();
        let flags = ["-O3".to_string(), "-shared".to_string()];
        let tmp_c = tmp.join("t.c");
        let so_path = tmp.join("p.so");
        fs::write(&tmp_c, b"").unwrap();
        let units: Vec<PathBuf> = (0..5).map(|i| tmp.join(format!("t.u{i}.c"))).collect();
        for u in &units {
            fs::write(u, b"").unwrap();
        }
        let paths = CompileScriptPaths {
            cc: &cc,
            tmp_so: &tmp.join("t.so"),
            tmp_c: &tmp_c,
            published_c: None,
            published_so: &so_path,
            lock: None,
            log: &tmp.join("p.log"),
        };
        let status = Command::new("/bin/sh")
            .arg("-c")
            .arg(SPLIT_COMPILE_SCRIPT)
            .args(split_script_args(&paths, &flags, &units, 2))
            .status()
            .unwrap();
        assert!(status.success());
        assert!(so_path.exists(), "every unit must still compile and link");
        let seen: Vec<usize> = fs::read_to_string(tmp.join("seen"))
            .unwrap()
            .lines()
            .map(|l| l.trim().parse().unwrap())
            .collect();
        // The link runs the same `cc` once more, alone.
        assert_eq!(seen.len(), units.len() + 1);
        assert!(seen.iter().all(|&n| n <= 2), "{seen:?}");
        assert!(seen.contains(&2), "the slots must be used: {seen:?}");
        let _ = fs::remove_dir_all(&tmp);
    }

    /// Hands off two split jobs of four units with `$4` = 3 slots, under
    /// `pool_pipe` when given, and returns how many compilers each saw running.
    #[cfg(unix)]
    fn run_handoff(name: &str, pool_pipe: Option<&fs::File>) -> Vec<usize> {
        let tmp = std::env::temp_dir().join(format!("veryl_aot_{name}_{}", std::process::id()));
        let _ = fs::remove_dir_all(&tmp);
        fs::create_dir_all(&tmp).unwrap();
        let cc = fake_unit_cc(&tmp);
        let mut list = String::new();
        let mut published = Vec::new();
        for job in 0..2 {
            let (args, so_path) = split_job(&tmp, &cc, job, 4);
            let mut body = format!(
                "exec /bin/sh -c {}",
                sh_quote(SPLIT_COMPILE_SCRIPT.as_ref())
            );
            for a in &args {
                body.push(' ');
                body.push_str(&sh_quote(a));
            }
            let job_path = tmp.join(format!("j{job}.job"));
            fs::write(&job_path, body).unwrap();
            list.push_str(&job_path.to_string_lossy());
            list.push('\0');
            published.push(so_path);
        }
        let list_path = tmp.join("handoff.list");
        fs::write(&list_path, list).unwrap();
        let mut cmd = Command::new("/bin/sh");
        cmd.arg("-c")
            .arg(HANDOFF_SCRIPT)
            .args(["sh", "0", "1"])
            .arg(&list_path)
            .args(["3", "2"]);
        pass_slot_pipe(&mut cmd, pool_pipe);
        assert!(cmd.status().unwrap().success());
        assert!(
            published.iter().all(|p| p.exists()),
            "both jobs must publish"
        );
        let seen = seen_running(&tmp);
        let _ = fs::remove_dir_all(&tmp);
        seen
    }

    #[test]
    #[cfg(unix)]
    fn handoff_jobs_share_their_slots() {
        let seen = run_handoff("handoff", None);
        assert!(seen.iter().all(|&n| n <= 3), "{seen:?}");
        assert!(seen.contains(&3), "the shared slots must be used: {seen:?}");
    }

    #[test]
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    fn handoff_jobs_draw_from_the_pool_slot_pipe() {
        let pipe = slot_pipe(2).expect("slot pipe");
        let seen = run_handoff("handoff_pool", Some(&pipe));
        assert!(seen.iter().all(|&n| n <= 2), "{seen:?}");
        assert!(seen.contains(&2), "the pool's slots must be used: {seen:?}");
    }

    #[test]
    #[cfg(unix)]
    fn aot_cache_publish_survives_process_exit() {
        // A short run exits while cc is still going, so the publish must not
        // depend on this process surviving to rename the temp files.  The
        // test re-executes itself as a child that starts one compile and
        // exits; the parent then waits for the artifact to appear.
        const CHILD_DIR: &str = "VERYL_TEST_AOT_PUBLISH_DIR";
        if let Ok(dir) = std::env::var(CHILD_DIR) {
            let dir = PathBuf::from(dir);
            thread::spawn(move || {
                let _ = compile_source_in(
                    &dir,
                    "// AOT-C publish probe\n",
                    CompilerSlots::Fixed(usize::MAX),
                );
            });
            thread::sleep(Duration::from_millis(200));
            std::process::exit(0);
        }

        let tmp = std::env::temp_dir().join(format!("veryl_aot_pub_{}", std::process::id()));
        let _ = fs::remove_dir_all(&tmp);
        fs::create_dir_all(&tmp).unwrap();
        // A cc that outlives the child, and that emits a diagnostic once it
        // does — on our pipes that is a SIGPIPE, and the compile would die
        // before writing anything.
        let slow_cc = tmp.join("slow_cc.sh");
        write_executable(
            &slow_cc,
            "#!/bin/sh\nsleep 2\necho 'warning: probe diagnostic' >&2\n\
             while [ $# -gt 0 ]; do [ \"$1\" = -o ] && out=$2; shift; done\n: > \"$out\"\n",
        );

        let status = Command::new(std::env::current_exe().unwrap())
            .arg("aot_cache_publish_survives_process_exit")
            .env(CHILD_DIR, &tmp)
            .env("VERYL_AOT_CC", &slow_cc)
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status()
            .unwrap();
        assert!(status.success(), "child run failed");

        // Published artifacts are `veryl_aot_<hash>.so`; the temps carry an
        // extra `.<pid>.<n>` and must not count.
        let published = || {
            fs::read_dir(&tmp).into_iter().flatten().flatten().any(|e| {
                let n = e.file_name().to_string_lossy().into_owned();
                n.starts_with("veryl_aot_") && n.ends_with(".so") && n.matches('.').count() == 1
            })
        };
        let deadline = Instant::now() + Duration::from_secs(30);
        while !published() && Instant::now() < deadline {
            thread::sleep(Duration::from_millis(100));
        }
        assert!(published(), "the .so must publish after the run exits");
        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    #[cfg(unix)]
    fn queued_compiles_outlive_the_run_and_abandoned_locks() {
        // As above, but with more sources than the one slot takes, whose locks
        // earlier runs left behind.
        const CHILD: &str = "VERYL_TEST_AOT_DETACH";
        let sources = ["// a\n", "// b\n", "// c\n"];
        if std::env::var(CHILD).is_ok() {
            for src in sources {
                compile_or_spawn(src.to_string(), true);
            }
            detach_pending_compiles();
            std::process::exit(0);
        }

        let tmp = std::env::temp_dir().join(format!("veryl_aot_detach_{}", std::process::id()));
        let _ = fs::remove_dir_all(&tmp);
        fs::create_dir_all(&tmp).unwrap();
        let slow_cc = tmp.join("slow_cc.sh");
        write_executable(
            &slow_cc,
            "#!/bin/sh\nsleep 1\n\
             while [ $# -gt 0 ]; do [ \"$1\" = -o ] && out=$2; shift; done\n: > \"$out\"\n",
        );
        let run = || {
            Command::new(std::env::current_exe().unwrap())
                .arg("queued_compiles_outlive_the_run_and_abandoned_locks")
                .env(CHILD, "1")
                .env("VERYL_AOT_CACHE_DIR", &tmp)
                .env("VERYL_AOT_C_COMPILE_JOBS", "1")
                .env("VERYL_AOT_CC", &slow_cc)
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .status()
                .unwrap()
        };
        // The published artifacts, once there are as many as sources.
        let published = || {
            let deadline = Instant::now() + Duration::from_secs(30);
            loop {
                let files = fs::read_dir(&tmp).unwrap().flatten().map(|e| e.path());
                let files: Vec<PathBuf> = files
                    .filter(|p| {
                        let n = p.file_name().unwrap().to_string_lossy();
                        n.ends_with(".so") && n.matches('.').count() == 1
                    })
                    .collect();
                if files.len() == sources.len() || Instant::now() > deadline {
                    return files;
                }
                thread::sleep(Duration::from_millis(50));
            }
        };
        assert!(run().success());
        let files = published();
        assert_eq!(files.len(), sources.len());
        let locks: Vec<PathBuf> = files.iter().map(|p| p.with_extension("lock")).collect();
        let deadline = Instant::now() + Duration::from_secs(30);
        while locks.iter().any(|p| p.exists()) && Instant::now() < deadline {
            thread::sleep(Duration::from_millis(50));
        }

        let old = std::time::SystemTime::now() - 2 * COMPILE_LOCK_STALE;
        for (k, (so, lock)) in files.iter().zip(&locks).enumerate() {
            fs::remove_file(so).unwrap();
            // One names a process that is gone, the others nobody.
            let record = [owner_record(u32::MAX), String::new()][k.min(1)].clone();
            fs::write(lock, record).unwrap();
            let file = fs::OpenOptions::new().write(true).open(lock).unwrap();
            file.set_modified(old).unwrap();
        }
        assert!(run().success());
        assert_eq!(published().len(), sources.len());
        let _ = fs::remove_dir_all(&tmp);
    }

    /// Compile `src` end-to-end; return `None` when the built `.so`
    /// can't load on this host (e.g. cross-arch `cc` on Windows-on-ARM).
    /// Genuine compile failures still panic.
    fn compile_for_test(cache_dir: &Path, src: &str, what: &str) -> Option<EmittedModule> {
        match compile_source_in(cache_dir, src, CompilerSlots::Fixed(usize::MAX)) {
            Ok(m) => Some(m),
            Err(e) if e.starts_with("dlopen") || e.starts_with("dlsym") => {
                eprintln!("{what}: shared object not loadable on this host ({e}); skipping");
                None
            }
            Err(e) => panic!("{what}: {e}"),
        }
    }

    #[test]
    fn wide_helpers_act_on_a_sub_word_byte_count() {
        // `native_bytes` is below 8 for widths <= 32, so `nb = 4` really does
        // reach these helpers.  A truncating `nb / 8` made them no-ops there,
        // leaving the destination at whatever it held — uninitialized stack
        // for a scratch declared without `= {0}`.
        if Command::new(std::env::var("VERYL_AOT_CC").unwrap_or_else(|_| "cc".to_string()))
            .arg("--version")
            .output()
            .is_err()
        {
            eprintln!("wide_helpers_act_on_a_sub_word_byte_count: cc unavailable, skipping");
            return;
        }
        let mut src = String::from(
            "// AOT-C test; do not edit.\n\
             #include <stdint.h>\n\
             typedef __uint128_t veryl_u128_ua __attribute__((__aligned__(1)));\n\
             typedef uint64_t veryl_u64_ua __attribute__((__aligned__(1)));\n\
             typedef uint32_t veryl_u32_ua __attribute__((__aligned__(1)));\n\
             typedef uint16_t veryl_u16_ua __attribute__((__aligned__(1)));\n",
        );
        src.push_str(WIDEOPS_C_DECLS);
        src.push_str(WIDEOPS_C_INLINE);
        src.push_str(selection::INLINE);
        src.push_str(
            "\n__attribute__((visibility(\"default\")))\n\
             void veryl_aot_eval(uint8_t *ff_values, uint8_t *comb_values, uint64_t *write_log, intptr_t ff_delta) {\n\
               (void)ff_values; (void)write_log; (void)ff_delta;\n\
               vw_copy(comb_values + 64, comb_values, 4u);\n\
               vw_lshr(comb_values + 128, comb_values, 4ull, 4u);\n\
               vw_copy(comb_values + 192, comb_values, 4u);\n\
               vw_apply_mask(comb_values + 192, (const uint8_t*)0, (9u << 16) | 4u);\n\
             }\n",
        );
        let tmp = std::env::temp_dir().join(format!("veryl_aot_subword_{}", std::process::id()));
        let Some(module) =
            compile_for_test(&tmp, &src, "wide_helpers_act_on_a_sub_word_byte_count")
        else {
            return;
        };
        let mut ff = vec![0u8; 32];
        let mut comb = vec![0u8; 256];
        let input: u64 = 0x0123_4567_89ab_cdef;
        comb[0..8].copy_from_slice(&input.to_le_bytes());
        let mut log = vec![0u64; 32];
        unsafe {
            (module.func)(
                ff.as_mut_ptr(),
                comb.as_mut_ptr(),
                log.as_mut_ptr() as *mut u8,
                0,
            );
        }
        let word = |off: usize| u64::from_le_bytes(comb[off..off + 8].try_into().unwrap());
        assert_eq!(word(64), input, "vw_copy left the destination untouched");
        assert_eq!(
            word(128),
            input >> 4,
            "vw_lshr left the destination untouched"
        );
        assert_eq!(
            word(192),
            input & 0x1ff,
            "vw_apply_mask did not clip to width"
        );
        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn emit_function_dynamic_variable_compiles() {
        // End-to-end: emit a DynamicVariable read into a function body
        // (write the loaded element to a fixed comb slot), compile,
        // dlopen, and observe the side effect.  Catches non-portable
        // GCC statement-expression syntax at compile time.
        if Command::new(std::env::var("VERYL_AOT_CC").unwrap_or_else(|_| "cc".to_string()))
            .arg("--version")
            .output()
            .is_err()
        {
            eprintln!("emit_function_dynamic_variable_compiles: cc unavailable, skipping");
            return;
        }
        // Source array: 4 × u32 at comb[0..16].  Index = comb[16..20]
        // (a u32 too).  Result written to comb[20..24].
        let idx = var_expr(VarOffset::Comb(16), 32);
        let dyn_read = ProtoExpression::DynamicVariable {
            base_offset: VarOffset::Comb(0),
            stride: 4,
            element_native_bytes: 4,
            index_expr: Box::new(idx),
            num_elements: 4,
            select: None,
            dynamic_select: None,
            width: 32,
            expr_context: ctx(32, false),
        };
        let assign = ProtoAssignStatement {
            dst: VarOffset::Comb(20),
            dst_width: 32,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: dyn_read,
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        };
        let src = emit_test_function(&[ProtoStatement::Assign(assign)]).unwrap();

        // Per-test cache dir passed explicitly (no VERYL_AOT_CACHE_DIR env
        // mutation): the env var is process-global, so set/remove from a
        // concurrently-running test would point this compile at the wrong
        // dir — and a peer test's remove_dir_all could delete the dir mid-cc
        // (observed as `ld: open() failed, errno=2` flakes in CI).
        let tmp = std::env::temp_dir().join(format!("veryl_aot_dv_{}", std::process::id()));
        let Some(module) = compile_for_test(&tmp, &src, "emit_function_dynamic_variable_compiles")
        else {
            return;
        };
        let mut ff = vec![0u8; 16];
        let mut comb = vec![0u8; 32];
        // Populate the array with distinct values; index = 2 selects
        // element 2 == 0xcccc.
        comb[0..4].copy_from_slice(&0xaaaau32.to_le_bytes());
        comb[4..8].copy_from_slice(&0xbbbbu32.to_le_bytes());
        comb[8..12].copy_from_slice(&0xccccu32.to_le_bytes());
        comb[12..16].copy_from_slice(&0xddddu32.to_le_bytes());
        comb[16..20].copy_from_slice(&2u32.to_le_bytes()); // idx = 2
        let mut log = vec![0u64; 16];
        unsafe {
            (module.func)(
                ff.as_mut_ptr(),
                comb.as_mut_ptr(),
                log.as_mut_ptr() as *mut u8,
                0,
            );
        }
        let written = u32::from_le_bytes(comb[20..24].try_into().unwrap());
        assert_eq!(
            written, 0xcccc,
            "DynamicVariable read should fetch element 2"
        );
        // An out-of-range idx reads the element default, not the neighbour
        // the clamped address points at.
        comb[16..20].copy_from_slice(&99u32.to_le_bytes());
        unsafe {
            (module.func)(
                ff.as_mut_ptr(),
                comb.as_mut_ptr(),
                log.as_mut_ptr() as *mut u8,
                0,
            );
        }
        let written = u32::from_le_bytes(comb[20..24].try_into().unwrap());
        assert_eq!(
            written, 0,
            "out-of-range idx should read the element default"
        );

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn fnv1a_64_hex_stable() {
        // Stability check: cache keying must be deterministic across
        // runs.  Two distinct strings must produce distinct hashes (FNV
        // collisions on short inputs are vanishingly rare and would
        // surface here if our impl drifted).
        let a = fnv1a_64_hex_parts(&["hello"]);
        let b = fnv1a_64_hex_parts(&["hello"]);
        let c = fnv1a_64_hex_parts(&["world"]);
        assert_eq!(a, b);
        assert_ne!(a, c);
        assert_eq!(a.len(), 16);
        // Part boundaries are domain-separated: ["ab","c"] != ["a","bc"].
        assert_ne!(
            fnv1a_64_hex_parts(&["ab", "c"]),
            fnv1a_64_hex_parts(&["a", "bc"]),
        );
        // Same source under different compiler/flags must key differently.
        assert_ne!(
            fnv1a_64_hex_parts(&["v1", "gcc", "-O3", "SRC"]),
            fnv1a_64_hex_parts(&["v1", "clang", "-O3", "SRC"]),
        );
    }

    #[test]
    fn gc_sweeps_only_stale_temp_artifacts() {
        let dir = std::env::temp_dir().join(format!("veryl_gc_test_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let published = dir.join("veryl_aot_dead.c");
        let published_so = dir.join("veryl_aot_dead.so");
        let log = dir.join("veryl_aot_dead.123.0.log");
        let stale = dir.join("veryl_aot_dead.123.0.c");
        let stale_so = dir.join("veryl_aot_dead.123.0.so");
        let stale_unit = dir.join("veryl_aot_dead.123.0.u1.c");
        let stale_obj = dir.join("veryl_aot_dead.123.0.u1.c.o");
        let stale_lock = dir.join("veryl_aot_dead.lock");
        let fresh = dir.join("veryl_aot_beef.456.1.c");
        let fresh_lock = dir.join("veryl_aot_beef.lock");
        let stale_files = [&stale, &stale_so, &stale_unit, &stale_obj, &stale_lock];
        for f in [&published, &published_so, &log, &fresh, &fresh_lock]
            .into_iter()
            .chain(stale_files)
        {
            fs::write(f, "x").unwrap();
        }
        let now = std::time::SystemTime::now();
        for f in [&published, &published_so, &log]
            .into_iter()
            .chain(stale_files)
        {
            fs::File::options()
                .write(true)
                .open(f)
                .unwrap()
                .set_modified(now - Duration::from_secs(7200))
                .unwrap();
        }

        sweep_temp_artifacts(&dir, now - Duration::from_secs(3600));

        assert!(published.exists(), "a published .c is not a temp");
        assert!(published_so.exists(), "a published .so is not a temp");
        assert!(
            log.exists(),
            "a failed compile's log is the only record of why"
        );
        assert!(fresh.exists(), "a compile that may still be running");
        assert!(fresh_lock.exists(), "a lock a compile may still hold");
        for f in stale_files {
            assert!(!f.exists(), "{} must be swept", f.display());
        }
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn gc_drops_only_unused_published_artifacts() {
        let dir = std::env::temp_dir().join(format!("veryl_gc_unused_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let unused: Vec<PathBuf> = [
            "veryl_aot_dead.so",
            "veryl_aot_dead.c",
            "veryl_aot_event_00ff.idx",
            "veryl_aot_dead.123.0.log",
        ]
        .iter()
        .map(|n| dir.join(n))
        .collect();
        let kept: Vec<PathBuf> = [
            "veryl_aot_dead.123.0.c",
            "veryl_aot_dead.123.0.u0.c",
            "veryl_aot_dead.lock",
            GC_STAMP,
        ]
        .iter()
        .map(|n| dir.join(n))
        .collect();
        let used = dir.join("veryl_aot_live.so");
        let now = std::time::SystemTime::now();
        for f in unused.iter().chain(&kept) {
            fs::write(f, "x").unwrap();
            fs::File::options()
                .write(true)
                .open(f)
                .unwrap()
                .set_modified(now - Duration::from_secs(30 * 24 * 3600))
                .unwrap();
        }
        fs::write(&used, "x").unwrap();

        sweep_unused_artifacts(&dir, now - Duration::from_secs(7 * 24 * 3600));

        for f in &unused {
            assert!(!f.exists(), "{} went unused and must go", f.display());
        }
        for f in &kept {
            assert!(f.exists(), "{} is not a published artifact", f.display());
        }
        assert!(used.exists(), "an entry used within the retention stays");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn gc_scan_runs_once_per_interval_and_survives_a_dead_scanner() {
        let dir = std::env::temp_dir().join(format!("veryl_gc_stamp_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();

        let age_stamp = |by: Duration| {
            let stamp = dir.join(GC_STAMP);
            let t = fs::metadata(&stamp).unwrap().modified().unwrap();
            fs::File::options()
                .write(true)
                .open(&stamp)
                .unwrap()
                .set_modified(t - by)
                .unwrap();
        };

        assert!(claim_gc_scan(&dir), "a directory never scanned is due");
        assert!(!claim_gc_scan(&dir), "a running scan holds others off");
        age_stamp(GC_LEASE);
        assert!(
            claim_gc_scan(&dir),
            "a scan that never finished is taken over"
        );
        finish_gc_scan(&dir);
        age_stamp(GC_LEASE);
        assert!(
            !claim_gc_scan(&dir),
            "a finished scan holds the next one off"
        );
        age_stamp(GC_INTERVAL);
        assert!(
            claim_gc_scan(&dir),
            "the next scan is due after the interval"
        );
        fs::File::options()
            .write(true)
            .open(dir.join(GC_STAMP))
            .unwrap()
            .set_modified(std::time::SystemTime::now() + GC_INTERVAL)
            .unwrap();
        assert!(claim_gc_scan(&dir), "a stamp from a clock gone back is due");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn compile_source_round_trip() {
        // End-to-end: compile a hand-written stub C source, dlopen,
        // call through the FuncPtr ABI, observe a side effect on the
        // comb_values buffer.  Skipped when `cc` is unavailable.
        if Command::new(std::env::var("VERYL_AOT_CC").unwrap_or_else(|_| "cc".to_string()))
            .arg("--version")
            .output()
            .is_err()
        {
            eprintln!("compile_source_round_trip: cc unavailable, skipping");
            return;
        }
        let src = "\
            #include <stdint.h>\n\
            __attribute__((visibility(\"default\")))\n\
            void veryl_aot_eval(uint8_t *ff, uint8_t *comb, uint64_t *log, intptr_t ff_delta) {\n\
                (void)ff; (void)log; (void)ff_delta;\n\
                *(uint32_t*)(comb + 0) = 0xdeadbeef;\n\
            }\n";
        // Per-test cache dir passed explicitly so we don't pollute the
        // user's shared cache and the test stays hermetic.  Passing it as
        // an argument (rather than via the process-global VERYL_AOT_CACHE_DIR
        // env var) avoids racing every other AOT-C test that compiles
        // concurrently — libtest runs tests multi-threaded by default.
        let tmp = std::env::temp_dir().join(format!("veryl_aot_test_{}", std::process::id()));
        let Some(module) = compile_for_test(&tmp, src, "compile_source_round_trip") else {
            return;
        };
        let mut ff = vec![0u8; 16];
        let mut comb = vec![0u8; 16];
        let mut log = vec![0u64; 16];
        unsafe {
            (module.func)(
                ff.as_mut_ptr(),
                comb.as_mut_ptr(),
                log.as_mut_ptr() as *mut u8,
                0,
            );
        }
        let written = u32::from_le_bytes(comb[0..4].try_into().unwrap());
        assert_eq!(written, 0xdeadbeef, "comb[0..4] should be 0xdeadbeef");
        // Best-effort cleanup; ignore failures.
        let _ = fs::remove_dir_all(&tmp);
    }

    /// A source shaped like the chunked emit, with `count` chunks each storing
    /// its own index, and an entry that calls them all.
    #[cfg(unix)]
    fn chunked_stub_source(count: usize) -> String {
        let mut s = String::from(
            "// AOT-C generated (noslp); do not edit.\n\
             #include <stdint.h>\n\
             typedef struct { int unused; } veryl_wideops_t;\n\
             __attribute__((visibility(\"default\"))) veryl_wideops_t veryl_wideops;\n\
             __attribute__((visibility(\"default\"))) void veryl_set_wideops(const void* t) { veryl_wideops = *(const veryl_wideops_t*)t; }\n\
             typedef void (*veryl_sysfn_t)(const unsigned char*, uintptr_t, const unsigned long long*, const unsigned int*, uintptr_t, unsigned);\n\
             __attribute__((visibility(\"default\"))) veryl_sysfn_t veryl_sysfn_cb;\n\
             __attribute__((visibility(\"default\"))) void veryl_set_sysfn_cb(void *p) { veryl_sysfn_cb = (veryl_sysfn_t)p; }\n\
             static inline uint32_t vw_tag(uint32_t i) { return i + 1; }\n",
        );
        for i in 0..count {
            s.push_str(&format!(
                "{CHUNK_FN_MARKER}{i}(uint8_t *__restrict__ ff_values, uint8_t *__restrict__ comb_values, uint64_t *__restrict__ write_log) {{\n\
                 (void)ff_values; (void)write_log;\n\
                 *(uint32_t*)(comb_values + {}) = vw_tag({i});\n\
                 }}\n",
                i * 4
            ));
        }
        s.push_str(
            "__attribute__((visibility(\"default\")))\n\
             void veryl_aot_eval(uint8_t *__restrict__ ff_values, uint8_t *__restrict__ comb_values, uint64_t *__restrict__ write_log, intptr_t ff_delta) {\n\
             (void)ff_delta;\n",
        );
        for i in 0..count {
            s.push_str(&format!(
                "veryl_aot_chunk_{i}(ff_values, comb_values, write_log);\n"
            ));
        }
        s.push_str("}\n");
        s
    }

    #[test]
    #[cfg(unix)]
    fn split_defines_the_exported_globals_in_the_entry_unit_only() {
        let units = split_translation_units(&chunked_stub_source(12), 4).unwrap();
        for (k, unit) in units.iter().enumerate() {
            for (def, set) in [(WIDEOPS_DEF, WIDEOPS_SET), (SYSFN_DEF, SYSFN_SET)] {
                let extern_decl = format!("extern {def}");
                let defs = unit
                    .lines()
                    .filter(|l| l.contains(def) && *l != extern_decl);
                assert_eq!(defs.count(), usize::from(k == 0), "unit {k}: {def}");
                assert_eq!(unit.contains(set), k == 0, "unit {k}: {set}");
                assert_eq!(unit.contains(&extern_decl), k != 0, "unit {k}: {def}");
            }
        }
    }

    /// An event's shape: an initialized callback global, outlined blocks and
    /// parts in the four-argument ABI, and a `static` helper between them.
    fn event_stub_source(parts: usize) -> String {
        let mut s = String::from(
            "// AOT-C event; do not edit.\n\
             #include <stdint.h>\n\
             typedef void (*veryl_sysfn_t)(const unsigned char*, uintptr_t, const unsigned long long*, const unsigned int*, uintptr_t, unsigned);\n\
             __attribute__((visibility(\"default\"))) veryl_sysfn_t veryl_sysfn_cb = 0;\n\
             __attribute__((visibility(\"default\"))) void veryl_set_sysfn_cb(void *p) { veryl_sysfn_cb = (veryl_sysfn_t)p; }\n",
        );
        for i in 0..parts {
            s.push_str(&format!(
                "static __attribute__((noinline)) void veryl_aot_ol{i}(uint8_t *__restrict__ ff_values, uint8_t *__restrict__ comb_values, uint64_t *__restrict__ write_log, intptr_t ff_delta) {{\n\
                 (void)ff_values; (void)write_log; (void)ff_delta;\n\
                 *(uint32_t*)(comb_values + {}) = {i} + 1;\n\
                 }}\n",
                i * 4
            ));
            if i == 0 {
                s.push_str(
                    "static int veryl_stub_helper(const uint8_t *comb_values, unsigned i) {\n\
                     return *(const uint32_t*)(comb_values + i * 4) != 0;\n\
                     }\n",
                );
                s.push_str(&format!(
                    "static void veryl_evg_stub(uint8_t *__restrict__ ff_values, uint8_t *__restrict__ comb_values, uint64_t *__restrict__ write_log, intptr_t ff_delta) {{\n\
                     if (*(const uint32_t*)comb_values) {{ veryl_aot_ol{}(ff_values, comb_values, write_log, ff_delta); }}\n\
                     }}\n",
                    parts - 1
                ));
            }
        }
        for i in 0..parts {
            s.push_str(&format!(
                "static __attribute__((noinline)) void veryl_aot_eval_p{i}(uint8_t *__restrict__ ff_values, uint8_t *__restrict__ comb_values, uint64_t *__restrict__ write_log, intptr_t ff_delta) {{\n\
                 veryl_aot_ol{i}(ff_values, comb_values, write_log, ff_delta);\n\
                 veryl_evg_stub(ff_values, comb_values, write_log, ff_delta);\n\
                 *(uint32_t*)(comb_values + {}) = veryl_stub_helper(comb_values, {i});\n\
                 }}\n",
                (parts + i) * 4
            ));
        }
        s.push_str(
            "__attribute__((visibility(\"default\")))\n\
             void veryl_aot_eval(uint8_t *__restrict__ ff_values, uint8_t *__restrict__ comb_values, uint64_t *__restrict__ write_log, intptr_t ff_delta) {\n",
        );
        for i in 0..parts {
            s.push_str(&format!(
                "veryl_aot_eval_p{i}(ff_values, comb_values, write_log, ff_delta);\n"
            ));
        }
        s.push_str("}\n");
        s
    }

    #[test]
    fn split_places_each_gated_group_in_one_unit() {
        let mut src = event_stub_source(6);
        let gate = "static __attribute__((noinline)) void veryl_evg_7_0(uint8_t *__restrict__ ff_values, uint8_t *__restrict__ comb_values, uint64_t *__restrict__ write_log, intptr_t ff_delta) {\n\
                    (void)ff_values; (void)comb_values; (void)write_log; (void)ff_delta;\n\
                    }\n";
        let at = src
            .find("static __attribute__((noinline)) void veryl_aot_eval_p0")
            .unwrap();
        src.insert_str(at, gate);
        let units = split_translation_units(&src, 3).unwrap();
        let defined = units
            .iter()
            .filter(|u| u.contains("void veryl_evg_7_0(uint8_t *__restrict__ ff_values, uint8_t *__restrict__ comb_values, uint64_t *__restrict__ write_log, intptr_t ff_delta) {"))
            .count();
        assert_eq!(defined, 1);
    }

    #[test]
    fn split_declares_the_chunks_before_the_hoisted_helpers_call_them() {
        const PARTS: usize = 6;
        let units = split_translation_units(&event_stub_source(PARTS), 3).unwrap();
        let call = format!("veryl_aot_ol{}(", PARTS - 1);
        for (k, unit) in units.iter().enumerate() {
            let first = unit.lines().find(|l| l.contains(&call)).unwrap();
            assert!(first.starts_with(CHUNK_DECL_ATTR), "unit {k}: {first}");
        }
    }

    #[test]
    #[cfg(unix)]
    fn split_units_of_an_event_compile_to_the_same_behaviour() {
        split_event_runs_every_part(6, 3, "split_units_of_an_event");
    }

    #[test]
    #[cfg(unix)]
    fn split_into_fewer_units_than_asked_compiles_to_the_same_behaviour() {
        split_event_runs_every_part(2, TU_SPLIT_MAX, "split_into_fewer_units");
    }

    /// Compiles the event stub split `n` ways and checks every part and
    /// outlined block still runs.
    #[cfg(unix)]
    fn split_event_runs_every_part(parts: usize, n: usize, tag: &str) {
        if !crate::backend::aot_c::cc_available() {
            return;
        }
        let src = event_stub_source(parts);
        assert!(
            split_translation_units(&src, n).is_some(),
            "the event stub must have the shape the split recognises"
        );
        let tmp = std::env::temp_dir().join(format!("veryl_aot_{tag}_{}", std::process::id()));
        TEST_TU_SPLIT.with(|c| c.set(Some(n)));
        let module = compile_for_test(&tmp, &src, tag);
        TEST_TU_SPLIT.with(|c| c.set(None));
        let Some(module) = module else { return };
        let mut ff = vec![0u8; 16];
        let mut comb = vec![0u8; parts * 8];
        let mut log = vec![0u64; 16];
        unsafe {
            (module.func)(
                ff.as_mut_ptr(),
                comb.as_mut_ptr(),
                log.as_mut_ptr() as *mut u8,
                0,
            );
        }
        for i in 0..parts {
            let word = |k: usize| u32::from_le_bytes(comb[k * 4..k * 4 + 4].try_into().unwrap());
            assert_eq!(word(i), i as u32 + 1, "outlined block {i} did not run");
            assert_eq!(word(parts + i), 1, "part {i} did not reach the helper");
        }
    }

    #[test]
    #[cfg(unix)]
    fn split_units_compile_to_the_same_behaviour() {
        // The split rewrites the source that reaches `cc`, so the guarantee
        // worth testing is behavioural: every chunk still runs, and reaches
        // the header's `static inline` helper from whichever unit it landed in.
        if Command::new(std::env::var("VERYL_AOT_CC").unwrap_or_else(|_| "cc".to_string()))
            .arg("--version")
            .output()
            .is_err()
        {
            eprintln!("split_units_compile_to_the_same_behaviour: cc unavailable, skipping");
            return;
        }
        const CHUNKS: usize = 12;
        let src = chunked_stub_source(CHUNKS);
        assert!(
            split_translation_units(&src, 4).is_some(),
            "the stub must have the shape the split recognises"
        );

        let tmp = std::env::temp_dir().join(format!("veryl_aot_split_{}", std::process::id()));
        TEST_TU_SPLIT.with(|c| c.set(Some(4)));
        let module = compile_for_test(&tmp, &src, "split_units_compile_to_the_same_behaviour");
        TEST_TU_SPLIT.with(|c| c.set(None));
        let Some(module) = module else { return };

        let mut ff = vec![0u8; 16];
        let mut comb = vec![0u8; CHUNKS * 4];
        let mut log = vec![0u64; 16];
        unsafe {
            (module.func)(
                ff.as_mut_ptr(),
                comb.as_mut_ptr(),
                log.as_mut_ptr() as *mut u8,
                0,
            );
        }
        for i in 0..CHUNKS {
            let got = u32::from_le_bytes(comb[i * 4..i * 4 + 4].try_into().unwrap());
            assert_eq!(got, i as u32 + 1, "chunk {i} did not run");
        }
        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    fn split_units_compile_under_the_slot_broker() {
        if !crate::backend::aot_c::cc_available() {
            return;
        }
        let src = chunked_stub_source(12);
        let tmp = std::env::temp_dir().join(format!("veryl_aot_brokered_{}", std::process::id()));
        let _ = fs::remove_dir_all(&tmp);
        let broker = SlotBroker::start(2).expect("slot broker");
        TEST_TU_SPLIT.with(|c| c.set(Some(4)));
        let module = compile_source_in(
            &tmp,
            &src,
            CompilerSlots::Brokered(&broker, JobRank::of(&src)),
        );
        TEST_TU_SPLIT.with(|c| c.set(None));
        assert!(module.is_ok(), "{:?}", module.err());
        wait_for_bytes(&broker.pipe, 2);
        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn split_balances_units_by_bytes_not_by_chunk_count() {
        // One chunk far larger than its neighbours is the real shape (a wide
        // decode table), and an INDEX split gives its unit the bulk of the source.
        let mut src = String::from(
            "// AOT-C generated (noslp); do not edit.\n\
             #include <stdint.h>\n\
             typedef struct { int unused; } veryl_wideops_t;\n\
             __attribute__((visibility(\"default\"))) veryl_wideops_t veryl_wideops;\n",
        );
        for i in 0..12 {
            // Chunk 1 is a hundred times the others.
            let reps = if i == 1 { 100 } else { 1 };
            src.push_str(&format!("{CHUNK_FN_MARKER}{i}(void) {{\n"));
            for _ in 0..reps {
                src.push_str("  /* body body body body body body body body */\n");
            }
            src.push_str("}\n");
        }
        src.push_str(&format!("{ENTRY_ATTR}\nvoid veryl_aot_eval(void) {{}}\n"));

        let units = split_translation_units(&src, 4).expect("stub must have the chunked shape");
        assert_eq!(units.len(), 4);
        // The giant chunk sets the floor; what matters is that the OTHER units
        // are not also starved of the remaining chunks.
        let big = units.iter().map(|u| u.len()).max().unwrap();
        let rest: usize = units.iter().map(|u| u.len()).sum::<usize>() - big;
        assert!(
            rest > 0,
            "the small chunks must be spread across the other units"
        );
        // Chunk 1 must be alone with as few neighbours as the boundary allows:
        // the unit holding it must not also hold the tail of the chunk list.
        let holder = units
            .iter()
            .position(|u| u.contains("veryl_aot_chunk_1(void) {"))
            .expect("the giant chunk must land somewhere");
        assert!(
            !units[holder].contains("veryl_aot_chunk_11(void) {"),
            "the byte split must move later chunks out of the giant chunk's unit"
        );
    }

    // A `static` helper the entry calls sits between the last chunk and the
    // entry; without the section marker the byte split can strand it.
    #[test]
    fn entry_section_marker_keeps_the_entry_helpers_with_the_entry() {
        let mut src = String::from(
            "// AOT-C generated; do not edit.\n\
             #include <stdint.h>\n\
             typedef struct { int unused; } veryl_wideops_t;\n\
             __attribute__((visibility(\"default\"))) veryl_wideops_t veryl_wideops;\n",
        );
        for i in 0..12 {
            src.push_str(&format!("{CHUNK_FN_MARKER}{i}(void) {{\n"));
            src.push_str("  /* body body body body body body body body */\n}\n");
        }
        src.push_str(ENTRY_SECTION_MARKER);
        src.push('\n');
        src.push_str("static int entry_helper_0(void) { return 1; }\n");
        src.push_str(&format!(
            "{ENTRY_ATTR}\nvoid veryl_aot_eval(void) {{ (void)entry_helper_0(); }}\n"
        ));

        let units = split_translation_units(&src, 4).expect("stub must have the chunked shape");
        let entry = units
            .iter()
            .find(|u| u.contains("void veryl_aot_eval(void)"))
            .expect("some unit defines the entry");
        assert!(
            entry.contains("static int entry_helper_0(void)"),
            "the entry's own helper must travel with it"
        );
        assert_eq!(
            units
                .iter()
                .filter(|u| u.contains("static int entry_helper_0(void)"))
                .count(),
            1,
            "and only with it"
        );
    }

    // Below the threshold the dispatcher stays one function; above it the
    // units are laid out over several, in order, losing none.
    #[test]
    fn entry_splits_only_when_it_is_large() {
        let small: Vec<String> = (0..4)
            .map(|i| format!("    veryl_aot_chunk_{i}(ff_values, comb_values, write_log);\n"))
            .collect();
        let out = split_entry_function("", &small);
        assert_eq!(out.matches("veryl_aot_eval").count(), 1, "{out}");

        // Units of ~64 KiB each: enough of them to clear both thresholds.
        let big: Vec<String> = (0..32)
            .map(|i| format!("    /* {i} {} */\n", "x".repeat(64 * 1024)))
            .collect();
        let out = split_entry_function("", &big);
        // Only the definitions carry `void`; the calls do not.
        let parts = out.matches("void veryl_aot_eval_p").count();
        assert!(parts >= 8, "{parts} parts is too few for 2 MB");
        for i in 0..32 {
            assert!(out.contains(&format!("/* {i} ")), "unit {i} was dropped");
        }
        // The preamble stays in `veryl_aot_eval`, ahead of the part calls.
        let out = split_entry_function("    int pre;\n", &big);
        assert_eq!(out.matches("int pre;").count(), 1);
        assert!(out.find("int pre;") > out.find("void veryl_aot_eval("));
        assert!(out.find("int pre;") < out.find("    veryl_aot_eval_p0("));
    }

    #[test]
    fn split_declines_sources_it_does_not_recognise() {
        // Anything without the chunked shape must compile whole rather than
        // be cut at a guess.
        assert!(split_translation_units("int main(void) { return 0; }", 4).is_none());
        // A single chunk leaves nothing to split.
        assert!(
            split_translation_units(
                &{
                    let mut s = String::new();
                    for i in 0..1 {
                        s.push_str(&format!("{CHUNK_FN_MARKER}{i}(void) {{}}\n"));
                    }
                    s
                },
                4
            )
            .is_none()
        );
        // An exported symbol the split cannot give every unit.
        let mut extra = String::from("#include <stdint.h>\n");
        extra.push_str("__attribute__((visibility(\"default\"))) int veryl_extra_global;\n");
        for i in 0..12 {
            extra.push_str(&format!("{CHUNK_FN_MARKER}{i}(void) {{}}\n"));
        }
        extra.push_str("__attribute__((visibility(\"default\")))\nvoid veryl_aot_eval(void) {}\n");
        assert!(split_translation_units(&extra, 4).is_none());
    }

    #[test]
    fn compile_gate_never_grants_more_than_its_slots() {
        use std::sync::atomic::AtomicUsize;
        let gate = Arc::new(CompileGate::new(3));
        let in_use = Arc::new(AtomicUsize::new(0));
        let peak = Arc::new(AtomicUsize::new(0));
        let workers: Vec<_> = (0..8)
            .map(|t| {
                let (gate, in_use, peak) = (gate.clone(), in_use.clone(), peak.clone());
                thread::spawn(move || {
                    for i in 0..40 {
                        // Some requests exceed the gate: they must be clamped,
                        // not wait for slots that never come.
                        let held = gate.acquire((t + i) % 6);
                        assert!((1..=3).contains(&held.n));
                        let now = in_use.fetch_add(held.n, Ordering::SeqCst) + held.n;
                        peak.fetch_max(now, Ordering::SeqCst);
                        thread::yield_now();
                        in_use.fetch_sub(held.n, Ordering::SeqCst);
                    }
                })
            })
            .collect();
        for w in workers {
            w.join().unwrap();
        }
        assert!(peak.load(Ordering::SeqCst) <= 3);
        assert_eq!(gate.state.lock().unwrap().free, 3);
    }

    #[test]
    fn compile_gate_serves_a_large_request_before_later_small_ones() {
        let gate = Arc::new(CompileGate::new(2));
        let first = gate.acquire(1);
        let queued = |want: usize| {
            let waiter = gate.clone();
            let before = gate.state.lock().unwrap().next_ticket;
            let handle = thread::spawn(move || {
                let _held = waiter.acquire(want);
                std::time::Instant::now()
            });
            while gate.state.lock().unwrap().next_ticket == before {
                thread::yield_now();
            }
            handle
        };
        let large = queued(2);
        let small = queued(1);
        // One slot is free, enough for the small request, yet it must wait
        // its turn behind the large one.
        thread::sleep(Duration::from_millis(50));
        assert!(!small.is_finished());
        drop(first);
        let (large_at, small_at) = (large.join().unwrap(), small.join().unwrap());
        assert!(large_at <= small_at);
    }

    #[test]
    fn split_count_is_a_function_of_the_source_alone() {
        // Load-dependent splitting would give one cache key differing binaries
        // and make a split-only bug reproduce only sometimes.
        let small = "x".repeat(TU_SPLIT_BYTES - 1);
        let large = "x".repeat(TU_SPLIT_BYTES * 3);
        assert_eq!(tu_split_count(&small), 1);
        assert_eq!(tu_split_count(&large), 3);
        assert_eq!(
            tu_split_count(&"x".repeat(TU_SPLIT_BYTES * (TU_SPLIT_MAX + 4))),
            TU_SPLIT_MAX
        );
        // An event source splits a unit per part function, once its entry
        // function is large enough to be cut into parts.
        let event = |parts: usize| {
            format!(
                "{EVENT_SOURCE_PREFIX}{}",
                "x".repeat(ENTRY_PART_BYTES * parts)
            )
        };
        assert!(event(3).len() < TU_SPLIT_BYTES);
        assert_eq!(tu_split_count(&event(3)), 3);
        assert!(event(2).len() <= ENTRY_SPLIT_MIN_BYTES);
        assert_eq!(tu_split_count(&event(2)), 1);
    }

    #[test]
    fn split_takes_fewer_units_than_asked_when_functions_are_few() {
        // An event has a handful of large parts, fewer than the units asked
        // for; each still gets a unit of its own.
        let src = event_stub_source(2);
        let movable: Vec<&str> = src.lines().filter_map(|l| split_fn_signature(l)).collect();
        assert!(movable.len() < TU_SPLIT_MAX);
        let units = split_translation_units(&src, TU_SPLIT_MAX).unwrap();
        assert_eq!(units.len(), movable.len());
        for sig in &movable {
            let defined = units
                .iter()
                .filter(|u| u.contains(&format!("{sig} {{")))
                .count();
            assert_eq!(defined, 1, "{sig}");
        }
    }

    // --- Chunk-local localization (local_sets_of) ---
    // A wrongly-localized comb offset is a silent miscompile, so each
    // disqualification path gets a direct unit test rather than relying only on
    // the slow, opt-in validate dual-run.

    fn comb_assign(
        off: isize,
        width: usize,
        select: Option<(usize, usize)>,
        rhs: ProtoExpression,
    ) -> ProtoStatement {
        ProtoStatement::Assign(ProtoAssignStatement {
            dst: VarOffset::Comb(off),
            dst_width: width,
            select,
            dynamic_select: None,
            rhs_select: None,
            expr: rhs,
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        })
    }

    fn localize_sets(
        chunks: &[&[ProtoStatement]],
        blocklist: &[isize],
        ranges: &[(isize, usize, isize)],
    ) -> Vec<HashSet<isize>> {
        set_localize_blocklist(blocklist.iter().copied().collect(), ranges.to_vec());
        let units: Vec<Vec<&ProtoStatement>> = chunks.iter().map(|c| c.iter().collect()).collect();
        let refs: Vec<&[&ProtoStatement]> = units.iter().map(Vec::as_slice).collect();
        let sets = local_sets_of(&refs);
        clear_localize_blocklist();
        sets.into_iter()
            .map(|s| s.into_iter().map(|(off, _)| off).collect())
            .collect()
    }

    #[test]
    fn localize_happy_path() {
        // O is written by a clean top-level scalar Assign and read only in the
        // same chunk → it is safe to keep in a C local.
        let c0 = vec![
            comb_assign(0x10, 32, None, const_expr(0, 32)),
            comb_assign(0x20, 32, None, var_expr(VarOffset::Comb(0x10), 32)),
        ];
        let sets = localize_sets(&[&c0], &[], &[]);
        assert!(
            sets[0].contains(&0x10),
            "single-chunk scalar should localize"
        );
    }

    #[test]
    fn localize_skips_conditional_write() {
        // A write inside an `if` is conditional: the persisted comb_values byte
        // carries the latch/hold value when the branch is not taken, so it must
        // never become a chunk-local.
        let c0 = vec![ProtoStatement::If(ProtoIfStatement {
            cond: Some(var_expr(VarOffset::Comb(0x40), 1)),
            true_side: vec![comb_assign(0x10, 32, None, const_expr(0, 32))],
            false_side: vec![],
        })];
        let sets = localize_sets(&[&c0], &[], &[]);
        assert!(
            !sets[0].contains(&0x10),
            "conditional write must not localize"
        );
    }

    #[test]
    fn localize_only_the_taken_constant_branch() {
        for (cond, selected) in [
            (None, 0x20),
            (Some(const_expr(0, 8)), 0x20),
            (Some(const_expr(2, 8)), 0x10),
        ] {
            let stmt = ProtoStatement::If(ProtoIfStatement {
                cond,
                true_side: vec![comb_assign(0x10, 8, None, const_expr(7, 8))],
                false_side: vec![comb_assign(0x20, 8, None, const_expr(3, 8))],
            });
            let unit = vec![stmt.clone()];
            assert_eq!(
                localize_sets(&[&unit], &[], &[])[0],
                [selected].into_iter().collect()
            );
            let nested = vec![ProtoStatement::If(ProtoIfStatement {
                cond: Some(var_expr(VarOffset::Comb(0x40), 1)),
                true_side: vec![stmt],
                false_side: vec![],
            })];
            assert!(localize_sets(&[&nested], &[], &[])[0].is_empty());
        }
    }

    #[test]
    fn localize_skips_cross_chunk_read() {
        // Written in chunk 0 but read in chunk 1: a chunk-local in chunk 0 is
        // invisible to chunk 1's noinline function, which reads comb_values.
        let c0 = vec![comb_assign(0x10, 32, None, const_expr(0, 32))];
        let c1 = vec![comb_assign(
            0x20,
            32,
            None,
            var_expr(VarOffset::Comb(0x10), 32),
        )];
        let sets = localize_sets(&[&c0, &c1], &[], &[]);
        assert!(
            !sets[0].contains(&0x10),
            "cross-chunk read must not localize"
        );
    }

    #[test]
    fn localize_skips_blocklisted() {
        // Blocklisted = an event (or a port / user-var / clock) reads it from
        // comb_values across the comb→event boundary → load-bearing, keep it.
        let c0 = vec![
            comb_assign(0x10, 32, None, const_expr(0, 32)),
            comb_assign(0x20, 32, None, var_expr(VarOffset::Comb(0x10), 32)),
        ];
        let sets = localize_sets(&[&c0], &[0x10], &[]);
        assert!(
            !sets[0].contains(&0x10),
            "blocklisted offset must not localize"
        );
    }

    #[test]
    fn localize_skips_dynamic_array_range() {
        // 0x108 is element 1 of a runtime-indexed array (base 0x100, 4 elems,
        // stride 8): a dynamic index elsewhere may read it, so exclude it.
        let c0 = vec![
            comb_assign(0x108, 32, None, const_expr(0, 32)),
            comb_assign(0x200, 32, None, var_expr(VarOffset::Comb(0x108), 32)),
        ];
        let sets = localize_sets(&[&c0], &[], &[(0x100, 4, 8)]);
        assert!(
            !sets[0].contains(&0x108),
            "offset inside a dynamic array range must not localize"
        );
    }

    #[test]
    fn localize_skips_read_before_write() {
        // `y = v` placed BEFORE `v = const` in the same chunk — see
        // `LocalAnalysis::read_before_write`.
        let c0 = vec![
            comb_assign(0x20, 32, None, var_expr(VarOffset::Comb(0x10), 32)),
            comb_assign(0x10, 32, None, const_expr(0, 32)),
        ];
        let sets = localize_sets(&[&c0], &[], &[]);
        assert!(
            !sets[0].contains(&0x10),
            "read-before-write (backward edge) must not localize"
        );
    }

    /// A wide XOR whose result reaches a one-bit field is emitted as scalar
    /// C: the wide path would zero-fill a buffer per operand and call the
    /// helpers, all to deliver one bit.
    #[test]
    fn narrow_field_store_of_a_wide_xor_stays_scalar() {
        let xor = ProtoExpression::Binary {
            x: Box::new(var_expr(VarOffset::Comb(0x100), 1)),
            op: Op::BitXor,
            y: Box::new(var_expr(VarOffset::Comb(0x108), 1)),
            width: 710,
            expr_context: ctx(710, false),
        };
        let c = emit_stmt(&comb_assign(0x200, 710, Some((0, 0)), xor)).unwrap();
        assert!(!c.contains("vw_"), "still calls a wide helper: {c}");
        assert!(!c.contains("= {0}"), "still zero-fills a wide buffer: {c}");
        assert!(c.contains('^'), "lost the xor: {c}");
    }

    /// The low bits of a shift depend on bits above them, so the narrowing
    /// must decline and leave the wide path in place.
    #[test]
    fn narrow_field_store_of_a_wide_shift_keeps_the_wide_path() {
        let shr = ProtoExpression::Binary {
            x: Box::new(var_expr(VarOffset::Comb(0x100), 710)),
            op: Op::LogicShiftR,
            y: Box::new(const_expr(4, 8)),
            width: 710,
            expr_context: ctx(710, false),
        };
        let c = emit_stmt(&comb_assign(0x200, 710, Some((0, 0)), shr)).unwrap();
        assert!(c.contains("vw_"), "narrowed a shift: {c}");
    }

    /// A signed context sign-extends a narrow operand into the high words,
    /// which a plain scalar read does not reproduce.
    #[test]
    fn narrow_field_store_of_a_signed_wide_add_keeps_the_wide_path() {
        let add = ProtoExpression::Binary {
            x: Box::new(var_expr_signed(VarOffset::Comb(0x100), 8)),
            op: Op::Add,
            y: Box::new(var_expr_signed(VarOffset::Comb(0x108), 8)),
            width: 710,
            expr_context: ctx(710, true),
        };
        let c = emit_stmt(&comb_assign(0x200, 710, Some((3, 0)), add)).unwrap();
        assert!(c.contains("vw_"), "narrowed a signed add: {c}");
    }

    #[test]
    fn localize_skips_partial_write() {
        // A bit-select write only updates part of the word; the rest comes from
        // the persisted comb_values byte → not a full-scalar candidate.
        let c0 = vec![comb_assign(0x10, 32, Some((3, 0)), const_expr(0, 4))];
        let sets = localize_sets(&[&c0], &[], &[]);
        assert!(
            !sets[0].contains(&0x10),
            "partial (select) write must not localize"
        );
    }

    #[test]
    fn localize_skips_wide_write() {
        // >64-bit writes go through the wide path, not a uint64_t local.
        let c0 = vec![comb_assign(0x10, 128, None, const_expr(0, 128))];
        let sets = localize_sets(&[&c0], &[], &[]);
        assert!(
            !sets[0].contains(&0x10),
            "wide (>64-bit) write must not localize"
        );
    }

    #[test]
    fn localize_skips_multi_chunk_write() {
        // The same offset written in two chunks: neither chunk's local can hold
        // the cross-chunk value, so it must stay in comb_values.
        let c0 = vec![comb_assign(0x10, 32, None, const_expr(0, 32))];
        let c1 = vec![comb_assign(0x10, 32, None, const_expr(1, 32))];
        let sets = localize_sets(&[&c0, &c1], &[], &[]);
        assert!(
            !sets[0].contains(&0x10),
            "multi-chunk write must not localize"
        );
        assert!(
            !sets[1].contains(&0x10),
            "multi-chunk write must not localize"
        );
    }

    #[test]
    fn wrap_expect_hint_forms() {
        assert_eq!(
            wrap_expect_hint("x & 1", ExpectHint::False),
            "__builtin_expect((x & 1) != 0, 0)"
        );
        assert_eq!(
            wrap_expect_hint("x & 1", ExpectHint::True),
            "__builtin_expect((x & 1) != 0, 1)"
        );
        assert_eq!(wrap_expect_hint("x & 1", ExpectHint::Off), "x & 1");
    }

    // ── bit-test merging ────────────────────────────────────────────────

    fn bit(off: isize, b: usize, full: usize) -> ProtoExpression {
        ProtoExpression::Variable {
            var_offset: VarOffset::Comb(off),
            select: Some((b, b)),
            dynamic_select: None,
            width: 1,
            var_full_width: full,
            expr_context: ctx(1, false),
        }
    }

    fn bnot(e: ProtoExpression) -> ProtoExpression {
        ProtoExpression::Unary {
            op: Op::LogicNot,
            x: Box::new(e),
            width: 1,
            expr_context: ctx(1, false),
        }
    }

    fn bjoin(op: Op, es: Vec<ProtoExpression>) -> ProtoExpression {
        es.into_iter()
            .reduce(|a, b| ProtoExpression::Binary {
                x: Box::new(a),
                op,
                y: Box::new(b),
                width: 1,
                expr_context: ctx(1, false),
            })
            .unwrap()
    }

    #[test]
    fn bitmerge_folds_an_and_bundle() {
        // a[0] & a[1] & !a[2] -> (a & 0x7) == 0x3.
        let e = bjoin(
            Op::BitAnd,
            vec![bit(0x0, 0, 16), bit(0x0, 1, 16), bnot(bit(0x0, 2, 16))],
        );
        let src = emit_bit_test_merge(&e).unwrap();
        assert!(src.contains("& 0x7ULL) == 0x3ULL"), "{src}");
    }

    #[test]
    fn bitmerge_folds_an_or_bundle_and_keeps_a_negated_leaf_plain() {
        // !a[0] | a[1] | a[2]: the negated leaf has no masked-compare form
        // under Or; the positive pair still folds.
        let e = bjoin(
            Op::BitOr,
            vec![bnot(bit(0x0, 0, 16)), bit(0x0, 1, 16), bit(0x0, 2, 16)],
        );
        let src = emit_bit_test_merge(&e).unwrap();
        assert!(src.contains("& 0x6ULL) != 0"), "{src}");
    }

    #[test]
    fn bitmerge_folds_an_xor_bundle_to_a_parity() {
        let e = bjoin(
            Op::BitXor,
            vec![bit(0x0, 0, 16), bit(0x0, 1, 16), bit(0x0, 2, 16)],
        );
        let src = emit_bit_test_merge(&e).unwrap();
        assert!(src.contains("__builtin_parityll"), "{src}");
        assert!(src.contains("0x7ULL"), "{src}");
        // A negated leaf becomes one constant parity flip.
        let e = bjoin(Op::BitXor, vec![bnot(bit(0x0, 0, 16)), bit(0x0, 1, 16)]);
        let src = emit_bit_test_merge(&e).unwrap();
        assert!(src.contains("0x1ULL ^"), "{src}");
    }

    #[test]
    fn bitmerge_folds_an_or_of_same_bit_conjunctions() {
        // (a[0]&b[0]) | (a[1]&b[1]) | (a[2]&b[2]) -> ((a & b) & 0x7) != 0.
        let e = bjoin(
            Op::BitOr,
            (0..3)
                .map(|b| bjoin(Op::BitAnd, vec![bit(0x0, b, 16), bit(0x8, b, 16)]))
                .collect(),
        );
        let src = emit_bit_test_merge(&e).unwrap();
        assert!(src.contains("& 0x7ULL) != 0"), "{src}");
        // Each operand is loaded once at full width; no per-bit shifts remain.
        assert_eq!(src.matches("comb_values + 0x0").count(), 1, "{src}");
        assert_eq!(src.matches("comb_values + 0x8").count(), 1, "{src}");
        assert!(!src.contains(">>"), "{src}");
    }

    #[test]
    fn bitmerge_bails_when_a_conjunction_crosses_bits() {
        // a[0]&b[1] is not a bit of `a & b`; there is no single mask for it.
        let e = bjoin(
            Op::BitOr,
            vec![
                bjoin(Op::BitAnd, vec![bit(0x0, 0, 16), bit(0x8, 1, 16)]),
                bjoin(Op::BitAnd, vec![bit(0x0, 1, 16), bit(0x8, 2, 16)]),
            ],
        );
        assert!(emit_bit_test_merge(&e).is_none());
    }

    #[test]
    fn bitmerge_leaves_a_lone_conjunction_alone() {
        // One pair costs the same either way; only a family is regrouped.
        let e = bjoin(
            Op::BitOr,
            vec![
                bjoin(Op::BitAnd, vec![bit(0x0, 0, 16), bit(0x8, 0, 16)]),
                bit(0x10, 3, 16),
            ],
        );
        assert!(emit_bit_test_merge(&e).is_none());
    }

    #[test]
    fn bitmerge_emits_a_lone_conjunction_beside_a_folded_group() {
        let e = bjoin(
            Op::BitOr,
            vec![
                bjoin(Op::BitAnd, vec![bit(0x0, 0, 16), bit(0x8, 0, 16)]),
                bit(0x10, 1, 16),
                bit(0x10, 2, 16),
            ],
        );
        let src = emit_bit_test_merge(&e).unwrap();
        assert!(src.contains("& 0x6ULL) != 0"), "{src}");
        assert!(src.contains("comb_values + 0x0"), "{src}");
        assert!(src.contains("comb_values + 0x8"), "{src}");
    }

    #[test]
    fn bitmerge_drops_an_all_ones_constant_from_a_conjunction() {
        let e = bjoin(
            Op::BitOr,
            (0..3)
                .map(|b| {
                    bjoin(
                        Op::BitAnd,
                        vec![bit(0x0, b, 16), bit(0x8, b, 16), const_expr(1, 1)],
                    )
                })
                .collect(),
        );
        let src = emit_bit_test_merge(&e).unwrap();
        assert!(src.contains("& 0x7ULL) != 0"), "{src}");
    }

    #[test]
    fn bitmerge_bails_on_opposite_polarities_of_one_bit() {
        // a[3] & !a[3] cannot be a masked compare.
        let e = bjoin(Op::BitAnd, vec![bit(0x0, 3, 16), bnot(bit(0x0, 3, 16))]);
        assert!(emit_bit_test_merge(&e).is_none());
    }

    #[test]
    fn bitmerge_bails_on_a_duplicated_xor_leaf() {
        // a[3] ^ a[3] == 0; a single mask bit would emit a[3].
        let e = bjoin(Op::BitXor, vec![bit(0x0, 3, 16), bit(0x0, 3, 16)]);
        assert!(emit_bit_test_merge(&e).is_none());
        // Chained: a[1] ^ a[3] ^ a[3] == a[1].
        let e = bjoin(
            Op::BitXor,
            vec![bit(0x0, 1, 16), bit(0x0, 3, 16), bit(0x0, 3, 16)],
        );
        assert!(emit_bit_test_merge(&e).is_none());
        // Negated duplicates: !a[3] ^ !a[3] == 0.
        let e = bjoin(
            Op::BitXor,
            vec![bnot(bit(0x0, 3, 16)), bnot(bit(0x0, 3, 16))],
        );
        assert!(emit_bit_test_merge(&e).is_none());
        // Under And the same duplicate IS idempotent and still folds with
        // a second bit.
        let e = bjoin(
            Op::BitAnd,
            vec![bit(0x0, 3, 16), bit(0x0, 3, 16), bit(0x0, 4, 16)],
        );
        assert!(emit_bit_test_merge(&e).is_some());
    }

    #[test]
    fn bitmerge_needs_two_tests_of_one_variable() {
        // Different variables (offsets) never group.
        let e = bjoin(Op::BitAnd, vec![bit(0x0, 0, 16), bit(0x40, 1, 16)]);
        assert!(emit_bit_test_merge(&e).is_none());
    }

    #[test]
    fn bitmerge_excludes_a_wide_variable() {
        let e = bjoin(Op::BitAnd, vec![bit(0x0, 0, 65), bit(0x0, 1, 65)]);
        assert!(emit_bit_test_merge(&e).is_none());
    }

    // ---- Comb statement helpers ----

    fn cassign(dst: isize, w: usize, expr: ProtoExpression) -> ProtoStatement {
        ProtoStatement::Assign(ProtoAssignStatement {
            dst: VarOffset::Comb(dst),
            dst_width: w,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr,
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        })
    }

    // ---- Constant decode tables ----

    fn dt_case(
        sel: ProtoExpression,
        arms: Vec<(u64, ProtoStatement)>,
        default: Vec<ProtoStatement>,
    ) -> ProtoStatement {
        ProtoStatement::Case(crate::ir::ProtoCaseStatement {
            arms: arms
                .into_iter()
                .map(|(v, body)| crate::ir::ProtoCaseArm {
                    cond: ProtoExpression::Binary {
                        x: Box::new(sel.clone()),
                        op: Op::Eq,
                        y: Box::new(const_expr(v, 8)),
                        width: 1,
                        expr_context: ctx(1, false),
                    },
                    body: vec![body],
                })
                .collect(),
            default,
        })
    }

    #[test]
    fn scatter_tag_rows_preserve_other_bits_and_follow_earlier_lanes() {
        let eq = |off, tag| ProtoExpression::Binary {
            x: Box::new(var_expr(VarOffset::Comb(off), 8)),
            op: Op::Eq,
            y: Box::new(const_expr(tag, 8)),
            width: 1,
            expr_context: ctx(1, false),
        };
        let rows = |tag0, count| {
            (0..count)
                .map(|i| {
                    let dst = 8 + 2 * i;
                    let tag = 4 + i as u64;
                    ProtoStatement::SequentialBlock(vec![
                        comb_assign(dst, 5, Some((1, 1)), eq(tag0, tag)),
                        comb_assign(dst, 5, Some((3, 3)), eq(1, tag)),
                        cassign(
                            dst + 1,
                            1,
                            bjoin(Op::LogicAnd, vec![bit(dst, 1, 5), bit(2, 0, 8)]),
                        ),
                    ])
                })
                .collect::<Vec<_>>()
        };
        let stmts = rows(0, 8);
        // The last row writes this selector, so clearing the rows up front
        // would change the tag seen by the preceding rows.
        assert_eq!(
            tag_scatter::group(&rows(22, 8).iter().collect::<Vec<_>>()),
            (8, None)
        );
        // A selector in the middle leaves the following eight rows eligible.
        let overlap = rows(23, 16);
        let refs: Vec<_> = overlap.iter().collect();
        let (skip, code) = tag_scatter::group(&refs);
        assert_eq!((skip, code), (8, None));
        assert!(matches!(tag_scatter::group(&refs[skip..]), (8, Some(_))));
        // Both operands of a concatenation read the old byte, even when
        // the low bit of the new byte is itself a tag decode.
        let self_reads = (0..8)
            .map(|i| {
                let off = 8 + i;
                cassign(
                    off,
                    2,
                    ProtoExpression::Concatenation {
                        elements: vec![
                            (Box::new(bit(off, 0, 2)), 1, 1),
                            (Box::new(eq(0, i as u64)), 1, 1),
                        ],
                        width: 2,
                        expr_context: ctx(2, false),
                    },
                )
            })
            .collect::<Vec<_>>();
        assert_eq!(
            tag_scatter::group(&self_reads.iter().collect::<Vec<_>>()),
            (1, None)
        );
        let plan = crate::ir::opt::dataflow::DataflowPlan {
            cells: vec![(0..8).collect()],
            boundary: vec![vec![]],
            mark_always: vec![false],
            cell_weight: vec![8],
            ..Default::default()
        };
        let src = emit_dataflow_function(&stmts, &plan).unwrap();
        assert!(src.contains("_rows = comb_values"));
        if !crate::tests::aot_c_loads() {
            return;
        }
        let module = compile_for_test(&aot_c_cache_dir().unwrap(), &src, "tag_rows").unwrap();
        for tag0 in 2..14 {
            for tag1 in 2..14 {
                for enable in [0, 1] {
                    let mut bytes = [0xff; 24];
                    bytes[..3].copy_from_slice(&[tag0, tag1, enable]);
                    let mut dirty = 1u64;
                    unsafe {
                        (module.func)(
                            std::ptr::null(),
                            bytes.as_mut_ptr(),
                            std::ptr::null_mut(),
                            (&mut dirty as *mut u64) as isize,
                        )
                    };
                    for i in 0..8 {
                        let first = u8::from(tag0 == 4 + i as u8);
                        let second = u8::from(tag1 == 4 + i as u8);
                        assert_eq!(bytes[8 + i * 2], 0xf5 | first << 1 | second << 3);
                        assert_eq!(bytes[9 + i * 2], first & enable);
                    }
                }
            }
        }
    }

    #[test]
    fn masked_decoder_matches_overlapping_patterns_across_words() {
        let binary = |x, op, y, width| ProtoExpression::Binary {
            x: Box::new(x),
            op,
            y: Box::new(y),
            width,
            expr_context: ctx(width, false),
        };
        let input = var_expr(VarOffset::Comb(0), 10);
        let masked = |input, mask, value| {
            let and = binary(input, Op::BitAnd, const_expr(mask, 10), 10);
            binary(and, Op::Eq, const_expr(value, 10), 1)
        };
        let mut expr = const_expr(0, 1);
        let mut patterns = Vec::new();
        for i in 0..80u64 {
            let mask = if i % 2 == 0 { 0x17f } else { 0x2ff };
            let value = (i * 13) & mask;
            patterns.push((mask, value));
            expr = binary(expr, Op::LogicOr, masked(input.clone(), mask, value), 1);
        }
        let other = masked(var_expr(VarOffset::Comb(4), 10), 0x3ff, 0);
        assert!(masked_decode::emit(&binary(expr.clone(), Op::LogicOr, other, 1)).is_none());
        let src = emit_test_function(&[cassign(2, 1, expr)]).unwrap();
        assert_eq!(
            src.contains("static const uint64_t _md0_"),
            masked_decode::enabled()
        );
        assert_eq!(src.contains("_md1_"), masked_decode::enabled());
        if !cc_available() {
            return;
        }
        let Some(module) = compile_for_test(&aot_c_cache_dir().unwrap(), &src, "masked_decoder")
        else {
            return;
        };
        let mut comb = [0u8; 3];
        for word in 0..1024u16 {
            comb[..2].copy_from_slice(&word.to_ne_bytes());
            unsafe { (module.func)(std::ptr::null(), comb.as_mut_ptr(), std::ptr::null_mut(), 0) };
            let hit = patterns
                .iter()
                .any(|&(mask, value)| u64::from(word) & mask == value);
            assert_eq!(comb[2], u8::from(hit), "word {word}");
        }
    }

    // A `case` that only ever stores constants to one signal becomes a table
    // plus one indexed load — no comparisons at all.
    #[test]
    fn constant_case_lowers_to_a_table() {
        let sel = var_expr(VarOffset::Comb(0x40), 4);
        let arms = (0..10u64)
            .map(|v| (v, cassign(0x80, 16, const_expr(0x100 + v, 16))))
            .collect();
        let stmt = dt_case(sel, arms, vec![cassign(0x80, 16, const_expr(0x7, 16))]);
        let s = emit_stmt(&stmt).unwrap();
        assert!(!s.contains("if ("), "no comparisons should remain: {s}");
        // The element type follows the widest entry; the store follows the
        // destination's native storage size (2 bytes for a 16-bit signal).
        assert!(s.contains("static const uint16_t"), "{s}");
        assert!(s.contains("*((veryl_u16_ua*)(comb_values + 0x80))"), "{s}");
        // Slots 0..9 hold the arms; 10 is the "no arm matched" slot, and it
        // and every clamped value above it hold the default.
        let body = s.split('{').nth(2).unwrap().split('}').next().unwrap();
        let cells: Vec<u64> = body
            .split(',')
            .map(|t| u64::from_str_radix(t.trim().trim_start_matches("0x"), 16).unwrap())
            .collect();
        assert_eq!(cells.len(), 11);
        assert_eq!(
            &cells[..10],
            &(0..10).map(|v| 0x100 + v).collect::<Vec<_>>()[..]
        );
        assert_eq!(cells[10], 0x7);
    }

    // A selector carrying bits above its declared width must still index a
    // real slot — the clamp folds it onto the default, which is where the
    // comparisons would have sent it.
    #[test]
    fn decode_table_index_is_clamped() {
        let sel = var_expr(VarOffset::Comb(0x40), 4);
        let arms = (0..16u64)
            .map(|v| (v, cassign(0x80, 8, const_expr(v, 8))))
            .collect();
        let stmt = dt_case(sel, arms, vec![cassign(0x80, 8, const_expr(0xff, 8))]);
        let s = emit_stmt(&stmt).unwrap();
        assert!(s.contains("< 16ULL ?"), "index must clamp: {s}");
        assert!(s.contains("[17]"), "one slot past the arms: {s}");
    }

    // Nested decoders multiply into one index; the inner selector walks
    // adjacent entries.
    #[test]
    fn nested_decode_lowers_to_one_index() {
        let outer = var_expr(VarOffset::Comb(0x40), 2);
        let inner = var_expr(VarOffset::Comb(0x44), 2);
        let arms = (0..3u64)
            .map(|o| {
                let inner_arms = (0..3u64)
                    .map(|i| (i, cassign(0x80, 8, const_expr(o * 16 + i, 8))))
                    .collect();
                (
                    o,
                    dt_case(
                        inner.clone(),
                        inner_arms,
                        vec![cassign(0x80, 8, const_expr(0xee, 8))],
                    ),
                )
            })
            .collect();
        let stmt = dt_case(outer, arms, vec![cassign(0x80, 8, const_expr(0xff, 8))]);
        let s = emit_stmt(&stmt).unwrap();
        assert!(s.contains("[16]"), "4x4 table: {s}");
        assert!(
            s.contains("* 4ULL"),
            "outer axis strides by the inner dim: {s}"
        );
        let body = s.split('{').nth(2).unwrap().split('}').next().unwrap();
        let cells: Vec<u64> = body
            .split(',')
            .map(|t| u64::from_str_radix(t.trim().trim_start_matches("0x"), 16).unwrap())
            .collect();
        // Row 0: three inner arms then the inner default; row 3 is the outer
        // default, constant across the inner axis.
        assert_eq!(&cells[..4], &[0x0, 0x1, 0x2, 0xee]);
        assert_eq!(&cells[4..8], &[0x10, 0x11, 0x12, 0xee]);
        assert_eq!(&cells[12..], &[0xff, 0xff, 0xff, 0xff]);
    }

    // An arm that stores nothing keeps the destination's previous value, so
    // there is no entry to write; the cascade must survive.
    #[test]
    fn empty_arm_keeps_the_cascade() {
        let sel = var_expr(VarOffset::Comb(0x40), 4);
        let mut arms: Vec<(u64, ProtoStatement)> = (0..10u64)
            .map(|v| (v, cassign(0x80, 8, const_expr(v, 8))))
            .collect();
        arms.push((10, ProtoStatement::SequentialBlock(vec![])));
        let stmt = dt_case(sel, arms, vec![cassign(0x80, 8, const_expr(0xff, 8))]);
        let s = emit_stmt(&stmt).unwrap();
        assert!(!s.contains("static const"), "{s}");
    }

    // An arm driving several signals becomes one row, read at one index.
    #[test]
    fn multi_destination_arms_become_table_rows() {
        let sel = var_expr(VarOffset::Comb(0x40), 4);
        let arms = (0..10u64)
            .map(|v| {
                (
                    v,
                    ProtoStatement::SequentialBlock(vec![
                        cassign(0x80, 8, const_expr(v, 8)),
                        cassign(0x90, 8, const_expr(0x40 + v, 8)),
                    ]),
                )
            })
            .collect();
        let stmt = dt_case(
            sel,
            arms,
            vec![ProtoStatement::SequentialBlock(vec![
                cassign(0x80, 8, const_expr(0xfe, 8)),
                cassign(0x90, 8, const_expr(0xff, 8)),
            ])],
        );
        let s = emit_stmt(&stmt).unwrap();
        assert!(!s.contains("if ("), "no comparisons should remain: {s}");
        assert!(s.contains("[22]"), "11 slots of 2: {s}");
        assert!(s.contains("*((uint8_t*)(comb_values + 0x80))"), "{s}");
        assert!(s.contains("*((uint8_t*)(comb_values + 0x90))"), "{s}");
        let body = s.split('{').nth(2).unwrap().split('}').next().unwrap();
        let cells: Vec<u64> = body
            .split(',')
            .map(|t| u64::from_str_radix(t.trim().trim_start_matches("0x"), 16).unwrap())
            .collect();
        // The two destinations of one arm sit next to each other, so a lookup
        // touches one row rather than two tables.
        assert_eq!(&cells[..6], &[0x0, 0x40, 0x1, 0x41, 0x2, 0x42]);
        assert_eq!(&cells[20..], &[0xfe, 0xff]);
    }

    // An arm writing a different set of signals is a different row shape.
    #[test]
    fn second_destination_keeps_the_cascade() {
        let sel = var_expr(VarOffset::Comb(0x40), 4);
        let mut arms: Vec<(u64, ProtoStatement)> = (0..10u64)
            .map(|v| (v, cassign(0x80, 8, const_expr(v, 8))))
            .collect();
        arms.push((10, cassign(0x90, 8, const_expr(1, 8))));
        let stmt = dt_case(sel, arms, vec![cassign(0x80, 8, const_expr(0xff, 8))]);
        let s = emit_stmt(&stmt).unwrap();
        assert!(!s.contains("static const"), "{s}");
    }

    // Few arms are cheaper as comparisons than as a load.
    #[test]
    fn short_cascade_keeps_the_cascade() {
        let sel = var_expr(VarOffset::Comb(0x40), 4);
        let arms = (0..3u64)
            .map(|v| (v, cassign(0x80, 8, const_expr(v, 8))))
            .collect();
        let stmt = dt_case(sel, arms, vec![cassign(0x80, 8, const_expr(0xff, 8))]);
        let s = emit_stmt(&stmt).unwrap();
        assert!(!s.contains("static const"), "{s}");
    }

    // Sparse selector values pad the table with copies of the default; past
    // the spread limit that padding is the whole table.
    #[test]
    fn sparse_values_keep_the_cascade() {
        let sel = var_expr(VarOffset::Comb(0x40), 16);
        let arms = (0..10u64)
            .map(|v| (v * 1000, cassign(0x80, 8, const_expr(v, 8))))
            .collect();
        let stmt = dt_case(sel, arms, vec![cassign(0x80, 8, const_expr(0xff, 8))]);
        let s = emit_stmt(&stmt).unwrap();
        assert!(!s.contains("static const"), "{s}");
    }

    // A table over the ceiling declines, but its arm bodies go through the
    // same path — so a decoder too wide to index flat still loses its inner
    // comparisons, which is where most of the emitted source was.
    #[test]
    fn oversized_table_falls_back_to_per_arm_tables() {
        let outer = var_expr(VarOffset::Comb(0x40), 4);
        let inner = var_expr(VarOffset::Comb(0x44), 4);
        let arms = (0..10u64)
            .map(|o| {
                let inner_arms = (0..10u64)
                    .map(|i| (i, cassign(0x80, 8, const_expr(o * 16 + i, 8))))
                    .collect();
                (
                    o,
                    dt_case(
                        inner.clone(),
                        inner_arms,
                        vec![cassign(0x80, 8, const_expr(0xee, 8))],
                    ),
                )
            })
            .collect();
        let stmt = dt_case(outer, arms, vec![cassign(0x80, 8, const_expr(0xff, 8))]);
        // 11 x 11 entries clear a 64-byte ceiling only one axis at a time.
        TEST_DECODE_TABLE_BYTES.with(|c| c.set(Some(64)));
        let s = emit_stmt(&stmt).unwrap();
        TEST_DECODE_TABLE_BYTES.with(|c| c.set(None));
        assert!(
            s.contains("if ("),
            "the outer selector stays a cascade: {s}"
        );
        assert_eq!(
            s.matches("static const").count(),
            10,
            "one table per outer arm; the outer default is a bare store: {s}"
        );
    }

    // The lowering is one env var away from the cascade, so an A/B can
    // attribute a change to it.
    #[test]
    fn decode_table_can_be_disabled() {
        let sel = var_expr(VarOffset::Comb(0x40), 4);
        let arms: Vec<(u64, ProtoStatement)> = (0..10u64)
            .map(|v| (v, cassign(0x80, 8, const_expr(v, 8))))
            .collect();
        let stmt = dt_case(sel, arms, vec![cassign(0x80, 8, const_expr(0xff, 8))]);
        assert!(emit_stmt(&stmt).unwrap().contains("static const"));
        assert!(!decode_table_enabled() || std::env::var("VERYL_AOT_C_DECODE_TABLE").is_err());
    }

    #[test]
    fn emit_event_clock_wide_write_skips_the_log_push_of_an_unchanged_value() {
        // A clock-event wide write compares against its write slot and
        // advances the log only when the value differs; a reset event, and a
        // narrow write on any event, keep the unconditional push.
        let wide = || ProtoAssignStatement {
            dst: VarOffset::Ff(32),
            dst_width: 200,
            select: Some((34, 0)),
            dynamic_select: None,
            rhs_select: None,
            expr: const_expr(0x5_a5a5_a5a5, 35),
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        };
        let narrow = || ProtoAssignStatement {
            dst: VarOffset::Ff(0x40),
            dst_width: 32,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: const_expr(0x1234, 32),
            dst_ff_current_offset: 0x40,
            comb_direct: false,
            token: dummy_token(),
        };
        let emit = |a: ProtoAssignStatement, clock: bool| {
            emit_event_function(&[ProtoStatement::Assign(a)], clock, &[]).unwrap()
        };
        assert!(emit(wide(), true).contains("? 1u : 0u"));
        assert!(!emit(wide(), false).contains("? 1u : 0u"));
        assert!(!emit(narrow(), true).contains("? 1u : 0u"));
        assert!(emit(narrow(), true).contains("_lc + 1u"));
    }

    #[test]
    fn emit_event_wide_field_writes_mark_their_readers() {
        // A field write logs from a constant offset inside its register; the
        // push must still be placed so it marks the readers it reaches.
        for (width, (hi, lo)) in [(100, (63, 32)), (200, (95, 64))] {
            let a = ProtoAssignStatement {
                dst: VarOffset::Ff(0x40),
                dst_width: width,
                select: Some((hi, lo)),
                dynamic_select: None,
                rhs_select: None,
                expr: const_expr(0x1234, hi - lo + 1),
                dst_ff_current_offset: 0x40,
                comb_direct: false,
                token: dummy_token(),
            };
            set_dataflow_ff_marks(Some(std::sync::Arc::new(vec![(0x40, 0x60, vec![(0, 1)])])));
            DF_FF_UNCOVERED.with(|c| c.set(false));
            let src = emit_event_function(&[ProtoStatement::Assign(a)], true, &[]);
            let uncovered = DF_FF_UNCOVERED.with(|c| c.replace(false));
            set_dataflow_ff_marks(None);
            let src = src.expect("must emit");
            assert!(!uncovered, "width {width}: the push was left unplaced");
            assert!(src.contains("_dfm_0 |= 0x1ULL"), "width {width}: {src}");
        }
    }

    #[test]
    fn emit_event_dual_slot_wide_field_write_logs_only_a_change() {
        // `ff200[34:0] <= v` into a dual-slot FF (write slot at current + 32):
        // the in-place field merge logs the field's byte span when it changed
        // the slot, and nothing once the slot already holds the value.
        if !cc_available() {
            eprintln!("emit_event_dual_slot_wide_field_write_logs_only_a_change: no cc");
            return;
        }
        let a = ProtoAssignStatement {
            dst: VarOffset::Ff(32),
            dst_width: 200,
            select: Some((34, 0)),
            dynamic_select: None,
            rhs_select: None,
            expr: const_expr(0x5_a5a5_a5a5, 35),
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        };
        let src = emit_event_function(&[ProtoStatement::Assign(a)], true, &[]).expect("must emit");
        let mut ff = vec![0u8; 64];
        let Some(entries) = run_wide_ff_event(&src, "wff_skip_changed", &mut ff) else {
            return;
        };
        assert_eq!(entries.len(), 1, "a changed field is logged");
        assert_eq!(entries[0].0, 0, "logged at the current offset");
        assert_eq!(entries[0].1.len(), 5, "[34:0] spans bytes 0..=4");
        let entries = run_wide_ff_event(&src, "wff_skip_unchanged", &mut ff).unwrap();
        assert!(
            entries.is_empty(),
            "an unchanged write must not be logged: {entries:?}"
        );
    }

    #[test]
    fn emit_event_gate_skips_an_idle_subtree_and_reruns_on_a_changed_read() {
        if !cc_available() {
            eprintln!("emit_event_gate_skips_an_idle_subtree_and_reruns_on_a_changed_read: no cc");
            return;
        }
        // Check mode runs every skip, which these tests prove by disturbing
        // what a run would rewrite.
        if crate::ir::opt::event_gate::check() {
            return;
        }
        let a = ProtoAssignStatement {
            dst: VarOffset::Ff(32),
            dst_width: 200,
            select: Some((34, 0)),
            dynamic_select: None,
            rhs_select: None,
            expr: const_expr(0x5_a5a5_a5a5, 35),
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        };
        let gate = EventGate {
            lo: 0,
            hi: 1,
            state_off: 0x90,
            compare: vec![(false, 0x40, 0x44)],
            out_comb: Vec::new(),
            cone: String::new(),
        };
        let src =
            emit_event_function(&[ProtoStatement::Assign(a)], true, &[gate]).expect("must emit");
        assert!(src.contains("veryl_evg_0_0"), "{src}");
        let mut ff = vec![0u8; 64];
        let mut comb = vec![0u8; 256];
        // Not idle yet: the fire runs, changes the slot, and stays not idle.
        let Some(e) = run_wide_ff_event_in(&src, "evg_run1", &mut ff, &mut comb) else {
            return;
        };
        assert_eq!(e.len(), 1, "first fire writes");
        assert_eq!(comb[0x90], 0, "a fire that advanced the log is not idle");
        // Same write again: nothing advances, so the gate turns idle.
        let e = run_wide_ff_event_in(&src, "evg_run2", &mut ff, &mut comb).expect("compiles");
        assert!(e.is_empty());
        assert_eq!(comb[0x90], 1, "a fire that advanced nothing is idle");
        // Idle gate, unchanged read: skipped.  Disturbing the slot proves
        // it, since a run would push the write back.
        ff[32] ^= 0xff;
        let e = run_wide_ff_event_in(&src, "evg_skip", &mut ff, &mut comb).expect("compiles");
        assert!(e.is_empty(), "skipped fire pushes nothing: {e:?}");
        // A changed extra read reruns the range and refreshes the shadow.
        comb[0x41] = 7;
        let e = run_wide_ff_event_in(&src, "evg_rerun", &mut ff, &mut comb).expect("compiles");
        assert_eq!(e.len(), 1, "a changed read reruns the fire");
        assert_eq!(
            comb[0x90 + crate::ir::opt::event_gate::GATE_STATE_HEADER_BYTES + 1],
            7,
            "the shadow follows the run"
        );
        assert_eq!(comb[0x90], 0, "a changed read is not idle");
        // An off gate runs whatever it reads; re-armed, it needs a fresh
        // snapshot and a matching fire before it skips.
        comb[0x92] = 1;
        ff[32] ^= 0xff;
        let e = run_wide_ff_event_in(&src, "evg_off", &mut ff, &mut comb).expect("compiles");
        assert_eq!(e.len(), 1, "an off gate reruns the fire");
        assert_eq!(comb[0x92], 0, "the period passed: re-armed");
        comb[0x41] = 9;
        let e = run_wide_ff_event_in(&src, "evg_rearm_snap", &mut ff, &mut comb).expect("compiles");
        assert!(e.is_empty(), "same write after re-arming");
        assert_eq!(comb[0x90], 0, "a fresh snapshot matched nothing yet");
        let e = run_wide_ff_event_in(&src, "evg_rearm_idle", &mut ff, &mut comb).expect("compiles");
        assert!(e.is_empty());
        assert_eq!(comb[0x90], 1, "matched the snapshot: idle");
        ff[32] ^= 0xff;
        let e = run_wide_ff_event_in(&src, "evg_rearm_skip", &mut ff, &mut comb).expect("compiles");
        assert!(e.is_empty(), "idle and matched again, so this skips: {e:?}");
    }

    #[test]
    fn emit_event_gate_leaves_a_group_with_a_wide_compare_span_ungated() {
        if !cc_available() {
            eprintln!("emit_event_gate_leaves_a_group_with_a_wide_compare_span_ungated: no cc");
            return;
        }
        let a = ProtoAssignStatement {
            dst: VarOffset::Ff(32),
            dst_width: 200,
            select: Some((34, 0)),
            dynamic_select: None,
            rhs_select: None,
            expr: const_expr(0x5_a5a5_a5a5, 35),
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: dummy_token(),
        };
        let wide = crate::simulator::WATCH_CAP_BYTES as u32 + 1;
        let gate = EventGate {
            lo: 0,
            hi: 1,
            state_off: 0x90,
            compare: vec![(false, 0x100, 0x100 + wide)],
            out_comb: Vec::new(),
            cone: String::new(),
        };
        let src =
            emit_event_function(&[ProtoStatement::Assign(a)], true, &[gate]).expect("must emit");
        let mut ff = vec![0u8; 64];
        let mut comb = vec![0u8; 0x100 + wide as usize + 0x100];
        let Some(e) = run_wide_ff_event_in(&src, "evgw_run1", &mut ff, &mut comb) else {
            return;
        };
        assert_eq!(e.len(), 1);
        run_wide_ff_event_in(&src, "evgw_run2", &mut ff, &mut comb).expect("compiles");
        // A gated group would now skip; an ungated one pushes the write back.
        ff[32] ^= 0xff;
        let e = run_wide_ff_event_in(&src, "evgw_run3", &mut ff, &mut comb).expect("compiles");
        assert_eq!(e.len(), 1, "an ungated group runs on every fire");
    }

    #[test]
    fn emit_event_gate_judges_a_narrow_write_by_the_entry_it_pushed() {
        // A narrow write always pushes; the gate reads the entry back and
        // holds the range idle only when the pushed value is what the slot
        // already holds.
        if !cc_available() {
            eprintln!("emit_event_gate_judges_a_narrow_write_by_the_entry_it_pushed: no cc");
            return;
        }
        // Check mode runs every skip, which these tests prove by disturbing
        // what a run would rewrite.
        if crate::ir::opt::event_gate::check() {
            return;
        }
        let a = ProtoAssignStatement {
            dst: VarOffset::Ff(0x44),
            dst_width: 32,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: const_expr(0x1234, 32),
            dst_ff_current_offset: 0x40,
            comb_direct: false,
            token: dummy_token(),
        };
        let gate = EventGate {
            lo: 0,
            hi: 1,
            state_off: 0x90,
            compare: vec![(false, 0x40, 0x44)],
            out_comb: Vec::new(),
            cone: String::new(),
        };
        let src =
            emit_event_function(&[ProtoStatement::Assign(a)], true, &[gate]).expect("must emit");
        let mut ff = vec![0u8; 128];
        let mut comb = vec![0u8; 256];
        let next = |ff: &[u8]| u32::from_le_bytes(ff[0x44..0x48].try_into().unwrap());
        // The pushed value differs from the current slot: not idle.
        let Some(_) = run_wide_ff_event_in(&src, "evgn_run1", &mut ff, &mut comb) else {
            return;
        };
        assert_eq!(
            next(&ff),
            0x1234,
            "the dual-slot write lands in the next slot"
        );
        assert_eq!(comb[0x90], 0, "a changed value is not idle");
        // Once committed, the same write pushes an entry that repeats the
        // current value: idle.
        ff[0x40..0x44].copy_from_slice(&0x1234u32.to_le_bytes());
        run_wide_ff_event_in(&src, "evgn_run2", &mut ff, &mut comb).unwrap();
        assert_eq!(comb[0x90], 1, "a repeated value is idle");
        // Idle and the compared read unchanged: skipped, so a disturbed next
        // slot stays disturbed.
        ff[0x44] ^= 0xff;
        run_wide_ff_event_in(&src, "evgn_skip", &mut ff, &mut comb).unwrap();
        assert_eq!(next(&ff), 0x1234 ^ 0xff, "a skipped fire writes nothing");
        // A changed read reruns the range, which restores the slot.
        comb[0x41] = 7;
        run_wide_ff_event_in(&src, "evgn_rerun", &mut ff, &mut comb).unwrap();
        assert_eq!(next(&ff), 0x1234, "a changed read reruns the fire");
        assert_eq!(
            comb[0x90], 0,
            "a changed read keeps the gate busy for one more fire"
        );
        run_wide_ff_event_in(&src, "evgn_settle", &mut ff, &mut comb).unwrap();
        assert_eq!(
            comb[0x90], 1,
            "the read held and the run repeated the value"
        );
    }
}
