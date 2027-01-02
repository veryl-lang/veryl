use crate::simulator_error::SimulatorError;
use crate::{HashMap, HashSet};
use std::fmt;
use veryl_analyzer::ir as air;
use veryl_analyzer::ir::{Type, VarId, VarPath};
use veryl_analyzer::symbol::Affiliation;
use veryl_analyzer::value::Value;
use veryl_parser::resource_table::StrId;

/// Typed variable offset that encodes buffer identity (FF or Comb).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum VarOffset {
    Ff(isize),
    Comb(isize),
}

impl VarOffset {
    #[inline]
    pub fn is_ff(&self) -> bool {
        matches!(self, VarOffset::Ff(_))
    }
    #[inline]
    pub fn raw(&self) -> isize {
        match self {
            VarOffset::Ff(o) | VarOffset::Comb(o) => *o,
        }
    }
    #[inline]
    pub fn adjust(&self, ff_delta: isize, comb_delta: isize) -> Self {
        match self {
            VarOffset::Ff(o) => VarOffset::Ff(o + ff_delta),
            VarOffset::Comb(o) => VarOffset::Comb(o + comb_delta),
        }
    }
    #[inline]
    pub fn new(is_ff: bool, offset: isize) -> Self {
        if is_ff {
            VarOffset::Ff(offset)
        } else {
            VarOffset::Comb(offset)
        }
    }
    #[inline]
    pub fn to_pair(&self) -> (bool, isize) {
        (self.is_ff(), self.raw())
    }
}

/// The bytes `[lo, hi)` that `n` elements of `nb` bytes cover, element `k`
/// at `base + stride * k`.  A negative stride puts element 0 at the top.
pub fn strided_span(base: isize, stride: isize, n: usize, nb: usize) -> Option<(isize, isize)> {
    let reach = stride.checked_mul(isize::try_from(n.saturating_sub(1)).ok()?)?;
    let lo = base.checked_add(reach.min(0))?;
    let hi = base
        .checked_add(reach.max(0))?
        .checked_add(isize::try_from(nb).ok()?)?;
    Some((lo, hi))
}

/// The load/store, write-log and payload paths handle exactly these sizes.
/// Slots are packed with no alignment.
pub fn native_bytes(width: usize) -> usize {
    if width <= 8 {
        1
    } else if width <= 16 {
        2
    } else if width <= 32 {
        4
    } else if width <= 64 {
        8
    } else if width <= 128 {
        16
    } else {
        width.div_ceil(64) * 8
    }
}

/// Clip a part-select to the width the variable declares; `None` once the
/// whole window is past it.  Windows do overhang: a runtime index is clamped
/// to the last ELEMENT rather than the last legal window start, and a constant
/// one can name a position the analyzer's bounds check never evaluated.
pub fn clip_select_to_width(beg: usize, end: usize, width: usize) -> Option<(usize, usize)> {
    (end < width && beg >= end).then(|| (beg.min(width - 1), end))
}

/// The single authority for register-vs-pointer representation: a value wider
/// than a native register (`native_bytes > 16`, i.e. > 128 bit) is materialised
/// as a pointer into flat LE-u64 storage rather than an I64/I128 scalar.  Both
/// the IR-layer `builds_wide_pointer` predicate and the Cranelift backend key
/// their pointer/scalar dispatch on this, so they cannot drift apart.
pub fn is_wide_ptr(width: usize) -> bool {
    native_bytes(width) > 16
}

/// Inst-boundary cache-line padding for FF storage.  When
/// `VERYL_FF_CACHELINE_PAD=1`, each child module's FF allocation is
/// rounded up to the next 64-byte boundary, eliminating false sharing
/// between sibling Inst FF regions at the cost of ~32B per Inst.
pub fn ff_cacheline_pad_enabled() -> bool {
    use std::sync::OnceLock;
    static ENABLED: OnceLock<bool> = OnceLock::new();
    *ENABLED.get_or_init(|| std::env::var("VERYL_FF_CACHELINE_PAD").ok().as_deref() == Some("1"))
}

#[inline]
pub fn align_up_64(pos: isize) -> isize {
    (pos + 63) & !63
}

/// Returns the byte size of a single value slot (payload + optional mask_xz).
pub fn value_size(native_bytes: usize, use_4state: bool) -> usize {
    if use_4state {
        native_bytes * 2
    } else {
        native_bytes
    }
}

/// Read a native-width payload from a byte buffer pointer.
#[inline(always)]
#[allow(clippy::not_unsafe_ptr_arg_deref)]
pub fn read_payload(ptr: *const u8, nb: usize) -> u64 {
    unsafe {
        match nb {
            1 => ptr.read_unaligned() as u64,
            2 => (ptr as *const u16).read_unaligned() as u64,
            4 => (ptr as *const u32).read_unaligned() as u64,
            8 => (ptr as *const u64).read_unaligned(),
            _ => unreachable!("read_payload called with nb={}, expected 1, 2, 4 or 8", nb),
        }
    }
}

/// Read a 128-bit native-width payload from a byte buffer pointer.
#[inline(always)]
pub fn read_payload_128(ptr: *const u8) -> u128 {
    unsafe { (ptr as *const u128).read_unaligned() }
}

/// Write a native-width payload to a byte buffer pointer.
#[inline(always)]
#[allow(clippy::not_unsafe_ptr_arg_deref)]
pub fn write_payload(ptr: *mut u8, nb: usize, val: u64) {
    unsafe {
        match nb {
            1 => ptr.write_unaligned(val as u8),
            2 => (ptr as *mut u16).write_unaligned(val as u16),
            4 => (ptr as *mut u32).write_unaligned(val as u32),
            8 => (ptr as *mut u64).write_unaligned(val),
            _ => unreachable!("write_payload called with nb={}, expected 1, 2, 4 or 8", nb),
        }
    }
}

/// Write a 128-bit native-width payload to a byte buffer pointer.
#[inline(always)]
pub fn write_payload_128(ptr: *mut u8, val: u128) {
    unsafe { (ptr as *mut u128).write_unaligned(val) }
}

/// Read a full Value from native byte storage.
///
/// # Safety
/// `ptr` must point to a valid buffer of at least `nb * (1 + use_4state as usize)` bytes.
pub unsafe fn read_native_value(
    ptr: *const u8,
    nb: usize,
    use_4state: bool,
    width: u32,
    signed: bool,
) -> Value {
    unsafe {
        if nb > 16 {
            let payload = std::slice::from_raw_parts(ptr, nb);
            let zeros;
            let mask_xz_slice: &[u8] = if use_4state {
                std::slice::from_raw_parts(ptr.add(nb), nb)
            } else {
                zeros = vec![0u8; nb];
                &zeros
            };
            Value::from_le_bytes(payload, mask_xz_slice, width as usize, signed)
        } else if nb == 16 {
            let payload = read_payload_128(ptr);
            let mask_xz = if use_4state {
                read_payload_128(ptr.add(nb))
            } else {
                0u128
            };
            Value::from_u128(payload, mask_xz, width as usize, signed)
        } else {
            let payload = read_payload(ptr, nb);
            let mask_xz = if use_4state {
                read_payload(ptr.add(nb), nb)
            } else {
                0
            };
            Value::U64(veryl_analyzer::value::ValueU64 {
                payload,
                mask_xz,
                width,
                signed,
            })
        }
    }
}

/// Write a Value into native byte storage.
///
/// # Safety
/// `ptr` must point to a valid buffer of at least `nb * (1 + use_4state as usize)` bytes.
pub unsafe fn write_native_value(ptr: *mut u8, nb: usize, use_4state: bool, val: &Value) {
    unsafe {
        if nb > 16 {
            let payload_buf = std::slice::from_raw_parts_mut(ptr, nb);
            val.write_payload_to_bytes(payload_buf);
            if use_4state {
                let mask_xz_buf = std::slice::from_raw_parts_mut(ptr.add(nb), nb);
                val.write_mask_xz_to_bytes(mask_xz_buf);
            }
        } else if nb == 16 {
            let payload = val.payload_u128();
            write_payload_128(ptr, payload);
            if use_4state {
                let mask_xz = val.mask_xz_u128();
                write_payload_128(ptr.add(nb), mask_xz);
            }
        } else {
            match val {
                Value::U64(v) => {
                    write_payload(ptr, nb, v.payload);
                    if use_4state {
                        write_payload(ptr.add(nb), nb, v.mask_xz);
                    }
                }
                Value::BigUint(_) => {
                    unreachable!("BigUint with nb < 16");
                }
            }
        }
    }
}

#[derive(Clone, Debug)]
pub struct Variable {
    pub path: VarPath,
    pub r#type: Type,
    pub width: usize,
    pub native_bytes: usize,
    pub current_values: Vec<*mut u8>,
    pub next_values: Vec<*mut u8>,
    /// For a runtime `string` (which stores a `string_pool` handle), the
    /// width of the bytes of its text, `None` when not known before the
    /// simulation starts. Only the wave dumper reads it, to declare the
    /// variable as its text.
    pub string_width: Option<usize>,
    /// Left out of a dumped waveform (`#[nodump]`).
    pub nodump: bool,
}

impl fmt::Display for Variable {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut ret = String::new();

        for (i, &ptr) in self.current_values.iter().enumerate() {
            let value = unsafe {
                read_native_value(ptr, self.native_bytes, false, self.width as u32, false)
            };
            ret.push_str(&format!("{}[{}] = {:x};\n", self.path, i, value));
        }

        ret.trim_end().fmt(f)
    }
}

#[derive(Clone, Debug)]
pub struct VariableElement {
    /// Native storage width in bytes (4 or 8)
    pub native_bytes: usize,
    /// Typed byte offset of current value from ff_buf[0] (Ff) or comb_buf[0] (Comb)
    pub current: VarOffset,
    /// byte offset of next value from ff_buf[0]; meaningful only when is_ff == true
    pub next_offset: isize,
}

impl VariableElement {
    #[inline]
    pub fn is_ff(&self) -> bool {
        self.current.is_ff()
    }
    #[inline]
    pub fn current_offset(&self) -> isize {
        self.current.raw()
    }
}

/// The part of a variable's metadata that does not depend on where it is
/// stored.  Relocating a subtree or relaying out the comb buffer rewrites only
/// `VariableMeta::elements`, so the copies share this.
#[derive(Clone, Debug)]
pub struct VariableShape {
    pub path: VarPath,
    pub r#type: Type,
    pub width: usize,
    pub native_bytes: usize,
    /// initial value for each element; used when instantiating
    pub initial_values: Vec<Value>,
    /// All elements share one buffer kind, giving the array a single stride for
    /// runtime indexing; false for a genuinely mixed comb/FF array.
    pub uniform_buffer: bool,
    /// For a `string` variable, which holds a `string_pool` handle of its
    /// text (see `collect_string_widths`), the width of the bytes of its text
    /// that an operation on its bits sees; `None` when the length of its text
    /// is not known before the simulation starts.
    pub string_width: Option<usize>,
    /// Left out of a dumped waveform (`#[nodump]`).
    pub nodump: bool,
}

#[derive(Clone, Debug)]
pub struct VariableMeta {
    pub shape: std::sync::Arc<VariableShape>,
    pub elements: Vec<VariableElement>,
}

impl std::ops::Deref for VariableMeta {
    type Target = VariableShape;
    fn deref(&self) -> &VariableShape {
        &self.shape
    }
}

impl VariableMeta {
    /// Returns (base_current_offset, base_next_offset, stride, is_ff) for dynamic indexing.
    pub fn dynamic_index_info(&self) -> Option<(isize, isize, isize, bool)> {
        // A mixed comb/FF array has no single stride; bail so the caller raises
        // a clean unsupported diagnostic instead of computing a garbage stride.
        if !self.uniform_buffer {
            return None;
        }
        let first = self.elements.first()?;
        let is_ff = first.is_ff();
        let stride = if self.elements.len() > 1 {
            self.elements[1].current_offset() - self.elements[0].current_offset()
        } else {
            // Single-element: compute stride from native_bytes
            // FF: [current vs][next vs] → stride = 2 * vs
            // Comb: [vs] → stride = vs
            // vs is already accounted for in the layout, but for single elements
            // we need to provide a sensible stride for bounds checking.
            // Use the offset gap between current and next as the half-stride for FF.
            if is_ff {
                (first.next_offset - first.current_offset()) * 2
            } else {
                // Cannot determine from single element; use value_size as stride
                // This only matters for dynamic index bounds, so any positive value works.
                first.native_bytes as isize
            }
        };
        Some((first.current_offset(), first.next_offset, stride, is_ff))
    }
}

pub(crate) fn packed_arrays_enabled() -> bool {
    static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ENABLED.get_or_init(|| std::env::var("VERYL_AOT_C_PACKED_ARRAYS").as_deref() != Ok("0"))
}

/// Compute offset-based VariableMeta for each variable using native-width byte storage.
///
/// Returns `(variable_meta, ff_bytes, comb_bytes)`.
/// `ff_bytes` / `comb_bytes` are the number of bytes allocated by this module only
/// (not including the start offset).
/// Iterates variables sorted by VarId so the iteration order is deterministic
/// and matches the buffer allocation order in `fill_buffers`.
/// A const lifted out of a package gets a synthesized `__const_…` path, which
/// means nothing to a reader. `__` is reserved, so no source name collides.
fn report_subject(v: &air::Variable) -> String {
    let path = v.path.to_string();
    if path.starts_with("__const_") {
        "this constant".to_string()
    } else {
        format!("\"{path}\"")
    }
}

/// The runtime `string` variables of a module. Every one stores a 64-bit
/// `string_pool` handle; `widths` gives the width at which a read of its bits
/// (a select, a concatenation, an assignment to a non-string, an ordering
/// comparison, ...) sees the bytes of its text.
#[derive(Default)]
pub struct StringLayout {
    /// Width of the bytes of each runtime `string` variable's text: the
    /// widest text any assignment can store into it, or `None` when its text
    /// comes from outside what this module's scan sees (a port, a function
    /// argument, a hierarchical reference, a runtime argument), so its length
    /// is not known before the simulation starts.
    pub widths: HashMap<VarId, Option<usize>>,
}

/// The width of the bytes of each runtime `string` variable's text: the
/// widest text any assignment can store into it. A string read from another
/// string variable takes that variable's width, hence the fixed point; one
/// whose text comes from outside the module has no known width.
pub fn collect_string_widths(
    variables: &HashMap<VarId, air::Variable>,
    functions: &HashMap<VarId, air::Function>,
    decls: &[air::Declaration],
) -> Result<StringLayout, SimulatorError> {
    let mut assigns: Vec<(VarId, &air::Expression)> = Vec::new();
    let mut unknown: HashSet<VarId> = HashSet::default();
    for decl in decls {
        let stmts = match decl {
            air::Declaration::Comb(x) => &x.statements,
            air::Declaration::Ff(x) => &x.statements,
            air::Declaration::Initial(x) => &x.statements,
            air::Declaration::Final(x) => &x.statements,
            air::Declaration::Inst(x) => {
                // A child's output carries text the child module sized.
                for output in &x.outputs {
                    unknown.extend(output.dst.iter().map(|x| x.id));
                }
                continue;
            }
            _ => continue,
        };
        for stmt in stmts {
            collect_string_assigns(stmt, variables, &mut assigns, &mut unknown);
        }
    }
    for function in functions.values() {
        for body in &function.functions {
            for stmt in &body.statements {
                collect_string_assigns(stmt, variables, &mut assigns, &mut unknown);
            }
        }
    }
    let mut widths: HashMap<VarId, Option<usize>> = HashMap::default();
    for (id, v) in variables {
        if v.r#type.is_string() && !matches!(v.kind, air::VarKind::Param | air::VarKind::Const) {
            // A module's input port or a function's argument takes its text
            // from the other side of the connection or the call.
            let from_outside =
                matches!(v.kind, air::VarKind::Input | air::VarKind::Inout) || unknown.contains(id);
            let width = if from_outside {
                None
            } else {
                Some(v.value.iter().map(|x| x.width()).max().unwrap_or(0))
            };
            widths.insert(*id, width);
        }
    }

    loop {
        let mut changed = false;
        for (id, expr) in &assigns {
            let width = string_expr_width(expr, &widths, functions);
            if let Some(x) = widths.get_mut(id)
                && let Some(current) = *x
            {
                match width {
                    None => {
                        *x = None;
                        changed = true;
                    }
                    Some(width) if width > current => {
                        *x = Some(width);
                        changed = true;
                    }
                    _ => {}
                }
            }
        }
        if !changed {
            break;
        }
    }
    Ok(StringLayout { widths })
}

fn collect_string_assigns<'a>(
    stmt: &'a air::Statement,
    variables: &HashMap<VarId, air::Variable>,
    out: &mut Vec<(VarId, &'a air::Expression)>,
    unknown: &mut HashSet<VarId>,
) {
    match stmt {
        // A function's output argument carries text the call sets.
        air::Statement::FunctionCall(x) => {
            for dsts in x.outputs.values() {
                unknown.extend(dsts.iter().map(|x| x.id));
            }
        }
        // A runtime argument's text is known only once the simulation runs.
        air::Statement::TbMethodCall(x) => {
            if let air::TbMethod::RuntimeArg {
                op: air::RuntimeArgOp::GetString { .. },
                ..
            } = &x.method
                && let Some(dst) = &x.ret
            {
                unknown.insert(dst.id);
            }
        }
        // A formatted text is known only once the call runs.
        air::Statement::SystemFunctionCall(x) => {
            if let air::SystemFunctionKind::Sformat(output, _) = &x.kind {
                unknown.extend(output.local().iter().map(|x| x.id));
            }
        }
        air::Statement::Assign(x) => {
            for dst in &x.dst {
                if variables.get(&dst.id).is_some_and(|v| v.r#type.is_string()) {
                    out.push((dst.id, &x.expr));
                }
            }
        }
        air::Statement::If(x) => {
            for s in x.true_side.iter().chain(&x.false_side) {
                collect_string_assigns(s, variables, out, unknown);
            }
        }
        air::Statement::IfReset(x) => {
            for s in x.true_side.iter().chain(&x.false_side) {
                collect_string_assigns(s, variables, out, unknown);
            }
        }
        air::Statement::Case(x) => {
            for arm in &x.arms {
                for s in &arm.body {
                    collect_string_assigns(s, variables, out, unknown);
                }
            }
            for s in &x.default {
                collect_string_assigns(s, variables, out, unknown);
            }
        }
        air::Statement::For(x) => {
            for s in &x.body {
                collect_string_assigns(s, variables, out, unknown);
            }
        }
        _ => {}
    }
}

fn string_expr_width(
    expr: &air::Expression,
    widths: &HashMap<VarId, Option<usize>>,
    functions: &HashMap<VarId, air::Function>,
) -> Option<usize> {
    match expr {
        air::Expression::Term(factor) => match factor.as_ref() {
            air::Factor::Variable(id, _, _, _) if widths.contains_key(id) => {
                *widths.get(id).unwrap()
            }
            air::Factor::HierVariable(x) if x.comptime.r#type.is_string() => None,
            // A formatted text is known only once the call runs.
            air::Factor::SystemFunctionCall(x)
                if matches!(x.kind, air::SystemFunctionKind::Sformatf(_)) =>
            {
                None
            }
            air::Factor::FunctionCall(call)
                if let Some(body) = functions
                    .get(&call.id)
                    .and_then(|f| f.get_function(call.index.as_deref().unwrap_or(&[])))
                    && let Some(ret) = body.ret
                    && let Some(width) = widths.get(&ret) =>
            {
                width.map(|x| x.max(comptime_string_width(factor.comptime())))
            }
            _ => Some(comptime_string_width(factor.comptime())),
        },
        air::Expression::Ternary(_, x, y, _) => {
            let x = string_expr_width(x, widths, functions)?;
            let y = string_expr_width(y, widths, functions)?;
            Some(x.max(y))
        }
        // A concatenation of strings is taken as of unknown length: it can
        // feed a text back into itself (`s = {s, "x"}`), growing it each time
        // it runs.
        air::Expression::Concatenation(_, comptime) if comptime.r#type.is_string() => None,
        _ => Some(comptime_string_width(expr.comptime())),
    }
}

fn comptime_string_width(comptime: &air::Comptime) -> usize {
    let value_width = match &comptime.value {
        air::ValueVariant::Numeric(x) => x.width(),
        _ => 0,
    };
    let type_width = comptime.r#type.total_width().unwrap_or(0);
    value_width.max(type_width)
}

#[allow(clippy::too_many_arguments)]
pub fn create_variable_meta(
    src: &HashMap<VarId, air::Variable>,
    string_widths: &StringLayout,
    ff_table: &air::FfTable,
    multi_rmw_set: &HashSet<(VarId, usize)>,
    dyn_indexed: &HashSet<VarId>,
    use_4state: bool,
    ff_start_bytes: isize,
    comb_start_bytes: isize,
) -> Result<(HashMap<VarId, VariableMeta>, usize, usize), SimulatorError> {
    let mut ff_pos: isize = ff_start_bytes;
    let mut comb_pos: isize = comb_start_bytes;

    let mut src_sorted: Vec<_> = src.iter().collect();
    src_sorted.sort_by_key(|(k, _)| **k);

    // Temporary diagnostic (VERYL_VARMETA_DUMP=1): print VarId -> path in
    // allocation order to localize run-to-run VarId permutations.
    if std::env::var("VERYL_VARMETA_DUMP").as_deref() == Ok("1") {
        for (k, v) in &src_sorted {
            eprintln!("[varmeta] {:?} {:?}", k, v.path);
        }
    }

    let mut variables = HashMap::default();

    for (k, v) in src_sorted {
        // `string`-typed params/consts have no well-defined native byte
        // width; they are always comptime-inlined so no runtime storage
        // is needed.
        if matches!(v.kind, air::VarKind::Param | air::VarKind::Const)
            && v.r#type.kind == air::TypeKind::String
        {
            continue;
        }
        // In practice a `$sv::` constant, whose value lives in external
        // SystemVerilog. Reported here because only this loop knows which
        // variable carries the width.
        let string_width = string_widths.widths.get(k).copied();
        let is_string = string_width.is_some();
        let string_width = string_width.flatten();
        let width = if is_string {
            crate::string_pool::HANDLE_WIDTH
        } else {
            v.r#type
                .total_width()
                .ok_or_else(|| SimulatorError::undetermined_width(&report_subject(v), &v.token))?
        };

        // Analyzer collapses all-same initial arrays down to a single
        // template value (eval_variable), so derive the real array length
        // from the type.
        let total_array = v.r#type.total_array().unwrap_or(v.value.len());
        let total_array = total_array.max(v.value.len()).max(1);

        // Classify each element by its own driver: a comb-driven element
        // (`assign`) must not land in the FF dual-slot buffer, which would
        // register it and add a one-cycle delay (sarugaku bug #8: r_locrange).
        // Exception: a runtime-indexed array needs one uniform buffer/stride for
        // DynamicVariable access, yet the FfTable only flags its base element --
        // so force every element to FF for the arrays in `dyn_indexed`, and for
        // an array whose every element is written in always_ff and that is read
        // at a runtime index.
        let any_ff = (0..total_array).any(|i| ff_table.is_ff(v.id, i));
        let all_ff = (0..total_array).all(|i| ff_table.is_ff(v.id, i));
        let dyn_read = ff_table.range_refered.contains_key(&v.id)
            && (0..total_array).all(|i| ff_table.writers(v.id, i).0.is_some());
        let force_ff = any_ff && total_array > 1 && (dyn_indexed.contains(&v.id) || dyn_read);
        // Lets `dynamic_index_info` reject a runtime index into a mixed array
        // in O(1).
        let uniform_buffer = force_ff || all_ff || !any_ff;

        let is_ff_var = if total_array > 1 {
            force_ff || all_ff
        } else {
            ff_table.is_ff(v.id, 0)
        };
        let nb = native_bytes(width);
        let vs = value_size(nb, use_4state);

        // A mixed array already has no dynamic stride. Its statically addressed
        // FFs can also drop their next slots when no element needs forwarding.
        let pack_mixed =
            !use_4state && !uniform_buffer && matches!(nb, 1 | 2 | 4) && packed_arrays_enabled();
        let packed_ff = (is_ff_var || pack_mixed)
            && !(0..total_array).any(|i| multi_rmw_set.contains(&(v.id, i)));

        // `v.value.len() < total_array` means the analyzer supplied only
        // the template entry — replicate it across all elements.
        let template_mode = v.value.len() < total_array;

        let mut elements = Vec::with_capacity(total_array);
        let mut initial_values = if template_mode {
            Vec::with_capacity(1)
        } else {
            Vec::with_capacity(total_array)
        };

        for i in 0..total_array {
            if force_ff || ff_table.is_ff(v.id, i) {
                let current_offset = ff_pos;
                if packed_ff {
                    // Sentinel: next == current, only `vs` bytes occupied.
                    elements.push(VariableElement {
                        native_bytes: nb,
                        current: VarOffset::Ff(current_offset),
                        next_offset: current_offset,
                    });
                    ff_pos += vs as isize;
                } else {
                    let next_offset = ff_pos + vs as isize;
                    elements.push(VariableElement {
                        native_bytes: nb,
                        current: VarOffset::Ff(current_offset),
                        next_offset,
                    });
                    ff_pos += (vs * 2) as isize; // current + next
                }
            } else {
                let current_offset = comb_pos;
                elements.push(VariableElement {
                    native_bytes: nb,
                    current: VarOffset::Comb(current_offset),
                    next_offset: 0,
                });
                comb_pos += vs as isize;
            }

            if template_mode && i > 0 {
                continue;
            }
            let raw = if let Some(val) = v.value.get(i) {
                val.clone()
            } else if let Some(template) = v.value.first() {
                template.clone()
            } else {
                Value::new_x(width, v.r#type.signed)
            };
            let mut val = if is_string {
                // The text of a string initial value; X (no value) is the
                // empty text.
                let handle = if raw.is_xz() {
                    0
                } else {
                    crate::string_pool::from_value(&raw, raw.width())
                };
                Value::new(handle, width, false)
            } else {
                raw
            };
            if !use_4state {
                val.clear_xz();
            }
            initial_values.push(val);
        }

        let meta = VariableMeta {
            shape: std::sync::Arc::new(VariableShape {
                path: v.path.clone(),
                r#type: v.r#type.clone(),
                width,
                native_bytes: nb,
                initial_values,
                uniform_buffer,
                string_width,
                nodump: v.nodump || v.affiliation == Affiliation::Function,
            }),
            elements,
        };
        variables.insert(*k, meta);
    }

    #[cfg(debug_assertions)]
    {
        let ff_end = ff_pos;
        let comb_end = comb_pos;
        for meta in variables.values() {
            for elem in &meta.elements {
                let off = elem.current_offset();
                match elem.current {
                    VarOffset::Ff(_) => debug_assert!(
                        off >= ff_start_bytes && off < ff_end,
                        "FF offset {} out of range [{}, {})",
                        off,
                        ff_start_bytes,
                        ff_end
                    ),
                    VarOffset::Comb(_) => debug_assert!(
                        off >= comb_start_bytes && off < comb_end,
                        "Comb offset {} out of range [{}, {})",
                        off,
                        comb_start_bytes,
                        comb_end
                    ),
                }
            }
        }
    }

    Ok((
        variables,
        (ff_pos - ff_start_bytes) as usize,
        (comb_pos - comb_start_bytes) as usize,
    ))
}

/// Hierarchical variable metadata tree: each module has its own variable_meta
/// and a list of child modules.
#[derive(Clone, Debug)]
pub struct ModuleVariableMeta {
    pub name: StrId,
    /// Generate-block prefix addressing this node (e.g. `["g_leaf[0]"]`), from
    /// `air::InstDeclaration::hierarchy`; empty for a plain instance or the top.
    pub hierarchy: Vec<StrId>,
    /// A `#[test]` / `#[testbench]` module, whose variables no pass may leave
    /// stale (see `test_module_storage`).
    pub is_test: bool,
    pub variable_meta: HashMap<VarId, VariableMeta>,
    /// Shared: tests reusing a subtree share its metadata too.
    pub children: std::sync::Arc<Vec<ModuleVariableMeta>>,
    /// The instance and everything below it are left out of a dumped
    /// waveform (`#[nodump]`).
    pub nodump: bool,
}

/// The storage of every variable of the `#[test]` / `#[testbench]` modules at
/// or below a module, itself described by `is_test` and `variable_meta`.  A
/// testbench component reads it by path at any time of the run, which no
/// statement shows, so every pass that could leave it stale must keep it.  The
/// other modules' variables are not covered.
pub fn test_module_storage(
    is_test: bool,
    variable_meta: &HashMap<VarId, VariableMeta>,
    children: &[ModuleVariableMeta],
) -> HashSet<VarOffset> {
    let mut ret = HashSet::default();
    let mut add = |meta: &HashMap<VarId, VariableMeta>| {
        for meta in meta.values() {
            ret.extend(meta.elements.iter().map(|x| x.current));
        }
    };
    if is_test {
        add(variable_meta);
    }
    let mut stack: Vec<_> = children.iter().collect();
    while let Some(x) = stack.pop() {
        if x.is_test {
            add(&x.variable_meta);
        }
        stack.extend(x.children.iter());
    }
    ret
}

impl ModuleVariableMeta {
    /// The instance's name below its parent, generate blocks included.
    pub fn qualified_name(&self) -> String {
        qualified_name(&self.hierarchy, self.name)
    }
}

fn qualified_name(hierarchy: &[StrId], name: StrId) -> String {
    let mut ret = String::new();
    for x in hierarchy {
        ret.push_str(&x.to_string());
        ret.push('.');
    }
    ret.push_str(&name.to_string());
    ret
}

/// Hierarchical variable tree with resolved pointers into the flat buffers.
/// A module's own variables are resolved; its children are resolved from the
/// shared metadata when asked for, since a large design holds far more
/// variables below its top than any caller looks at.
#[derive(Clone, Debug)]
pub struct ModuleVariables {
    pub name: StrId,
    /// See `ModuleVariableMeta::hierarchy`.
    pub hierarchy: Vec<StrId>,
    pub variables: HashMap<VarId, Variable>,
    children: std::sync::Arc<Vec<ModuleVariableMeta>>,
    ff_base: *mut u8,
    comb_base: *mut u8,
}

impl fmt::Display for ModuleVariables {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.fmt_with_indent(f, 0)
    }
}

impl ModuleVariables {
    pub(crate) fn new(meta: &ModuleVariableMeta, ff_base: *mut u8, comb_base: *mut u8) -> Self {
        let mut variables = HashMap::default();
        for (id, meta) in &meta.variable_meta {
            let mut current_values: Vec<*mut u8> = vec![];
            let mut next_values: Vec<*mut u8> = vec![];
            for element in &meta.elements {
                let current = unsafe {
                    let base = if element.is_ff() { ff_base } else { comb_base };
                    base.add(element.current_offset() as usize)
                };
                current_values.push(current);
                if element.is_ff() {
                    next_values.push(unsafe { ff_base.add(element.next_offset as usize) });
                }
            }
            variables.insert(
                *id,
                Variable {
                    path: meta.path.clone(),
                    r#type: meta.r#type.clone(),
                    width: meta.width,
                    native_bytes: meta.native_bytes,
                    current_values,
                    next_values,
                    string_width: meta.string_width,
                    nodump: meta.nodump,
                },
            );
        }
        Self {
            name: meta.name,
            hierarchy: meta.hierarchy.clone(),
            variables,
            children: std::sync::Arc::clone(&meta.children),
            ff_base,
            comb_base,
        }
    }

    /// Every variable here and in the descendants, as its type, native byte
    /// width and the addresses of its current then next elements, without
    /// building the descendants' tables: those clone each variable's path and
    /// type.
    pub(crate) fn for_each_storage(&self, mut f: impl FnMut(&Type, usize, &[*mut u8])) {
        fn walk(
            metas: &[ModuleVariableMeta],
            ff_base: *mut u8,
            comb_base: *mut u8,
            buf: &mut Vec<*mut u8>,
            f: &mut impl FnMut(&Type, usize, &[*mut u8]),
        ) {
            for m in metas {
                for meta in m.variable_meta.values() {
                    buf.clear();
                    for element in &meta.elements {
                        let base = if element.is_ff() { ff_base } else { comb_base };
                        buf.push(unsafe { base.add(element.current_offset() as usize) });
                    }
                    for element in meta.elements.iter().filter(|e| e.is_ff()) {
                        buf.push(unsafe { ff_base.add(element.next_offset as usize) });
                    }
                    f(&meta.r#type, meta.native_bytes, buf);
                }
                walk(&m.children, ff_base, comb_base, buf, f);
            }
        }
        let mut buf = Vec::new();
        for var in self.variables.values() {
            buf.clear();
            buf.extend(var.current_values.iter().chain(&var.next_values).copied());
            f(&var.r#type, var.native_bytes, &buf);
        }
        walk(
            &self.children,
            self.ff_base,
            self.comb_base,
            &mut buf,
            &mut f,
        );
    }

    /// How many addresses `for_each_storage` passes in total, without
    /// computing them.
    pub(crate) fn storage_len(&self) -> usize {
        fn walk(metas: &[ModuleVariableMeta]) -> usize {
            metas
                .iter()
                .map(|m| {
                    let own: usize = m
                        .variable_meta
                        .values()
                        .map(|meta| {
                            meta.elements.len() + meta.elements.iter().filter(|e| e.is_ff()).count()
                        })
                        .sum();
                    own + walk(&m.children)
                })
                .sum()
        }
        let own: usize = self
            .variables
            .values()
            .map(|var| var.current_values.len() + var.next_values.len())
            .sum();
        own + walk(&self.children)
    }

    /// Every variable here and in the descendants, as its type and the address
    /// of its first current element.  Unlike `for_each_storage` it costs one
    /// step per variable, not per element, so it suits a lookup by address.
    pub(crate) fn for_each_first_storage(&self, mut f: impl FnMut(&Type, *mut u8)) {
        fn walk(
            metas: &[ModuleVariableMeta],
            ff_base: *mut u8,
            comb_base: *mut u8,
            f: &mut impl FnMut(&Type, *mut u8),
        ) {
            for m in metas {
                for meta in m.variable_meta.values() {
                    if let Some(element) = meta.elements.first() {
                        let base = if element.is_ff() { ff_base } else { comb_base };
                        f(&meta.r#type, unsafe {
                            base.add(element.current_offset() as usize)
                        });
                    }
                }
                walk(&m.children, ff_base, comb_base, f);
            }
        }
        for var in self.variables.values() {
            if let Some(&ptr) = var.current_values.first() {
                f(&var.r#type, ptr);
            }
        }
        walk(&self.children, self.ff_base, self.comb_base, &mut f);
    }

    pub fn children(&self) -> impl Iterator<Item = ModuleVariables> + '_ {
        self.children
            .iter()
            .map(|m| ModuleVariables::new(m, self.ff_base, self.comb_base))
    }

    /// See `ModuleVariableMeta::qualified_name`.
    pub fn qualified_name(&self) -> String {
        qualified_name(&self.hierarchy, self.name)
    }

    /// The variables `path` names, here or through child instances.  An
    /// instance in a generate block is addressed by its full path
    /// (`dut.g[0].u.x`), as testbench references address it.  Scopes of one
    /// module may hold variables of the same path, so there can be several.
    pub fn find_variables(&self, path: &VarPath) -> Vec<Variable> {
        let mut ret = vec![];
        for child in self.children.iter() {
            if let Some(n) = air::qualified_prefix_len(&child.hierarchy, child.name, &path.0)
                && n < path.0.len()
            {
                let child = ModuleVariables::new(child, self.ff_base, self.comb_base);
                ret.extend(child.find_variables(&VarPath::from_slice(&path.0[n..])));
            }
        }
        ret.extend(self.variables.values().filter(|x| x.path == *path).cloned());
        ret
    }

    /// The children that belong in a dumped waveform. `#[nodump]` instances
    /// are skipped on the metadata, before their variables are resolved: a
    /// large simulation-only memory would otherwise be built just to be
    /// thrown away.
    pub(crate) fn dumped_children(&self) -> impl Iterator<Item = ModuleVariables> + '_ {
        self.children
            .iter()
            .filter(|m| !m.nodump)
            .map(|m| ModuleVariables::new(m, self.ff_base, self.comb_base))
    }

    fn fmt_with_indent(&self, f: &mut fmt::Formatter<'_>, indent: usize) -> fmt::Result {
        let prefix = "  ".repeat(indent);
        writeln!(f, "{}module {}:", prefix, self.name)?;
        let mut variables: Vec<_> = self.variables.iter().collect();
        variables.sort_by(|a, b| a.0.cmp(b.0));
        for (_, x) in variables {
            for line in format!("{}", x).lines() {
                writeln!(f, "{}  {}", prefix, line)?;
            }
        }
        for child in self.children() {
            child.fmt_with_indent(f, indent + 1)?;
        }
        Ok(())
    }
}
