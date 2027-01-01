//! Memory for generated code.
//!
//! Code is packed tightly, in compile (≈ schedule) order, into a shared
//! executable arena: one mmap per function scatters thousands of small
//! functions across the address space, and the settle loop, whose per-run cost
//! is dominated by L1-icache misses, then gets no spatial locality between
//! consecutively dispatched functions. Blocks are never unmapped: artifacts
//! cached across tests may outlive any single simulator, and the whole arena
//! stays far smaller than a page for each function would make it.

use crate::backend::native::{Code, set_address, wir::Symbol};
use crate::ir::interp;

/// Makes `code` executable: in the shared arena, else in a mapping of its
/// own that the caller keeps.
pub fn publish(code: &[u8]) -> Option<(*const u8, Option<memmap2::Mmap>)> {
    publish_with(code, |_, _| ())
}

/// `publish` with a last change to the code where it knows its address.
fn publish_with(
    code: &[u8],
    set: impl Fn(&mut [u8], u64),
) -> Option<(*const u8, Option<memmap2::Mmap>)> {
    if let Some(p) = arena::alloc(code, &set) {
        return Some((p, None));
    }
    let own = alone(code, set)?;
    Some((own.as_ptr(), Some(own)))
}

/// Makes `code` executable in a mapping of its own, after a last change by
/// `set` where it knows its address.
pub fn alone(code: &[u8], set: impl Fn(&mut [u8], u64)) -> Option<memmap2::Mmap> {
    let mut buffer = memmap2::MmapOptions::new()
        .len(code.len())
        .map_anon()
        .ok()?;
    buffer.copy_from_slice(code);
    let at = buffer.as_ptr() as u64;
    set(&mut buffer, at);
    let buffer = buffer.make_exec().ok()?;
    // Linux does this as it makes the pages executable.
    #[cfg(all(target_arch = "aarch64", any(target_os = "macos", windows)))]
    // SAFETY: the whole of a live mapping.
    unsafe {
        icache::sync(buffer.as_ptr(), buffer.len())
    };
    Some(buffer)
}

/// Makes `code` executable with the addresses it names, `given` those the
/// program does not know.
pub fn place(code: &Code, given: &[u64]) -> Option<(*const u8, Option<memmap2::Mmap>)> {
    // Looked up first: finding one may itself place code.
    let to: Vec<u64> = code
        .symbols
        .iter()
        .map(|&(_, s)| match s {
            Symbol::Given(n) => given[n as usize],
            // Counted from the code, which has no place yet.
            Symbol::Data(n) => (code.data + n) as u64,
            Symbol::Counters => code.counters.as_ref().expect("it counts").address(),
            _ => address(s),
        })
        .collect();
    publish_with(&code.bytes, |bytes, at| {
        for (&(o, s), &to) in code.symbols.iter().zip(&to) {
            let from = if matches!(s, Symbol::Data(_)) { at } else { 0 };
            set_address(bytes, o as usize, from + to);
        }
    })
}

/// Where a function or static of the program is.
pub fn address(s: Symbol) -> u64 {
    use crate::backend::lir::eval;
    use crate::backend::runtime::dirty_sink;
    let at = match s {
        Symbol::Sdiv => eval::sdiv64 as *const (),
        Symbol::Srem => eval::srem64 as *const (),
        Symbol::Pow => eval::pow64 as *const (),
        Symbol::WideMul => crate::wide_ops::wide_mul as *const (),
        Symbol::Print => interp::event_print as *const (),
        Symbol::DirtySink => dirty_sink() as *const (),
        Symbol::HierRun => crate::ir::run::hier::hier_run as *const (),
        Symbol::HierRunBatch => crate::ir::run::hier::hier_run_batch as *const (),
        Symbol::Caller => crate::backend::runtime::caller() as *const (),
        Symbol::Given(_) | Symbol::Data(_) | Symbol::Counters => unreachable!("not the program's"),
    };
    at as u64
}

#[cfg(all(
    any(target_os = "linux", target_os = "macos", windows),
    any(target_arch = "x86_64", target_arch = "aarch64")
))]
mod arena {
    use std::sync::Mutex;

    struct Arena {
        cur: *mut u8,
        remaining: usize,
    }
    // SAFETY: the raw pointer is only touched under the mutex.
    unsafe impl Send for Arena {}

    static ARENA: Mutex<Arena> = Mutex::new(Arena {
        cur: std::ptr::null_mut(),
        remaining: 0,
    });

    const BLOCK: usize = 8 << 20;
    /// A multiple of every platform's page.
    const PAGE: usize = 1 << 16;

    pub fn alloc(code: &[u8], set: impl Fn(&mut [u8], u64)) -> Option<*mut u8> {
        #[cfg(target_arch = "aarch64")]
        if !super::icache::ready() {
            return None;
        }
        let need = code.len().checked_add(15)? & !15;
        let mut a = ARENA.lock().unwrap();
        if a.remaining < need {
            let size = BLOCK.max(need.next_multiple_of(PAGE));
            a.cur = map(size)?;
            a.remaining = size;
        }
        let dst = a.cur;
        // SAFETY: dst..dst+need is inside the current block (checked
        // above) and nothing has been published there yet. x86 keeps the
        // icache coherent with these stores once the pointer is published
        // through the artifact; elsewhere `sync` does.
        unsafe {
            {
                #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
                let _open = Open::new();
                std::ptr::copy_nonoverlapping(code.as_ptr(), dst, code.len());
                set(std::slice::from_raw_parts_mut(dst, code.len()), dst as u64);
            }
            #[cfg(target_arch = "aarch64")]
            super::icache::sync(dst, code.len());
            a.cur = dst.add(need);
        }
        a.remaining -= need;
        Some(dst)
    }

    #[cfg(target_os = "linux")]
    fn map(size: usize) -> Option<*mut u8> {
        // SAFETY: a fresh anonymous mapping, error-checked below.
        let p = unsafe {
            libc::mmap(
                std::ptr::null_mut(),
                size,
                libc::PROT_READ | libc::PROT_WRITE | libc::PROT_EXEC,
                libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
                -1,
                0,
            )
        };
        if p == libc::MAP_FAILED {
            return None;
        }
        // Huge pages keep the call-heavy settle loop off iTLB walks;
        // best-effort.
        // SAFETY: the mapping made above.
        unsafe {
            libc::madvise(p, size, libc::MADV_HUGEPAGE);
        }
        Some(p as *mut u8)
    }

    #[cfg(target_os = "macos")]
    fn map(size: usize) -> Option<*mut u8> {
        // SAFETY: a fresh anonymous mapping, error-checked below.
        let p = unsafe {
            libc::mmap(
                std::ptr::null_mut(),
                size,
                libc::PROT_READ | libc::PROT_WRITE | libc::PROT_EXEC,
                libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_JIT,
                -1,
                0,
            )
        };
        (p != libc::MAP_FAILED).then_some(p as *mut u8)
    }

    /// While this lives its thread can write the arena and cannot run it;
    /// the other threads go on running it.
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    struct Open;

    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    impl Open {
        fn new() -> Open {
            // SAFETY: changes this thread's access to its own arena.
            unsafe { libc::pthread_jit_write_protect_np(0) };
            Open
        }
    }

    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    impl Drop for Open {
        fn drop(&mut self) {
            // SAFETY: as in `new`.
            unsafe { libc::pthread_jit_write_protect_np(1) };
        }
    }

    #[cfg(windows)]
    fn map(size: usize) -> Option<*mut u8> {
        #[link(name = "kernel32")]
        unsafe extern "system" {
            fn VirtualAlloc(at: *mut u8, size: usize, kind: u32, protect: u32) -> *mut u8;
        }
        const MEM_COMMIT_RESERVE: u32 = 0x3000;
        const PAGE_EXECUTE_READWRITE: u32 = 0x40;
        // SAFETY: fresh memory wherever the system likes, null on failure.
        let p = unsafe {
            VirtualAlloc(
                std::ptr::null_mut(),
                size,
                MEM_COMMIT_RESERVE,
                PAGE_EXECUTE_READWRITE,
            )
        };
        (!p.is_null()).then_some(p)
    }
}

#[cfg(not(all(
    any(target_os = "linux", target_os = "macos", windows),
    any(target_arch = "x86_64", target_arch = "aarch64")
)))]
mod arena {
    /// Elsewhere every function gets a mapping of its own.
    pub fn alloc(_code: &[u8], _set: impl Fn(&mut [u8], u64)) -> Option<*mut u8> {
        None
    }
}

/// Makes stores to code visible to instruction fetches.
#[cfg(all(target_arch = "aarch64", target_os = "linux"))]
mod icache {
    use std::arch::asm;

    fn membarrier(cmd: libc::c_int) -> bool {
        // SAFETY: takes no pointers.
        unsafe { libc::syscall(libc::SYS_membarrier, cmd, 0, 0) == 0 }
    }

    /// Whether the system can have every thread of the process drop what it
    /// has fetched ahead.
    pub fn ready() -> bool {
        static READY: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        *READY.get_or_init(|| membarrier(libc::MEMBARRIER_CMD_REGISTER_PRIVATE_EXPEDITED_SYNC_CORE))
    }

    /// # Safety
    /// `at..at + len` is mapped.
    pub unsafe fn sync(at: *const u8, len: usize) {
        // SAFETY: cache maintenance on the caller's range.
        unsafe {
            let ctr: usize;
            asm!("mrs {}, ctr_el0", out(reg) ctr);
            let (icache, dcache) = (4usize << (ctr & 15), 4usize << (ctr >> 16 & 15));
            let (start, end) = (at as usize, at as usize + len);
            for line in (start & !(dcache - 1)..end).step_by(dcache) {
                asm!("dc cvau, {}", in(reg) line);
            }
            asm!("dsb ish");
            for line in (start & !(icache - 1)..end).step_by(icache) {
                asm!("ic ivau, {}", in(reg) line);
            }
            asm!("dsb ish", "isb");
        }
        membarrier(libc::MEMBARRIER_CMD_PRIVATE_EXPEDITED_SYNC_CORE);
    }
}

/// Makes stores to code visible to instruction fetches.
#[cfg(all(target_arch = "aarch64", any(target_os = "macos", windows)))]
mod icache {
    pub fn ready() -> bool {
        true
    }

    /// # Safety
    /// `at..at + len` is mapped.
    #[cfg(target_os = "macos")]
    pub unsafe fn sync(at: *const u8, len: usize) {
        unsafe extern "C" {
            fn sys_icache_invalidate(at: *const std::ffi::c_void, len: usize);
        }
        // SAFETY: the caller's range.
        unsafe { sys_icache_invalidate(at.cast(), len) };
    }

    /// # Safety
    /// `at..at + len` is mapped.
    #[cfg(windows)]
    pub unsafe fn sync(at: *const u8, len: usize) {
        #[link(name = "kernel32")]
        unsafe extern "system" {
            fn GetCurrentProcess() -> *mut std::ffi::c_void;
            fn FlushInstructionCache(
                process: *mut std::ffi::c_void,
                at: *const std::ffi::c_void,
                len: usize,
            ) -> i32;
        }
        // SAFETY: the caller's range, in this process.
        unsafe { FlushInstructionCache(GetCurrentProcess(), at.cast(), len) };
    }
}
