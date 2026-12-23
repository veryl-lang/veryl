//! Memory for generated code.
//!
//! Code is packed tightly, in compile (≈ schedule) order, into a shared
//! executable arena: one page-per-chunk mmap scatters thousands of small
//! chunks across the address space, and the settle loop, whose per-run cost
//! is dominated by L1-icache misses, then gets no spatial locality between
//! consecutively dispatched chunks. Blocks are never unmapped: artifacts
//! cached across tests may outlive any single simulator, and the whole arena
//! stays far smaller than the page-per-chunk scheme it replaces.

/// Makes `code` executable: in the shared arena, else in a mapping of its
/// own that the caller keeps.
pub fn publish(code: &[u8]) -> Option<(*const u8, Option<memmap2::Mmap>)> {
    if let Some(p) = arena::alloc(code) {
        return Some((p, None));
    }
    let mut buffer = memmap2::MmapOptions::new()
        .len(code.len())
        .map_anon()
        .ok()?;
    buffer.copy_from_slice(code);
    let buffer = buffer.make_exec().ok()?;
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    {
        unsafe extern "C" {
            fn sys_icache_invalidate(at: *const std::ffi::c_void, len: usize);
        }
        // SAFETY: the whole of a live mapping.
        unsafe { sys_icache_invalidate(buffer.as_ptr().cast(), buffer.len()) };
    }
    Some((buffer.as_ptr(), Some(buffer)))
}

/// Platforms where one mapping can be written and run at the same time.
#[cfg(any(
    all(target_arch = "x86_64", any(target_os = "linux", windows)),
    all(target_arch = "aarch64", target_os = "linux")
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

    pub fn alloc(code: &[u8]) -> Option<*mut u8> {
        // Cranelift on its own keeps a mapping per function there.
        let native = crate::backend::native::enabled();
        if !cfg!(all(target_arch = "x86_64", target_os = "linux")) && !native {
            return None;
        }
        #[cfg(target_arch = "aarch64")]
        if !super::icache::ready() {
            return None;
        }
        let need = code.len().checked_add(15)? & !15;
        let mut a = ARENA.lock().unwrap();
        if a.remaining < need {
            let size = BLOCK.max(need.next_multiple_of(4096));
            a.cur = map(size)?;
            a.remaining = size;
        }
        let dst = a.cur;
        // SAFETY: dst..dst+need is inside the current block (checked
        // above) and nothing has been published there yet. x86 keeps the
        // icache coherent with these stores once the pointer is published
        // through the artifact; elsewhere `sync` does.
        unsafe {
            std::ptr::copy_nonoverlapping(code.as_ptr(), dst, code.len());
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

#[cfg(not(any(
    all(target_arch = "x86_64", any(target_os = "linux", windows)),
    all(target_arch = "aarch64", target_os = "linux")
)))]
mod arena {
    /// macOS keeps memory from being writable and executable at once: there
    /// every function gets a mapping of its own.
    pub fn alloc(_code: &[u8]) -> Option<*mut u8> {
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
