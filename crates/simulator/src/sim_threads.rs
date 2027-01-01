//! The worker threads the simulators of the process share.
//!
//! One batch runs at a time: a caller that finds the pool busy runs its work
//! itself, so simulators run in parallel (`veryl test`) never multiply the
//! threads.

use std::any::Any;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::atomic::{AtomicPtr, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Condvar, Mutex};

static REQUESTED: std::sync::OnceLock<usize> = std::sync::OnceLock::new();

/// Run the independent work of each simulator on `n` threads, overriding
/// `VERYL_SIM_THREADS`. Under two runs it serially. Takes effect only before
/// the first simulator is built.
pub fn set_threads(n: usize) {
    let _ = REQUESTED.set(n);
}

pub(crate) fn threads() -> usize {
    *REQUESTED.get_or_init(|| {
        std::env::var("VERYL_SIM_THREADS")
            .ok()
            .and_then(|s| s.parse().ok())
            .unwrap_or(0)
    })
}

/// The process's pool, or `None` when `threads` is under two or no worker
/// could be started.
pub(crate) fn pool() -> Option<&'static Pool> {
    #[cfg(test)]
    if let Some(pool) = TEST_POOL.get() {
        return Some(pool);
    }
    static POOL: std::sync::OnceLock<Option<&'static Pool>> = std::sync::OnceLock::new();
    *POOL.get_or_init(|| Pool::start(threads()))
}

#[cfg(test)]
thread_local! {
    /// The pool of simulators run by this test.
    pub(crate) static TEST_POOL: std::cell::Cell<Option<&'static Pool>> =
        const { std::cell::Cell::new(None) };
}

/// A value the tasks of a batch may share although it holds raw pointers:
/// `Pool::run` returns only once every task is done with it.
pub(crate) struct Shared<T>(T);

// SAFETY: see the type's doc; the callers keep what the pointers address
// alive and unaliased for the batch.
unsafe impl<T> Sync for Shared<T> {}

impl<T> Shared<T> {
    pub(crate) fn new(value: T) -> Self {
        Self(value)
    }

    /// The value; a method so a closure captures the wrapper, not the field.
    pub(crate) fn get(&self) -> &T {
        &self.0
    }
}

type Task<'a> = dyn Fn(usize, usize) + Sync + 'a;

struct Batch {
    len: usize,
    next: AtomicUsize,
    done: AtomicUsize,
    /// Borrowed for the batch; `run` outlives every use.
    task: *const Task<'static>,
    panic: Mutex<Option<Box<dyn Any + Send>>>,
}

impl Batch {
    /// Take tasks until none is left, as thread `thread`.
    fn work(&self, thread: usize) {
        loop {
            let i = self.next.fetch_add(1, Ordering::AcqRel);
            if i >= self.len {
                break;
            }
            // SAFETY: `run` keeps the task alive until `done` reaches `len`.
            let task = unsafe { &*self.task };
            if let Err(p) = catch_unwind(AssertUnwindSafe(|| task(i, thread))) {
                self.panic.lock().unwrap().get_or_insert(p);
            }
            self.done.fetch_add(1, Ordering::AcqRel);
        }
    }
}

pub(crate) struct Pool {
    workers: AtomicUsize,
    batch: AtomicPtr<Batch>,
    generation: AtomicU64,
    /// Workers holding the batch: `run` waits them out before it returns.
    active: AtomicUsize,
    sleeping: AtomicUsize,
    sleep: Mutex<()>,
    wake: Condvar,
    busy: Mutex<()>,
}

/// How long an idle worker polls for the next batch before it sleeps: long
/// enough to bridge the batches of one cycle, short enough to leave the
/// cores to others between runs.
const SPIN: std::time::Duration = std::time::Duration::from_micros(200);

impl Pool {
    /// A pool of `threads` threads counting the caller's, never freed.
    pub(crate) fn start(threads: usize) -> Option<&'static Pool> {
        if threads < 2 || cfg!(target_family = "wasm") {
            return None;
        }
        let pool: &'static Pool = Box::leak(Box::new(Pool {
            workers: AtomicUsize::new(0),
            batch: AtomicPtr::new(std::ptr::null_mut()),
            generation: AtomicU64::new(0),
            active: AtomicUsize::new(0),
            sleeping: AtomicUsize::new(0),
            sleep: Mutex::new(()),
            wake: Condvar::new(),
            busy: Mutex::new(()),
        }));
        let mut workers = 0;
        for k in 1..threads {
            // Workers run the compiled code the simulation thread does.
            let spawned = std::thread::Builder::new()
                .stack_size(crate::IR_WALK_STACK_BYTES)
                .name(format!("veryl-sim-{k}"))
                .spawn(move || worker(pool, k));
            if spawned.is_err() {
                break;
            }
            workers += 1;
        }
        if workers == 0 {
            return None;
        }
        pool.workers.store(workers, Ordering::Relaxed);
        Some(pool)
    }

    /// The threads a batch runs on, the caller's counted as thread 0.
    pub(crate) fn threads(&self) -> usize {
        self.workers.load(Ordering::Relaxed) + 1
    }

    /// Run `task(i, thread)` for every `i < len` on the workers and this
    /// thread, after `own` on this thread; `None`, having run nothing, when
    /// another batch holds the pool.  `thread` is below `threads()` and no
    /// two tasks running at once share it.  Returns once every task is done,
    /// a panicking one included, then resumes the first panic.
    pub(crate) fn run<R>(
        &self,
        len: usize,
        task: &(dyn Fn(usize, usize) + Sync),
        own: impl FnOnce() -> R,
    ) -> Option<R> {
        let busy = match self.busy.try_lock() {
            Ok(guard) => guard,
            Err(std::sync::TryLockError::Poisoned(p)) => p.into_inner(),
            Err(std::sync::TryLockError::WouldBlock) => return None,
        };
        // SAFETY: the batch, and with it the borrow, ends before `run` does.
        let task: *const Task<'static> = unsafe { std::mem::transmute(task as *const Task<'_>) };
        let batch = Batch {
            len,
            next: AtomicUsize::new(0),
            done: AtomicUsize::new(0),
            task,
            panic: Mutex::new(None),
        };
        self.batch
            .store(&batch as *const Batch as *mut Batch, Ordering::SeqCst);
        self.generation.fetch_add(1, Ordering::SeqCst);
        if self.sleeping.load(Ordering::SeqCst) > 0 {
            let _guard = self.sleep.lock().unwrap();
            self.wake.notify_all();
        }
        let own = catch_unwind(AssertUnwindSafe(own));
        batch.work(0);
        while batch.done.load(Ordering::Acquire) < len {
            std::hint::spin_loop();
        }
        self.batch.store(std::ptr::null_mut(), Ordering::SeqCst);
        while self.active.load(Ordering::SeqCst) > 0 {
            std::hint::spin_loop();
        }
        // Released before any panic resumes, so it does not poison.
        drop(busy);
        let own = own.unwrap_or_else(|p| resume_unwind(p));
        if let Some(p) = batch.panic.into_inner().unwrap() {
            resume_unwind(p);
        }
        Some(own)
    }
}

fn worker(pool: &'static Pool, thread: usize) {
    let mut seen = 0u64;
    loop {
        let since = std::time::Instant::now();
        let mut spins = 0u32;
        while pool.generation.load(Ordering::SeqCst) == seen {
            spins += 1;
            if spins.is_multiple_of(64) && since.elapsed() > SPIN {
                let guard = pool.sleep.lock().unwrap();
                pool.sleeping.fetch_add(1, Ordering::SeqCst);
                let guard = pool
                    .wake
                    .wait_while(guard, |_| pool.generation.load(Ordering::SeqCst) == seen)
                    .unwrap();
                pool.sleeping.fetch_sub(1, Ordering::SeqCst);
                drop(guard);
                break;
            }
            std::hint::spin_loop();
        }
        seen = pool.generation.load(Ordering::SeqCst);
        pool.active.fetch_add(1, Ordering::SeqCst);
        let b = pool.batch.load(Ordering::SeqCst);
        if !b.is_null() {
            // SAFETY: `run` keeps the batch alive while `active` counts this
            // worker.
            unsafe { &*b }.work(thread);
        }
        pool.active.fetch_sub(1, Ordering::SeqCst);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_batch_runs_every_task_once_on_distinct_threads() {
        let Some(pool) = Pool::start(4) else {
            return;
        };
        let hits: Vec<AtomicUsize> = (0..100).map(|_| AtomicUsize::new(0)).collect();
        let max_thread = AtomicUsize::new(0);
        pool.run(
            hits.len(),
            &|i, t| {
                hits[i].fetch_add(1, Ordering::Relaxed);
                max_thread.fetch_max(t, Ordering::Relaxed);
            },
            || (),
        )
        .unwrap();
        assert!(hits.iter().all(|h| h.load(Ordering::Relaxed) == 1));
        assert!(max_thread.load(Ordering::Relaxed) < pool.threads());
    }

    #[test]
    fn a_panicking_task_surfaces_after_every_task_is_done() {
        let Some(pool) = Pool::start(3) else {
            return;
        };
        let done = AtomicUsize::new(0);
        let r = catch_unwind(AssertUnwindSafe(|| {
            pool.run(
                16,
                &|i, _| {
                    if i == 3 {
                        panic!("task 3");
                    }
                    std::thread::sleep(std::time::Duration::from_millis(1));
                    done.fetch_add(1, Ordering::Relaxed);
                },
                || (),
            )
        }));
        assert!(r.is_err());
        assert_eq!(done.load(Ordering::Relaxed), 15);
        // The pool is free again.
        assert_eq!(pool.run(2, &|_, _| {}, || 7), Some(7));
    }

    #[test]
    fn a_panic_in_own_work_waits_for_the_tasks() {
        let Some(pool) = Pool::start(3) else {
            return;
        };
        let done = AtomicUsize::new(0);
        let r = catch_unwind(AssertUnwindSafe(|| {
            pool.run(
                8,
                &|_, _| {
                    std::thread::sleep(std::time::Duration::from_millis(2));
                    done.fetch_add(1, Ordering::Relaxed);
                },
                || panic!("own"),
            )
        }));
        assert!(r.is_err());
        assert_eq!(done.load(Ordering::Relaxed), 8);
    }

    #[test]
    fn a_busy_pool_runs_nothing() {
        let Some(pool) = Pool::start(2) else {
            return;
        };
        let inner = pool.run(1, &|_, _| {}, || pool.run(1, &|_, _| {}, || ()));
        assert_eq!(inner, Some(None));
    }
}
