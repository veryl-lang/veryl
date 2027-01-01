//! Work spread over threads.

use std::sync::{LazyLock, Mutex};

/// `f` of every item, in order, on `threads` threads or, below two, this one.
pub(crate) fn spread<I: Send, T: Send>(
    items: Vec<I>,
    threads: usize,
    f: impl Fn(I) -> T + Sync,
) -> Vec<T> {
    if threads < 2 {
        return items.into_iter().map(f).collect();
    }
    let n = items.len();
    let queue = &Mutex::new(items.into_iter().enumerate());
    let f = &f;
    #[cfg(all(test, not(target_family = "wasm")))]
    let saved_to = &crate::backend::code_cache::TEST_DIR.with(|d| d.borrow().clone());
    let mut done: Vec<Option<T>> = (0..n).map(|_| None).collect();
    let parts: Vec<Vec<(usize, T)>> = std::thread::scope(|s| {
        let run = move || {
            #[cfg(all(test, not(target_family = "wasm")))]
            crate::backend::code_cache::TEST_DIR.set(saved_to.clone());
            let mut mine = Vec::new();
            loop {
                let next = queue.lock().unwrap().next();
                let Some((i, item)) = next else {
                    return mine;
                };
                mine.push((i, f(item)));
            }
        };
        let handles: Vec<_> = (0..threads)
            .map(|_| {
                // The compile recurses over statement trees like the workers do.
                std::thread::Builder::new()
                    .stack_size(crate::IR_WALK_STACK_BYTES)
                    .spawn_scoped(s, run)
                    .expect("spawn a compiling thread")
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });
    for (i, out) in parts.into_iter().flatten() {
        done[i] = Some(out);
    }
    done.into_iter()
        .map(|o| o.expect("every item is claimed exactly once"))
        .collect()
}

pub(crate) fn parallelism() -> usize {
    static N: LazyLock<usize> = LazyLock::new(|| {
        std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1)
    });
    *N
}
