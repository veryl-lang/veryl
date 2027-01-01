//! The directory [`code_cache`](super::code_cache) keeps its files in, and
//! what is dropped from it.

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::thread;
use std::time::{Duration, SystemTime};

/// `VERYL_AOT_CACHE_DIR`, or the user's cache.
pub fn cache_dir() -> Option<PathBuf> {
    if let Some(dir) = std::env::var_os("VERYL_AOT_CACHE_DIR") {
        return Some(PathBuf::from(dir));
    }
    Some(veryl_path::try_cache_path()?.join("native"))
}

/// Where earlier versions kept theirs in the user's cache, which nothing here
/// reads.  `None` when the variable has the cache elsewhere.
fn old_cache_dir() -> Option<PathBuf> {
    if std::env::var_os("VERYL_AOT_CACHE_DIR").is_some() {
        return None;
    }
    Some(veryl_path::try_cache_path()?.join("aot_c"))
}

/// The running binary, by size and modification time: a rebuild changes the
/// code made without changing what it is made from, and the version tells
/// apart only builds that stamp `VERSION`.
pub fn binary_identity() -> Option<(u64, SystemTime)> {
    static ID: OnceLock<Option<(u64, SystemTime)>> = OnceLock::new();
    *ID.get_or_init(|| {
        let meta = fs::metadata(std::env::current_exe().ok()?).ok()?;
        Some((meta.len(), meta.modified().ok()?))
    })
}

/// The `VERYL_` variables, which switch what the compiler does.  How cells
/// are grouped is in what they hold, so its switch is left out.
pub fn veryl_environment() -> &'static [(String, String)] {
    static ENV: OnceLock<Vec<(String, String)>> = OnceLock::new();
    ENV.get_or_init(|| {
        let mut vars: Vec<_> = std::env::vars()
            .filter(|(k, _)| k.starts_with("VERYL_") && k != "VERYL_CELL_REGROUP")
            .collect();
        vars.sort();
        vars
    })
}

/// Bumps the mtime of a file so the sweep can tell entries still in use from
/// ones nothing reaches anymore.  Best effort.
pub fn mark_used(path: &Path) {
    if let Ok(file) = fs::File::options().write(true).open(path) {
        let _ = file.set_modified(SystemTime::now());
    }
}

/// How long a file may go unused before the cache drops it
/// (`VERYL_AOT_CACHE_RETAIN_DAYS`, default 7; 0 keeps everything).
fn retention() -> Option<Duration> {
    let days = std::env::var("VERYL_AOT_CACHE_RETAIN_DAYS")
        .ok()
        .and_then(|s| s.parse::<u64>().ok())
        .unwrap_or(7);
    (days != 0).then(|| Duration::from_secs(days * 24 * 3600))
}

/// How often a cache directory is scanned for unused files.  A scan stats
/// every entry, which runs to seconds on a directory of a few hundred
/// thousand files.
const GC_INTERVAL: Duration = Duration::from_secs(24 * 3600);

/// How long a started scan holds others off.  A scan dies with its process,
/// so a claim that never completes expires after this and another process
/// takes the scan over.
const GC_LEASE: Duration = Duration::from_secs(600);

/// The cache's own record of its scans: its mtime is when the next one is
/// due, less [`GC_INTERVAL`].
const GC_STAMP: &str = "veryl_native_gc.stamp";

/// Whether the cache made the file: `veryl_native_*`, or `veryl_aot_*` by
/// earlier versions, whatever its extension.
fn is_ours(name: &str) -> bool {
    name != GC_STAMP && (name.starts_with("veryl_native_") || name.starts_with("veryl_aot_"))
}

fn sweep(dir: &Path, cutoff: SystemTime) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        if !entry.file_name().to_str().is_some_and(is_ours) {
            continue;
        }
        let modified = entry.metadata().and_then(|m| m.modified());
        if modified.is_ok_and(|m| m < cutoff) {
            let _ = fs::remove_file(entry.path());
        }
    }
}

/// [`sweep`], and the directory itself once nothing is left in it.  An earlier
/// version still in use keeps its files recent, and so keeps them.
fn sweep_old(dir: &Path, cutoff: SystemTime) {
    sweep(dir, cutoff);
    let _ = fs::remove_dir(dir);
}

/// Sets the stamp so the next scan of `dir` is due after `wait`.
fn set_gc_stamp(dir: &Path, wait: Duration) -> bool {
    let stamp = dir.join(GC_STAMP);
    let Some(time) = (SystemTime::now() + wait).checked_sub(GC_INTERVAL) else {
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

/// Drops the files unused for longer than [`retention`] from `dir` and from
/// [`old_cache_dir`], at most once per [`GC_INTERVAL`] per cache directory.
///
/// The scan runs on its own thread so no simulation waits for it.  A process
/// that exits first leaves the rest to whoever takes the scan once its lease
/// runs out.
pub fn sweep_unused(dir: &Path) {
    let Some(cutoff) = retention().and_then(|age| SystemTime::now().checked_sub(age)) else {
        return;
    };
    if !claim_gc_scan(dir) {
        return;
    }
    let dir = dir.to_path_buf();
    let _ = thread::Builder::new()
        .name("veryl-cache-gc".into())
        .spawn(move || {
            sweep(&dir, cutoff);
            if let Some(old) = old_cache_dir() {
                sweep_old(&old, cutoff);
            }
            set_gc_stamp(&dir, GC_INTERVAL);
        });
}

#[cfg(test)]
mod tests {
    use super::*;

    const DAY: Duration = Duration::from_secs(24 * 3600);

    fn new_dir(name: &str) -> PathBuf {
        let name = format!("veryl_cache_{name}_{}", std::process::id());
        let dir = std::env::temp_dir().join(name);
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    fn set_age(file: &Path, age: Duration) {
        let file = fs::File::options().write(true).open(file).unwrap();
        file.set_modified(SystemTime::now() - age).unwrap();
    }

    #[test]
    fn the_sweep_drops_only_the_caches_own_unused_files() {
        let dir = &new_dir("sweep");
        let unused = [
            "veryl_native_00ff.bin",
            "veryl_aot_dead.so",
            "veryl_aot_dead.123.0.u0.c.o",
            "veryl_aot_dead.lock",
        ];
        let kept = [GC_STAMP, "notes.txt", "veryl_native_used.bin"];
        for name in unused.iter().chain(&kept) {
            fs::write(dir.join(name), "x").unwrap();
            set_age(&dir.join(name), 30 * DAY);
        }
        mark_used(&dir.join("veryl_native_used.bin"));

        sweep(dir, SystemTime::now() - 7 * DAY);

        for name in unused {
            assert!(!dir.join(name).exists(), "{name}");
        }
        for name in kept {
            assert!(dir.join(name).exists(), "{name}");
        }
        let _ = fs::remove_dir_all(dir);
    }

    #[test]
    fn the_old_directory_goes_with_its_last_file() {
        let dir = &new_dir("old");
        for name in [
            "veryl_aot_dead.so",
            "veryl_aot_used.so",
            "veryl_aot_gc.stamp",
        ] {
            fs::write(dir.join(name), "x").unwrap();
            set_age(&dir.join(name), 30 * DAY);
        }
        mark_used(&dir.join("veryl_aot_used.so"));
        let cutoff = SystemTime::now() - 7 * DAY;

        sweep_old(dir, cutoff);
        assert!(!dir.join("veryl_aot_dead.so").exists());
        assert!(dir.join("veryl_aot_used.so").exists());

        set_age(&dir.join("veryl_aot_used.so"), 30 * DAY);
        sweep_old(dir, cutoff);
        assert!(!dir.exists());
    }

    #[test]
    fn a_scan_runs_once_per_interval_and_survives_a_dead_scanner() {
        let dir = &new_dir("scan");
        let age_stamp = |by: Duration| {
            let stamp = dir.join(GC_STAMP);
            let t = fs::metadata(&stamp).unwrap().modified().unwrap();
            let file = fs::File::options().write(true).open(&stamp).unwrap();
            file.set_modified(t - by).unwrap();
        };
        assert!(claim_gc_scan(dir), "a directory never scanned is due");
        assert!(!claim_gc_scan(dir), "a running scan holds others off");
        age_stamp(GC_LEASE);
        assert!(claim_gc_scan(dir), "an unfinished scan is taken over");
        set_gc_stamp(dir, GC_INTERVAL);
        age_stamp(GC_LEASE);
        assert!(!claim_gc_scan(dir), "a finished scan holds the next off");
        age_stamp(GC_INTERVAL);
        assert!(claim_gc_scan(dir), "the next is due after the interval");
        set_gc_stamp(dir, 2 * GC_INTERVAL);
        assert!(claim_gc_scan(dir), "a stamp from a clock gone back is due");
        let _ = fs::remove_dir_all(dir);
    }
}
