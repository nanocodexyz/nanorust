use crate::config::Config;
use crate::store::{Store, StoreError};
use nanorust::key::{self, Manifest};
use nanorust::retain;
use nanorust::sha256::Digest;
use nanorust_index::DenseBitSet;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant, SystemTime};

macro_rules! say {
    ($($argument:tt)*) => {{
        use std::io::Write as _;
        let _ = writeln!(std::io::stdout(), $($argument)*);
    }};
}

pub const GC_SIZE_DEFAULT_BYTES: u64 = 20 * 1024 * 1024 * 1024;
pub const GC_GRACE: Duration = Duration::from_secs(600);
pub const STAT_RECORD_AGE_MAX: Duration = Duration::from_secs(7 * 24 * 3600);
pub const BG_GC_LOCK_FILE: &str = "gc-bg.lock";
pub const BG_GC_EST_FILE: &str = "gc-est";
pub const BG_GC_STAMP_FILE: &str = "gc-stamp";
pub const BG_GC_LOCK_AGE_MAX: Duration = Duration::from_secs(3600);
const BG_GC_LOCK_FRESH_GRACE: Duration = Duration::from_secs(2);

pub fn store_budget_bytes() -> u64 {
    std::env::var("NANORUST_STORE_MAX_SIZE")
        .ok()
        .and_then(|text| parse_size(&text))
        .unwrap_or(GC_SIZE_DEFAULT_BYTES)
}

#[cfg(target_os = "linux")]
fn lower_background_priority() {
    const PRIO_PROCESS: i32 = 0;
    const BG_NICE_LEVEL: i32 = 19;
    const IOPRIO_WHO_PROCESS: i64 = 1;
    const IOPRIO_CLASS_IDLE: i64 = 3;
    const IOPRIO_CLASS_SHIFT: u32 = 13;
    #[cfg(target_arch = "x86_64")]
    const SYS_IOPRIO_SET: i64 = 251;
    #[cfg(target_arch = "aarch64")]
    const SYS_IOPRIO_SET: i64 = 30;
    unsafe extern "C" {
        fn setpriority(which: i32, who: u32, prio: i32) -> i32;
        fn syscall(num: i64, ...) -> i64;
    }
    unsafe {
        let _ = setpriority(PRIO_PROCESS, 0, BG_NICE_LEVEL);
        let _ = syscall(SYS_IOPRIO_SET, IOPRIO_WHO_PROCESS, 0i64, IOPRIO_CLASS_IDLE << IOPRIO_CLASS_SHIFT);
    }
}

#[cfg(not(target_os = "linux"))]
fn lower_background_priority() {}

#[cfg(unix)]
fn pid_alive(pid: i32) -> bool {
    if pid <= 0 {
        return false;
    }
    unsafe extern "C" {
        fn kill(pid: i32, sig: i32) -> i32;
    }
    let rc = unsafe { kill(pid, 0) };
    if rc == 0 {
        return true;
    }
    std::io::Error::last_os_error().raw_os_error() != Some(3)
}

#[cfg(not(unix))]
fn pid_alive(_pid: i32) -> bool {
    true
}

fn lock_stale(lock: &Path) -> bool {
    let Ok(meta) = fs::metadata(lock) else {
        return false;
    };
    if old(&meta, BG_GC_LOCK_AGE_MAX) {
        return true;
    }
    if let Ok(text) = fs::read_to_string(lock)
        && let Some(line) = text.strip_suffix('\n')
        && let Ok(pid) = line.trim().parse::<i32>()
        && !pid_alive(pid)
    {
        return true;
    }
    if old(&meta, BG_GC_LOCK_FRESH_GRACE)
        && let Ok(text) = fs::read_to_string(lock)
    {
        if let Ok(pid) = text.trim().parse::<i32>() {
            return !pid_alive(pid);
        }
        return text.trim().is_empty();
    }
    false
}

pub fn bg_gc_lock_active(store_root: &Path) -> bool {
    let lock = store_root.join(BG_GC_LOCK_FILE);
    lock.exists() && !lock_stale(&lock)
}

struct BgGcLockGuard {
    path: PathBuf,
}

impl BgGcLockGuard {
    fn acquire(store_root: &Path) -> Option<Self> {
        use std::io::Write as _;
        let path = store_root.join(BG_GC_LOCK_FILE);
        for _ in 0..2 {
            match fs::OpenOptions::new().write(true).create_new(true).open(&path) {
                Ok(mut file) => {
                    let _ = writeln!(file, "{}", std::process::id());
                    return Some(Self { path });
                }
                Err(_) => {
                    if lock_stale(&path) {
                        let _ = fs::remove_file(&path);
                        continue;
                    }
                    return None;
                }
            }
        }
        None
    }
}

impl Drop for BgGcLockGuard {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.path);
    }
}

pub fn store_disk_bytes(store: &Store) -> u64 {
    let blobs: u64 = files_two_deep(&store.layout.blobs()).iter().map(|(_, m)| m.len()).sum();
    let actions: u64 = files_two_deep(&store.layout.actions()).iter().map(|(_, m)| m.len()).sum();
    let inc: u64 = files_two_deep(&crate::incremental::records_dir(store))
        .iter()
        .map(|(_, m)| m.len())
        .sum();
    let fns = crate::fnstore::total_bytes(&store.layout.root);
    blobs.saturating_add(actions).saturating_add(inc).saturating_add(fns)
}

fn write_bg_est(store_root: &Path, bytes: u64) {
    let _ = crate::store::write_atomic(
        &store_root.join(BG_GC_EST_FILE),
        format!(
            "{bytes}
"
        )
        .as_bytes(),
        0o644,
    );
}

pub fn spawn_bg_gc(store_root: &Path, budget_bytes: u64) -> bool {
    if budget_bytes == 0 || bg_gc_lock_active(store_root) {
        return false;
    }
    let Ok(exe) = std::env::current_exe() else {
        return false;
    };
    use std::os::unix::process::CommandExt;
    Command::new(exe)
        .args(["__store-bg-gc", "--max-size", &budget_bytes.to_string()])
        .env("NANORUST_STORE", store_root)
        .env_remove("NANORUST_WRAPPER")
        .env_remove("NANORUST_SHIM_ACTIVE")
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .process_group(0)
        .spawn()
        .is_ok()
}

pub fn run_bg_gc(args: &[String]) -> i32 {
    lower_background_priority();
    let store = match open() {
        Ok(store) => store,
        Err(_) => return 1,
    };
    let Some(_guard) = BgGcLockGuard::acquire(&store.layout.root) else {
        return 0;
    };
    let mut budget = store_budget_bytes();
    if let Some(index) = args.iter().position(|arg| arg == "--max-size")
        && let Some(bytes) = args.get(index + 1).and_then(|text| parse_size(text))
    {
        budget = bytes;
    }
    let used = store_disk_bytes(&store);
    if retain::should_trigger_bg_gc(used, budget) {
        let target = retain::low_watermark_bytes(budget);
        gc_internal(&store, target, true);
        let after = store_disk_bytes(&store);
        write_bg_est(&store.layout.root, after);
    } else {
        write_bg_est(&store.layout.root, used);
    }
    let _ = crate::store::write_atomic(&store.layout.root.join(BG_GC_STAMP_FILE), b"", 0o644);
    0
}

fn files_two_deep(directory: &Path) -> Vec<(PathBuf, fs::Metadata)> {
    let mut out = Vec::new();
    let Ok(fans) = fs::read_dir(directory) else { return out };
    let mut fans: Vec<PathBuf> = fans
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .filter(|path| path.is_dir())
        .collect();
    fans.sort();
    for fan in fans {
        let Ok(entries) = fs::read_dir(&fan) else { continue };
        let mut entries: Vec<(PathBuf, fs::Metadata)> = entries
            .filter_map(Result::ok)
            .filter_map(|entry| Some((entry.path(), entry.metadata().ok()?)))
            .collect();
        entries.sort_by(|left, right| left.0.cmp(&right.0));
        out.extend(entries);
    }
    out
}

fn digest_of(path: &Path) -> Option<Digest> {
    Digest::from_hex(path.file_name()?.to_str()?)
}

pub fn human_bytes(bytes: u64) -> String {
    const UNITS: [&str; 5] = ["B", "KiB", "MiB", "GiB", "TiB"];
    let mut value = bytes as f64;
    let mut unit = 0usize;
    while value >= 1024.0 && unit + 1 < UNITS.len() {
        value /= 1024.0;
        unit += 1;
    }
    if unit == 0 {
        format!("{bytes} B")
    } else {
        format!("{value:.1} {}", UNITS[unit])
    }
}

pub fn parse_size(text: &str) -> Option<u64> {
    let text = text.trim();
    let (number, multiplier) = match text.chars().last()? {
        'K' | 'k' => (&text[..text.len() - 1], 1024u64),
        'M' | 'm' => (&text[..text.len() - 1], 1024 * 1024),
        'G' | 'g' => (&text[..text.len() - 1], 1024 * 1024 * 1024),
        'T' | 't' => (&text[..text.len() - 1], 1024 * 1024 * 1024 * 1024),
        _ => (text, 1),
    };
    number.trim().parse::<u64>().ok()?.checked_mul(multiplier)
}

fn open() -> Result<Store, String> {
    let config = Config::from_env();
    let root = config.store.ok_or("store disabled by NANORUST_NO_STORE")?;
    Store::open(&root).map_err(|error: StoreError| error.to_string())
}

pub fn run(args: &[String]) -> i32 {
    let store = match open() {
        Ok(store) => store,
        Err(error) => {
            eprintln!("nanorust store: {error}");
            return 1;
        }
    };
    match args.first().map(String::as_str) {
        Some("stats") => stats(&store),
        Some("gc") => {
            let mut limit = store_budget_bytes();
            if let Some(index) = args.iter().position(|arg| arg == "--max-size") {
                match args.get(index + 1).and_then(|text| parse_size(text)) {
                    Some(bytes) => limit = bytes,
                    None => {
                        eprintln!("nanorust store gc: --max-size needs a size like 10G");
                        return 2;
                    }
                }
            }
            if args.iter().any(|arg| arg == "--background") {
                let _ = spawn_bg_gc(&store.layout.root, limit);
                0
            } else {
                gc(&store, limit)
            }
        }
        Some("verify") => verify(&store, args.iter().any(|arg| arg == "--repair")),
        Some("serve") => crate::serve::serve(store, &args[1..]),
        Some("push") => push_all(&store),
        Some("warm") => warm(&store, &args[1..]),
        _ => {
            eprintln!(
                "usage: nanorust store stats | gc [--max-size SIZE] | verify [--repair] | serve [--listen ADDR] [--read-only] [--max-size SIZE] [--hot-cache-size SIZE] [--workers N] [--upstream URL[,URL...]] [--s3-endpoint URL] [--s3-bucket BUCKET] [--s3-region REGION] [--token TOK] [--write-token TOK] [--write-tokens-file PATH] [--read-token TOK] [--read-tokens-file PATH] [--quarantine-dir DIR] | push | warm [--push] [--release] [--all-targets] [--locked] [--json] [--manifest-path PATH]..."
            );
            2
        }
    }
}

struct PushSummary {
    total: usize,
    sent: usize,
    skipped: usize,
    failed: usize,
}

fn push_entries(store: &Store, mirror: &crate::mirror::Mirror, label: &str) -> PushSummary {
    let mut entries: Vec<(Digest, Digest)> = Vec::new();
    for (directory, _) in files_two_deep(&store.layout.manifests()) {
        let Some(pre_key) = directory.file_name().and_then(|name| name.to_str()).and_then(Digest::from_hex) else {
            continue;
        };
        let Ok(names) = fs::read_dir(&directory) else { continue };
        for name in names.filter_map(Result::ok) {
            if let Some(manifest) = name.file_name().to_str().and_then(Digest::from_hex) {
                entries.push((pre_key, manifest));
            }
        }
    }
    entries.sort();
    let worker_count = std::thread::available_parallelism()
        .map_or(4, usize::from)
        .clamp(1, 8)
        .min(entries.len().max(1));
    let mut outcomes: Vec<Result<usize, String>> = vec![Ok(0); entries.len()];
    if worker_count <= 1 || entries.len() < 4 {
        for (slot, (pre_key, manifest)) in outcomes.iter_mut().zip(&entries) {
            *slot = mirror.push(store, pre_key, manifest);
        }
    } else {
        let next_idx = std::sync::atomic::AtomicUsize::new(0);
        let results = std::sync::Mutex::new(Vec::<(usize, Result<usize, String>)>::with_capacity(entries.len()));
        std::thread::scope(|scope| {
            for _ in 0..worker_count {
                let (entries, next_idx, results) = (&entries, &next_idx, &results);
                scope.spawn(move || {
                    loop {
                        let idx = next_idx.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        let Some((pre_key, manifest)) = entries.get(idx) else {
                            return;
                        };
                        let outcome = mirror.push(store, pre_key, manifest);
                        results.lock().unwrap_or_else(|poisoned| poisoned.into_inner()).push((idx, outcome));
                    }
                });
            }
        });
        for (idx, outcome) in results.into_inner().unwrap_or_else(|poisoned| poisoned.into_inner()) {
            outcomes[idx] = outcome;
        }
    }
    let (mut sent, mut skipped, mut failed) = (0usize, 0usize, 0usize);
    for ((pre_key, _), outcome) in entries.iter().zip(outcomes) {
        match outcome {
            Ok(0) => skipped += 1,
            Ok(_) => sent += 1,
            Err(error) => {
                failed += 1;
                if failed <= 3 {
                    eprintln!("nanorust store {label}: {}: {error}", pre_key.hex());
                }
            }
        }
    }
    PushSummary {
        total: entries.len(),
        sent,
        skipped,
        failed,
    }
}

fn push_all(store: &Store) -> i32 {
    let config = Config::from_env();
    let Some(mirror) = crate::mirror::direct_from_env(&config.home) else {
        eprintln!(
            "nanorust store push: set NANORUST_REMOTE=http://host:port[,http://host2:port] (or it was unreachable in the last minute)"
        );
        return 2;
    };
    let summary = push_entries(store, &mirror, "push");
    say!(
        "nanorust store push: {} entries: {} sent, {} already there, {} failed",
        summary.total,
        summary.sent,
        summary.skipped,
        summary.failed
    );
    if summary.failed == 0 { 0 } else { 1 }
}

fn json_u64(value: &nanorust::json::Value, key: &str) -> u64 {
    match value.get(key) {
        Some(nanorust::json::Value::Number(text)) => text.parse::<u64>().unwrap_or(0),
        _ => 0,
    }
}

fn warm(store: &Store, args: &[String]) -> i32 {
    let mut push = false;
    let mut release = false;
    let mut all_targets = false;
    let mut locked = false;
    let mut json = false;
    let mut target_dir: Option<String> = None;
    let mut manifests: Vec<String> = Vec::new();
    let mut index = 0usize;
    while index < args.len() {
        let arg = args[index].as_str();
        if arg == "--push" {
            push = true;
        } else if arg == "--release" {
            release = true;
        } else if arg == "--all-targets" {
            all_targets = true;
        } else if arg == "--locked" {
            locked = true;
        } else if arg == "--json" {
            json = true;
        } else if arg == "--manifest-path" {
            let Some(path) = args.get(index + 1) else {
                eprintln!("nanorust store warm: --manifest-path needs a path");
                return 2;
            };
            manifests.push(path.clone());
            index += 1;
        } else if let Some(path) = arg.strip_prefix("--manifest-path=") {
            if path.is_empty() {
                eprintln!("nanorust store warm: --manifest-path needs a path");
                return 2;
            }
            manifests.push(path.to_string());
        } else if arg == "--target-dir" {
            let Some(path) = args.get(index + 1) else {
                eprintln!("nanorust store warm: --target-dir needs a path");
                return 2;
            };
            target_dir = Some(path.clone());
            index += 1;
        } else if let Some(path) = arg.strip_prefix("--target-dir=") {
            if path.is_empty() {
                eprintln!("nanorust store warm: --target-dir needs a path");
                return 2;
            }
            target_dir = Some(path.to_string());
        } else {
            eprintln!(
                "usage: nanorust store warm [--push] [--release] [--all-targets] [--locked] [--json] [--target-dir DIR] [--manifest-path PATH]..."
            );
            return 2;
        }
        index += 1;
    }
    if manifests.is_empty() {
        manifests.push("Cargo.toml".to_string());
    }
    let exe = match std::env::current_exe() {
        Ok(exe) => exe,
        Err(error) => {
            eprintln!("nanorust store warm: cannot find own executable: {error}");
            return 1;
        }
    };
    let clock = Instant::now();
    let mut warmed = 0usize;
    let mut restored = 0u64;
    let mut compiled = 0u64;
    let mut exit_code = 0i32;
    for (step, manifest) in manifests.iter().enumerate() {
        let telemetry = store.layout.tmp().join(crate::store::temporary_name(&format!("warm-{step}.jsonl")));
        let mut command = Command::new(&exe);
        command.arg("build").args(["--manifest-path", manifest]);
        if release {
            command.arg("--release");
        }
        if all_targets {
            command.arg("--all-targets");
        }
        if locked {
            command.arg("--locked");
        }
        if let Some(dir) = &target_dir {
            command.args(["--target-dir", dir]);
        }
        command
            .env("NANORUST_REMOTE_PUSH", "0")
            .env("NANORUST_JOURNAL", "0")
            .env("NANORUST_TELEMETRY_JSON", &telemetry)
            .env_remove("NANORUST_WRAPPER")
            .env_remove("NANORUST_SHIM_ACTIVE");
        if json {
            command.stdout(Stdio::null());
        }
        let status = match command.status() {
            Ok(status) => status,
            Err(error) => {
                eprintln!("nanorust store warm: cannot build {manifest}: {error}");
                let _ = fs::remove_file(&telemetry);
                exit_code = 1;
                break;
            }
        };
        if let Ok(text) = fs::read_to_string(&telemetry) {
            for line in text.lines() {
                if let Ok(row) = nanorust::json::parse(line) {
                    restored += json_u64(&row, "restored_local") + json_u64(&row, "restored_remote");
                    compiled += json_u64(&row, "compiled");
                }
            }
        }
        let _ = fs::remove_file(&telemetry);
        if !status.success() {
            exit_code = status.code().unwrap_or(1);
            break;
        }
        warmed += 1;
    }
    let mut uploaded = 0usize;
    if exit_code == 0 && push {
        let config = Config::from_env();
        if crate::mirror::remote_url(&config.home).is_some() {
            match crate::mirror::direct_from_env(&config.home) {
                Some(mirror) => {
                    let summary = push_entries(store, &mirror, "warm");
                    uploaded = summary.sent;
                    if summary.failed > 0 {
                        exit_code = 1;
                    }
                }
                None => {
                    eprintln!("nanorust store warm: remote is unavailable");
                    exit_code = 1;
                }
            }
        }
    }
    let elapsed_ms = u64::try_from(clock.elapsed().as_millis()).unwrap_or(u64::MAX);
    if json {
        say!(
            "{{\"manifests\":{warmed},\"restored\":{restored},\"compiled\":{compiled},\"uploaded\":{uploaded},\"elapsed_ms\":{elapsed_ms}}}"
        );
    } else {
        say!("nanorust store warm: manifests={warmed} restored={restored} compiled={compiled} uploaded={uploaded} elapsed_ms={elapsed_ms}");
    }
    exit_code
}

fn stats(store: &Store) -> i32 {
    let blobs = files_two_deep(&store.layout.blobs());
    let blob_bytes: u64 = blobs.iter().map(|(_, metadata)| metadata.len()).sum();
    let actions = files_two_deep(&store.layout.actions());
    let keys = files_two_deep(&store.layout.manifests());
    let manifests: usize = keys
        .iter()
        .filter_map(|(path, _)| fs::read_dir(path).ok())
        .map(|entries| entries.count())
        .sum();
    say!("store      {}", store.layout.root.display());
    say!("blobs      {} ({})", blobs.len(), human_bytes(blob_bytes));
    say!("actions    {}", actions.len());
    say!("manifests  {manifests} under {} pre-keys", keys.len());
    let mut events: BTreeMap<String, u64> = BTreeMap::new();
    let mut backends: BTreeMap<String, u64> = BTreeMap::new();
    let mut saved_ms = 0u128;
    if let Ok(text) = fs::read_to_string(store.layout.events()) {
        for line in text.lines() {
            let parts: Vec<&str> = line.splitn(5, ' ').collect();
            if parts.len() < 4 {
                continue;
            }
            *events.entry(parts[0].to_string()).or_default() += 1;
            if parts[0] != "hit" {
                *backends.entry(parts[2].to_string()).or_default() += 1;
            } else {
                saved_ms += parts[3].parse::<u128>().unwrap_or(0);
            }
        }
    }
    let line: Vec<String> = events.iter().map(|(event, count)| format!("{count} {event}")).collect();
    say!("events     {}", if line.is_empty() { "none".to_string() } else { line.join(", ") });
    let line: Vec<String> = backends.iter().map(|(backend, count)| format!("{count} {backend}")).collect();
    say!("compiled   {}", if line.is_empty() { "none".to_string() } else { line.join(", ") });
    let hits = events.get("hit").copied().unwrap_or(0);
    let total: u64 = events.values().sum();
    if total > 0 {
        say!(
            "hit rate   {:.1}% ({hits} of {total}; restores took {:.1}s summed)",
            hits as f64 * 100.0 / total as f64,
            saved_ms as f64 / 1000.0
        );
    }
    0
}

fn old(metadata: &fs::Metadata, age: Duration) -> bool {
    metadata
        .modified()
        .ok()
        .and_then(|modified| SystemTime::now().duration_since(modified).ok())
        .is_some_and(|elapsed| elapsed >= age)
}

pub fn gc(store: &Store, limit: u64) -> i32 {
    gc_internal(store, limit, false)
}

fn gc_internal(store: &Store, limit: u64, quiet: bool) -> i32 {
    let now = SystemTime::now();
    let age = |metadata: &fs::Metadata| {
        metadata
            .modified()
            .ok()
            .and_then(|modified| now.duration_since(modified).ok())
            .unwrap_or(Duration::ZERO)
    };
    let files: BTreeMap<Digest, (PathBuf, fs::Metadata)> = files_two_deep(&store.layout.blobs())
        .into_iter()
        .filter_map(|(path, metadata)| Some((digest_of(&path)?, (path, metadata))))
        .collect();
    let blobs: BTreeMap<Digest, retain::Blob> = files
        .iter()
        .map(|(digest, (_, metadata))| {
            (
                *digest,
                retain::Blob {
                    bytes: metadata.len(),
                    age: age(metadata),
                },
            )
        })
        .collect();
    let mut entries: Vec<retain::Entry> = Vec::new();
    let mut paths: Vec<PathBuf> = Vec::new();
    for (path, metadata) in files_two_deep(&store.layout.actions()) {
        let Some(key) = digest_of(&path) else { continue };
        let referenced = fs::read(&path).ok().and_then(|bytes| key::action_blobs(&bytes)).unwrap_or_default();
        entries.push(retain::Entry {
            kind: retain::Kind::Action,
            key,
            age: age(&metadata),
            blobs: referenced,
        });
        paths.push(path);
    }
    for (path, metadata) in files_two_deep(&crate::incremental::records_dir(store)) {
        let Some(key) = digest_of(&path) else { continue };
        let referenced = crate::incremental::read_record(&path)
            .map(|record| crate::incremental::blobs_of(&record))
            .unwrap_or_default();
        entries.push(retain::Entry {
            kind: retain::Kind::Incremental,
            key,
            age: age(&metadata),
            blobs: referenced,
        });
        paths.push(path);
    }
    let plan = retain::entries_to_remove(&entries, &blobs, limit);
    let mut removed = DenseBitSet::new_empty(entries.len());
    for index in plan.expired.iter().chain(&plan.evicted) {
        removed.set(*index, fs::remove_file(&paths[*index]).is_ok());
    }
    let gone = |kind: retain::Kind| removed.iter().filter(|&index| entries[index].kind == kind).count();
    let (removed_actions, removed_records) = (gone(retain::Kind::Action), gone(retain::Kind::Incremental));
    let expired_records = plan.expired.iter().filter(|&&index| removed.contains(index)).count();
    let live_bytes = plan.live_bytes;
    let mut removed_blobs = 0u64;
    let mut freed = 0u64;
    for digest in retain::evictable_blobs(&entries, &removed, &blobs, limit) {
        let (path, metadata) = &files[&digest];
        if fs::remove_file(path).is_ok() {
            removed_blobs += 1;
            freed += metadata.len();
        }
    }
    let mut removed_manifests = 0u64;
    for (directory, _) in files_two_deep(&store.layout.manifests()) {
        let Some(pre_key) = digest_of(&directory) else { continue };
        let Ok(entries) = fs::read_dir(&directory) else { continue };
        for entry in entries.filter_map(Result::ok) {
            let path = entry.path();
            let Some(manifest) = digest_of(&path) else { continue };
            let orphan = !store.layout.action(&key::action_key(&pre_key, &manifest)).is_file();
            if orphan && entry.metadata().is_ok_and(|metadata| old(&metadata, GC_GRACE)) && fs::remove_file(&path).is_ok() {
                removed_manifests += 1;
            }
        }
        let _ = fs::remove_dir(&directory);
    }
    if let Ok(entries) = fs::read_dir(store.layout.root.join("tables")) {
        for entry in entries.filter_map(Result::ok) {
            if entry.metadata().is_ok_and(|metadata| old(&metadata, retain::INCREMENTAL_AGE_MAX)) {
                let _ = fs::remove_file(entry.path());
            }
        }
    }
    let mut removed_stats = 0u64;
    for (path, metadata) in files_two_deep(&store.layout.stats()) {
        if old(&metadata, STAT_RECORD_AGE_MAX) && fs::remove_file(&path).is_ok() {
            removed_stats += 1;
        }
    }
    if let Ok(entries) = fs::read_dir(store.layout.tmp()) {
        for entry in entries.filter_map(Result::ok) {
            if entry.metadata().is_ok_and(|metadata| old(&metadata, GC_GRACE)) {
                let _ = fs::remove_file(entry.path());
            }
        }
    }
    if !quiet {
        say!(
            "removed {removed_actions} actions, {removed_records} incremental records ({expired_records} unused for 3 days), {removed_blobs} blobs ({}), {removed_manifests} manifests, {removed_stats} stat records; {} referenced, limit {}",
            human_bytes(freed),
            human_bytes(live_bytes),
            human_bytes(limit)
        );
    }
    let functions = crate::fnstore::gc(&store.layout.root, now);
    if !quiet && functions.removed > 0 {
        say!(
            "removed {} function record sets ({}) unused for 3 days; {} kept",
            functions.removed,
            human_bytes(functions.freed_bytes),
            functions.kept
        );
    }
    write_bg_est(&store.layout.root, store_disk_bytes(store));
    0
}

fn verify(store: &Store, repair: bool) -> i32 {
    let mut problems = 0u64;
    let mut checked = 0u64;
    let mut report = |what: String, path: &Path| {
        problems += 1;
        say!("{what}: {}", path.display());
        if repair {
            let _ = fs::remove_file(path);
        }
    };
    for (path, _) in files_two_deep(&store.layout.blobs()) {
        checked += 1;
        let Some(expected) = digest_of(&path) else {
            report("stray file".to_string(), &path);
            continue;
        };
        match crate::store::hash_blob_file(&path) {
            Ok((digest, _)) if digest == expected => {}
            Ok((digest, _)) => report(format!("blob hashes to {digest}"), &path),
            Err(error) => report(format!("unreadable blob ({error})"), &path),
        }
    }
    for (path, _) in files_two_deep(&store.layout.actions()) {
        checked += 1;
        match fs::read(&path).ok().and_then(|bytes| key::action_blobs(&bytes)) {
            Some(referenced) => {
                let missing = referenced.into_iter().find(|digest| !store.has_blob(digest));
                if let Some(digest) = missing {
                    report(format!("action references missing blob {digest}"), &path);
                }
            }
            None => report("undecodable action".to_string(), &path),
        }
    }
    for (directory, _) in files_two_deep(&store.layout.manifests()) {
        let Ok(entries) = fs::read_dir(&directory) else { continue };
        for entry in entries.filter_map(Result::ok) {
            checked += 1;
            let path = entry.path();
            let decoded = fs::read_to_string(&path).ok().and_then(|text| Manifest::decode(&text).ok());
            match (decoded, digest_of(&path)) {
                (Some(manifest), Some(name)) if manifest.digest() == name => {}
                _ => report("manifest does not match its name".to_string(), &path),
            }
        }
    }
    say!(
        "checked {checked} files, {problems} problems{}",
        if repair && problems > 0 { " (removed)" } else { "" }
    );
    if problems > 0 { 1 } else { 0 }
}
