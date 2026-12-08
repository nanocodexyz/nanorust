use crate::noop::{Plan, stamp, stamp_from_file_meta};
use crate::store::{HASH_STACK_BYTES, Store, copy_file_fast, temporary_name, write_atomic};
use nanorust::journal::{self, KIND_ABSENT, KIND_DIRECTORY, KIND_EXECUTABLE, KIND_EXTERNAL, KIND_FILE, KIND_OUTPUT, Row, Stamp, TreeView};
use nanorust::sha256::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Read;
use std::os::unix::fs::{MetadataExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::Instant;

pub const THREADS_MAX: usize = 64;
pub const RECORD_OUTPUT_THREADS_MAX: usize = 16;
const VALIDATE_CHUNK_ITEMS: usize = 64;
const STAGE_FILES_CONCURRENT_MAX: usize = 48;
const HISTORY_MAX: usize = 8;
const OUTPUT_STAMP_PLAIN: Stamp = Stamp {
    size: 0,
    mtime: 0,
    inode: 1,
    ctime: 0,
};
const OUTPUT_STAMP_RELOC: Stamp = Stamp {
    size: 0,
    mtime: 0,
    inode: 2,
    ctime: 0,
};
pub const INTERMEDIATE: [&str; 4] = ["build", "deps", "incremental", ".fingerprint"];
pub const HASH_BYTES_PER_US: u128 = 2000;
pub const LINK_US: u128 = 5;

pub fn target_root(manifest_root: &Path) -> PathBuf {
    match std::env::var_os("CARGO_TARGET_DIR").filter(|value| !value.is_empty()) {
        Some(directory) => {
            let directory = PathBuf::from(directory);
            if directory.is_absolute() {
                directory
            } else {
                std::env::current_dir().unwrap_or_default().join(directory)
            }
        }
        None => manifest_root.join("target"),
    }
}

pub fn manifest_root(cwd: &Path) -> Option<PathBuf> {
    if let Some(found) = cwd.ancestors().find(|directory| directory.join("Cargo.lock").is_file()) {
        return Some(found.to_path_buf());
    }
    let home = crate::config::home_dir();
    let git = crate::wrapper::find_upwards(cwd, ".git");
    let mut found = None;
    for directory in cwd.ancestors() {
        if directory == home || directory == Path::new("/") {
            break;
        }
        if directory.join("Cargo.toml").is_file() {
            found = Some(directory.to_path_buf());
        }
        if git.as_deref() == Some(directory) {
            break;
        }
    }
    found
}

fn safe_scope(parent: &Path, cargo_home: &str) -> bool {
    let home = crate::config::home_dir();
    let Some(text) = parent.to_str() else { return false };
    if parent == Path::new("/") || parent == home || matches!(text, "/tmp" | "/var" | "/var/tmp" | "/dev" | "/dev/shm" | "/home" | "/Users")
    {
        return false;
    }
    !nanorust::derive::under(cargo_home, text) && !nanorust::derive::under(text, cargo_home)
}

fn has_sibling_path_dep(manifest_dir: &Path, cargo_home: &str) -> bool {
    let Ok(text) = fs::read_to_string(manifest_dir.join("Cargo.toml")) else {
        return false;
    };
    let Some(parent) = manifest_dir.parent() else {
        return false;
    };
    if !safe_scope(parent, cargo_home) {
        return false;
    }
    for line in text.lines() {
        let trimmed = line.split('#').next().unwrap_or("");
        for quote in ['"', '\''] {
            let mut rest = trimmed;
            while let Some(at) = rest.find("path") {
                rest = &rest[at + 4..];
                let after = rest.trim_start();
                let Some(after) = after.strip_prefix('=') else { continue };
                let after = after.trim_start();
                let Some(after) = after.strip_prefix(quote) else { continue };
                let Some(end) = after.find(quote) else { continue };
                let rel = &after[..end];
                if let Some(sub) = rel.strip_prefix("../")
                    && !sub.starts_with("..")
                    && !sub.is_empty()
                {
                    let candidate = parent.join(sub);
                    if candidate.exists() && !candidate.starts_with(manifest_dir) {
                        return true;
                    }
                }
            }
        }
    }
    false
}

pub fn workspace_scope(manifest_dir: &Path) -> PathBuf {
    let cargo_home = nanorust::roots::plain(&crate::wrapper::cargo_home());
    if has_sibling_path_dep(manifest_dir, &cargo_home)
        && let Some(parent) = manifest_dir.parent()
    {
        return parent.to_path_buf();
    }
    manifest_dir.to_path_buf()
}

pub fn workspace_root(cwd: &Path) -> Option<PathBuf> {
    manifest_root(cwd).map(|root| workspace_scope(&root))
}

pub fn key(
    relative_cwd: &str,
    args: &[String],
    llvm: bool,
    no_store: bool,
    toolchain: &str,
    environment: &Digest,
    manifest_digest: &Digest,
) -> String {
    let mut hasher = Sha256::new();
    hasher.field("cwd", relative_cwd.as_bytes());
    for arg in args {
        hasher.field("arg", arg.as_bytes());
    }
    hasher.field("llvm", &[u8::from(llvm), u8::from(no_store)]);
    hasher.field("toolchain", toolchain.as_bytes());
    hasher.field("environment", &environment.0);
    hasher.field("manifest", &manifest_digest.0);
    hasher.finish().hex()[..32].to_string()
}

fn record_path(store: &Store, key: &str) -> PathBuf {
    store.layout.root.join("worktrees").join(key)
}

fn neutral_record_path(store: &Store, key: &str) -> PathBuf {
    store.layout.root.join("worktrees").join(format!("{key}.neutral"))
}

fn history_record_path(store: &Store, key: &str, slot: usize) -> PathBuf {
    store.layout.root.join("worktrees").join(format!("{key}.h{slot}"))
}

fn history_neutral_path(store: &Store, key: &str, slot: usize) -> PathBuf {
    store.layout.root.join("worktrees").join(format!("{key}.n{slot}"))
}

fn rotate_history(store: &Store, key: &str, new_bytes: &[u8]) {
    let primary = record_path(store, key);
    let Ok(existing) = fs::read(&primary) else {
        return;
    };
    if existing == new_bytes {
        return;
    }
    let existing_neutral = fs::read(neutral_record_path(store, key)).ok();
    let mut dup_slot: Option<usize> = None;
    for slot in 0..HISTORY_MAX {
        if let Ok(hist) = fs::read(history_record_path(store, key, slot))
            && hist == existing
        {
            dup_slot = Some(slot);
            break;
        }
    }
    let shift_end = dup_slot.unwrap_or(HISTORY_MAX - 1);
    for slot in (1..=shift_end).rev() {
        let prev_rec = history_record_path(store, key, slot - 1);
        let cur_rec = history_record_path(store, key, slot);
        if prev_rec.is_file() {
            let _ = fs::rename(&prev_rec, &cur_rec);
        }
        let prev_neu = history_neutral_path(store, key, slot - 1);
        let cur_neu = history_neutral_path(store, key, slot);
        if prev_neu.is_file() {
            let _ = fs::rename(&prev_neu, &cur_neu);
        } else {
            let _ = fs::remove_file(&cur_neu);
        }
    }
    let _ = write_atomic(&history_record_path(store, key, 0), &existing, 0o644);
    if let Some(neu) = existing_neutral {
        let _ = write_atomic(&history_neutral_path(store, key, 0), &neu, 0o644);
    } else {
        let _ = fs::remove_file(history_neutral_path(store, key, 0));
    }
}

fn listing(directory: &Path) -> Digest {
    crate::noop::listing(directory)
}

fn stamp_from_file_metadata(metadata: &fs::Metadata) -> Stamp {
    Stamp {
        size: metadata.size(),
        mtime: metadata.mtime() * 1_000_000_000 + metadata.mtime_nsec(),
        ctime: metadata.ctime() * 1_000_000_000 + metadata.ctime_nsec(),
        inode: metadata.ino(),
    }
}

fn stamp_from_dir_listing(metadata: &fs::Metadata, digest: &Digest) -> Stamp {
    Stamp {
        size: u64::from_le_bytes(digest.0[..8].try_into().expect("8 bytes")),
        mtime: metadata.mtime() * 1_000_000_000 + metadata.mtime_nsec(),
        ctime: metadata.ctime() * 1_000_000_000 + metadata.ctime_nsec(),
        inode: metadata.ino(),
    }
}

fn hash_file_stream(path: &Path, buffer: &mut [u8; HASH_STACK_BYTES]) -> Result<(Digest, Stamp), std::io::Error> {
    let mut file = fs::File::open(path)?;
    let metadata = file.metadata()?;
    if metadata.is_dir() {
        return Err(std::io::Error::from(std::io::ErrorKind::IsADirectory));
    }
    let mut hasher = Sha256::new();
    loop {
        let read = file.read(buffer)?;
        if read == 0 {
            break;
        }
        hasher.update(&buffer[..read]);
    }
    Ok((hasher.finish(), stamp_from_file_metadata(&metadata)))
}

fn validate_file_stream(path: &Path, recorded: Stamp, expected: Digest, buffer: &mut [u8], fresh_ws: Option<&AtomicBool>) -> Option<Stamp> {
    let skip_prestat = fresh_ws.is_some_and(|flag| flag.load(Ordering::Relaxed));
    if recorded != Stamp::ABSENT && !skip_prestat {
        let meta = fs::metadata(path).ok()?;
        if meta.is_dir() {
            return None;
        }
        let current = stamp_from_file_metadata(&meta);
        if recorded.unchanged(current) {
            return Some(current);
        }
        if current.size != recorded.size {
            return None;
        }
        if let Some(flag) = fresh_ws
            && current.inode != recorded.inode
        {
            flag.store(true, Ordering::Relaxed);
        }
    }
    let mut file = fs::File::open(path).ok()?;
    let metadata = file.metadata().ok()?;
    if metadata.is_dir() {
        return None;
    }
    let current = stamp_from_file_metadata(&metadata);
    if recorded != Stamp::ABSENT && recorded.unchanged(current) {
        return Some(current);
    }
    if recorded != Stamp::ABSENT && current.size != recorded.size {
        return None;
    }
    let mut hasher = Sha256::new();
    loop {
        let read = file.read(buffer).ok()?;
        if read == 0 {
            break;
        }
        hasher.update(&buffer[..read]);
    }
    (hasher.finish() == expected).then_some(current)
}

fn nearest_existing_dev(path: &Path) -> Option<u64> {
    for ancestor in path.ancestors() {
        if let Ok(metadata) = fs::metadata(ancestor) {
            return Some(metadata.dev());
        }
    }
    None
}

fn same_device(left: &Path, right: &Path) -> bool {
    matches!((nearest_existing_dev(left), nearest_existing_dev(right)), (Some(a), Some(b)) if a == b)
}

pub fn record(
    store: &Store,
    ws: &Path,
    key: &str,
    paths: &BTreeSet<String>,
    outputs: &BTreeSet<String>,
    target: &Path,
    neutral_digests: &BTreeMap<String, Digest>,
) -> Result<usize, String> {
    let zero = Digest([0u8; 32]);
    let needle = ws.as_os_str().as_encoded_bytes();
    let target_needle = target.as_os_str().as_encoded_bytes();
    let ws_plain = nanorust::roots::plain(&ws.to_string_lossy());
    let target_plain = nanorust::roots::plain(&target.to_string_lossy());
    let alias = store
        .ws_alias_allowed(&ws_plain, Some(&target_plain))
        .then(|| store.ws_alias_path(&ws_plain));
    let mut scope_hasher = Sha256::new();
    scope_hasher.field("ws", needle);
    scope_hasher.field("target", target_needle);
    if let Some(alias) = &alias {
        scope_hasher.field("alias", alias.as_bytes());
    }
    let scope_hex = scope_hasher.finish().hex();
    let scope_tag = &scope_hex[..16];

    let mut output_items: Vec<(usize, &String, PathBuf)> = Vec::new();
    let mut input_items: Vec<(usize, &String)> = Vec::new();
    for (order, path) in paths.iter().enumerate() {
        let full = Path::new(path);
        if full.starts_with(target) {
            let relative = full.strip_prefix(target).map_err(|error| error.to_string())?;
            let intermediate = relative
                .components()
                .any(|part| INTERMEDIATE.iter().any(|name| part.as_os_str() == *name));
            if intermediate || !outputs.contains(path) || !full.is_file() || path.ends_with(".d") {
                continue;
            }
            output_items.push((order, path, relative.to_path_buf()));
        } else {
            input_items.push((order, path));
        }
    }

    let first_error: Mutex<Option<String>> = Mutex::new(None);
    let aborted = AtomicBool::new(false);
    let set_error = |message: String| {
        aborted.store(true, Ordering::Relaxed);
        if let Ok(mut slot) = first_error.lock()
            && slot.is_none()
        {
            *slot = Some(message);
        }
    };

    let output_threads = std::thread::available_parallelism()
        .map_or(1, |cores| cores.get())
        .clamp(1, RECORD_OUTPUT_THREADS_MAX)
        .min(output_items.len().max(1));
    let output_next = AtomicUsize::new(0);
    let output_rows: Vec<(usize, Row)> = std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(output_threads);
        for _ in 0..output_threads {
            let (output_items, output_next, aborted, set_error, alias) = (&output_items, &output_next, &aborted, &set_error, &alias);
            handles.push(scope.spawn(move || {
                let mut local = Vec::new();
                loop {
                    if aborted.load(Ordering::Relaxed) {
                        break;
                    }
                    let idx = output_next.fetch_add(1, Ordering::Relaxed);
                    let Some((order, path, relative)) = output_items.get(idx) else {
                        break;
                    };
                    let full = Path::new(path);
                    let metadata = match fs::metadata(full) {
                        Ok(metadata) => metadata,
                        Err(error) => {
                            set_error(error.to_string());
                            break;
                        }
                    };
                    let clean_path = store.layout.root.join("worktrees").join("clean-v2").join(format!(
                        "{:x}-{:x}-{scope_tag}",
                        metadata.dev(),
                        metadata.ino()
                    ));
                    let stamp_text = format!("{} {}", metadata.size(), crate::store::mtime_nanos(&metadata));
                    let cached = fs::read_to_string(&clean_path).ok().and_then(|text| {
                        let (seen, hex) = text.trim_end().rsplit_once(' ')?;
                        if seen != stamp_text {
                            return None;
                        }
                        let digest = Digest::from_hex(hex)?;
                        store.has_blob(&digest).then_some(digest)
                    });
                    let digest = match cached {
                        Some(digest) => digest,
                        None => match store.ingest_worktree_output(full, needle, target_needle, alias.as_deref()) {
                            Ok((digest, _)) => {
                                let _ = write_atomic(&clean_path, format!("{stamp_text} {}\n", digest.hex()).as_bytes(), 0o644);
                                digest
                            }
                            Err(reason) => {
                                set_error(reason);
                                break;
                            }
                        },
                    };
                    let executable = metadata.permissions().mode() & 0o111 != 0;
                    if executable {
                        let _ = fs::set_permissions(store.layout.blob(&digest), fs::Permissions::from_mode(0o555));
                    }
                    let has_offsets = store.layout.offsets(&digest).is_file();
                    local.push((
                        *order,
                        Row {
                            kind: if executable { KIND_EXECUTABLE } else { KIND_OUTPUT },
                            path: relative.to_string_lossy().into_owned(),
                            digest,
                            stamp: if has_offsets { OUTPUT_STAMP_RELOC } else { OUTPUT_STAMP_PLAIN },
                        },
                    ));
                }
                local
            }));
        }
        let mut collected = Vec::with_capacity(output_items.len());
        for handle in handles {
            if let Ok(part) = handle.join() {
                collected.extend(part);
            }
        }
        collected
    });
    if let Ok(mut slot) = first_error.lock()
        && let Some(error) = slot.take()
    {
        return Err(error);
    }

    let input_threads = std::thread::available_parallelism()
        .map_or(1, |cores| cores.get())
        .clamp(1, THREADS_MAX)
        .min(input_items.len().max(1));
    let input_next = AtomicUsize::new(0);
    let input_rows: Vec<(usize, Row)> = std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(input_threads);
        for _ in 0..input_threads {
            let (input_items, input_next, aborted, set_error) = (&input_items, &input_next, &aborted, &set_error);
            handles.push(scope.spawn(move || {
                let mut local = Vec::new();
                let mut buffer = [0u8; HASH_STACK_BYTES];
                loop {
                    if aborted.load(Ordering::Relaxed) {
                        break;
                    }
                    let idx = input_next.fetch_add(1, Ordering::Relaxed);
                    let Some((order, path)) = input_items.get(idx) else {
                        break;
                    };
                    let full = Path::new(path);
                    if let Ok(relative) = full.strip_prefix(ws) {
                        let relative = relative.to_string_lossy().into_owned();
                        let row = match fs::metadata(full) {
                            Ok(metadata) if metadata.is_dir() => {
                                let digest = listing(full);
                                Row {
                                    kind: KIND_DIRECTORY,
                                    path: relative,
                                    digest,
                                    stamp: stamp_from_dir_listing(&metadata, &digest),
                                }
                            }
                            Ok(_) => match hash_file_stream(full, &mut buffer) {
                                Ok((digest, current)) => Row {
                                    kind: KIND_FILE,
                                    path: relative,
                                    digest,
                                    stamp: current,
                                },
                                Err(error) => {
                                    set_error(format!("{}: {error}", full.display()));
                                    break;
                                }
                            },
                            Err(_) => Row {
                                kind: KIND_ABSENT,
                                path: relative,
                                digest: zero,
                                stamp: Stamp::ABSENT,
                            },
                        };
                        local.push((*order, row));
                    } else {
                        let current = stamp(full);
                        let digest = if current != Stamp::ABSENT && full.is_file() {
                            match store.file_digest(full) {
                                Ok(digest) => digest,
                                Err(error) => {
                                    set_error(error.to_string());
                                    break;
                                }
                            }
                        } else {
                            zero
                        };
                        local.push((
                            *order,
                            Row {
                                kind: KIND_EXTERNAL,
                                path: (*path).clone(),
                                digest,
                                stamp: current,
                            },
                        ));
                    }
                }
                local
            }));
        }
        let mut collected = Vec::with_capacity(input_items.len());
        for handle in handles {
            if let Ok(part) = handle.join() {
                collected.extend(part);
            }
        }
        collected
    });
    if let Ok(mut slot) = first_error.lock()
        && let Some(error) = slot.take()
    {
        return Err(error);
    }

    let mut ordered: Vec<(usize, Row)> = Vec::with_capacity(output_rows.len() + input_rows.len());
    ordered.extend(output_rows);
    ordered.extend(input_rows);
    ordered.sort_by_key(|(order, _)| *order);
    let mut rows: Vec<Row> = ordered.into_iter().map(|(_, row)| row).collect();

    let tag = target.join("CACHEDIR.TAG");
    if let (Ok(bytes), Ok(relative)) = (fs::read(&tag), tag.strip_prefix(target)) {
        let digest = store.put_blob(&bytes).map_err(|error| error.to_string())?;
        rows.push(Row {
            kind: KIND_OUTPUT,
            path: relative.to_string_lossy().into_owned(),
            digest,
            stamp: OUTPUT_STAMP_PLAIN,
        });
    }
    if !rows.iter().any(|row| row.kind == KIND_OUTPUT || row.kind == KIND_EXECUTABLE) {
        return Err("no final outputs".to_string());
    }
    let count = rows.len();
    let encoded = journal::encode_tree(&rows);
    rotate_history(store, key, &encoded);
    write_atomic(&record_path(store, key), &encoded, 0o644).map_err(|error| error.to_string())?;
    let ws_norm = nanorust_syntax::crate_table::normalize(&ws.to_string_lossy());
    let mut relative_neutral: BTreeMap<String, Digest> = BTreeMap::new();
    for (path, digest) in neutral_digests {
        if let Some(rest) = path.strip_prefix(&ws_norm).and_then(|rest| rest.strip_prefix('/')) {
            relative_neutral.insert(rest.to_string(), *digest);
        }
    }
    if relative_neutral.is_empty() {
        let _ = fs::remove_file(neutral_record_path(store, key));
    } else {
        let _ = write_atomic(
            &neutral_record_path(store, key),
            &crate::neutral::encode_journal(&relative_neutral),
            0o644,
        );
    }
    Ok(count)
}

fn validate_and_stamp(
    view: &TreeView<'_>,
    index: usize,
    ws: &Path,
    store: &Store,
    buffer: &mut [u8],
    scratch: &mut PathBuf,
    fresh_ws: Option<&AtomicBool>,
) -> Option<Stamp> {
    use std::os::unix::ffi::OsStrExt;
    let raw = std::ffi::OsStr::from_bytes(view.path(index));
    match view.kind(index) {
        KIND_FILE => {
            scratch.clear();
            scratch.push(ws);
            scratch.push(raw);
            validate_file_stream(scratch, view.stamp(index), view.digest(index), buffer, fresh_ws)
        }
        KIND_DIRECTORY => {
            scratch.clear();
            scratch.push(ws);
            scratch.push(raw);
            let metadata = fs::metadata(&*scratch).ok()?;
            if !metadata.is_dir() {
                return None;
            }
            let recorded = view.stamp(index);
            let cur_mtime = metadata.mtime() * 1_000_000_000 + metadata.mtime_nsec();
            let cur_ctime = metadata.ctime() * 1_000_000_000 + metadata.ctime_nsec();
            if recorded != Stamp::ABSENT
                && recorded.mtime != 0
                && metadata.ino() == recorded.inode
                && cur_mtime == recorded.mtime
                && cur_ctime == recorded.ctime
            {
                return Some(recorded);
            }
            let digest = listing(scratch);
            (digest == view.digest(index)).then_some(stamp_from_dir_listing(&metadata, &digest))
        }
        KIND_ABSENT => {
            scratch.clear();
            scratch.push(ws);
            scratch.push(raw);
            (!scratch.exists()).then_some(Stamp::ABSENT)
        }
        KIND_EXTERNAL => {
            let path = Path::new(raw);
            let recorded = view.stamp(index);
            let (current, unchanged) = crate::noop::check_entry_stamp(path, recorded, false);
            if unchanged {
                return Some(current);
            }
            let ok = current != Stamp::ABSENT
                && (recorded == Stamp::ABSENT || current.size == recorded.size)
                && store.file_digest(path).is_ok_and(|digest| digest == view.digest(index));
            ok.then_some(current)
        }
        KIND_OUTPUT | KIND_EXECUTABLE => store.has_blob(&view.digest(index)).then_some(Stamp::ABSENT),
        _ => None,
    }
}

struct RelocatedSpec {
    index: usize,
    digest: Digest,
    offsets: Vec<u64>,
    len: u64,
    executable: bool,
    staging: PathBuf,
}

fn probe_entry_matches(view: &TreeView<'_>, target_path: &[u8], target_kind: u8, ws: &Path, store: &Store) -> bool {
    let mut buffer = [0u8; HASH_STACK_BYTES];
    let mut scratch = PathBuf::with_capacity(ws.as_os_str().len() + target_path.len() + 8);
    let count = view.len();
    for index in 0..count {
        let kind = view.kind(index);
        if view.path(index) == target_path {
            let same_class = (kind == target_kind)
                || (matches!(kind, KIND_FILE | KIND_DIRECTORY | KIND_ABSENT)
                    && matches!(target_kind, KIND_FILE | KIND_DIRECTORY | KIND_ABSENT));
            if same_class {
                return validate_and_stamp(view, index, ws, store, &mut buffer, &mut scratch, None).is_some();
            }
        }
    }
    false
}

pub fn restore_with_hint(plan: &Plan, store: &Store, ws: &Path, manifest: &Path, key: &str, hint: Option<&Path>) -> Option<String> {
    let clock = Instant::now();
    let bytes = fs::read(record_path(store, key)).ok()?;
    let primary_neutral = neutral_record_path(store, key);
    match restore_from_bytes(plan, store, ws, manifest, hint, &bytes, &primary_neutral, clock) {
        Ok(summary) => Some(summary),
        Err(Some((stale_path, stale_kind))) => {
            for slot in 0..HISTORY_MAX {
                let Ok(hist_bytes) = fs::read(history_record_path(store, key, slot)) else {
                    continue;
                };
                let Some(hist_view) = TreeView::open(&hist_bytes) else {
                    continue;
                };
                if !probe_entry_matches(&hist_view, &stale_path, stale_kind, ws, store) {
                    continue;
                }
                let hist_neutral = history_neutral_path(store, key, slot);
                if let Ok(summary) = restore_from_bytes(plan, store, ws, manifest, hint, &hist_bytes, &hist_neutral, clock) {
                    return Some(summary);
                }
            }
            None
        }
        Err(None) => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn restore_from_bytes(
    plan: &Plan,
    store: &Store,
    ws: &Path,
    manifest: &Path,
    hint: Option<&Path>,
    bytes: &[u8],
    neutral_record: &Path,
    clock: Instant,
) -> Result<String, Option<(Vec<u8>, u8)>> {
    use std::os::unix::ffi::OsStrExt;
    let view = TreeView::open(bytes).ok_or(None)?;
    let count = view.len();
    if let Some(hint_path) = hint
        && let Ok(rel) = hint_path.strip_prefix(ws)
    {
        let rel_bytes = rel.as_os_str().as_bytes();
        let mut scratch = PathBuf::with_capacity(ws.as_os_str().len() + rel_bytes.len() + 8);
        for index in 0..count {
            let kind = view.kind(index);
            if matches!(kind, KIND_FILE | KIND_DIRECTORY | KIND_ABSENT) && view.path(index) == rel_bytes {
                if kind == KIND_FILE {
                    let recorded = view.stamp(index);
                    if recorded != Stamp::ABSENT
                        && let Ok(meta) = fs::metadata(hint_path)
                        && (!meta.is_file() || meta.len() != recorded.size)
                    {
                        return Err(Some((rel_bytes.to_vec(), kind)));
                    }
                }
                let mut buffer = [0u8; HASH_STACK_BYTES];
                if validate_and_stamp(&view, index, ws, store, &mut buffer, &mut scratch, None).is_none() {
                    return Err(Some((rel_bytes.to_vec(), kind)));
                }
                break;
            }
        }
    }
    let threads = crate::noop::parallelism().clamp(1, THREADS_MAX);
    let target = target_root(manifest);
    let ws_plain = nanorust::roots::plain(&ws.to_string_lossy());
    let ws_alias_ok = store.ws_alias_allowed(&ws_plain, None);
    let store_same_dev = same_device(&store.layout.tmp(), &target);
    let mut local_stage_dir: Option<PathBuf> = None;
    let mut created_target_for_stage = false;

    let mut non_plain_indices: Vec<usize> = Vec::with_capacity(32);
    let mut plain_outputs: Vec<(usize, Digest, bool, Option<Stamp>)> = Vec::with_capacity(64);
    let mut input_indices: Vec<usize> = Vec::with_capacity(count);
    for index in 0..count {
        let kind = view.kind(index);
        if kind == KIND_OUTPUT || kind == KIND_EXECUTABLE {
            if view.stamp(index) == OUTPUT_STAMP_PLAIN {
                plain_outputs.push((index, view.digest(index), kind == KIND_EXECUTABLE, None));
            } else {
                non_plain_indices.push(index);
            }
        } else {
            input_indices.push(index);
        }
    }
    let mut relocated_outputs: Vec<RelocatedSpec> = Vec::with_capacity(non_plain_indices.len());
    if non_plain_indices.len() < 4 {
        for &index in &non_plain_indices {
            let digest = view.digest(index);
            let executable = view.kind(index) == KIND_EXECUTABLE;
            let blob = store.layout.blob(&digest);
            let meta = fs::metadata(&blob).ok().ok_or(None)?;
            if !meta.is_file() {
                return Err(None);
            }
            if let Some(offsets) = store.read_offsets(&digest) {
                relocated_outputs.push(RelocatedSpec {
                    index,
                    digest,
                    offsets,
                    len: meta.len(),
                    executable,
                    staging: PathBuf::new(),
                });
            } else {
                let mut blob_stamp = stamp_from_file_meta(&meta);
                blob_stamp.ctime = journal::CTIME_ANY;
                plain_outputs.push((index, digest, executable, Some(blob_stamp)));
            }
        }
    } else {
        let classify_failed = AtomicBool::new(false);
        let classify_next = AtomicUsize::new(0);
        let classify_threads = threads.min(16).min(non_plain_indices.len());
        let classified = std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(classify_threads);
            for _ in 0..classify_threads {
                let (view, non_plain_indices, classify_next, classify_failed) =
                    (&view, &non_plain_indices, &classify_next, &classify_failed);
                handles.push(scope.spawn(move || {
                    let mut plain: Vec<(usize, Digest, bool, Option<Stamp>)> = Vec::new();
                    let mut relocated: Vec<RelocatedSpec> = Vec::new();
                    loop {
                        if classify_failed.load(Ordering::Relaxed) {
                            return (plain, relocated);
                        }
                        let pos = classify_next.fetch_add(1, Ordering::Relaxed);
                        let Some(&index) = non_plain_indices.get(pos) else {
                            return (plain, relocated);
                        };
                        let digest = view.digest(index);
                        let executable = view.kind(index) == KIND_EXECUTABLE;
                        let blob = store.layout.blob(&digest);
                        let Ok(meta) = fs::metadata(&blob) else {
                            classify_failed.store(true, Ordering::Relaxed);
                            return (plain, relocated);
                        };
                        if !meta.is_file() {
                            classify_failed.store(true, Ordering::Relaxed);
                            return (plain, relocated);
                        }
                        if let Some(offsets) = store.read_offsets(&digest) {
                            relocated.push(RelocatedSpec {
                                index,
                                digest,
                                offsets,
                                len: meta.len(),
                                executable,
                                staging: PathBuf::new(),
                            });
                        } else {
                            let mut blob_stamp = stamp_from_file_meta(&meta);
                            blob_stamp.ctime = journal::CTIME_ANY;
                            plain.push((index, digest, executable, Some(blob_stamp)));
                        }
                    }
                }));
            }
            let mut plain_extra = Vec::new();
            let mut relocated_all = Vec::with_capacity(non_plain_indices.len());
            for handle in handles {
                if let Ok((p, r)) = handle.join() {
                    plain_extra.extend(p);
                    relocated_all.extend(r);
                }
            }
            (plain_extra, relocated_all)
        });
        if classify_failed.load(Ordering::Relaxed) {
            return Err(None);
        }
        plain_outputs.extend(classified.0);
        relocated_outputs = classified.1;
    }
    let stage_root = if !ws_alias_ok || relocated_outputs.is_empty() {
        None
    } else if store_same_dev {
        Some(store.layout.tmp())
    } else {
        let existed = target.exists();
        let candidate = target.join(temporary_name("wt-stage-dir"));
        if fs::create_dir_all(&candidate).is_ok() {
            created_target_for_stage = !existed;
            local_stage_dir = Some(candidate.clone());
            Some(candidate)
        } else {
            None
        }
    };
    let can_prestage = stage_root.is_some();
    if let Some(dir) = &stage_root {
        for spec in &mut relocated_outputs {
            spec.staging = dir.join(temporary_name("wt-stage"));
        }
    }
    relocated_outputs.sort_by(|left, right| right.len.cmp(&left.len).then(left.index.cmp(&right.index)));
    if can_prestage && !relocated_outputs.is_empty() {
        let _ = store.ensure_ws_alias(&ws_plain);
    }

    let stale = AtomicBool::new(false);
    let fresh_ws = AtomicBool::new(false);
    let next = AtomicUsize::new(0);
    let debug = std::env::var("NANORUST_DEBUG").is_ok_and(|value| value == "1");
    let prestage_active = can_prestage && !relocated_outputs.is_empty();
    let batch_specs: Vec<(Digest, &[u64], u64, PathBuf, bool)> = if prestage_active {
        relocated_outputs
            .iter()
            .map(|spec| {
                (
                    spec.digest,
                    spec.offsets.as_slice(),
                    spec.len,
                    spec.staging.clone(),
                    spec.executable,
                )
            })
            .collect()
    } else {
        Vec::new()
    };
    let batch = if prestage_active {
        Some(store.prepare_relocated_batch(&batch_specs, &ws_plain, &stale))
    } else {
        None
    };
    let batch_chunks = batch.as_ref().map_or(0, |b| b.chunk_count());
    let valid_threads = (if batch_chunks > 0 { (threads / 2).clamp(1, 32) } else { threads })
        .min(input_indices.len().div_ceil(VALIDATE_CHUNK_ITEMS).max(1));
    let stage_threads = if batch_chunks > 0 {
        threads
            .saturating_sub(valid_threads)
            .clamp(1, STAGE_FILES_CONCURRENT_MAX)
            .min(batch_chunks)
    } else {
        0
    };
    let mut stamps = vec![Stamp::ABSENT; count];
    let mat_failed = AtomicBool::new(false);
    let plain_next = AtomicUsize::new(0);
    let first_stale: std::sync::Mutex<Option<(Vec<u8>, u8)>> = std::sync::Mutex::new(None);
    let val_gate = (std::sync::Mutex::new(valid_threads), std::sync::Condvar::new());
    let (plain_parts, dir_ok) = std::thread::scope(|scope| {
        let mut valid_handles = Vec::with_capacity(valid_threads);
        for _ in 0..valid_threads {
            let (view, input_indices, stale, first_stale, next, fresh_ws, batch_ref, val_gate) = (
                &view,
                &input_indices,
                &stale,
                &first_stale,
                &next,
                &fresh_ws,
                batch.as_ref(),
                &val_gate,
            );
            valid_handles.push(scope.spawn(move || {
                let mut local: Vec<(usize, Stamp)> = Vec::new();
                let mut buffer = vec![0u8; HASH_STACK_BYTES * 2];
                let mut scratch = PathBuf::with_capacity(ws.as_os_str().len() + 128);
                loop {
                    if stale.load(Ordering::Relaxed) {
                        break;
                    }
                    let start = next.fetch_add(VALIDATE_CHUNK_ITEMS, Ordering::Relaxed);
                    if start >= input_indices.len() {
                        break;
                    }
                    let end = (start + VALIDATE_CHUNK_ITEMS).min(input_indices.len());
                    for &index in &input_indices[start..end] {
                        if stale.load(Ordering::Relaxed) {
                            break;
                        }
                        match validate_and_stamp(view, index, ws, store, &mut buffer, &mut scratch, Some(fresh_ws)) {
                            Some(current) => local.push((index, current)),
                            None => {
                                if debug {
                                    eprintln!(
                                        "nanorust: debug: worktree record stale at {} (kind {})",
                                        String::from_utf8_lossy(view.path(index)),
                                        view.kind(index)
                                    );
                                }
                                if let Ok(mut slot) = first_stale.lock()
                                    && slot.is_none()
                                {
                                    *slot = Some((view.path(index).to_vec(), view.kind(index)));
                                }
                                stale.store(true, Ordering::Relaxed);
                                break;
                            }
                        }
                    }
                }
                {
                    let mut rem = val_gate.0.lock().unwrap();
                    *rem = rem.saturating_sub(1);
                    if *rem == 0 {
                        val_gate.1.notify_all();
                    }
                }
                if let Some(batch) = batch_ref
                    && !stale.load(Ordering::Relaxed)
                {
                    batch.run_worker(stale);
                }
                local
            }));
        }
        let mut stage_handles = Vec::with_capacity(stage_threads);
        if let Some(batch_ref) = batch.as_ref() {
            for _ in 0..stage_threads {
                let stale = &stale;
                stage_handles.push(scope.spawn(move || {
                    batch_ref.run_worker(stale);
                }));
            }
        }
        let mut unique_rel_parents: std::collections::HashSet<&[u8]> = std::collections::HashSet::with_capacity(16);
        let mut need_target_root = false;
        for index in plain_outputs
            .iter()
            .map(|&(index, _, _, _)| index)
            .chain(relocated_outputs.iter().map(|spec| spec.index))
        {
            let raw = view.path(index);
            if let Some(pos) = raw.iter().rposition(|&b| b == b'/') {
                if pos > 0 {
                    unique_rel_parents.insert(&raw[..pos]);
                } else {
                    need_target_root = true;
                }
            } else {
                need_target_root = true;
            }
        }
        {
            let mut rem = val_gate.0.lock().unwrap();
            while *rem > 0 {
                rem = val_gate.1.wait(rem).unwrap();
            }
        }
        if stale.load(Ordering::Relaxed) {
            for handle in valid_handles {
                let _ = handle.join();
            }
            for handle in stage_handles {
                let _ = handle.join();
            }
            return (Vec::new(), false);
        }
        let mut dir_ok = true;
        if need_target_root && fs::create_dir_all(&target).is_err() {
            dir_ok = false;
        }
        if dir_ok {
            for rel_parent in &unique_rel_parents {
                if fs::create_dir_all(target.join(std::ffi::OsStr::from_bytes(rel_parent))).is_err() {
                    dir_ok = false;
                    break;
                }
            }
        }
        let plain_parts = if dir_ok && !plain_outputs.is_empty() {
            let plain_threads = threads.min(16).min(plain_outputs.len());
            let mut plain_handles = Vec::with_capacity(plain_threads);
            for _ in 0..plain_threads {
                let (view, target, plain_outputs, plain_next, mat_failed) = (&view, &target, &plain_outputs, &plain_next, &mat_failed);
                plain_handles.push(scope.spawn(move || {
                    let mut local = Vec::new();
                    loop {
                        if mat_failed.load(Ordering::Relaxed) {
                            return local;
                        }
                        let pos = plain_next.fetch_add(1, Ordering::Relaxed);
                        let Some(&(index, digest, executable, blob_stamp)) = plain_outputs.get(pos) else {
                            return local;
                        };
                        let path = target.join(std::ffi::OsStr::from_bytes(view.path(index)));
                        let blob = store.layout.blob(&digest);
                        let linked = match fs::hard_link(&blob, &path) {
                            Ok(()) => true,
                            Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => {
                                let _ = fs::remove_file(&path);
                                fs::hard_link(&blob, &path).is_ok()
                            }
                            Err(err) if err.kind() == std::io::ErrorKind::NotFound => {
                                mat_failed.store(true, Ordering::Relaxed);
                                return local;
                            }
                            Err(_) => {
                                let _ = fs::remove_file(&path);
                                false
                            }
                        };
                        let current = if linked {
                            if let Some(known) = blob_stamp {
                                known
                            } else if let Ok(meta) = fs::metadata(&path) {
                                let mut s = stamp_from_file_metadata(&meta);
                                s.ctime = journal::CTIME_ANY;
                                s
                            } else {
                                mat_failed.store(true, Ordering::Relaxed);
                                return local;
                            }
                        } else {
                            if copy_file_fast(&blob, &path).is_err() {
                                mat_failed.store(true, Ordering::Relaxed);
                                return local;
                            }
                            let mode = if executable { 0o755 } else { 0o644 };
                            if fs::set_permissions(&path, fs::Permissions::from_mode(mode)).is_err() {
                                mat_failed.store(true, Ordering::Relaxed);
                                return local;
                            }
                            let mut stamped = stamp(&path);
                            stamped.ctime = journal::CTIME_ANY;
                            stamped
                        };
                        local.push((index, current));
                    }
                }));
            }
            let mut out = Vec::with_capacity(plain_threads);
            for handle in plain_handles {
                out.push(handle.join().unwrap_or_default());
            }
            out
        } else {
            Vec::new()
        };
        for handle in valid_handles {
            for (index, current) in handle.join().unwrap_or_default() {
                stamps[index] = current;
            }
        }
        for handle in stage_handles {
            let _ = handle.join();
        }
        (plain_parts, dir_ok)
    });
    let prestaged_results = batch.map(|b| b.finish(stale.load(Ordering::Relaxed) || !dir_ok));

    if stale.load(Ordering::Relaxed) || !dir_ok {
        if can_prestage {
            for spec in &relocated_outputs {
                let _ = fs::remove_file(&spec.staging);
            }
        }
        if let Some(dir) = &local_stage_dir {
            let _ = fs::remove_dir_all(dir);
            if created_target_for_stage {
                let _ = fs::remove_dir(&target);
            }
        }
        let stale_item = first_stale.into_inner().ok().flatten();
        return Err(stale_item);
    }

    let mut mat_parts: Vec<Vec<(usize, Stamp)>> = plain_parts;
    let mut deferred_reloc_notes: Vec<(fs::Metadata, Digest)> = Vec::new();
    let shared_alias_tag: Option<String> = prestaged_results
        .as_ref()
        .and_then(|list| list.iter().find_map(Option::as_ref))
        .map(|alias| nanorust::sha256::digest(alias.as_bytes()).hex()[..16].to_string());
    let store_intact = store.root_intact();
    if !relocated_outputs.is_empty() && !mat_failed.load(Ordering::Relaxed) {
        let reloc_threads = threads.min(32).min(relocated_outputs.len());
        let reloc_next = AtomicUsize::new(0);
        type RelocPart = (Vec<(usize, Stamp)>, Vec<(fs::Metadata, Digest)>);
        let reloc_parts: Vec<RelocPart> = std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(reloc_threads);
            for _ in 0..reloc_threads {
                let (view, target, relocated_outputs, prestaged_results, ws_plain, reloc_next, mat_failed) = (
                    &view,
                    &target,
                    &relocated_outputs,
                    &prestaged_results,
                    &ws_plain,
                    &reloc_next,
                    &mat_failed,
                );
                handles.push(scope.spawn(move || {
                    let mut local = Vec::new();
                    let mut notes = Vec::new();
                    loop {
                        if mat_failed.load(Ordering::Relaxed) {
                            return (local, notes);
                        }
                        let rpos = reloc_next.fetch_add(1, Ordering::Relaxed);
                        let Some(spec) = relocated_outputs.get(rpos) else {
                            return (local, notes);
                        };
                        let path = target.join(std::ffi::OsStr::from_bytes(view.path(spec.index)));
                        let placed_meta = prestaged_results
                            .as_ref()
                            .and_then(|list| list.get(rpos))
                            .and_then(Option::as_ref)
                            .and_then(|_| {
                                if fs::rename(&spec.staging, &path).is_ok() {
                                    fs::metadata(&path).ok()
                                } else {
                                    let _ = fs::remove_file(&spec.staging);
                                    None
                                }
                            });
                        let mut current = if let Some(meta) = placed_meta {
                            let s = stamp_from_file_metadata(&meta);
                            if store_intact {
                                notes.push((meta, spec.digest));
                            }
                            s
                        } else {
                            let _ = fs::remove_file(&spec.staging);
                            let _ = fs::remove_file(&path);
                            if store
                                .restore_blob_for_ws(&spec.digest, spec.len, &path, spec.executable, Some(ws_plain))
                                .is_err()
                            {
                                mat_failed.store(true, Ordering::Relaxed);
                                return (local, notes);
                            }
                            stamp(&path)
                        };
                        current.ctime = journal::CTIME_ANY;
                        local.push((spec.index, current));
                    }
                }));
            }
            let mut out = Vec::with_capacity(reloc_threads);
            for handle in handles {
                out.push(handle.join().unwrap_or_default());
            }
            out
        });
        for (part, notes) in reloc_parts {
            mat_parts.push(part);
            deferred_reloc_notes.extend(notes);
        }
    }
    if mat_failed.load(Ordering::Relaxed) {
        for spec in &relocated_outputs {
            let _ = fs::remove_file(&spec.staging);
        }
        if let Some(dir) = &local_stage_dir {
            let _ = fs::remove_dir_all(dir);
        }
        return Err(None);
    }
    let mut restored = 0usize;
    for part in mat_parts {
        for (index, current) in part {
            stamps[index] = current;
            restored += 1;
        }
    }

    let ws_prefix = ws.to_string_lossy();
    let ws_base = ws_prefix.trim_end_matches('/').as_bytes();
    let target_prefix = target.to_string_lossy();
    let target_base = target_prefix.trim_end_matches('/').as_bytes();
    let avg_prefix = ws_base.len().max(target_base.len()) + 48;
    let mut arena: Vec<u8> = Vec::with_capacity(count * avg_prefix);
    let mut entries: Vec<(u32, u32, Stamp)> = Vec::with_capacity(count);
    let mut sorted = true;
    let mut prev_span: Option<(usize, usize)> = None;
    for (index, current) in stamps.into_iter().enumerate() {
        let raw_bytes = view.path(index);
        let start = arena.len();
        if std::str::from_utf8(raw_bytes).is_ok() {
            match view.kind(index) {
                KIND_EXTERNAL => arena.extend_from_slice(raw_bytes),
                KIND_OUTPUT | KIND_EXECUTABLE => {
                    if raw_bytes.first() == Some(&b'/') {
                        arena.extend_from_slice(raw_bytes);
                    } else {
                        arena.extend_from_slice(target_base);
                        arena.push(b'/');
                        arena.extend_from_slice(raw_bytes);
                    }
                }
                _ => {
                    if raw_bytes.first() == Some(&b'/') {
                        arena.extend_from_slice(raw_bytes);
                    } else {
                        arena.extend_from_slice(ws_base);
                        arena.push(b'/');
                        arena.extend_from_slice(raw_bytes);
                    }
                }
            }
        } else {
            let raw = std::ffi::OsStr::from_bytes(raw_bytes);
            let path = match view.kind(index) {
                KIND_EXTERNAL => PathBuf::from(raw),
                KIND_OUTPUT | KIND_EXECUTABLE => target.join(raw),
                _ => ws.join(raw),
            };
            arena.extend_from_slice(path.to_string_lossy().as_bytes());
        }
        let len = arena.len() - start;
        if sorted
            && let Some((ps, pl)) = prev_span
            && arena[ps..ps + pl] > arena[start..start + len]
        {
            sorted = false;
        }
        prev_span = Some((start, len));
        entries.push((start as u32, len as u32, current));
    }
    let hashed: u64 = (0..count)
        .filter(|index| view.kind(*index) == KIND_FILE)
        .map(|index| view.stamp(index).size)
        .sum();
    let bound = u128::from(hashed) / (HASH_BYTES_PER_US * threads as u128) + (count / threads) as u128 + restored as u128 * LINK_US;
    crate::noop::component("worktree", clock.elapsed().as_micros(), bound);
    std::thread::scope(|scope| {
        let notes_ref = &deferred_reloc_notes;
        let tag_ref = shared_alias_tag.as_deref();
        let notes_handle = scope.spawn(move || {
            if let Some(tag) = tag_ref {
                for (meta, digest) in notes_ref {
                    store.note_written_relocated_with_meta(meta, digest, tag);
                }
            }
        });
        let cleanup_handle = scope.spawn(|| {
            if let Some(dir) = &local_stage_dir
                && fs::remove_dir(dir).is_err()
            {
                let _ = fs::remove_dir_all(dir);
            }
        });
        let neutral_handle = scope.spawn(|| {
            if !nanorust_sim_core::armed(nanorust_sim_core::Canary::WorktreeKeepsUnits) {
                let units = crate::direct::units_path(plan);
                let _ = fs::rename(&units, units.with_extension("units-held"));
            }
            let neutral_file = crate::noop::neutral_path(plan);
            if crate::neutral::enabled()
                && let Ok(raw_neutral) = fs::read(neutral_record)
            {
                let ws_norm = nanorust_syntax::crate_table::normalize(&ws.to_string_lossy());
                if let Some(expanded) = crate::neutral::expand_relative_journal(&raw_neutral, &ws_norm) {
                    let _ = write_atomic(&neutral_file, &expanded, 0o644);
                } else {
                    let _ = fs::remove_file(&neutral_file);
                }
            } else {
                let _ = fs::remove_file(&neutral_file);
            }
        });
        if !sorted {
            entries.sort_by(|left, right| {
                let a = &arena[left.0 as usize..(left.0 + left.1) as usize];
                let b = &arena[right.0 as usize..(right.0 + right.1) as usize];
                a.cmp(b)
            });
        }
        entries.dedup_by(|right, left| {
            let a = &arena[left.0 as usize..(left.0 + left.1) as usize];
            let b = &arena[right.0 as usize..(right.0 + right.1) as usize];
            a == b
        });
        let _ = write_atomic(&plan.path, &journal::encode_arena(&plan.environment, &arena, &entries), 0o644);
        let _ = neutral_handle.join();
        let _ = cleanup_handle.join();
        let _ = notes_handle.join();
    });
    Ok(format!(
        "    Finished nanorust: {restored} outputs restored from the store, {count} inputs checked, no cargo ({:.1} ms)",
        clock.elapsed().as_secs_f64() * 1000.0
    ))
}
