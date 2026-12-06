use crate::noop::{Plan, stamp};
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

pub const THREADS_MAX: usize = 32;
pub const RECORD_OUTPUT_THREADS_MAX: usize = 16;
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

pub fn key(relative_cwd: &str, args: &[String], llvm: bool, no_store: bool, environment: &Digest) -> String {
    let mut hasher = Sha256::new();
    hasher.field("cwd", relative_cwd.as_bytes());
    for arg in args {
        hasher.field("arg", arg.as_bytes());
    }
    hasher.field("llvm", &[u8::from(llvm), u8::from(no_store)]);
    hasher.field("toolchain", crate::driver::chosen_toolchain().as_bytes());
    hasher.field("environment", &environment.0);
    hasher.finish().hex()[..32].to_string()
}

fn record_path(store: &Store, key: &str) -> PathBuf {
    store.layout.root.join("worktrees").join(key)
}

fn neutral_record_path(store: &Store, key: &str) -> PathBuf {
    store.layout.root.join("worktrees").join(format!("{key}.neutral"))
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
        mtime: 0,
        ctime: 0,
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
                    local.push((
                        *order,
                        Row {
                            kind: if executable { KIND_EXECUTABLE } else { KIND_OUTPUT },
                            path: relative.to_string_lossy().into_owned(),
                            digest,
                            stamp: Stamp::ABSENT,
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
            stamp: Stamp::ABSENT,
        });
    }
    if !rows.iter().any(|row| row.kind == KIND_OUTPUT || row.kind == KIND_EXECUTABLE) {
        return Err("no final outputs".to_string());
    }
    let count = rows.len();
    write_atomic(&record_path(store, key), &journal::encode_tree(&rows), 0o644).map_err(|error| error.to_string())?;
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

fn validate_and_stamp(view: &TreeView<'_>, index: usize, ws: &Path, store: &Store, buffer: &mut [u8; HASH_STACK_BYTES]) -> Option<Stamp> {
    use std::os::unix::ffi::OsStrExt;
    let raw = std::ffi::OsStr::from_bytes(view.path(index));
    match view.kind(index) {
        KIND_FILE => {
            let path = ws.join(raw);
            let (digest, current) = hash_file_stream(&path, buffer).ok()?;
            (digest == view.digest(index)).then_some(current)
        }
        KIND_DIRECTORY => {
            let path = ws.join(raw);
            let metadata = fs::metadata(&path).ok()?;
            if !metadata.is_dir() {
                return None;
            }
            let digest = listing(&path);
            (digest == view.digest(index)).then_some(stamp_from_dir_listing(&metadata, &digest))
        }
        KIND_ABSENT => (!ws.join(raw).exists()).then_some(Stamp::ABSENT),
        KIND_EXTERNAL => {
            let path = Path::new(raw);
            let recorded = view.stamp(index);
            let current = stamp(path);
            let ok = recorded.unchanged(current)
                || (current != Stamp::ABSENT && path.is_file() && store.file_digest(path).is_ok_and(|digest| digest == view.digest(index)));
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

pub fn restore(plan: &Plan, store: &Store, ws: &Path, manifest: &Path, key: &str) -> Option<String> {
    use std::os::unix::ffi::OsStrExt;
    let clock = Instant::now();
    let bytes = fs::read(record_path(store, key)).ok()?;
    let view = TreeView::open(&bytes)?;
    let count = view.len();
    let threads = std::thread::available_parallelism()
        .map_or(1, |cores| cores.get())
        .clamp(1, THREADS_MAX);
    let target = target_root(manifest);
    let ws_plain = nanorust::roots::plain(&ws.to_string_lossy());
    let ws_alias_ok = store.ws_alias_allowed(&ws_plain, None);
    let can_prestage = ws_alias_ok && same_device(&store.layout.tmp(), &target);

    let mut plain_outputs: Vec<(usize, Digest, bool)> = Vec::new();
    let mut relocated_outputs: Vec<RelocatedSpec> = Vec::new();
    for index in 0..count {
        let kind = view.kind(index);
        if kind != KIND_OUTPUT && kind != KIND_EXECUTABLE {
            continue;
        }
        let digest = view.digest(index);
        let executable = kind == KIND_EXECUTABLE;
        if let Some(offsets) = store.read_offsets(&digest) {
            let blob = store.layout.blob(&digest);
            let len = fs::metadata(&blob).ok()?.len();
            relocated_outputs.push(RelocatedSpec {
                index,
                digest,
                offsets,
                len,
                executable,
                staging: store.layout.tmp().join(temporary_name("wt-stage")),
            });
        } else {
            plain_outputs.push((index, digest, executable));
        }
    }

    let stale = AtomicBool::new(false);
    let next = AtomicUsize::new(0);
    let debug = std::env::var("NANORUST_DEBUG").is_ok_and(|value| value == "1");
    let valid_threads = if can_prestage && !relocated_outputs.is_empty() {
        threads.min(16)
    } else {
        threads
    };
    let (captured_parts, prestaged_results) = std::thread::scope(|scope| {
        let mut valid_handles = Vec::with_capacity(valid_threads);
        for _ in 0..valid_threads {
            let (view, stale, next) = (&view, &stale, &next);
            valid_handles.push(scope.spawn(move || {
                let mut local: Vec<(usize, Stamp)> = Vec::new();
                let mut buffer = [0u8; HASH_STACK_BYTES];
                loop {
                    if stale.load(Ordering::Relaxed) {
                        return local;
                    }
                    let index = next.fetch_add(1, Ordering::Relaxed);
                    if index >= count {
                        return local;
                    }
                    match validate_and_stamp(view, index, ws, store, &mut buffer) {
                        Some(current) => local.push((index, current)),
                        None => {
                            if debug {
                                eprintln!(
                                    "nanorust: debug: worktree record stale at {} (kind {})",
                                    String::from_utf8_lossy(view.path(index)),
                                    view.kind(index)
                                );
                            }
                            stale.store(true, Ordering::Relaxed);
                            return local;
                        }
                    }
                }
            }));
        }
        let stage_handle = if can_prestage && !relocated_outputs.is_empty() {
            let (relocated_outputs, stale, ws_plain) = (&relocated_outputs, &stale, &ws_plain);
            Some(scope.spawn(move || {
                let mut aliases: Vec<Option<String>> = Vec::with_capacity(relocated_outputs.len());
                for spec in relocated_outputs {
                    if stale.load(Ordering::Relaxed) {
                        aliases.push(None);
                        continue;
                    }
                    let staged = store.stage_relocated_blob(
                        &spec.digest,
                        &spec.offsets,
                        spec.len,
                        &spec.staging,
                        spec.executable,
                        ws_plain,
                        Some(stale),
                    );
                    aliases.push(staged.ok());
                }
                aliases
            }))
        } else {
            None
        };
        let mut parts = Vec::with_capacity(valid_threads);
        for handle in valid_handles {
            parts.push(handle.join().unwrap_or_default());
        }
        let staged = stage_handle.and_then(|handle| handle.join().ok());
        (parts, staged)
    });

    if stale.load(Ordering::Relaxed) {
        if can_prestage {
            for spec in &relocated_outputs {
                let _ = fs::remove_file(&spec.staging);
            }
        }
        return None;
    }

    let mut stamps = vec![Stamp::ABSENT; count];
    for part in captured_parts {
        for (index, current) in part {
            stamps[index] = current;
        }
    }

    let mut created_parents: BTreeSet<PathBuf> = BTreeSet::new();
    let mut restored = 0usize;
    for &(index, digest, executable) in &plain_outputs {
        let path = target.join(std::ffi::OsStr::from_bytes(view.path(index)));
        let parent = path.parent()?.to_path_buf();
        if created_parents.insert(parent.clone()) {
            fs::create_dir_all(&parent).ok()?;
        }
        let _ = fs::remove_file(&path);
        let blob = store.layout.blob(&digest);
        if fs::hard_link(&blob, &path).is_err() {
            copy_file_fast(&blob, &path).ok()?;
            let mode = if executable { 0o755 } else { 0o644 };
            fs::set_permissions(&path, fs::Permissions::from_mode(mode)).ok()?;
        }
        let mut current = stamp(&path);
        current.ctime = journal::CTIME_ANY;
        stamps[index] = current;
        restored += 1;
    }

    for (pos, spec) in relocated_outputs.iter().enumerate() {
        let path = target.join(std::ffi::OsStr::from_bytes(view.path(spec.index)));
        let parent = path.parent()?.to_path_buf();
        if created_parents.insert(parent.clone()) {
            fs::create_dir_all(&parent).ok()?;
        }
        let _ = fs::remove_file(&path);
        let placed = prestaged_results
            .as_ref()
            .and_then(|list| list.get(pos))
            .and_then(Option::as_ref)
            .is_some_and(|alias| {
                if fs::rename(&spec.staging, &path).is_ok() {
                    store.note_written_relocated(&path, &spec.digest, alias);
                    true
                } else {
                    let _ = fs::remove_file(&spec.staging);
                    false
                }
            });
        if !placed {
            let _ = fs::remove_file(&spec.staging);
            store
                .restore_blob_for_ws(&spec.digest, spec.len, &path, spec.executable, Some(&ws_plain))
                .ok()?;
        }
        let mut current = stamp(&path);
        current.ctime = journal::CTIME_ANY;
        stamps[spec.index] = current;
        restored += 1;
    }

    let mut entries: Vec<(String, Stamp)> = Vec::with_capacity(count);
    for (index, current) in stamps.into_iter().enumerate() {
        let raw = std::ffi::OsStr::from_bytes(view.path(index));
        let path = match view.kind(index) {
            KIND_EXTERNAL => PathBuf::from(raw),
            KIND_OUTPUT | KIND_EXECUTABLE => target.join(raw),
            _ => ws.join(raw),
        };
        entries.push((path.to_string_lossy().into_owned(), current));
    }
    let hashed: u64 = (0..count)
        .filter(|index| view.kind(*index) == KIND_FILE)
        .map(|index| view.stamp(index).size)
        .sum();
    let bound = u128::from(hashed) / (HASH_BYTES_PER_US * threads as u128) + (count / threads) as u128 + restored as u128 * LINK_US;
    crate::noop::component("worktree", clock.elapsed().as_micros(), bound);
    entries.sort_by(|left, right| left.0.cmp(&right.0));
    entries.dedup_by(|left, right| left.0 == right.0);
    if !nanorust_sim_core::armed(nanorust_sim_core::Canary::WorktreeKeepsUnits) {
        let units = crate::direct::units_path(plan);
        let _ = fs::rename(&units, units.with_extension("units-held"));
    }
    let neutral_file = crate::noop::neutral_path(plan);
    if crate::neutral::enabled()
        && let Ok(raw_neutral) = fs::read(neutral_record_path(store, key))
        && let Some(relative_neutral) = crate::neutral::decode_journal(&raw_neutral)
    {
        let ws_norm = nanorust_syntax::crate_table::normalize(&ws.to_string_lossy());
        let mut expanded: BTreeMap<String, Digest> = BTreeMap::new();
        for (rel, digest) in relative_neutral {
            expanded.insert(format!("{ws_norm}/{rel}"), digest);
        }
        let _ = write_atomic(&neutral_file, &crate::neutral::encode_journal(&expanded), 0o644);
    } else {
        let _ = fs::remove_file(&neutral_file);
    }
    let _ = write_atomic(&plan.path, &journal::encode(&plan.environment, &entries), 0o644);
    Some(format!(
        "    Finished nanorust: {restored} outputs restored from the store, {count} inputs checked, no cargo ({:.1} ms)",
        clock.elapsed().as_secs_f64() * 1000.0
    ))
}
