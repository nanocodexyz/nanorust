use crate::noop::{Plan, stamp};
use crate::store::{Store, write_atomic};
use nanorust::journal::{self, KIND_ABSENT, KIND_DIRECTORY, KIND_EXECUTABLE, KIND_EXTERNAL, KIND_FILE, KIND_OUTPUT, Row, Stamp, TreeView};
use nanorust::sha256::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::os::unix::fs::{MetadataExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::time::Instant;

pub const THREADS_MAX: usize = 16;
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

pub fn record(
    store: &Store,
    ws: &Path,
    key: &str,
    paths: &BTreeSet<String>,
    outputs: &BTreeSet<String>,
    target: &Path,
    neutral_digests: &BTreeMap<String, Digest>,
) -> Result<usize, String> {
    let mut rows: Vec<Row> = Vec::with_capacity(paths.len());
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
    for path in paths {
        let full = Path::new(path);
        if full.starts_with(target) {
            let relative = full.strip_prefix(target).map_err(|error| error.to_string())?;
            let intermediate = relative
                .components()
                .any(|part| INTERMEDIATE.iter().any(|name| part.as_os_str() == *name));
            let is_file = full.is_file();
            if intermediate || !outputs.contains(path) || !is_file || path.ends_with(".d") {
                continue;
            }
            let metadata = fs::metadata(full).map_err(|error| error.to_string())?;
            let clean_path =
                store
                    .layout
                    .root
                    .join("worktrees")
                    .join("clean-v2")
                    .join(format!("{:x}-{:x}-{scope_tag}", metadata.dev(), metadata.ino()));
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
                None => {
                    let (digest, _) = store.ingest_worktree_output(full, needle, target_needle, alias.as_deref())?;
                    let _ = write_atomic(
                        &clean_path,
                        format!(
                            "{stamp_text} {}
",
                            digest.hex()
                        )
                        .as_bytes(),
                        0o644,
                    );
                    digest
                }
            };
            let executable = metadata.permissions().mode() & 0o111 != 0;
            if executable {
                let _ = fs::set_permissions(store.layout.blob(&digest), fs::Permissions::from_mode(0o555));
            }
            rows.push(Row {
                kind: if executable { KIND_EXECUTABLE } else { KIND_OUTPUT },
                path: relative.to_string_lossy().into_owned(),
                digest,
                stamp: Stamp::ABSENT,
            });
            continue;
        }
        let current = stamp(full);
        if let Ok(relative) = full.strip_prefix(ws) {
            let relative = relative.to_string_lossy().into_owned();
            let row = if current == Stamp::ABSENT {
                Row {
                    kind: KIND_ABSENT,
                    path: relative,
                    digest: zero,
                    stamp: current,
                }
            } else if full.is_dir() {
                Row {
                    kind: KIND_DIRECTORY,
                    path: relative,
                    digest: listing(full),
                    stamp: current,
                }
            } else {
                let digest = store.file_digest(full).map_err(|error| error.to_string())?;
                Row {
                    kind: KIND_FILE,
                    path: relative,
                    digest,
                    stamp: current,
                }
            };
            rows.push(row);
        } else {
            let digest = if full.is_file() {
                store.file_digest(full).map_err(|error| error.to_string())?
            } else {
                zero
            };
            rows.push(Row {
                kind: KIND_EXTERNAL,
                path: path.clone(),
                digest,
                stamp: current,
            });
        }
    }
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

fn valid(view: &TreeView<'_>, index: usize, ws: &Path, store: &Store) -> bool {
    use std::os::unix::ffi::OsStrExt;
    let raw = std::ffi::OsStr::from_bytes(view.path(index));
    match view.kind(index) {
        KIND_FILE => fs::read(ws.join(raw)).is_ok_and(|bytes| nanorust::sha256::digest(&bytes) == view.digest(index)),
        KIND_DIRECTORY => ws.join(raw).is_dir() && listing(&ws.join(raw)) == view.digest(index),
        KIND_ABSENT => !ws.join(raw).exists(),
        KIND_EXTERNAL => {
            let path = Path::new(raw);
            let recorded = view.stamp(index);
            let current = stamp(path);
            recorded.unchanged(current)
                || (current != Stamp::ABSENT && path.is_file() && store.file_digest(path).is_ok_and(|digest| digest == view.digest(index)))
        }
        KIND_OUTPUT | KIND_EXECUTABLE => store.has_blob(&view.digest(index)),
        _ => false,
    }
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
    let chunk = count.div_ceil(threads).max(1);
    let stale = std::sync::atomic::AtomicBool::new(false);
    std::thread::scope(|scope| {
        for part in 0..threads {
            let (view, stale) = (&view, &stale);
            scope.spawn(move || {
                for index in part * chunk..((part + 1) * chunk).min(count) {
                    if stale.load(std::sync::atomic::Ordering::Relaxed) {
                        return;
                    }
                    if !valid(view, index, ws, store) {
                        if std::env::var("NANORUST_DEBUG").is_ok_and(|value| value == "1") {
                            eprintln!(
                                "nanorust: debug: worktree record stale at {} (kind {})",
                                String::from_utf8_lossy(view.path(index)),
                                view.kind(index)
                            );
                        }
                        stale.store(true, std::sync::atomic::Ordering::Relaxed);
                        return;
                    }
                }
            });
        }
    });
    if stale.load(std::sync::atomic::Ordering::Relaxed) {
        return None;
    }
    let target = target_root(manifest);
    let ws_plain = nanorust::roots::plain(&ws.to_string_lossy());
    let mut restored = 0usize;
    for index in 0..count {
        let kind = view.kind(index);
        if kind != KIND_OUTPUT && kind != KIND_EXECUTABLE {
            continue;
        }
        let digest = view.digest(index);
        let path = target.join(std::ffi::OsStr::from_bytes(view.path(index)));
        let blob = store.layout.blob(&digest);
        fs::create_dir_all(path.parent()?).ok()?;
        let _ = fs::remove_file(&path);
        if store.read_offsets(&digest).is_some() {
            let len = fs::metadata(&blob).ok()?.len();
            store
                .restore_blob_for_ws(&digest, len, &path, kind == KIND_EXECUTABLE, Some(&ws_plain))
                .ok()?;
        } else if fs::hard_link(&blob, &path).is_err() {
            fs::copy(&blob, &path).ok()?;
            let mode = if kind == KIND_EXECUTABLE { 0o755 } else { 0o644 };
            fs::set_permissions(&path, fs::Permissions::from_mode(mode)).ok()?;
        }
        restored += 1;
    }
    let mut entries: Vec<(String, Stamp)> = Vec::with_capacity(count);
    for index in 0..count {
        let raw = std::ffi::OsStr::from_bytes(view.path(index));
        let kind = view.kind(index);
        let path = match kind {
            KIND_EXTERNAL => PathBuf::from(raw),
            KIND_OUTPUT | KIND_EXECUTABLE => target.join(raw),
            _ => ws.join(raw),
        };
        let mut current = stamp(&path);
        if kind == KIND_OUTPUT || kind == KIND_EXECUTABLE {
            current.ctime = journal::CTIME_ANY;
        }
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
