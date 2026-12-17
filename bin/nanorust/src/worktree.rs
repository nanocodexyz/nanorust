use crate::noop::{ListingScratch, Plan, listing_with_scratch, stamp, stamp_from_file_meta};
#[cfg(target_os = "linux")]
use crate::store::{DirFd, EEXIST, ParentFdCache, write_blob_rel_cstr};
use crate::store::{HASH_STACK_BYTES, Store, copy_file_fast, temporary_name, write_atomic, write_immutable_atomic};
use nanorust::journal::{
    self, DepBundleRow, KIND_ABSENT, KIND_DIRECTORY, KIND_EXECUTABLE, KIND_EXTERNAL, KIND_FILE, KIND_OUTPUT, MappedBytes, Row, Stamp,
    TreeBundleView, row_group,
};
use nanorust::sha256::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Read;
use std::os::unix::fs::{MetadataExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::{Instant, SystemTime};

#[cfg(target_os = "linux")]
const POSIX_FADV_SEQUENTIAL: i32 = 2;

#[cfg(target_os = "linux")]
unsafe extern "C" {
    fn posix_fadvise(fd: i32, offset: i64, len: i64, advice: i32) -> i32;
}

pub const THREADS_MAX: usize = 256;
pub const RECORD_OUTPUT_THREADS_MAX: usize = 256;
const VALIDATE_CHUNK_ITEMS: usize = 256;
const STAGE_FILES_CONCURRENT_MAX: usize = 256;
const SNAPSHOT_HISTORY_MAX: usize = 64;
const OUTPUT_STAMP_PLAIN: Stamp = Stamp {
    size: 0,
    mtime: 0,
    ctime: 0,
    inode: 1,
};
const OUTPUT_STAMP_RELOC: Stamp = Stamp {
    size: 0,
    mtime: 0,
    ctime: 0,
    inode: 2,
};
const EMPTY_DIGEST: Digest = Digest([
    0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14, 0x9a, 0xfb, 0xf4, 0xc8, 0x99, 0x6f, 0xb9, 0x24, 0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b,
    0x93, 0x4c, 0xa4, 0x95, 0x99, 0x1b, 0x78, 0x52, 0xb8, 0x55,
]);
const INTERMEDIATE: [&str; 4] = ["build", "deps", "incremental", ".fingerprint"];
const PLAIN_BATCH_ITEMS: usize = 32;
const MEMBER_GLOB_BUDGET: usize = 4096;
#[cfg(target_os = "linux")]
const PARENT_FD_CAP: usize = 64;

pub fn canonical_path(path: &Path) -> PathBuf {
    let cleaned = clean_path_buf(path);
    if let Ok(canon) = fs::canonicalize(&cleaned) {
        return canon;
    }
    let mut tail: Vec<std::ffi::OsString> = Vec::new();
    let mut cur = cleaned.as_path();
    while let Some(parent) = cur.parent() {
        if let Some(name) = cur.file_name() {
            tail.push(name.to_os_string());
        }
        if let Ok(mut canon) = fs::canonicalize(parent) {
            for part in tail.into_iter().rev() {
                canon.push(part);
            }
            return canon;
        }
        cur = parent;
    }
    cleaned
}

pub fn parse_target_dir(args: &[String]) -> Option<&str> {
    let mut found = None;
    let mut index = 0;
    while index < args.len() {
        let arg = args[index].as_str();
        if let Some(value) = arg.strip_prefix("--target-dir=") {
            if !value.is_empty() {
                found = Some(value);
            }
        } else if arg == "--target-dir" {
            if let Some(value) = args.get(index + 1)
                && !value.is_empty()
            {
                found = Some(value.as_str());
            }
            index += 1;
        }
        index += 1;
    }
    found
}

pub fn normalized_args(args: &[String]) -> Vec<&str> {
    let mut out = Vec::with_capacity(args.len());
    let mut index = 0;
    while index < args.len() {
        let arg = args[index].as_str();
        if arg.starts_with("--target-dir=") {
            index += 1;
            continue;
        }
        if arg == "--target-dir" {
            index += 2;
            continue;
        }
        out.push(arg);
        index += 1;
    }
    out
}

pub fn target_root_for(manifest_root: &Path, cwd: &Path, args: &[String]) -> PathBuf {
    if let Some(directory) = parse_target_dir(args) {
        let path = PathBuf::from(directory);
        let raw = if path.is_absolute() { path } else { cwd.join(path) };
        return canonical_path(&raw);
    }
    target_root(manifest_root)
}

pub fn target_root(manifest_root: &Path) -> PathBuf {
    let raw = match std::env::var_os("CARGO_TARGET_DIR") {
        Some(directory) if !directory.is_empty() => {
            let path = PathBuf::from(directory);
            if path.is_absolute() {
                path
            } else {
                std::env::current_dir().map_or(path.clone(), |cwd| cwd.join(path))
            }
        }
        _ => manifest_root.join("target"),
    };
    canonical_path(&raw)
}

fn manifest_has_workspace_section(text: &str) -> bool {
    text.lines().any(|line| {
        let trimmed = line.split('#').next().unwrap_or("").trim();
        trimmed == "[workspace]" || trimmed.starts_with("[workspace.")
    })
}

pub fn manifest_root(cwd: &Path) -> Option<PathBuf> {
    if let Some(found) = cwd
        .ancestors()
        .find(|directory| directory.join("Cargo.lock").is_file() && directory.join("Cargo.toml").is_file())
    {
        return Some(found.to_path_buf());
    }
    let mut deepest = None;
    for directory in cwd.ancestors() {
        let manifest = directory.join("Cargo.toml");
        if !manifest.is_file() {
            continue;
        }
        deepest.get_or_insert_with(|| directory.to_path_buf());
        if fs::read_to_string(&manifest).is_ok_and(|text| manifest_has_workspace_section(&text)) {
            return Some(directory.to_path_buf());
        }
    }
    deepest
}

fn clean_path_buf(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for component in path.components() {
        match component {
            std::path::Component::CurDir => {}
            std::path::Component::ParentDir => {
                out.pop();
            }
            other => out.push(other),
        }
    }
    out
}

fn safe_scope(candidate: &Path, cargo_home: &str) -> bool {
    let plain = nanorust::roots::plain(&candidate.to_string_lossy());
    if matches!(
        plain.as_str(),
        "/" | "/tmp" | "/var" | "/var/tmp" | "/private/tmp" | "/private/var" | "/private/var/tmp" | "/home" | "/Users"
    ) {
        return false;
    }
    if let Ok(home) = std::env::var("HOME")
        && plain == nanorust::roots::plain(&home)
    {
        return false;
    }
    cargo_home.is_empty() || (plain != cargo_home && !nanorust::derive::under(cargo_home, &plain))
}

fn rel_escapes_depth(rel: &str, depth: usize) -> bool {
    let mut level = depth as isize;
    for part in rel.split('/') {
        match part {
            "" | "." => {}
            ".." => {
                level -= 1;
                if level < 0 {
                    return true;
                }
            }
            _ => level += 1,
        }
    }
    false
}

fn text_has_sibling_dep(text: &str, pkg_dir: &Path, manifest_dir: &Path, parent: &Path, depth: usize) -> bool {
    if !text.as_bytes().windows(2).any(|w| w == b"..") {
        return false;
    }
    for line in text.lines() {
        let trimmed = line.split('#').next().unwrap_or("");
        if !trimmed.as_bytes().windows(2).any(|w| w == b"..") {
            continue;
        }
        let bytes = trimmed.as_bytes();
        let mut offset = 0usize;
        while let Some(at) = trimmed[offset..].find("path") {
            let start = offset + at;
            offset = start + 4;
            if start > 0 {
                let prev = bytes[start - 1];
                if prev.is_ascii_alphanumeric() || prev == b'_' || prev == b'-' {
                    continue;
                }
            }
            let after = trimmed[offset..].trim_start();
            let Some(after) = after.strip_prefix('=') else { continue };
            let after = after.trim_start();
            let Some(quote) = after.chars().next().filter(|&c| c == '"' || c == '\'') else {
                continue;
            };
            let after = &after[1..];
            let Some(end) = after.find(quote) else { continue };
            let rel = &after[..end];
            if !rel.starts_with("..") || !rel_escapes_depth(rel, depth) {
                continue;
            }
            let resolved = clean_path_buf(&pkg_dir.join(rel));
            if resolved.starts_with(parent) && !resolved.starts_with(manifest_dir) && resolved.exists() {
                return true;
            }
        }
    }
    false
}

fn glob_segment_matches(pattern: &str, name: &str) -> bool {
    if pattern == "*" {
        return true;
    }
    let p = pattern.as_bytes();
    let s = name.as_bytes();
    let (mut pi, mut si) = (0usize, 0usize);
    let (mut star_p, mut star_s) = (None, 0usize);
    while si < s.len() {
        if pi < p.len() && (p[pi] == b'?' || p[pi] == s[si]) {
            pi += 1;
            si += 1;
        } else if pi < p.len() && p[pi] == b'*' {
            star_p = Some(pi);
            pi += 1;
            star_s = si;
        } else if let Some(sp) = star_p {
            pi = sp + 1;
            star_s += 1;
            si = star_s;
        } else {
            return false;
        }
    }
    while pi < p.len() && p[pi] == b'*' {
        pi += 1;
    }
    pi == p.len()
}

fn expand_member_glob(manifest_dir: &Path, cur_rel: &Path, segments: &[&str], out: &mut Vec<PathBuf>, budget: &mut usize) {
    if *budget == 0 {
        return;
    }
    let Some((&seg, rest)) = segments.split_first() else {
        *budget = budget.saturating_sub(1);
        out.push(cur_rel.to_path_buf());
        return;
    };
    if seg.is_empty() || seg == "." {
        expand_member_glob(manifest_dir, cur_rel, rest, out, budget);
        return;
    }
    let dir = if cur_rel.as_os_str().is_empty() {
        manifest_dir.to_path_buf()
    } else {
        manifest_dir.join(cur_rel)
    };
    if seg == "**" {
        expand_member_glob(manifest_dir, cur_rel, rest, out, budget);
        if let Ok(entries) = fs::read_dir(&dir) {
            for entry in entries.filter_map(Result::ok) {
                if *budget == 0 {
                    return;
                }
                let Ok(ft) = entry.file_type() else {
                    continue;
                };
                if !ft.is_dir() {
                    continue;
                }
                let name = entry.file_name();
                if name.to_str().is_some_and(|n| n == "target" || n.starts_with('.')) {
                    continue;
                }
                let next_rel = cur_rel.join(name);
                expand_member_glob(manifest_dir, &next_rel, segments, out, budget);
            }
        }
        return;
    }
    if !seg.contains('*') && !seg.contains('?') {
        let next_rel = cur_rel.join(seg);
        expand_member_glob(manifest_dir, &next_rel, rest, out, budget);
        return;
    }
    if let Ok(entries) = fs::read_dir(&dir) {
        for entry in entries.filter_map(Result::ok) {
            if *budget == 0 {
                return;
            }
            let Ok(ft) = entry.file_type() else {
                continue;
            };
            if !ft.is_dir() {
                continue;
            }
            let name = entry.file_name();
            if let Some(name_str) = name.to_str()
                && glob_segment_matches(seg, name_str)
            {
                let next_rel = cur_rel.join(name);
                expand_member_glob(manifest_dir, &next_rel, rest, out, budget);
            }
        }
    }
}

fn workspace_member_rel_dirs(manifest_dir: &Path, text: &str) -> Vec<PathBuf> {
    let mut members: Vec<String> = Vec::new();
    let mut excludes: Vec<String> = Vec::new();
    let mut in_workspace = false;
    let mut array_kind: u8 = 0;
    for raw in text.lines() {
        let line = raw.split('#').next().unwrap_or("").trim();
        if line.starts_with('[') {
            in_workspace = line == "[workspace]";
            array_kind = 0;
            continue;
        }
        if !in_workspace {
            continue;
        }
        let scan = if let Some(rest) = line.strip_prefix("members") {
            let Some(after) = rest.trim_start().strip_prefix('=') else {
                continue;
            };
            let after = after.trim_start();
            if let Some(after) = after.strip_prefix('[') {
                array_kind = 1;
                after
            } else {
                continue;
            }
        } else if let Some(rest) = line.strip_prefix("exclude") {
            let Some(after) = rest.trim_start().strip_prefix('=') else {
                continue;
            };
            let after = after.trim_start();
            if let Some(after) = after.strip_prefix('[') {
                array_kind = 2;
                after
            } else {
                continue;
            }
        } else if array_kind != 0 {
            line
        } else {
            continue;
        };
        let target = if array_kind == 1 { &mut members } else { &mut excludes };
        let mut cursor = scan;
        while let Some(open) = cursor.find(['"', '\'']) {
            let quote = cursor.as_bytes()[open] as char;
            cursor = &cursor[open + 1..];
            let Some(close) = cursor.find(quote) else {
                break;
            };
            target.push(cursor[..close].to_string());
            cursor = &cursor[close + 1..];
        }
        if scan.contains(']') {
            array_kind = 0;
        }
    }
    let mut out = Vec::new();
    let mut budget = MEMBER_GLOB_BUDGET;
    for pat in members {
        let segments: Vec<&str> = pat.split('/').filter(|s| !s.is_empty()).collect();
        expand_member_glob(manifest_dir, Path::new(""), &segments, &mut out, &mut budget);
    }
    if !excludes.is_empty() {
        let mut excluded_dirs = Vec::new();
        let mut ex_budget = MEMBER_GLOB_BUDGET;
        for pat in excludes {
            let segments: Vec<&str> = pat.split('/').filter(|s| !s.is_empty()).collect();
            expand_member_glob(manifest_dir, Path::new(""), &segments, &mut excluded_dirs, &mut ex_budget);
        }
        let ex_set: BTreeSet<PathBuf> = excluded_dirs.into_iter().collect();
        out.retain(|p| !ex_set.contains(p));
    }
    out
}

fn check_member_manifest_bytes(bytes: &[u8], rel: &Path, manifest_dir: &Path, parent: &Path) -> bool {
    if !bytes.windows(2).any(|w| w == b"..") {
        return false;
    }
    let Ok(member_text) = std::str::from_utf8(bytes) else {
        return false;
    };
    let depth = rel.components().count();
    let pkg_dir = manifest_dir.join(rel);
    text_has_sibling_dep(member_text, &pkg_dir, manifest_dir, parent, depth)
}

fn has_sibling_path_dep(manifest_dir: &Path, cargo_home: &str, manifest_bytes: Option<&[u8]>) -> bool {
    let Some(parent) = manifest_dir.parent() else {
        return false;
    };
    if !safe_scope(parent, cargo_home) {
        return false;
    }
    let owned;
    let text = match manifest_bytes {
        Some(bytes) => match std::str::from_utf8(bytes) {
            Ok(s) => s,
            Err(_) => return false,
        },
        None => {
            let Ok(s) = fs::read_to_string(manifest_dir.join("Cargo.toml")) else {
                return false;
            };
            owned = s;
            &owned
        }
    };
    if text_has_sibling_dep(text, manifest_dir, manifest_dir, parent, 0) {
        return true;
    }
    if manifest_has_workspace_section(text) {
        let members = workspace_member_rel_dirs(manifest_dir, text);
        if members.is_empty() {
            return false;
        }
        #[cfg(target_os = "linux")]
        let manifest_fd = DirFd::open(manifest_dir);
        if members.len() <= 16 {
            let mut buf: Vec<u8> = Vec::with_capacity(4096);
            #[cfg(target_os = "linux")]
            let mut cbuf: Vec<u8> = Vec::with_capacity(128);
            for rel in &members {
                buf.clear();
                let read_ok = {
                    #[cfg(target_os = "linux")]
                    {
                        use std::os::unix::ffi::OsStrExt;
                        let mut rel_manifest = Vec::with_capacity(rel.as_os_str().len() + 12);
                        rel_manifest.extend_from_slice(rel.as_os_str().as_bytes());
                        rel_manifest.extend_from_slice(b"/Cargo.toml");
                        if let Some(mut file) = manifest_fd.as_ref().and_then(|fd| fd.open_file(&rel_manifest, &mut cbuf)) {
                            file.read_to_end(&mut buf).is_ok()
                        } else {
                            fs::File::open(manifest_dir.join(rel).join("Cargo.toml"))
                                .and_then(|mut f| f.read_to_end(&mut buf))
                                .is_ok()
                        }
                    }
                    #[cfg(not(target_os = "linux"))]
                    {
                        fs::File::open(manifest_dir.join(rel).join("Cargo.toml"))
                            .and_then(|mut f| f.read_to_end(&mut buf))
                            .is_ok()
                    }
                };
                if read_ok && check_member_manifest_bytes(&buf, rel, manifest_dir, parent) {
                    return true;
                }
            }
            return false;
        }
        let found = AtomicBool::new(false);
        let next = AtomicUsize::new(0);
        let workers = crate::noop::max_workers().min(members.len().div_ceil(8)).max(1);
        std::thread::scope(|scope| {
            for _ in 0..workers {
                let (members, found, next) = (&members, &found, &next);
                #[cfg(target_os = "linux")]
                let mfd = manifest_fd.as_ref();
                scope.spawn(move || {
                    let mut buf: Vec<u8> = Vec::with_capacity(4096);
                    #[cfg(target_os = "linux")]
                    let mut cbuf: Vec<u8> = Vec::with_capacity(128);
                    #[cfg(target_os = "linux")]
                    let mut rel_manifest: Vec<u8> = Vec::with_capacity(128);
                    loop {
                        if found.load(Ordering::Relaxed) {
                            return;
                        }
                        let start = next.fetch_add(8, Ordering::Relaxed);
                        if start >= members.len() {
                            return;
                        }
                        let end = (start + 8).min(members.len());
                        for rel in &members[start..end] {
                            if found.load(Ordering::Relaxed) {
                                return;
                            }
                            buf.clear();
                            let read_ok = {
                                #[cfg(target_os = "linux")]
                                {
                                    use std::os::unix::ffi::OsStrExt;
                                    rel_manifest.clear();
                                    rel_manifest.extend_from_slice(rel.as_os_str().as_bytes());
                                    rel_manifest.extend_from_slice(b"/Cargo.toml");
                                    if let Some(mut file) = mfd.and_then(|fd| fd.open_file(&rel_manifest, &mut cbuf)) {
                                        file.read_to_end(&mut buf).is_ok()
                                    } else {
                                        false
                                    }
                                }
                                #[cfg(not(target_os = "linux"))]
                                {
                                    fs::File::open(manifest_dir.join(rel).join("Cargo.toml"))
                                        .and_then(|mut f| f.read_to_end(&mut buf))
                                        .is_ok()
                                }
                            };
                            if read_ok && check_member_manifest_bytes(&buf, rel, manifest_dir, parent) {
                                found.store(true, Ordering::Relaxed);
                                return;
                            }
                        }
                    }
                });
            }
        });
        return found.load(Ordering::Relaxed);
    }
    false
}

pub fn workspace_scope_with_manifest(manifest_dir: &Path, manifest_bytes: Option<&[u8]>) -> PathBuf {
    let cargo_home = nanorust::roots::plain(&crate::wrapper::cargo_home());
    if has_sibling_path_dep(manifest_dir, &cargo_home, manifest_bytes)
        && let Some(parent) = manifest_dir.parent()
    {
        return parent.to_path_buf();
    }
    manifest_dir.to_path_buf()
}

pub fn workspace_scope(manifest_dir: &Path) -> PathBuf {
    workspace_scope_with_manifest(manifest_dir, None)
}

pub fn workspace_root(cwd: &Path) -> Option<PathBuf> {
    let manifest = manifest_root(cwd)?;
    Some(workspace_scope(&manifest))
}

pub fn key(
    relative_cwd: &str,
    args: &[String],
    llvm: bool,
    no_store: bool,
    toolchain: &str,
    environment: &Digest,
    manifest: &Digest,
) -> String {
    let mut hasher = Sha256::new();
    hasher.field("relative", relative_cwd.as_bytes());
    for arg in normalized_args(args) {
        hasher.field("arg", arg.as_bytes());
    }
    hasher.field("llvm", &[u8::from(llvm), u8::from(no_store)]);
    hasher.field("toolchain", toolchain.as_bytes());
    hasher.field("environment", &environment.0);
    hasher.field("manifest", &manifest.0);
    hasher.finish().hex()[..32].to_string()
}

fn legacy_record_path(store: &Store, key: &str) -> PathBuf {
    store.layout.root.join("worktrees").join(key)
}

fn legacy_neutral_path(store: &Store, key: &str) -> PathBuf {
    store.layout.root.join("worktrees").join(format!("{key}.neutral"))
}

fn snapshot_dir(store: &Store, key: &str) -> PathBuf {
    store.layout.root.join("worktrees").join(format!("{key}.d"))
}

fn latest_pointer_path(store: &Store, key: &str) -> PathBuf {
    store.layout.root.join("worktrees").join(format!("{key}.latest"))
}

fn prune_old_snapshots(dir: &Path) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut snaps: Vec<(SystemTime, PathBuf)> = entries
        .filter_map(Result::ok)
        .filter_map(|entry| {
            let path = entry.path();
            if path.extension().and_then(|e| e.to_str()) != Some("nrw") {
                return None;
            }
            let modified = entry.metadata().ok()?.modified().ok()?;
            Some((modified, path))
        })
        .collect();
    if snaps.len() <= SNAPSHOT_HISTORY_MAX {
        return;
    }
    snaps.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
    for (_, path) in snaps.into_iter().skip(SNAPSHOT_HISTORY_MAX) {
        let _ = fs::remove_file(path);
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

fn stamp_from_file_metadata(metadata: &fs::Metadata) -> Stamp {
    stamp_from_file_meta(metadata)
}

fn validate_opened_file(
    mut file: fs::File,
    recorded: Stamp,
    expected: Digest,
    buffer: &mut Vec<u8>,
    fresh_ws: Option<&AtomicBool>,
) -> Option<Stamp> {
    let metadata = file.metadata().ok()?;
    if !metadata.is_file() {
        return None;
    }
    let current = stamp_from_file_metadata(&metadata);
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
    if current.size == 0 {
        return (expected == EMPTY_DIGEST).then_some(current);
    }
    #[cfg(target_os = "linux")]
    if current.size >= 262_144 {
        use std::os::unix::io::AsRawFd;
        unsafe { posix_fadvise(file.as_raw_fd(), 0, current.size as i64, POSIX_FADV_SEQUENTIAL) };
    }
    if buffer.is_empty() {
        buffer.resize(HASH_STACK_BYTES * 2, 0);
    }
    let mut hasher = Sha256::new();
    let mut total = 0u64;
    let buf_len = buffer.len();
    loop {
        let read = file.read(buffer).ok()?;
        if read == 0 {
            break;
        }
        total += read as u64;
        hasher.update(&buffer[..read]);
        if total == current.size && read < buf_len {
            break;
        }
    }
    (total == current.size && hasher.finish() == expected).then_some(current)
}

fn validate_file_stream(
    path: &Path,
    recorded: Stamp,
    expected: Digest,
    buffer: &mut Vec<u8>,
    fresh_ws: Option<&AtomicBool>,
) -> Option<Stamp> {
    let skip_prestat = fresh_ws.is_some_and(|flag| flag.load(Ordering::Relaxed));
    if !skip_prestat {
        let metadata = fs::metadata(path).ok()?;
        if !metadata.is_file() {
            return None;
        }
        let current = stamp_from_file_metadata(&metadata);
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
        if current.size == 0 {
            return (expected == EMPTY_DIGEST).then_some(current);
        }
    }
    let file = fs::File::open(path).ok()?;
    validate_opened_file(file, recorded, expected, buffer, fresh_ws)
}

pub const HASH_BYTES_PER_US: u128 = 512;
pub const LINK_US: u128 = 5;

fn push_rel_path(scratch: &mut PathBuf, ws: &Path, rel: &[u8]) {
    use std::os::unix::ffi::OsStrExt;
    scratch.clear();
    scratch.push(ws);
    scratch.push(std::ffi::OsStr::from_bytes(rel));
}

#[allow(clippy::too_many_arguments)]
pub fn record(
    store: &Store,
    ws: &Path,
    key: &str,
    paths: &BTreeSet<String>,
    outputs: &BTreeSet<String>,
    fallback_outputs: &BTreeSet<String>,
    target: &Path,
    neutral_digests: &BTreeMap<String, Digest>,
    env: &str,
    generated_lock: Option<&Path>,
) -> Result<usize, String> {
    let needle = ws.as_os_str().as_encoded_bytes();
    let target_needle = target.as_os_str().as_encoded_bytes();
    let ws_plain = nanorust::roots::plain(&ws.to_string_lossy());
    let target_plain = nanorust::roots::plain(&target.to_string_lossy());
    let alias = store
        .ws_alias_allowed(&ws_plain, Some(&target_plain))
        .then(|| store.ws_alias_path(&ws_plain));
    let scope_tag = Store::worktree_scope_tag(ws_plain.as_bytes(), target_plain.as_bytes(), alias.as_deref());
    let mut output_items: Vec<(usize, &String, PathBuf)> = Vec::new();
    let mut fallback_items: Vec<(usize, &String, PathBuf)> = Vec::new();
    let mut input_items: Vec<(usize, &String)> = Vec::new();
    for (order, path) in paths.iter().enumerate() {
        let full = Path::new(path);
        if full.starts_with(target) {
            let relative = full.strip_prefix(target).map_err(|error| error.to_string())?;
            if !full.is_file() || path.ends_with(".d") {
                continue;
            }
            let intermediate = relative
                .components()
                .any(|part| INTERMEDIATE.iter().any(|name| part.as_os_str() == *name));
            if !intermediate && outputs.contains(path) {
                output_items.push((order, path, relative.to_path_buf()));
            } else if fallback_outputs.contains(path)
                && !relative
                    .components()
                    .any(|part| part.as_os_str() == "incremental" || part.as_os_str() == ".fingerprint")
            {
                fallback_items.push((order, path, relative.to_path_buf()));
            }
        } else {
            input_items.push((order, path));
        }
    }
    if output_items.is_empty() {
        output_items = fallback_items;
    }
    if output_items.is_empty() {
        return Err("no final outputs".to_string());
    }
    let failed = AtomicBool::new(false);
    let first_error: Mutex<Option<String>> = Mutex::new(None);
    let set_error = |message: String| {
        if let Ok(mut slot) = first_error.lock()
            && slot.is_none()
        {
            *slot = Some(message);
        }
        failed.store(true, Ordering::Relaxed);
    };
    let out_threads = crate::noop::max_workers().min(RECORD_OUTPUT_THREADS_MAX).min(output_items.len());
    let out_next = AtomicUsize::new(0);
    let output_rows: Vec<(Row, Option<Vec<u64>>)> = std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(out_threads);
        for _ in 0..out_threads {
            let (output_items, out_next, failed, set_error, alias_ref) = (&output_items, &out_next, &failed, &set_error, alias.as_deref());
            handles.push(scope.spawn(move || {
                let mut local: Vec<(Row, Option<Vec<u64>>)> = Vec::new();
                loop {
                    if failed.load(Ordering::Relaxed) {
                        return local;
                    }
                    let idx = out_next.fetch_add(1, Ordering::Relaxed);
                    let Some((_, path, relative)) = output_items.get(idx) else {
                        return local;
                    };
                    let full = Path::new(path);
                    let metadata = match fs::metadata(full) {
                        Ok(metadata) => metadata,
                        Err(error) => {
                            set_error(error.to_string());
                            return local;
                        }
                    };
                    let executable = metadata.permissions().mode() & 0o111 != 0;
                    let cached = store
                        .check_worktree_clean(&metadata, scope_tag)
                        .filter(|digest| store.layout.blob(digest).is_file());
                    let (digest, offsets_opt) = match cached {
                        Some(digest) => {
                            if executable
                                && let Ok(blob_meta) = fs::metadata(store.layout.blob(&digest))
                                && blob_meta.permissions().mode() & 0o111 == 0
                            {
                                let _ = fs::set_permissions(store.layout.blob(&digest), fs::Permissions::from_mode(0o555));
                            }
                            let offsets = store.read_offsets(&digest);
                            (digest, offsets)
                        }
                        None => match store.ingest_worktree_output(full, needle, target_needle, alias_ref, executable) {
                            Ok((digest, offsets)) => {
                                store.note_worktree_clean(&metadata, scope_tag, &digest);
                                let offsets_opt = (!offsets.is_empty()).then_some(offsets);
                                (digest, offsets_opt)
                            }
                            Err(error) => {
                                set_error(error);
                                return local;
                            }
                        },
                    };
                    let has_offsets = offsets_opt.is_some();
                    local.push((
                        Row {
                            kind: if executable { KIND_EXECUTABLE } else { KIND_OUTPUT },
                            path: relative.to_string_lossy().into_owned(),
                            digest,
                            stamp: if has_offsets { OUTPUT_STAMP_RELOC } else { OUTPUT_STAMP_PLAIN },
                        },
                        offsets_opt,
                    ));
                }
            }));
        }
        let mut all = Vec::with_capacity(output_items.len());
        for handle in handles {
            if let Ok(part) = handle.join() {
                all.extend(part);
            }
        }
        all
    });
    if failed.load(Ordering::Relaxed) {
        return Err(first_error
            .into_inner()
            .ok()
            .flatten()
            .unwrap_or_else(|| "worktree record failed".to_string()));
    }

    let in_threads = crate::noop::max_workers()
        .min(THREADS_MAX)
        .min(input_items.len().div_ceil(VALIDATE_CHUNK_ITEMS).max(1));
    let in_next = AtomicUsize::new(0);
    let zero = Digest([0; 32]);
    #[cfg(target_os = "linux")]
    let ws_dir_fd = DirFd::open(ws);
    let input_rows: Vec<Row> = std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(in_threads);
        for _ in 0..in_threads {
            let (input_items, in_next, failed, set_error) = (&input_items, &in_next, &failed, &set_error);
            #[cfg(target_os = "linux")]
            let ws_fd_ref = ws_dir_fd.as_ref();
            handles.push(scope.spawn(move || {
                let mut local: Vec<Row> = Vec::new();
                let mut dir_scratch = ListingScratch::default();
                #[cfg(target_os = "linux")]
                let mut fd_cache = ws_fd_ref.map(ParentFdCache::new);
                #[cfg(target_os = "linux")]
                let mut cbuf: Vec<u8> = Vec::with_capacity(128);
                #[cfg(target_os = "linux")]
                let mut dir_raw: Vec<u8> = Vec::new();
                #[cfg(target_os = "linux")]
                let mut dir_spans: Vec<(usize, usize)> = Vec::new();
                loop {
                    if failed.load(Ordering::Relaxed) {
                        return local;
                    }
                    let start = in_next.fetch_add(VALIDATE_CHUNK_ITEMS, Ordering::Relaxed);
                    if start >= input_items.len() {
                        return local;
                    }
                    let end = (start + VALIDATE_CHUNK_ITEMS).min(input_items.len());
                    for (_, path) in &input_items[start..end] {
                        if failed.load(Ordering::Relaxed) {
                            return local;
                        }
                        let full = Path::new(path);
                        if let Ok(relative) = full.strip_prefix(ws) {
                            let relative_str = relative.to_string_lossy().into_owned();
                            #[cfg(target_os = "linux")]
                            if let Some(ref mut cache) = fd_cache {
                                let rel_bytes = relative_str.as_bytes();
                                let stat_rel = if rel_bytes.is_empty() { b"." as &[u8] } else { rel_bytes };
                                match cache.stat(stat_rel, &mut cbuf) {
                                    Some(st) if st.is_dir() => {
                                        let digest = cache
                                            .listing_sha256(rel_bytes, &mut cbuf, &mut dir_raw, &mut dir_spans)
                                            .unwrap_or_else(|| listing_with_scratch(full, &mut dir_scratch));
                                        local.push(Row {
                                            kind: KIND_DIRECTORY,
                                            path: relative_str,
                                            digest,
                                            stamp: Stamp {
                                                size: u64::from_le_bytes(digest.0[..8].try_into().expect("8 bytes")),
                                                mtime: st.mtime_ns,
                                                ctime: st.ctime_ns,
                                                inode: st.ino,
                                            },
                                        });
                                        continue;
                                    }
                                    Some(st) if st.is_file() => {
                                        let digest =
                                            if let Some(cached) = store.file_digest_cached_stat(st.dev, st.ino, st.size, st.mtime_ns) {
                                                cached
                                            } else {
                                                let Ok(metadata) = fs::metadata(full) else {
                                                    set_error(format!("{path}: could not stat"));
                                                    return local;
                                                };
                                                let Ok(d) = store.file_digest_with_meta(full, &metadata) else {
                                                    set_error(format!("{path}: could not hash"));
                                                    return local;
                                                };
                                                d
                                            };
                                        local.push(Row {
                                            kind: KIND_FILE,
                                            path: relative_str,
                                            digest,
                                            stamp: Stamp {
                                                size: st.size,
                                                mtime: st.mtime_ns,
                                                ctime: st.ctime_ns,
                                                inode: st.ino,
                                            },
                                        });
                                        continue;
                                    }
                                    None => {
                                        local.push(Row {
                                            kind: KIND_ABSENT,
                                            path: relative_str,
                                            digest: zero,
                                            stamp: Stamp::ABSENT,
                                        });
                                        continue;
                                    }
                                    Some(_) => {}
                                }
                            }
                            match fs::metadata(full) {
                                Ok(metadata) if metadata.is_dir() => {
                                    let digest = listing_with_scratch(full, &mut dir_scratch);
                                    local.push(Row {
                                        kind: KIND_DIRECTORY,
                                        path: relative_str,
                                        digest,
                                        stamp: stamp_from_dir_listing(&metadata, &digest),
                                    });
                                }
                                Ok(metadata) if metadata.is_file() => {
                                    let Ok(digest) = store.file_digest_with_meta(full, &metadata) else {
                                        set_error(format!("{path}: could not hash"));
                                        return local;
                                    };
                                    local.push(Row {
                                        kind: KIND_FILE,
                                        path: relative_str,
                                        digest,
                                        stamp: stamp_from_file_metadata(&metadata),
                                    });
                                }
                                _ => {
                                    local.push(Row {
                                        kind: KIND_ABSENT,
                                        path: relative_str,
                                        digest: zero,
                                        stamp: Stamp::ABSENT,
                                    });
                                }
                            }
                        } else {
                            let current = stamp(full);
                            let digest = if current != Stamp::ABSENT && full.is_file() {
                                match store.file_digest(full) {
                                    Ok(digest) => digest,
                                    Err(error) => {
                                        set_error(error.to_string());
                                        return local;
                                    }
                                }
                            } else {
                                zero
                            };
                            local.push(Row {
                                kind: KIND_EXTERNAL,
                                path: (*path).clone(),
                                digest,
                                stamp: current,
                            });
                        }
                    }
                }
            }));
        }
        let mut all = Vec::with_capacity(input_items.len());
        for handle in handles {
            if let Ok(part) = handle.join() {
                all.extend(part);
            }
        }
        all
    });
    if failed.load(Ordering::Relaxed) {
        return Err(first_error
            .into_inner()
            .ok()
            .flatten()
            .unwrap_or_else(|| "worktree record failed".to_string()));
    }

    let mut ws_rows: Vec<Row> = Vec::new();
    let mut ext_rows: Vec<Row> = Vec::new();
    for row in input_rows {
        if row_group(row.kind) == 0 {
            ws_rows.push(row);
        } else {
            ext_rows.push(row);
        }
    }
    ws_rows.sort_by(|a, b| a.path.cmp(&b.path).then_with(|| a.kind.cmp(&b.kind)));
    ws_rows.dedup_by(|a, b| a.path == b.path);
    ext_rows.sort_by(|a, b| a.path.cmp(&b.path));
    ext_rows.dedup_by(|a, b| a.path == b.path);

    let mut out_sorted = output_rows;
    let tag = target.join("CACHEDIR.TAG");
    if let (Ok(bytes), Ok(relative)) = (fs::read(&tag), tag.strip_prefix(target)) {
        let digest = store.put_blob(&bytes).map_err(|error| error.to_string())?;
        out_sorted.push((
            Row {
                kind: KIND_OUTPUT,
                path: relative.to_string_lossy().into_owned(),
                digest,
                stamp: OUTPUT_STAMP_PLAIN,
            },
            None,
        ));
    }
    out_sorted.sort_by(|a, b| a.0.path.cmp(&b.0.path));
    out_sorted.dedup_by(|a, b| a.0.path == b.0.path);

    let ws_end = ws_rows.len();
    let ext_end = ws_end + ext_rows.len();
    let total_rows = ext_end + out_sorted.len();
    let mut rows: Vec<Row> = Vec::with_capacity(total_rows);
    rows.extend(ws_rows);
    rows.extend(ext_rows);
    let mut reloc_owned: Vec<(u32, Vec<u64>)> = Vec::new();
    for (row, offsets_opt) in out_sorted {
        let row_idx = rows.len() as u32;
        rows.push(row);
        if let Some(offsets) = offsets_opt {
            reloc_owned.push((row_idx, offsets));
        }
    }
    let reloc_refs: Vec<(u32, &[u64])> = reloc_owned.iter().map(|(idx, list)| (*idx, list.as_slice())).collect();

    let ws_norm = nanorust_syntax::crate_table::normalize(&ws.to_string_lossy());
    let mut relative_neutral: BTreeMap<String, Digest> = BTreeMap::new();
    for (path, digest) in neutral_digests {
        let norm = nanorust_syntax::crate_table::normalize(path);
        if let Some(rel) = norm.strip_prefix(&ws_norm).and_then(|rest| rest.strip_prefix('/')) {
            relative_neutral.insert(rel.to_string(), *digest);
        }
    }
    let neutral_bytes = if relative_neutral.is_empty() {
        Vec::new()
    } else {
        crate::neutral::encode_journal(&relative_neutral)
    };

    let mut encoded = journal::encode_tree_bundle(&rows, ws_end, ext_end, &reloc_refs, &neutral_bytes);
    crate::noop::append_env(&mut encoded, env);
    let snap_hex = nanorust::sha256::digest(&encoded).hex()[..32].to_string();
    let dir = snapshot_dir(store, key);
    let snap_path = dir.join(format!("{snap_hex}.nrw"));
    if !snap_path.is_file() {
        write_immutable_atomic(&snap_path, &encoded, 0o644).map_err(|error| error.to_string())?;
    } else if let Ok(file) = fs::File::open(&snap_path) {
        let _ = file.set_modified(SystemTime::now());
    }
    let _ = write_atomic(&latest_pointer_path(store, key), snap_hex.as_bytes(), 0o644);
    if let Some(lock_path) = generated_lock
        && let Ok(lock_rel_path) = lock_path.strip_prefix(ws)
    {
        let lock_rel = lock_rel_path.to_string_lossy().into_owned();
        let lock_dir_rel = lock_rel_path.parent().map(|p| p.to_string_lossy().into_owned()).unwrap_or_default();
        let lock_file_name = lock_path.file_name().map(|n| n.as_encoded_bytes()).unwrap_or(b"Cargo.lock");
        let lock_dir_abs = lock_path.parent().unwrap_or(ws);
        let mut alt_rows = rows.clone();
        let mut altered = false;
        for row in &mut alt_rows[..ws_end] {
            if row.path == lock_rel && row.kind == KIND_FILE {
                row.kind = KIND_ABSENT;
                row.digest = zero;
                row.stamp = Stamp::ABSENT;
                altered = true;
            } else if row.path == lock_dir_rel && row.kind == KIND_DIRECTORY {
                row.digest = crate::noop::listing_excluding(lock_dir_abs, lock_file_name);
                row.stamp = Stamp::ABSENT;
                altered = true;
            }
        }
        if altered {
            let mut alt_encoded = journal::encode_tree_bundle(&alt_rows, ws_end, ext_end, &reloc_refs, &neutral_bytes);
            crate::noop::append_env(&mut alt_encoded, env);
            let alt_hex = nanorust::sha256::digest(&alt_encoded).hex()[..32].to_string();
            let alt_path = dir.join(format!("{alt_hex}.nrw"));
            if !alt_path.is_file() {
                let _ = write_immutable_atomic(&alt_path, &alt_encoded, 0o644);
            }
        }
    }
    prune_old_snapshots(&dir);
    Ok(rows.len())
}

pub fn dep_bundle_key(plan: &Plan, manifest: &Path, store: &Store) -> Option<Digest> {
    let lock_bytes = fs::read(manifest.join("Cargo.lock")).ok()?;
    let config = crate::config::Config::from_env();
    let mut hasher = Sha256::new();
    hasher.field("lock", &lock_bytes);
    for arg in normalized_args(&plan.args) {
        hasher.field("arg", arg.as_bytes());
    }
    hasher.field("llvm", &[u8::from(plan.llvm), u8::from(plan.no_store)]);
    hasher.field("toolchain", plan.toolchain.as_bytes());
    hasher.field("env", &plan.movable_environment.0);
    if let Some(backend) = &config.backend
        && let Ok(digest) = store.file_digest(backend)
    {
        hasher.field("backend", &digest.0);
    }
    Some(hasher.finish())
}

pub fn record_dep_bundle(
    plan: &Plan,
    store: &Store,
    ws: &Path,
    manifest: &Path,
    target: &Path,
    dep_outputs: &[String],
    env: &str,
) -> Option<usize> {
    let key = dep_bundle_key(plan, manifest, store)?;
    if store.layout.bundle(&key).is_file() {
        return None;
    }
    let needle = ws.as_os_str().as_encoded_bytes();
    let target_needle = target.as_os_str().as_encoded_bytes();
    let ws_plain = nanorust::roots::plain(&ws.to_string_lossy());
    let target_plain = nanorust::roots::plain(&target.to_string_lossy());
    let dep_scope_tag = Store::worktree_scope_tag(ws_plain.as_bytes(), target_plain.as_bytes(), None);
    let mut items: Vec<(PathBuf, String)> = Vec::new();
    let mut seen: BTreeSet<String> = BTreeSet::new();
    for raw in dep_outputs {
        let full = Path::new(raw);
        let Ok(rel) = full.strip_prefix(target) else {
            continue;
        };
        let is_dep_dir = rel.components().any(|c| c.as_os_str() == "deps" || c.as_os_str() == "build");
        if !is_dep_dir || raw.ends_with(".d") || !full.is_file() {
            continue;
        }
        let rel_str = rel.to_string_lossy().into_owned();
        if seen.insert(rel_str.clone()) {
            items.push((full.to_path_buf(), rel_str));
        }
        let nrx = full.with_extension("nrx");
        if nrx.is_file()
            && let Ok(nrx_rel) = nrx.strip_prefix(target)
        {
            let nrx_str = nrx_rel.to_string_lossy().into_owned();
            if seen.insert(nrx_str.clone()) {
                items.push((nrx, nrx_str));
            }
        }
    }
    if items.is_empty() {
        return None;
    }
    let threads = crate::noop::max_workers().min(RECORD_OUTPUT_THREADS_MAX).min(items.len());
    let next = AtomicUsize::new(0);
    let rows: Vec<DepBundleRow> = std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(threads);
        for _ in 0..threads {
            let (items, next) = (&items, &next);
            handles.push(scope.spawn(move || {
                let mut local = Vec::new();
                loop {
                    let idx = next.fetch_add(1, Ordering::Relaxed);
                    let Some((full, rel_str)) = items.get(idx) else {
                        return local;
                    };
                    let Ok(meta) = fs::metadata(full) else {
                        continue;
                    };
                    if !meta.is_file() {
                        continue;
                    }
                    let executable = meta.permissions().mode() & 0o111 != 0;
                    let cached = store
                        .check_worktree_clean(&meta, dep_scope_tag)
                        .filter(|digest| store.layout.blob(digest).is_file() && store.read_offsets(digest).is_none());
                    let digest = match cached {
                        Some(digest) => {
                            if executable
                                && let Ok(blob_meta) = fs::metadata(store.layout.blob(&digest))
                                && blob_meta.permissions().mode() & 0o111 == 0
                            {
                                let _ = fs::set_permissions(store.layout.blob(&digest), fs::Permissions::from_mode(0o555));
                            }
                            Some(digest)
                        }
                        None => match store.ingest_worktree_output(full, needle, target_needle, None, executable) {
                            Ok((digest, offsets)) if offsets.is_empty() => {
                                store.note_worktree_clean(&meta, dep_scope_tag, &digest);
                                Some(digest)
                            }
                            _ => None,
                        },
                    };
                    if let Some(digest) = digest {
                        local.push(DepBundleRow {
                            path: rel_str.clone(),
                            digest,
                            size: meta.len(),
                            executable,
                        });
                    }
                }
            }));
        }
        let mut out = Vec::with_capacity(items.len());
        for h in handles {
            if let Ok(part) = h.join() {
                out.extend(part);
            }
        }
        out
    });
    if rows.is_empty() {
        return None;
    }
    let count = rows.len();
    store.write_dep_bundle(&key, &rows, env).ok()?;
    Some(count)
}

struct ValidateScratch<'a> {
    buffer: Vec<u8>,
    scratch: PathBuf,
    dir_scratch: ListingScratch,
    #[cfg(target_os = "linux")]
    ws_cache: Option<ParentFdCache<'a>>,
    #[cfg(not(target_os = "linux"))]
    _marker: std::marker::PhantomData<&'a ()>,
    #[cfg(target_os = "linux")]
    cbuf: Vec<u8>,
    #[cfg(target_os = "linux")]
    dir_raw: Vec<u8>,
    #[cfg(target_os = "linux")]
    dir_spans: Vec<(usize, usize)>,
}

impl<'a> ValidateScratch<'a> {
    fn new(ws: &Path, extra_cap: usize, #[cfg(target_os = "linux")] ws_fd: Option<&'a DirFd>) -> Self {
        Self {
            buffer: Vec::new(),
            scratch: PathBuf::with_capacity(ws.as_os_str().len() + extra_cap),
            dir_scratch: ListingScratch::default(),
            #[cfg(target_os = "linux")]
            ws_cache: ws_fd.map(ParentFdCache::new),
            #[cfg(not(target_os = "linux"))]
            _marker: std::marker::PhantomData,
            #[cfg(target_os = "linux")]
            cbuf: Vec::with_capacity(128),
            #[cfg(target_os = "linux")]
            dir_raw: Vec::new(),
            #[cfg(target_os = "linux")]
            dir_spans: Vec::new(),
        }
    }
}

fn validate_and_stamp(
    view: &TreeBundleView<'_>,
    index: usize,
    ws: &Path,
    store: &Store,
    vs: &mut ValidateScratch<'_>,
    fresh_ws: Option<&AtomicBool>,
) -> Option<Stamp> {
    use std::os::unix::ffi::OsStrExt;
    let raw = std::ffi::OsStr::from_bytes(view.path(index));
    match view.kind(index) {
        KIND_FILE => {
            #[cfg(target_os = "linux")]
            if let Some(ref mut cache) = vs.ws_cache {
                let rel = view.path(index);
                let recorded = view.stamp(index);
                if fresh_ws.is_some_and(|flag| flag.load(Ordering::Relaxed)) {
                    let file = cache.open_file(rel, &mut vs.cbuf)?;
                    return validate_opened_file(file, recorded, view.digest(index), &mut vs.buffer, fresh_ws);
                }
                if let Some(st) = cache.stat(rel, &mut vs.cbuf) {
                    if !st.is_file() {
                        return None;
                    }
                    let current = Stamp {
                        size: st.size,
                        mtime: st.mtime_ns,
                        ctime: st.ctime_ns,
                        inode: st.ino,
                    };
                    if recorded.unchanged(current) {
                        return Some(current);
                    }
                    if recorded != Stamp::ABSENT && current.size != recorded.size {
                        return None;
                    }
                    if let Some(flag) = fresh_ws
                        && recorded != Stamp::ABSENT
                        && current.inode != recorded.inode
                    {
                        flag.store(true, Ordering::Relaxed);
                    }
                    let file = cache.open_file(rel, &mut vs.cbuf)?;
                    return validate_opened_file(file, recorded, view.digest(index), &mut vs.buffer, fresh_ws);
                }
            }
            push_rel_path(&mut vs.scratch, ws, view.path(index));
            validate_file_stream(&vs.scratch, view.stamp(index), view.digest(index), &mut vs.buffer, fresh_ws)
        }
        KIND_DIRECTORY => {
            let recorded = view.stamp(index);
            #[cfg(target_os = "linux")]
            if let Some(ref mut cache) = vs.ws_cache {
                let rel = view.path(index);
                let stat_rel = if rel.is_empty() { b"." as &[u8] } else { rel };
                if let Some(st) = cache.stat(stat_rel, &mut vs.cbuf) {
                    if !st.is_dir() {
                        return None;
                    }
                    if recorded != Stamp::ABSENT
                        && recorded.mtime != 0
                        && st.ino == recorded.inode
                        && st.mtime_ns == recorded.mtime
                        && st.ctime_ns == recorded.ctime
                    {
                        return Some(recorded);
                    }
                    let digest = cache.listing_sha256(rel, &mut vs.cbuf, &mut vs.dir_raw, &mut vs.dir_spans)?;
                    return (digest == view.digest(index)).then_some(Stamp {
                        size: u64::from_le_bytes(digest.0[..8].try_into().expect("8 bytes")),
                        mtime: st.mtime_ns,
                        ctime: st.ctime_ns,
                        inode: st.ino,
                    });
                }
            }
            push_rel_path(&mut vs.scratch, ws, view.path(index));
            let metadata = fs::metadata(&vs.scratch).ok()?;
            if !metadata.is_dir() {
                return None;
            }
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
            let digest = listing_with_scratch(&vs.scratch, &mut vs.dir_scratch);
            (digest == view.digest(index)).then_some(stamp_from_dir_listing(&metadata, &digest))
        }
        KIND_ABSENT => {
            #[cfg(target_os = "linux")]
            if let Some(ref mut cache) = vs.ws_cache {
                return (!cache.exists(view.path(index), &mut vs.cbuf)).then_some(Stamp::ABSENT);
            }
            push_rel_path(&mut vs.scratch, ws, view.path(index));
            (!vs.scratch.exists()).then_some(Stamp::ABSENT)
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
        _ => None,
    }
}

struct RelocatedSpec {
    index: usize,
    digest: Digest,
    offsets: Vec<u64>,
    bytes: u64,
    executable: bool,
    staging: PathBuf,
}

fn candidate_allows_stale(
    view: &TreeBundleView<'_>,
    stale_path: &[u8],
    stale_kind: u8,
    ws: &Path,
    #[cfg(target_os = "linux")] ws_fd: Option<&DirFd>,
    store: &Store,
) -> bool {
    let group = row_group(stale_kind);
    let Some(index) = view.find_in_group(group, stale_path) else {
        return true;
    };
    let mut vs = ValidateScratch::new(
        ws,
        stale_path.len() + 8,
        #[cfg(target_os = "linux")]
        ws_fd,
    );
    validate_and_stamp(view, index, ws, store, &mut vs, None).is_some()
}

fn collect_candidates(store: &Store, key: &str) -> Vec<(PathBuf, Option<PathBuf>)> {
    let mut out: Vec<(PathBuf, Option<PathBuf>)> = Vec::new();
    let dir = snapshot_dir(store, key);
    let mut latest_name: Option<String> = None;
    if let Ok(hex) = fs::read_to_string(latest_pointer_path(store, key)) {
        let trimmed = hex.trim();
        if !trimmed.is_empty() {
            let candidate = dir.join(format!("{trimmed}.nrw"));
            if candidate.is_file() {
                latest_name = Some(format!("{trimmed}.nrw"));
                out.push((candidate, None));
            }
        }
    }
    if let Ok(entries) = fs::read_dir(&dir) {
        let mut rest: Vec<(SystemTime, PathBuf)> = entries
            .filter_map(Result::ok)
            .filter_map(|entry| {
                let name = entry.file_name().to_str()?.to_string();
                if !name.ends_with(".nrw") || latest_name.as_deref() == Some(name.as_str()) {
                    return None;
                }
                let modified = entry.metadata().ok()?.modified().ok()?;
                Some((modified, entry.path()))
            })
            .collect();
        rest.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        for (_, path) in rest {
            out.push((path, None));
        }
    }
    let legacy = legacy_record_path(store, key);
    if legacy.is_file() {
        out.push((legacy, Some(legacy_neutral_path(store, key))));
    }
    out
}

pub fn restore_with_hint(plan: &Plan, store: &Store, ws: &Path, manifest: &Path, key: &str, hint: Option<&Path>) -> Option<String> {
    let clock = Instant::now();
    #[cfg(target_os = "linux")]
    let ws_fd = DirFd::open(ws);
    let mut stale_checks: Vec<(Vec<u8>, u8)> = Vec::new();
    let latest_path = fs::read_to_string(latest_pointer_path(store, key))
        .ok()
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_hexdigit()))
        .map(|hex| snapshot_dir(store, key).join(format!("{hex}.nrw")));
    if let Some(ref snap_path) = latest_path
        && let Ok(mapped) = MappedBytes::open(snap_path)
        && let Some((data, env)) = crate::noop::check_env(&mapped)
        && let Some(view) = TreeBundleView::open(data)
    {
        match restore_from_view(
            plan,
            store,
            ws,
            #[cfg(target_os = "linux")]
            ws_fd.as_ref(),
            manifest,
            hint,
            &view,
            env,
            None,
            false,
            clock,
        ) {
            Ok(summary) => return Some(summary),
            Err(Some((stale_path, stale_kind))) => {
                stale_checks.push((stale_path, stale_kind));
            }
            Err(None) => {}
        }
    }
    let candidates = collect_candidates(store, key);
    let multi = candidates.len() > 1;
    for (snap_path, legacy_neutral) in &candidates {
        if latest_path.as_ref().is_some_and(|lp| lp == snap_path) {
            continue;
        }
        let Ok(mapped) = MappedBytes::open(snap_path) else {
            continue;
        };
        let Some((data, env)) = crate::noop::check_env(&mapped) else {
            continue;
        };
        let Some(view) = TreeBundleView::open(data) else {
            continue;
        };
        if !stale_checks.is_empty()
            && !stale_checks.iter().all(|(path, kind)| {
                candidate_allows_stale(
                    &view,
                    path,
                    *kind,
                    ws,
                    #[cfg(target_os = "linux")]
                    ws_fd.as_ref(),
                    store,
                )
            })
        {
            continue;
        }
        let defer_staging = multi && view.grouped() && view.ws_range().len() <= 512;
        match restore_from_view(
            plan,
            store,
            ws,
            #[cfg(target_os = "linux")]
            ws_fd.as_ref(),
            manifest,
            hint,
            &view,
            env,
            legacy_neutral.as_deref(),
            defer_staging,
            clock,
        ) {
            Ok(summary) => return Some(summary),
            Err(Some((stale_path, stale_kind))) => {
                stale_checks.push((stale_path, stale_kind));
            }
            Err(None) => {}
        }
    }
    let target = plan.target_root(manifest);
    if !target.join("debug").join("deps").exists()
        && !target.join("debug").join("build").exists()
        && !target.join("release").join("deps").exists()
        && !target.join("release").join("build").exists()
        && let Some(bundle_key) = dep_bundle_key(plan, manifest, store)
    {
        let _ = store.hydrate_dep_bundle(&bundle_key, &target);
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn restore_from_view(
    plan: &Plan,
    store: &Store,
    ws: &Path,
    #[cfg(target_os = "linux")] ws_fd: Option<&DirFd>,
    manifest: &Path,
    hint: Option<&Path>,
    view: &TreeBundleView<'_>,
    env: &str,
    legacy_neutral: Option<&Path>,
    defer_staging: bool,
    clock: Instant,
) -> Result<String, Option<(Vec<u8>, u8)>> {
    use std::os::unix::ffi::OsStrExt;
    let count = view.len();
    if let Some(hint_path) = hint
        && let Ok(rel) = hint_path.strip_prefix(ws)
    {
        let rel_bytes = rel.as_os_str().as_bytes();
        if let Some(index) = view.find_in_group(0, rel_bytes) {
            let kind = view.kind(index);
            if kind == KIND_FILE {
                let recorded = view.stamp(index);
                if recorded != Stamp::ABSENT
                    && let Ok(meta) = fs::metadata(hint_path)
                    && (!meta.is_file() || meta.len() != recorded.size)
                {
                    return Err(Some((rel_bytes.to_vec(), kind)));
                }
            }
            let mut vs = ValidateScratch::new(
                ws,
                rel_bytes.len() + 8,
                #[cfg(target_os = "linux")]
                ws_fd,
            );
            if validate_and_stamp(view, index, ws, store, &mut vs, None).is_none() {
                return Err(Some((rel_bytes.to_vec(), kind)));
            }
        }
    }

    let debug = std::env::var("NANORUST_DEBUG").is_ok_and(|value| value == "1");
    let target = plan.target_root(manifest);
    let mut input_indices: Vec<usize> = Vec::with_capacity(count);
    let mut plain_outputs: Vec<(usize, Digest, bool)> = Vec::new();
    let mut non_plain_indices: Vec<usize> = Vec::new();
    if view.grouped() {
        input_indices.extend(0..view.ext_range().end);
        for index in view.out_range() {
            if view.stamp(index) == OUTPUT_STAMP_PLAIN {
                plain_outputs.push((index, view.digest(index), view.kind(index) == KIND_EXECUTABLE));
            } else {
                non_plain_indices.push(index);
            }
        }
    } else {
        for index in 0..count {
            match view.kind(index) {
                KIND_OUTPUT | KIND_EXECUTABLE => {
                    if view.stamp(index) == OUTPUT_STAMP_PLAIN {
                        plain_outputs.push((index, view.digest(index), view.kind(index) == KIND_EXECUTABLE));
                    } else {
                        non_plain_indices.push(index);
                    }
                }
                _ => input_indices.push(index),
            }
        }
    }

    let mut local_stage_dir: Option<PathBuf> = None;
    let stage_root = if !non_plain_indices.is_empty() && fs::create_dir_all(&target).is_ok() {
        let dir = target.join(temporary_name("wt-stage"));
        if fs::create_dir(&dir).is_ok() {
            local_stage_dir = Some(dir.clone());
            dir
        } else {
            store.layout.tmp()
        }
    } else {
        store.layout.tmp()
    };

    let mut relocated_outputs: Vec<RelocatedSpec> = Vec::new();
    if non_plain_indices.len() <= 2 {
        for index in non_plain_indices {
            let digest = view.digest(index);
            let executable = view.kind(index) == KIND_EXECUTABLE;
            let blob = store.layout.blob(&digest);
            let meta = fs::metadata(&blob).ok().ok_or(None)?;
            if !meta.is_file() {
                return Err(None);
            }
            if let Some(offsets) = view.reloc_offsets(index).or_else(|| store.read_offsets(&digest)) {
                relocated_outputs.push(RelocatedSpec {
                    index,
                    digest,
                    offsets,
                    bytes: meta.len(),
                    executable,
                    staging: stage_root.join(temporary_name("wt-reloc")),
                });
            } else {
                plain_outputs.push((index, digest, executable));
            }
        }
    } else {
        let classify_failed = AtomicBool::new(false);
        let classify_next = AtomicUsize::new(0);
        let classify_threads = crate::noop::max_workers().min(non_plain_indices.len());
        let classified = std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(classify_threads);
            for _ in 0..classify_threads {
                let (view, stage_root, classify_failed, classify_next, indices_ref) =
                    (view, &stage_root, &classify_failed, &classify_next, &non_plain_indices);
                handles.push(scope.spawn(move || {
                    let mut plain = Vec::new();
                    let mut reloc = Vec::new();
                    loop {
                        if classify_failed.load(Ordering::Relaxed) {
                            return (plain, reloc);
                        }
                        let pos = classify_next.fetch_add(1, Ordering::Relaxed);
                        let Some(&index) = indices_ref.get(pos) else {
                            return (plain, reloc);
                        };
                        let digest = view.digest(index);
                        let executable = view.kind(index) == KIND_EXECUTABLE;
                        let blob = store.layout.blob(&digest);
                        let Ok(meta) = fs::metadata(&blob) else {
                            classify_failed.store(true, Ordering::Relaxed);
                            return (plain, reloc);
                        };
                        if !meta.is_file() {
                            classify_failed.store(true, Ordering::Relaxed);
                            return (plain, reloc);
                        }
                        if let Some(offsets) = view.reloc_offsets(index).or_else(|| store.read_offsets(&digest)) {
                            reloc.push(RelocatedSpec {
                                index,
                                digest,
                                offsets,
                                bytes: meta.len(),
                                executable,
                                staging: stage_root.join(temporary_name("wt-reloc")),
                            });
                        } else {
                            plain.push((index, digest, executable));
                        }
                    }
                }));
            }
            let mut plain_extra = Vec::new();
            let mut relocated_all = Vec::new();
            for handle in handles {
                if let Ok((p, r)) = handle.join() {
                    plain_extra.extend(p);
                    relocated_all.extend(r);
                }
            }
            plain_extra.sort_unstable_by_key(|(idx, _, _)| *idx);
            relocated_all.sort_unstable_by_key(|spec| spec.index);
            (plain_extra, relocated_all)
        });
        if classify_failed.load(Ordering::Relaxed) {
            if let Some(dir) = &local_stage_dir {
                let _ = fs::remove_dir_all(dir);
            }
            return Err(None);
        }
        plain_outputs.extend(classified.0);
        relocated_outputs = classified.1;
    }

    if !relocated_outputs.is_empty() && !store.ws_alias_allowed(&nanorust::roots::plain(&ws.to_string_lossy()), None) {
        if let Some(dir) = &local_stage_dir {
            let _ = fs::remove_dir_all(dir);
        }
        return Err(None);
    }

    let mut stamps = vec![Stamp::ABSENT; count];
    let mut prevalidated_ws = false;
    let fresh_ws = AtomicBool::new(false);
    if defer_staging && !relocated_outputs.is_empty() {
        let ws_range = view.ws_range();
        let ws_len = ws_range.len();
        if ws_len < 32 {
            let mut vs = ValidateScratch::new(
                ws,
                128,
                #[cfg(target_os = "linux")]
                ws_fd,
            );
            for index in ws_range {
                let Some(current) = validate_and_stamp(view, index, ws, store, &mut vs, Some(&fresh_ws)) else {
                    if let Some(dir) = &local_stage_dir {
                        let _ = fs::remove_dir_all(dir);
                    }
                    return Err(Some((view.path(index).to_vec(), view.kind(index))));
                };
                stamps[index] = current;
            }
        } else {
            let workers = crate::noop::max_workers()
                .min(THREADS_MAX)
                .min(ws_len.div_ceil(VALIDATE_CHUNK_ITEMS))
                .max(1);
            let ws_stale = AtomicBool::new(false);
            let ws_next = AtomicUsize::new(ws_range.start);
            let ws_end = ws_range.end;
            let ws_first_stale: Mutex<Option<(Vec<u8>, u8)>> = Mutex::new(None);
            let parts: Vec<Vec<(usize, Stamp)>> = std::thread::scope(|scope| {
                let mut handles = Vec::with_capacity(workers);
                for _ in 0..workers {
                    let (ws_stale, ws_next, ws_first_stale, fresh_ws) = (&ws_stale, &ws_next, &ws_first_stale, &fresh_ws);
                    handles.push(scope.spawn(move || {
                        let mut local = Vec::new();
                        let mut vs = ValidateScratch::new(
                            ws,
                            128,
                            #[cfg(target_os = "linux")]
                            ws_fd,
                        );
                        loop {
                            if ws_stale.load(Ordering::Relaxed) {
                                break;
                            }
                            let start = ws_next.fetch_add(VALIDATE_CHUNK_ITEMS, Ordering::Relaxed);
                            if start >= ws_end {
                                break;
                            }
                            let end = (start + VALIDATE_CHUNK_ITEMS).min(ws_end);
                            for index in start..end {
                                if ws_stale.load(Ordering::Relaxed) {
                                    break;
                                }
                                match validate_and_stamp(view, index, ws, store, &mut vs, Some(fresh_ws)) {
                                    Some(current) => local.push((index, current)),
                                    None => {
                                        if let Ok(mut slot) = ws_first_stale.lock()
                                            && slot.is_none()
                                        {
                                            *slot = Some((view.path(index).to_vec(), view.kind(index)));
                                        }
                                        ws_stale.store(true, Ordering::Relaxed);
                                        break;
                                    }
                                }
                            }
                        }
                        local
                    }));
                }
                handles.into_iter().map(|h| h.join().unwrap_or_default()).collect()
            });
            if ws_stale.load(Ordering::Relaxed) {
                if let Some(dir) = &local_stage_dir {
                    let _ = fs::remove_dir_all(dir);
                }
                return Err(ws_first_stale.into_inner().ok().flatten());
            }
            for part in parts {
                for (index, current) in part {
                    stamps[index] = current;
                }
            }
        }
        prevalidated_ws = true;
    }

    let mut unique_rel_parents: Vec<&[u8]> = Vec::new();
    for &(index, _, _) in &plain_outputs {
        let rel = view.path(index);
        if let Some(pos) = rel.iter().rposition(|&b| b == b'/') {
            unique_rel_parents.push(&rel[..pos]);
        }
    }
    for spec in &relocated_outputs {
        let rel = view.path(spec.index);
        if let Some(pos) = rel.iter().rposition(|&b| b == b'/') {
            unique_rel_parents.push(&rel[..pos]);
        }
    }
    unique_rel_parents.sort_unstable();
    unique_rel_parents.dedup();
    let mut leaf_parents: Vec<&[u8]> = Vec::with_capacity(unique_rel_parents.len());
    for idx in 0..unique_rel_parents.len() {
        let cur = unique_rel_parents[idx];
        let covered = unique_rel_parents
            .get(idx + 1)
            .is_some_and(|next| next.len() > cur.len() && next[cur.len()] == b'/' && &next[..cur.len()] == cur);
        if !covered {
            leaf_parents.push(cur);
        }
    }

    if prevalidated_ws {
        let ws_range = view.ws_range();
        input_indices.retain(|&index| !ws_range.contains(&index));
    }
    let target_existed = target.exists();
    let ws_plain = nanorust::roots::plain(&ws.to_string_lossy());
    let threads = crate::noop::max_workers().min(THREADS_MAX);
    let stale = AtomicBool::new(false);
    let next = AtomicUsize::new(0);
    let batch = if !relocated_outputs.is_empty() {
        let batch_specs: Vec<(Digest, &[u64], u64, PathBuf, bool)> = relocated_outputs
            .iter()
            .map(|spec| {
                (
                    spec.digest,
                    spec.offsets.as_slice(),
                    spec.bytes,
                    spec.staging.clone(),
                    spec.executable,
                )
            })
            .collect();
        Some(store.prepare_relocated_batch(&batch_specs, &ws_plain, &stale))
    } else {
        None
    };
    let batch_jobs = batch.as_ref().map_or(0, |b| b.chunk_count());
    let stage_threads = if batch_jobs > 0 {
        (threads / 2).clamp(1, STAGE_FILES_CONCURRENT_MAX).min(batch_jobs)
    } else {
        0
    };
    let valid_threads = threads
        .saturating_sub(stage_threads)
        .max(1)
        .min(input_indices.len().div_ceil(VALIDATE_CHUNK_ITEMS).max(1));
    let mat_failed = AtomicBool::new(false);
    let plain_next = AtomicUsize::new(0);
    let first_stale: Mutex<Option<(Vec<u8>, u8)>> = Mutex::new(None);
    let val_gate = (Mutex::new(valid_threads), std::sync::Condvar::new());
    let (plain_parts, dir_ok) = std::thread::scope(|scope| {
        let mut valid_handles = Vec::with_capacity(valid_threads);
        for _ in 0..valid_threads {
            let (view, input_indices, stale, first_stale, next, fresh_ws, batch_ref, val_gate) = (
                view,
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
                let mut vs = ValidateScratch::new(
                    ws,
                    128,
                    #[cfg(target_os = "linux")]
                    ws_fd,
                );
                let mut hashed = 0u64;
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
                        match validate_and_stamp(view, index, ws, store, &mut vs, Some(fresh_ws)) {
                            Some(current) => {
                                if view.kind(index) == KIND_FILE {
                                    hashed += current.size;
                                }
                                local.push((index, current));
                            }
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
                    *rem -= 1;
                    if *rem == 0 {
                        val_gate.1.notify_one();
                    }
                }
                if !stale.load(Ordering::Relaxed)
                    && let Some(batch) = batch_ref
                {
                    batch.run_worker(stale);
                }
                (local, hashed)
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
        {
            let mut rem = val_gate.0.lock().unwrap();
            while *rem > 0 {
                rem = val_gate.1.wait(rem).unwrap();
            }
        }
        let mut dir_ok = true;
        let mut plain_parts: Vec<Vec<(usize, Stamp)>> = Vec::new();
        if !stale.load(Ordering::Relaxed) {
            if fs::create_dir_all(&target).is_err() {
                dir_ok = false;
            } else if leaf_parents.len() <= 2 {
                for rel_parent in &leaf_parents {
                    if fs::create_dir_all(target.join(std::ffi::OsStr::from_bytes(rel_parent))).is_err() {
                        dir_ok = false;
                        break;
                    }
                }
            } else {
                let dir_failed = AtomicBool::new(false);
                let dir_next = AtomicUsize::new(0);
                let dir_workers = threads.min(leaf_parents.len());
                std::thread::scope(|dir_scope| {
                    for _ in 0..dir_workers {
                        let (leaf_parents, target, dir_next, dir_failed) = (&leaf_parents, &target, &dir_next, &dir_failed);
                        dir_scope.spawn(move || {
                            loop {
                                if dir_failed.load(Ordering::Relaxed) {
                                    return;
                                }
                                let idx = dir_next.fetch_add(1, Ordering::Relaxed);
                                let Some(rel_parent) = leaf_parents.get(idx) else {
                                    return;
                                };
                                if fs::create_dir_all(target.join(std::ffi::OsStr::from_bytes(rel_parent))).is_err() {
                                    dir_failed.store(true, Ordering::Relaxed);
                                    return;
                                }
                            }
                        });
                    }
                });
                dir_ok = !dir_failed.load(Ordering::Relaxed);
            }
            if dir_ok && !plain_outputs.is_empty() {
                #[cfg(target_os = "linux")]
                let blobs_fd = DirFd::open(&store.layout.root.join("blobs"));
                #[cfg(target_os = "linux")]
                let target_fd = DirFd::open(&target);
                #[cfg(target_os = "linux")]
                let parent_fds: Vec<(&[u8], DirFd)> = if let Some(tfd) = target_fd.as_ref() {
                    let mut open_cbuf = Vec::with_capacity(128);
                    let mut list = Vec::with_capacity(unique_rel_parents.len().min(PARENT_FD_CAP));
                    for &rel_parent in unique_rel_parents.iter().take(PARENT_FD_CAP) {
                        if let Some(pfd) = tfd.open_subdir(rel_parent, &mut open_cbuf) {
                            list.push((rel_parent, pfd));
                        }
                    }
                    list
                } else {
                    Vec::new()
                };
                let materialize_one = |index: usize,
                                       digest: Digest,
                                       executable: bool,
                                       #[cfg(target_os = "linux")] cbuf: &mut Vec<u8>,
                                       #[cfg(target_os = "linux")] blob_rel: &mut [u8; 68]|
                 -> Option<(usize, Stamp)> {
                    let mut known_compressed = false;
                    #[cfg(target_os = "linux")]
                    if let (Some(bfd), Some(tfd)) = (blobs_fd.as_ref(), target_fd.as_ref()) {
                        write_blob_rel_cstr(&digest, blob_rel);
                        known_compressed = bfd
                            .open_file(&blob_rel[..67], cbuf)
                            .and_then(|mut file| crate::store::file_starts_with_lz4(&mut file).ok())
                            .unwrap_or(false);
                        if !known_compressed {
                            let rel = view.path(index);
                            let (dst_dir, dst_rel) = match rel.iter().rposition(|&b| b == b'/') {
                                Some(pos) => match parent_fds.binary_search_by_key(&&rel[..pos], |entry| entry.0) {
                                    Ok(pidx) => (&parent_fds[pidx].1, &rel[pos + 1..]),
                                    Err(_) => (tfd, rel),
                                },
                                None => (tfd, rel),
                            };
                            if DirFd::prep_cstr(dst_rel, cbuf) {
                                let linked = match dst_dir.link_from_cstr(bfd, blob_rel, cbuf) {
                                    Ok(()) => true,
                                    Err(EEXIST) => {
                                        let _ = dst_dir.unlink_cstr(cbuf);
                                        dst_dir.link_from_cstr(bfd, blob_rel, cbuf).is_ok()
                                    }
                                    Err(_) => false,
                                };
                                if linked && let Some(st) = dst_dir.stat_cstr(cbuf) {
                                    if executable && (st.mode & 0o111) == 0 {
                                        let _ = dst_dir.chmod_cstr(cbuf, 0o555);
                                    }
                                    return Some((
                                        index,
                                        Stamp {
                                            size: st.size,
                                            mtime: st.mtime_ns,
                                            ctime: journal::CTIME_ANY,
                                            inode: st.ino,
                                        },
                                    ));
                                }
                            }
                        }
                    }
                    let blob = store.layout.blob(&digest);
                    let compressed = known_compressed
                        || fs::File::open(&blob)
                            .ok()
                            .and_then(|mut file| crate::store::file_starts_with_lz4(&mut file).ok())
                            .unwrap_or(false);
                    if compressed {
                        let path = target.join(std::ffi::OsStr::from_bytes(view.path(index)));
                        let _ = fs::remove_file(&path);
                        crate::store::materialize_blob_file(&blob, &path).ok()?;
                        fs::set_permissions(&path, fs::Permissions::from_mode(if executable { 0o755 } else { 0o644 })).ok()?;
                        let mut current = stamp(&path);
                        if current == Stamp::ABSENT {
                            return None;
                        }
                        current.ctime = journal::CTIME_ANY;
                        return Some((index, current));
                    }
                    let path = target.join(std::ffi::OsStr::from_bytes(view.path(index)));
                    let mut current = match fs::hard_link(&blob, &path) {
                        Ok(()) => {
                            let meta = fs::metadata(&path).ok()?;
                            if executable && meta.permissions().mode() & 0o111 == 0 {
                                let _ = fs::set_permissions(&path, fs::Permissions::from_mode(0o555));
                            }
                            stamp_from_file_metadata(&meta)
                        }
                        Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => {
                            let _ = fs::remove_file(&path);
                            if fs::hard_link(&blob, &path).is_ok() {
                                let meta = fs::metadata(&path).ok()?;
                                if executable && meta.permissions().mode() & 0o111 == 0 {
                                    let _ = fs::set_permissions(&path, fs::Permissions::from_mode(0o555));
                                }
                                stamp_from_file_metadata(&meta)
                            } else {
                                copy_file_fast(&blob, &path).ok()?;
                                fs::set_permissions(&path, fs::Permissions::from_mode(if executable { 0o755 } else { 0o644 })).ok()?;
                                stamp(&path)
                            }
                        }
                        Err(_) => {
                            let _ = fs::remove_file(&path);
                            copy_file_fast(&blob, &path).ok()?;
                            fs::set_permissions(&path, fs::Permissions::from_mode(if executable { 0o755 } else { 0o644 })).ok()?;
                            stamp(&path)
                        }
                    };
                    if current == Stamp::ABSENT {
                        return None;
                    }
                    current.ctime = journal::CTIME_ANY;
                    Some((index, current))
                };
                if plain_outputs.len() <= 1 {
                    let mut local = Vec::with_capacity(plain_outputs.len());
                    #[cfg(target_os = "linux")]
                    let mut cbuf = Vec::with_capacity(128);
                    #[cfg(target_os = "linux")]
                    let mut blob_rel = [0u8; 68];
                    for &(index, digest, executable) in &plain_outputs {
                        match materialize_one(
                            index,
                            digest,
                            executable,
                            #[cfg(target_os = "linux")]
                            &mut cbuf,
                            #[cfg(target_os = "linux")]
                            &mut blob_rel,
                        ) {
                            Some(item) => local.push(item),
                            None => {
                                mat_failed.store(true, Ordering::Relaxed);
                                break;
                            }
                        }
                    }
                    plain_parts.push(local);
                } else {
                    let plain_threads = threads.min(plain_outputs.len()).max(1);
                    let plain_batch = (plain_outputs.len() / (plain_threads * 2)).clamp(1, PLAIN_BATCH_ITEMS);
                    std::thread::scope(|plain_scope| {
                        let mut plain_handles = Vec::with_capacity(plain_threads);
                        for _ in 0..plain_threads {
                            let (plain_outputs, plain_next, mat_failed, materialize_one) =
                                (&plain_outputs, &plain_next, &mat_failed, &materialize_one);
                            plain_handles.push(plain_scope.spawn(move || {
                                let mut local = Vec::new();
                                #[cfg(target_os = "linux")]
                                let mut cbuf = Vec::with_capacity(128);
                                #[cfg(target_os = "linux")]
                                let mut blob_rel = [0u8; 68];
                                loop {
                                    if mat_failed.load(Ordering::Relaxed) {
                                        return local;
                                    }
                                    let start = plain_next.fetch_add(plain_batch, Ordering::Relaxed);
                                    if start >= plain_outputs.len() {
                                        return local;
                                    }
                                    let end = (start + plain_batch).min(plain_outputs.len());
                                    for &(index, digest, executable) in &plain_outputs[start..end] {
                                        if mat_failed.load(Ordering::Relaxed) {
                                            return local;
                                        }
                                        match materialize_one(
                                            index,
                                            digest,
                                            executable,
                                            #[cfg(target_os = "linux")]
                                            &mut cbuf,
                                            #[cfg(target_os = "linux")]
                                            &mut blob_rel,
                                        ) {
                                            Some(item) => local.push(item),
                                            None => {
                                                mat_failed.store(true, Ordering::Relaxed);
                                                return local;
                                            }
                                        }
                                    }
                                }
                            }));
                        }
                        for h in plain_handles {
                            if let Ok(part) = h.join() {
                                plain_parts.push(part);
                            }
                        }
                    });
                }
            }
        }
        let mut total_hashed = 0u64;
        for h in valid_handles {
            if let Ok((part, hashed)) = h.join() {
                total_hashed += hashed;
                for (index, current) in part {
                    stamps[index] = current;
                }
            }
        }
        for h in stage_handles {
            let _ = h.join();
        }
        ((plain_parts, total_hashed), dir_ok)
    });
    let (plain_parts, hashed) = plain_parts;
    let prestaged_results = batch.map(|b| b.finish(stale.load(Ordering::Relaxed)));
    if stale.load(Ordering::Relaxed) || !dir_ok {
        for spec in &relocated_outputs {
            let _ = fs::remove_file(&spec.staging);
        }
        if let Some(dir) = &local_stage_dir {
            let _ = fs::remove_dir_all(dir);
            if !target_existed {
                let _ = fs::remove_dir(&target);
            }
        }
        let stale_item = first_stale.into_inner().ok().flatten();
        return Err(stale_item);
    }

    let mut mat_parts: Vec<Vec<(usize, Stamp)>> = plain_parts;
    let shared_alias_tag: Option<String> = prestaged_results
        .as_ref()
        .and_then(|list| list.iter().find_map(Option::as_ref))
        .map(|alias| nanorust::sha256::digest(alias.as_bytes()).hex()[..16].to_string());
    let store_intact = store.root_intact();
    if !relocated_outputs.is_empty() && !mat_failed.load(Ordering::Relaxed) {
        let reloc_threads = threads.min(relocated_outputs.len());
        let reloc_next = AtomicUsize::new(0);
        let reloc_parts: Vec<Vec<(usize, Stamp)>> = std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(reloc_threads);
            for _ in 0..reloc_threads {
                let (view, target, relocated_outputs, prestaged_results, ws_plain, reloc_next, mat_failed, tag_ref) = (
                    view,
                    &target,
                    &relocated_outputs,
                    &prestaged_results,
                    &ws_plain,
                    &reloc_next,
                    &mat_failed,
                    shared_alias_tag.as_deref(),
                );
                handles.push(scope.spawn(move || {
                    let mut local = Vec::new();
                    loop {
                        if mat_failed.load(Ordering::Relaxed) {
                            return local;
                        }
                        let rpos = reloc_next.fetch_add(1, Ordering::Relaxed);
                        let Some(spec) = relocated_outputs.get(rpos) else {
                            return local;
                        };
                        let path = target.join(std::ffi::OsStr::from_bytes(view.path(spec.index)));
                        let placed_meta = prestaged_results
                            .as_ref()
                            .and_then(|list| list.get(rpos))
                            .and_then(Option::as_ref)
                            .and_then(|_| match fs::rename(&spec.staging, &path) {
                                Ok(()) => fs::metadata(&path).ok(),
                                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                                    let _ = fs::remove_file(&path);
                                    if fs::rename(&spec.staging, &path).is_ok() {
                                        fs::metadata(&path).ok()
                                    } else {
                                        let _ = fs::remove_file(&spec.staging);
                                        None
                                    }
                                }
                                Err(_) => {
                                    let _ = fs::remove_file(&spec.staging);
                                    None
                                }
                            });
                        let mut current = if let Some(meta) = placed_meta {
                            if store_intact && let Some(tag) = tag_ref {
                                store.note_written_relocated_with_meta(&meta, &spec.digest, tag);
                            }
                            stamp_from_file_metadata(&meta)
                        } else {
                            let _ = fs::remove_file(&spec.staging);
                            let _ = fs::remove_file(&path);
                            if store
                                .restore_blob_for_ws(&spec.digest, spec.bytes, &path, spec.executable, Some(ws_plain))
                                .is_err()
                            {
                                mat_failed.store(true, Ordering::Relaxed);
                                return local;
                            }
                            stamp(&path)
                        };
                        if current == Stamp::ABSENT {
                            mat_failed.store(true, Ordering::Relaxed);
                            return local;
                        }
                        current.ctime = journal::CTIME_ANY;
                        local.push((spec.index, current));
                    }
                }));
            }
            let mut out = Vec::with_capacity(reloc_threads);
            for h in handles {
                if let Ok(part) = h.join() {
                    out.push(part);
                }
            }
            out
        });
        mat_parts.extend(reloc_parts);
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
    if restored == 0 {
        if let Some(dir) = &local_stage_dir {
            let _ = fs::remove_dir_all(dir);
        }
        return Err(None);
    }

    let ws_bytes = ws.as_os_str().as_bytes();
    let ws_trimmed = ws_bytes.strip_suffix(b"/").unwrap_or(ws_bytes);
    let target_bytes = target.as_os_str().as_bytes();
    let target_trimmed = target_bytes.strip_suffix(b"/").unwrap_or(target_bytes);
    let mut arena: Vec<u8> = Vec::with_capacity(count * 72);
    let mut entries: Vec<(u32, u32, Stamp)> = Vec::with_capacity(count);
    let append_row = |arena: &mut Vec<u8>, index: usize| -> (u32, u32, Stamp) {
        let rel = view.path(index);
        let start = arena.len() as u32;
        match view.kind(index) {
            KIND_FILE | KIND_DIRECTORY | KIND_ABSENT => {
                arena.extend_from_slice(ws_trimmed);
                if !rel.is_empty() {
                    arena.push(b'/');
                    arena.extend_from_slice(rel);
                }
            }
            KIND_EXTERNAL => {
                arena.extend_from_slice(rel);
            }
            KIND_OUTPUT | KIND_EXECUTABLE => {
                arena.extend_from_slice(target_trimmed);
                if !rel.is_empty() {
                    arena.push(b'/');
                    arena.extend_from_slice(rel);
                }
            }
            _ => {}
        }
        let len = (arena.len() as u32) - start;
        (start, len, stamps[index])
    };

    if view.grouped() {
        let ws_r = view.ws_range();
        let ext_r = view.ext_range();
        let out_r = view.out_range();
        let mut ws_e: Vec<(u32, u32, Stamp)> = Vec::with_capacity(ws_r.len());
        for i in ws_r {
            ws_e.push(append_row(&mut arena, i));
        }
        let mut ext_e: Vec<(u32, u32, Stamp)> = Vec::with_capacity(ext_r.len());
        for i in ext_r {
            ext_e.push(append_row(&mut arena, i));
        }
        let mut out_e: Vec<(u32, u32, Stamp)> = Vec::with_capacity(out_r.len());
        for i in out_r {
            out_e.push(append_row(&mut arena, i));
        }
        let (mut i0, mut i1, mut i2) = (0usize, 0usize, 0usize);
        fn slice_of(a: &[u8], e: (u32, u32, Stamp)) -> &[u8] {
            &a[e.0 as usize..(e.0 + e.1) as usize]
        }
        while i0 < ws_e.len() || i1 < ext_e.len() || i2 < out_e.len() {
            let mut pick = 3u8;
            let mut best: &[u8] = &[];
            if i0 < ws_e.len() {
                pick = 0;
                best = slice_of(&arena, ws_e[i0]);
            }
            if i1 < ext_e.len() {
                let cand = slice_of(&arena, ext_e[i1]);
                if pick == 3 || cand < best {
                    pick = 1;
                    best = cand;
                }
            }
            if i2 < out_e.len() {
                let cand = slice_of(&arena, out_e[i2]);
                if pick == 3 || cand < best {
                    pick = 2;
                    best = cand;
                }
            }
            let chosen = match pick {
                0 => {
                    let v = ws_e[i0];
                    i0 += 1;
                    v
                }
                1 => {
                    let v = ext_e[i1];
                    i1 += 1;
                    v
                }
                _ => {
                    let v = out_e[i2];
                    i2 += 1;
                    v
                }
            };
            if entries.last().is_none_or(|prev| slice_of(&arena, *prev) != best) {
                entries.push(chosen);
            }
        }
        let mut still_sorted = true;
        for pair in entries.windows(2) {
            if slice_of(&arena, pair[0]) >= slice_of(&arena, pair[1]) {
                still_sorted = false;
                break;
            }
        }
        if !still_sorted {
            entries.sort_by(|left, right| slice_of(&arena, *left).cmp(slice_of(&arena, *right)));
            entries.dedup_by(|left, right| slice_of(&arena, *left) == slice_of(&arena, *right));
        }
    } else {
        let mut sorted = true;
        for index in 0..count {
            let entry = append_row(&mut arena, index);
            if sorted && let Some(&(ps, pl, _)) = entries.last() {
                let prev = &arena[ps as usize..(ps + pl) as usize];
                let cur = &arena[entry.0 as usize..(entry.0 + entry.1) as usize];
                if prev >= cur {
                    sorted = false;
                }
            }
            entries.push(entry);
        }
        if !sorted {
            entries.sort_by(|left, right| {
                let lb = &arena[left.0 as usize..(left.0 + left.1) as usize];
                let rb = &arena[right.0 as usize..(right.0 + right.1) as usize];
                lb.cmp(rb)
            });
            entries.dedup_by(|left, right| {
                let lb = &arena[left.0 as usize..(left.0 + left.1) as usize];
                let rb = &arena[right.0 as usize..(right.0 + right.1) as usize];
                lb == rb
            });
        }
    }

    let bound = u128::from(hashed) / (HASH_BYTES_PER_US * threads as u128) + (count / threads) as u128 + restored as u128 * LINK_US;
    crate::noop::component("worktree", clock.elapsed().as_micros(), bound);

    let embedded_neutral = view.neutral();
    let has_neutral = crate::neutral::enabled() && (embedded_neutral.is_some() || legacy_neutral.is_some_and(Path::is_file));
    let mut journal_bytes = journal::encode_arena(&plan.environment, &arena, &entries);
    crate::noop::append_env(&mut journal_bytes, env);
    if has_neutral || local_stage_dir.is_some() {
        std::thread::scope(|scope| {
            let cleanup_handle = local_stage_dir.as_ref().map(|dir| {
                scope.spawn(move || {
                    if fs::remove_dir(dir).is_err() {
                        let _ = fs::remove_dir_all(dir);
                    }
                })
            });
            let neutral_handle = scope.spawn(|| {
                if !nanorust_sim_core::armed(nanorust_sim_core::Canary::WorktreeKeepsUnits) {
                    let units_file = crate::direct::units_path(plan);
                    let held = units_file.with_extension("units-held");
                    if units_file.is_file() {
                        let _ = fs::rename(&units_file, &held);
                    }
                    let _ = fs::remove_file(&units_file);
                    let _ = fs::remove_file(crate::direct::index_path(&units_file));
                }
                let neutral_file = crate::noop::neutral_path(plan);
                let raw_owned;
                let raw_opt = if let Some(bytes) = embedded_neutral {
                    Some(bytes)
                } else if let Some(path) = legacy_neutral
                    && let Ok(bytes) = fs::read(path)
                {
                    raw_owned = bytes;
                    Some(raw_owned.as_slice())
                } else {
                    None
                };
                if crate::neutral::enabled()
                    && let Some(raw_neutral) = raw_opt
                {
                    let ws_norm = nanorust_syntax::crate_table::normalize(&ws.to_string_lossy());
                    if let Some(expanded) = crate::neutral::expand_relative_journal(raw_neutral, &ws_norm) {
                        let _ = write_atomic(&neutral_file, &expanded, 0o644);
                    } else {
                        let _ = fs::remove_file(&neutral_file);
                    }
                } else {
                    let _ = fs::remove_file(&neutral_file);
                }
            });
            let _ = write_atomic(&plan.path, &journal_bytes, 0o644);
            let _ = neutral_handle.join();
            if let Some(h) = cleanup_handle {
                let _ = h.join();
            }
        });
    } else {
        if !nanorust_sim_core::armed(nanorust_sim_core::Canary::WorktreeKeepsUnits) {
            let units_file = crate::direct::units_path(plan);
            let held = units_file.with_extension("units-held");
            if units_file.is_file() {
                let _ = fs::rename(&units_file, &held);
            }
            let _ = fs::remove_file(&units_file);
            let _ = fs::remove_file(crate::direct::index_path(&units_file));
        }
        let _ = fs::remove_file(crate::noop::neutral_path(plan));
        let _ = write_atomic(&plan.path, &journal_bytes, 0o644);
    }

    Ok(format!(
        "    Finished nanorust: {restored} outputs restored from the store, {count} inputs checked, no cargo ({:.1} ms)",
        clock.elapsed().as_secs_f64() * 1000.0
    ))
}
