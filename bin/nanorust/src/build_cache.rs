use crate::layout::Layout;
use crate::lz4;
use crate::sha256::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::io::{self, Read, Write};
use std::path::{Component, Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

#[cfg(unix)]
use std::os::unix::fs::{OpenOptionsExt, PermissionsExt, symlink};

pub const TREE_BUNDLE_MAGIC: &[u8; 8] = b"NRTB0001";
pub const BS_MANIFEST_MAGIC: &[u8; 8] = b"NRBM0001";
pub const BS_RESULT_MAGIC: &[u8; 8] = b"NRBR0001";
pub const CC_ENTRY_MAGIC: &[u8; 8] = b"NRCC0001";
pub const OUT_DIR_PLACEHOLDER: &str = "/__nanorust__/out";
pub const OUT_DIR_PLACEHOLDER_SLASH: &str = "/__nanorust__/out/";
pub const CWD_PLACEHOLDER: &str = "/__nanorust__/cwd";
pub const MAX_TREE_ENTRIES: u32 = 200_000;
pub const MAX_PATH_BYTES: usize = 4096;
pub const MAX_BUNDLE_EXTRACT_BYTES: u64 = 512 * 1024 * 1024;
pub const MAX_MANIFEST_VARIANTS: usize = 8;

const KIND_REGULAR_NON_EXEC: u8 = 0;
const KIND_REGULAR_EXEC: u8 = 1;
const KIND_SYMLINK: u8 = 2;
const KIND_EMPTY_DIR: u8 = 3;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TreeEntryKind {
    Regular { is_executable: bool, data: Vec<u8> },
    Symlink { target: String },
    EmptyDir,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TreeEntry {
    pub rel_path: String,
    pub kind: TreeEntryKind,
}

#[derive(Clone, Debug)]
pub struct BuildScriptCacheRequest<'a> {
    pub store_root: &'a Path,
    pub base_key: &'a str,
    pub manifest_dir: &'a Path,
    pub out_dir: &'a Path,
}

#[derive(Clone, Debug)]
pub struct BuildScriptCacheHit {
    pub stdout: String,
    pub file_count: usize,
    pub bundle_bytes: u64,
}

#[derive(Clone, Debug, Default)]
pub struct BuildCacheStats {
    pub bs_entries: usize,
    pub cc_entries: usize,
    pub total_bytes: u64,
    pub crate_times_entries: usize,
}

pub fn build_cache_enabled() -> bool {
    match env::var("NANORUST_BUILD_CACHE") {
        Ok(val) => {
            let t = val.trim();
            !(t == "0" || t.eq_ignore_ascii_case("false") || t.eq_ignore_ascii_case("off") || t.eq_ignore_ascii_case("no"))
        }
        Err(_) => true,
    }
}

pub fn cc_wrap_auto_enabled() -> bool {
    match env::var("NANORUST_CC_WRAP") {
        Ok(val) => {
            let t = val.trim();
            t == "1" || t.eq_ignore_ascii_case("true") || t.eq_ignore_ascii_case("on") || t.eq_ignore_ascii_case("yes")
        }
        Err(_) => false,
    }
}

fn temp_sibling_path(path: &Path, hint: &str) -> PathBuf {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    let parent = path.parent().unwrap_or_else(|| Path::new("."));
    parent.join(format!(".{hint}.{pid}.{seq}.tmp"))
}

fn write_file_atomic(path: &Path, bytes: &[u8], mode: u32) -> io::Result<()> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)?;
    }
    let tmp = temp_sibling_path(path, "nr-bc");
    let res = (|| {
        #[cfg(unix)]
        let mut file = fs::OpenOptions::new().write(true).create_new(true).mode(mode).open(&tmp)?;
        #[cfg(not(unix))]
        let mut file = fs::OpenOptions::new().write(true).create_new(true).open(&tmp)?;
        file.write_all(bytes)?;
        #[cfg(unix)]
        file.set_permissions(fs::Permissions::from_mode(mode))?;
        drop(file);
        fs::rename(&tmp, path)
    })();
    if res.is_err() {
        let _ = fs::remove_file(&tmp);
    }
    res
}

fn put_store_blob(store_root: &Path, raw: &[u8]) -> Result<Digest, String> {
    let layout = Layout::new(store_root);
    let digest = crate::sha256::digest(raw);
    let dst = layout.blob(&digest);
    if dst.is_file() {
        return Ok(digest);
    }
    let encoded = lz4::maybe_compress(raw);
    write_file_atomic(&dst, &encoded, 0o444).map_err(|e| format!("write blob {}: {e}", dst.display()))?;
    Ok(digest)
}

fn get_store_blob(store_root: &Path, digest: &Digest) -> Result<Vec<u8>, String> {
    let layout = Layout::new(store_root);
    let path = layout.blob(digest);
    let stored = fs::read(&path).map_err(|e| format!("read blob {}: {e}", path.display()))?;
    let raw = if stored.len() >= lz4::FRAME_MAGIC.len() && stored[..4] == lz4::FRAME_MAGIC {
        lz4::decompress_frame(&stored).map_err(|e| format!("decompress blob {}: {e}", path.display()))?
    } else {
        stored
    };
    let actual = crate::sha256::digest(&raw);
    if actual != *digest {
        return Err(format!("blob digest mismatch for {}", digest.hex()));
    }
    Ok(raw)
}

pub fn validate_rel_path(rel_path: &str) -> Result<(), String> {
    if rel_path.is_empty() || rel_path.len() > MAX_PATH_BYTES || rel_path.contains('\0') {
        return Err(format!("invalid bundle rel_path: {rel_path:?}"));
    }
    if rel_path.split('/').any(|seg| seg.is_empty() || seg == "." || seg == "..") {
        return Err(format!("bundle rel_path has bad segment: {rel_path:?}"));
    }
    for comp in Path::new(rel_path).components() {
        if !matches!(comp, Component::Normal(_)) {
            return Err(format!("non-normal component in rel_path: {rel_path:?}"));
        }
    }
    Ok(())
}

pub fn validate_symlink_target(rel_path: &str, target: &str) -> Result<(), String> {
    validate_rel_path(rel_path)?;
    if target.is_empty() || target.len() > MAX_PATH_BYTES || target.contains('\0') {
        return Err(format!("invalid symlink target: {target:?}"));
    }
    if target.split('/').any(|seg| seg.is_empty() || seg == ".") {
        return Err(format!("symlink target has invalid segment: {target:?}"));
    }
    let target_path = Path::new(target);
    if !target_path.is_relative() {
        return Err(format!("symlink target must be relative: {target:?}"));
    }
    let mut stack: Vec<String> = match Path::new(rel_path).parent() {
        Some(parent) => parent
            .components()
            .filter_map(|c| match c {
                Component::Normal(s) => s.to_str().map(str::to_string),
                _ => None,
            })
            .collect(),
        None => Vec::new(),
    };
    let mut saw_normal = false;
    for comp in target_path.components() {
        match comp {
            Component::CurDir => return Err(format!("symlink target contains '.': {target:?}")),
            Component::ParentDir => {
                if saw_normal {
                    return Err(format!("symlink target has '..' after normal segment: {target:?}"));
                }
                if stack.pop().is_none() {
                    return Err(format!("symlink target escapes root: {target:?}"));
                }
            }
            Component::Normal(s) => {
                saw_normal = true;
                stack.push(s.to_string_lossy().into_owned());
            }
            Component::RootDir | Component::Prefix(_) => {
                return Err(format!("symlink target must be relative: {target:?}"));
            }
        }
    }
    if stack.is_empty() {
        return Err(format!("symlink target resolves to root: {target:?}"));
    }
    Ok(())
}

fn check_no_prefix_collisions(entries: &[TreeEntry]) -> Result<(), String> {
    let mut ancestors: BTreeSet<&str> = BTreeSet::new();
    for entry in entries {
        for (idx, b) in entry.rel_path.bytes().enumerate() {
            if b == b'/' {
                ancestors.insert(&entry.rel_path[..idx]);
            }
        }
    }
    for entry in entries {
        if ancestors.contains(entry.rel_path.as_str()) {
            return Err(format!("bundle path collision at {:?}", entry.rel_path));
        }
    }
    Ok(())
}

pub fn encode_tree_bundle(entries: &mut [TreeEntry]) -> Result<Vec<u8>, String> {
    if entries.len() > MAX_TREE_ENTRIES as usize {
        return Err(format!("tree bundle entries {} exceeds {MAX_TREE_ENTRIES}", entries.len()));
    }
    for entry in entries.iter() {
        validate_rel_path(&entry.rel_path)?;
        if let TreeEntryKind::Symlink { target } = &entry.kind {
            validate_symlink_target(&entry.rel_path, target)?;
        }
    }
    entries.sort_by(|a, b| a.rel_path.as_bytes().cmp(b.rel_path.as_bytes()));
    for pair in entries.windows(2) {
        if pair[0].rel_path == pair[1].rel_path {
            return Err(format!("duplicate rel_path: {:?}", pair[0].rel_path));
        }
    }
    check_no_prefix_collisions(entries)?;

    let mut out = Vec::with_capacity(64 + entries.len() * 48);
    out.extend_from_slice(TREE_BUNDLE_MAGIC);
    out.extend_from_slice(&(entries.len() as u32).to_le_bytes());
    for entry in entries.iter() {
        match &entry.kind {
            TreeEntryKind::Regular { is_executable, data } => {
                out.push(if *is_executable { KIND_REGULAR_EXEC } else { KIND_REGULAR_NON_EXEC });
                out.extend_from_slice(&(entry.rel_path.len() as u32).to_le_bytes());
                out.extend_from_slice(entry.rel_path.as_bytes());
                out.extend_from_slice(&(data.len() as u64).to_le_bytes());
                out.extend_from_slice(data);
            }
            TreeEntryKind::Symlink { target } => {
                out.push(KIND_SYMLINK);
                out.extend_from_slice(&(entry.rel_path.len() as u32).to_le_bytes());
                out.extend_from_slice(entry.rel_path.as_bytes());
                out.extend_from_slice(&(target.len() as u32).to_le_bytes());
                out.extend_from_slice(target.as_bytes());
            }
            TreeEntryKind::EmptyDir => {
                out.push(KIND_EMPTY_DIR);
                out.extend_from_slice(&(entry.rel_path.len() as u32).to_le_bytes());
                out.extend_from_slice(entry.rel_path.as_bytes());
            }
        }
    }
    Ok(out)
}

fn read_u32_le(data: &[u8], pos: &mut usize) -> Option<u32> {
    let slice = data.get(*pos..*pos + 4)?;
    *pos += 4;
    Some(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

fn read_u64_le(data: &[u8], pos: &mut usize) -> Option<u64> {
    let slice = data.get(*pos..*pos + 8)?;
    *pos += 8;
    Some(u64::from_le_bytes([
        slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
    ]))
}

fn read_len_bytes<'a>(data: &'a [u8], pos: &mut usize, max_len: usize) -> Option<&'a [u8]> {
    let len = read_u32_le(data, pos)? as usize;
    if len > max_len {
        return None;
    }
    let slice = data.get(*pos..*pos + len)?;
    *pos += len;
    Some(slice)
}

pub fn decode_tree_bundle(bytes: &[u8]) -> Result<Vec<TreeEntry>, String> {
    if bytes.len() < 12 || &bytes[..8] != TREE_BUNDLE_MAGIC {
        return Err("invalid tree bundle magic".to_string());
    }
    let mut pos = 8usize;
    let count = read_u32_le(bytes, &mut pos).ok_or_else(|| "truncated entry count".to_string())?;
    if count > MAX_TREE_ENTRIES {
        return Err(format!("tree bundle entry count {count} exceeds limit"));
    }
    let mut entries = Vec::with_capacity(count as usize);
    let mut total_bytes = 0u64;
    let mut prev_path: Option<String> = None;
    for _ in 0..count {
        let &kind = bytes.get(pos).ok_or_else(|| "truncated entry kind".to_string())?;
        pos += 1;
        let path_bytes = read_len_bytes(bytes, &mut pos, MAX_PATH_BYTES).ok_or_else(|| "truncated rel_path".to_string())?;
        let rel_path = std::str::from_utf8(path_bytes)
            .map_err(|_| "non-UTF-8 rel_path".to_string())?
            .to_string();
        validate_rel_path(&rel_path)?;
        if let Some(prev) = &prev_path
            && rel_path.as_bytes() <= prev.as_bytes()
        {
            return Err("tree bundle entries are not strictly sorted".to_string());
        }
        let entry_kind = match kind {
            KIND_REGULAR_NON_EXEC | KIND_REGULAR_EXEC => {
                let len = read_u64_le(bytes, &mut pos).ok_or_else(|| "truncated data len".to_string())?;
                total_bytes = total_bytes.saturating_add(len);
                if total_bytes > MAX_BUNDLE_EXTRACT_BYTES {
                    return Err("tree bundle exceeds max extract bytes".to_string());
                }
                let data_len = usize::try_from(len).map_err(|_| "data len overflow".to_string())?;
                let slice = bytes.get(pos..pos + data_len).ok_or_else(|| "truncated file data".to_string())?;
                pos += data_len;
                TreeEntryKind::Regular {
                    is_executable: kind == KIND_REGULAR_EXEC,
                    data: slice.to_vec(),
                }
            }
            KIND_SYMLINK => {
                let target_bytes = read_len_bytes(bytes, &mut pos, MAX_PATH_BYTES).ok_or_else(|| "truncated symlink target".to_string())?;
                let target = std::str::from_utf8(target_bytes)
                    .map_err(|_| "non-UTF-8 symlink target".to_string())?
                    .to_string();
                validate_symlink_target(&rel_path, &target)?;
                TreeEntryKind::Symlink { target }
            }
            KIND_EMPTY_DIR => TreeEntryKind::EmptyDir,
            other => return Err(format!("unknown tree entry kind {other}")),
        };
        prev_path = Some(rel_path.clone());
        entries.push(TreeEntry {
            rel_path,
            kind: entry_kind,
        });
    }
    if pos != bytes.len() {
        return Err("trailing bytes in tree bundle".to_string());
    }
    check_no_prefix_collisions(&entries)?;
    Ok(entries)
}

pub fn should_exclude_out_dir_entry(rel_path: &str, is_dir: bool, keep_rel_paths: &BTreeSet<String>) -> bool {
    if !is_dir && keep_rel_paths.contains(rel_path) {
        return false;
    }
    if is_dir {
        return rel_path.split('/').any(|seg| seg == "CMakeFiles");
    }
    if rel_path.split('/').any(|seg| seg == "CMakeFiles") {
        return true;
    }
    let ext = Path::new(rel_path).extension().and_then(|e| e.to_str()).unwrap_or("");
    matches!(ext, "o" | "obj" | "d" | "dep" | "pdb")
}

fn is_rewritable_text(bytes: &[u8]) -> bool {
    if bytes.is_empty() || bytes.contains(&0) {
        return false;
    }
    if bytes.starts_with(b"!<arch>\n") || bytes.starts_with(b"\x7fELF") {
        return false;
    }
    std::str::from_utf8(bytes).is_ok()
}

fn out_dir_variants(out_dir: &Path) -> Vec<String> {
    let mut set = BTreeSet::new();
    let raw = out_dir.to_string_lossy().trim_end_matches('/').to_string();
    if !raw.is_empty() {
        set.insert(raw);
    }
    if let Ok(canon) = fs::canonicalize(out_dir) {
        let c = canon.to_string_lossy().trim_end_matches('/').to_string();
        if !c.is_empty() {
            set.insert(c);
        }
    }
    let mut list: Vec<String> = set.into_iter().collect();
    list.sort_by(|a, b| b.len().cmp(&a.len()).then_with(|| a.cmp(b)));
    list
}

pub fn rewrite_str_to_placeholder(text: &str, variants: &[String]) -> String {
    let mut out = text.to_string();
    for var in variants {
        let with_slash = format!("{var}/");
        if out.contains(&with_slash) {
            out = out.replace(&with_slash, OUT_DIR_PLACEHOLDER_SLASH);
        }
        if out.contains(var.as_str()) {
            out = out.replace(var.as_str(), OUT_DIR_PLACEHOLDER);
        }
    }
    out
}

pub fn restore_str_from_placeholder(text: &str, out_dir: &Path) -> String {
    if !text.contains(OUT_DIR_PLACEHOLDER) {
        return text.to_string();
    }
    let clean = out_dir.to_string_lossy().trim_end_matches('/').to_string();
    let with_slash = format!("{clean}/");
    text.replace(OUT_DIR_PLACEHOLDER_SLASH, &with_slash)
        .replace(OUT_DIR_PLACEHOLDER, &clean)
}

fn rewrite_bytes_to_placeholder(bytes: &[u8], variants: &[String]) -> Vec<u8> {
    if !is_rewritable_text(bytes) {
        return bytes.to_vec();
    }
    let Ok(text) = std::str::from_utf8(bytes) else {
        return bytes.to_vec();
    };
    if !variants.iter().any(|v| text.contains(v.as_str())) {
        return bytes.to_vec();
    }
    rewrite_str_to_placeholder(text, variants).into_bytes()
}

fn restore_bytes_from_placeholder(bytes: &[u8], out_dir: &Path) -> Vec<u8> {
    if !is_rewritable_text(bytes) {
        return bytes.to_vec();
    }
    let Ok(text) = std::str::from_utf8(bytes) else {
        return bytes.to_vec();
    };
    if !text.contains(OUT_DIR_PLACEHOLDER) {
        return bytes.to_vec();
    }
    restore_str_from_placeholder(text, out_dir).into_bytes()
}

fn normalize_relative_symlink(rel_path: &str, raw_target: &Path, root: &Path) -> Option<String> {
    let target_str = raw_target.to_str()?;
    let rel_target = if raw_target.is_relative() {
        target_str.to_string()
    } else if let Ok(stripped) = raw_target.strip_prefix(root) {
        let depth = Path::new(rel_path).parent().map_or(0, |p| p.components().count());
        let mut prefix = String::new();
        for _ in 0..depth {
            prefix.push_str("../");
        }
        format!("{prefix}{}", stripped.to_string_lossy())
    } else {
        return None;
    };
    let mut parts: Vec<&str> = Vec::new();
    for seg in rel_target.split('/') {
        if seg.is_empty() || seg == "." {
            continue;
        }
        if seg == ".." {
            if parts.last().is_some_and(|p| *p != "..") {
                parts.pop();
            } else {
                parts.push("..");
            }
        } else {
            parts.push(seg);
        }
    }
    let normalized = parts.join("/");
    validate_symlink_target(rel_path, &normalized).ok()?;
    Some(normalized)
}

fn collect_out_dir_entries(
    root: &Path,
    dir: &Path,
    rel_prefix: &str,
    keep_rel_paths: &BTreeSet<String>,
    variants: &[String],
    out: &mut Vec<TreeEntry>,
) -> Result<bool, String> {
    let read_dir = fs::read_dir(dir).map_err(|e| format!("read_dir {}: {e}", dir.display()))?;
    let mut names: Vec<(String, PathBuf)> = Vec::new();
    for entry in read_dir.flatten() {
        if let Some(name) = entry.file_name().to_str() {
            names.push((name.to_string(), entry.path()));
        }
    }
    names.sort_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
    let mut kept_any = false;
    for (name, path) in names {
        let rel = if rel_prefix.is_empty() {
            name.clone()
        } else {
            format!("{rel_prefix}/{name}")
        };
        let Ok(meta) = fs::symlink_metadata(&path) else {
            continue;
        };
        let ft = meta.file_type();
        if ft.is_dir() {
            if should_exclude_out_dir_entry(&rel, true, keep_rel_paths) {
                continue;
            }
            let child_had_entries = collect_out_dir_entries(root, &path, &rel, keep_rel_paths, variants, out)?;
            if !child_had_entries {
                out.push(TreeEntry {
                    rel_path: rel,
                    kind: TreeEntryKind::EmptyDir,
                });
            }
            kept_any = true;
        } else if ft.is_symlink() {
            if should_exclude_out_dir_entry(&rel, false, keep_rel_paths) {
                continue;
            }
            if let Ok(raw_target) = fs::read_link(&path)
                && let Some(target) = normalize_relative_symlink(&rel, &raw_target, root)
            {
                out.push(TreeEntry {
                    rel_path: rel,
                    kind: TreeEntryKind::Symlink { target },
                });
                kept_any = true;
            }
        } else if ft.is_file() {
            if should_exclude_out_dir_entry(&rel, false, keep_rel_paths) {
                continue;
            }
            let raw = fs::read(&path).map_err(|e| format!("read {}: {e}", path.display()))?;
            let rewritten = rewrite_bytes_to_placeholder(&raw, variants);
            #[cfg(unix)]
            let is_executable = (meta.permissions().mode() & 0o111) != 0;
            #[cfg(not(unix))]
            let is_executable = false;
            out.push(TreeEntry {
                rel_path: rel,
                kind: TreeEntryKind::Regular {
                    is_executable,
                    data: rewritten,
                },
            });
            kept_any = true;
        }
    }
    Ok(kept_any)
}

pub fn pack_out_dir(out_dir: &Path, keep_rel_paths: &BTreeSet<String>) -> Result<Vec<u8>, String> {
    let variants = out_dir_variants(out_dir);
    let mut entries = Vec::new();
    if out_dir.is_dir() {
        let _ = collect_out_dir_entries(out_dir, out_dir, "", keep_rel_paths, &variants, &mut entries)?;
    }
    encode_tree_bundle(&mut entries)
}

pub fn unpack_out_dir(bundle_bytes: &[u8], out_dir: &Path) -> Result<usize, String> {
    let entries = decode_tree_bundle(bundle_bytes)?;
    fs::create_dir_all(out_dir).map_err(|e| format!("create {}: {e}", out_dir.display()))?;
    let mut files = 0usize;
    for entry in entries {
        let dst = out_dir.join(&entry.rel_path);
        match entry.kind {
            TreeEntryKind::EmptyDir => {
                fs::create_dir_all(&dst).map_err(|e| format!("create dir {}: {e}", dst.display()))?;
            }
            TreeEntryKind::Regular { is_executable, data } => {
                let restored = restore_bytes_from_placeholder(&data, out_dir);
                let mode = if is_executable { 0o755 } else { 0o644 };
                write_file_atomic(&dst, &restored, mode).map_err(|e| format!("write {}: {e}", dst.display()))?;
                files += 1;
            }
            TreeEntryKind::Symlink { target } => {
                if let Some(parent) = dst.parent() {
                    fs::create_dir_all(parent).map_err(|e| format!("create dir {}: {e}", parent.display()))?;
                }
                let _ = fs::remove_file(&dst);
                #[cfg(unix)]
                symlink(&target, &dst).map_err(|e| format!("symlink {}: {e}", dst.display()))?;
                files += 1;
            }
        }
    }
    Ok(files)
}

fn referenced_out_dir_rel_paths(stdout: &str, out_dir: &Path) -> BTreeSet<String> {
    let mut keep = BTreeSet::new();
    let variants = out_dir_variants(out_dir);
    for line in stdout.lines() {
        for var in &variants {
            let prefix = format!("{var}/");
            let mut rest = line;
            while let Some(idx) = rest.find(&prefix) {
                let after = &rest[idx + prefix.len()..];
                let end = after
                    .find(|c: char| c.is_whitespace() || matches!(c, '"' | '\'' | '=' | ',' | ';'))
                    .unwrap_or(after.len());
                let cand = after[..end].trim_end_matches('/');
                if !cand.is_empty() && validate_rel_path(cand).is_ok() {
                    keep.insert(cand.to_string());
                }
                rest = &after[end..];
            }
        }
    }
    keep
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct WatchSpec {
    paths: Vec<String>,
    envs: Vec<String>,
}

fn normalize_watch_spec(manifest_dir: &Path, rerun_paths: &[PathBuf], rerun_envs: &[String]) -> WatchSpec {
    let mut paths: BTreeSet<String> = BTreeSet::new();
    let canon_manifest = fs::canonicalize(manifest_dir).ok();
    for p in rerun_paths {
        if let Ok(rel) = p.strip_prefix(manifest_dir) {
            let rel_s = rel.to_string_lossy().replace('\\', "/");
            if rel_s.is_empty() {
                paths.insert("rel:.".to_string());
            } else {
                paths.insert(format!("rel:{rel_s}"));
            }
        } else if let Some(cm) = &canon_manifest
            && let Ok(cp) = fs::canonicalize(p)
            && let Ok(rel) = cp.strip_prefix(cm)
        {
            let rel_s = rel.to_string_lossy().replace('\\', "/");
            if rel_s.is_empty() {
                paths.insert("rel:.".to_string());
            } else {
                paths.insert(format!("rel:{rel_s}"));
            }
        } else {
            paths.insert(format!("abs:{}", p.to_string_lossy()));
        }
    }
    if paths.is_empty() {
        paths.insert("rel:.".to_string());
    }
    let envs: BTreeSet<String> = rerun_envs.iter().cloned().collect();
    WatchSpec {
        paths: paths.into_iter().collect(),
        envs: envs.into_iter().collect(),
    }
}

fn hash_dir_deterministic(dir: &Path, rel_prefix: &str, hasher: &mut Sha256) {
    let Ok(read_dir) = fs::read_dir(dir) else {
        return;
    };
    let mut names: Vec<(String, PathBuf)> = Vec::new();
    for entry in read_dir.flatten() {
        if let Some(name) = entry.file_name().to_str() {
            if matches!(name, "target" | ".git") {
                continue;
            }
            names.push((name.to_string(), entry.path()));
        }
    }
    names.sort_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
    for (name, path) in names {
        let rel = if rel_prefix.is_empty() {
            name.clone()
        } else {
            format!("{rel_prefix}/{name}")
        };
        let Ok(meta) = fs::symlink_metadata(&path) else {
            continue;
        };
        let ft = meta.file_type();
        if ft.is_dir() {
            hasher.update(b"D");
            hasher.update(&(rel.len() as u32).to_le_bytes());
            hasher.update(rel.as_bytes());
            hash_dir_deterministic(&path, &rel, hasher);
        } else if ft.is_file() {
            hasher.update(b"F");
            hasher.update(&(rel.len() as u32).to_le_bytes());
            hasher.update(rel.as_bytes());
            if let Ok(bytes) = fs::read(&path) {
                let d = crate::sha256::digest(&bytes);
                hasher.update(&d.0);
            } else {
                hasher.update(b"ERR");
            }
        } else if ft.is_symlink() {
            hasher.update(b"L");
            hasher.update(&(rel.len() as u32).to_le_bytes());
            hasher.update(rel.as_bytes());
            if let Ok(t) = fs::read_link(&path) {
                let ts = t.to_string_lossy();
                hasher.update(&(ts.len() as u32).to_le_bytes());
                hasher.update(ts.as_bytes());
            }
        }
    }
}

fn compute_concrete_key(base_key: &str, manifest_dir: &Path, spec: &WatchSpec) -> String {
    let mut h = Sha256::new();
    h.update(b"nanorust-bs-concrete-v1\0");
    h.update(base_key.as_bytes());
    h.update(b"\0envs\0");
    h.update(&(spec.envs.len() as u32).to_le_bytes());
    for var in &spec.envs {
        h.update(&(var.len() as u32).to_le_bytes());
        h.update(var.as_bytes());
        match env::var_os(var) {
            Some(v) => {
                let vb = v.as_encoded_bytes();
                h.update(&[1]);
                h.update(&(vb.len() as u32).to_le_bytes());
                h.update(vb);
            }
            None => {
                h.update(&[0]);
            }
        }
    }
    h.update(b"\0paths\0");
    h.update(&(spec.paths.len() as u32).to_le_bytes());
    for entry in &spec.paths {
        h.update(&(entry.len() as u32).to_le_bytes());
        h.update(entry.as_bytes());
        let resolved = if let Some(rel) = entry.strip_prefix("rel:") {
            if rel == "." {
                manifest_dir.to_path_buf()
            } else {
                manifest_dir.join(rel)
            }
        } else if let Some(abs) = entry.strip_prefix("abs:") {
            PathBuf::from(abs)
        } else {
            manifest_dir.join(entry)
        };
        match fs::metadata(&resolved) {
            Err(_) => {
                h.update(&[0]);
            }
            Ok(meta) if meta.is_file() => {
                h.update(&[1]);
                if let Ok(bytes) = fs::read(&resolved) {
                    let d = crate::sha256::digest(&bytes);
                    h.update(&d.0);
                } else {
                    h.update(b"ERR");
                }
            }
            Ok(meta) if meta.is_dir() => {
                h.update(&[2]);
                hash_dir_deterministic(&resolved, "", &mut h);
            }
            Ok(_) => {
                h.update(&[3]);
            }
        }
    }
    h.finish().hex()
}

fn bs_manifest_path(store_root: &Path, base_key: &str) -> PathBuf {
    let prefix = if base_key.len() >= 2 { &base_key[..2] } else { "00" };
    store_root.join("build_cache").join("bs_manifest").join(prefix).join(base_key)
}

fn bs_result_path(store_root: &Path, concrete_key: &str) -> PathBuf {
    let prefix = if concrete_key.len() >= 2 { &concrete_key[..2] } else { "00" };
    store_root.join("build_cache").join("bs_result").join(prefix).join(concrete_key)
}

fn encode_manifest(specs: &[WatchSpec]) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(BS_MANIFEST_MAGIC);
    out.extend_from_slice(&(specs.len() as u32).to_le_bytes());
    for spec in specs {
        out.extend_from_slice(&(spec.paths.len() as u32).to_le_bytes());
        for p in &spec.paths {
            out.extend_from_slice(&(p.len() as u32).to_le_bytes());
            out.extend_from_slice(p.as_bytes());
        }
        out.extend_from_slice(&(spec.envs.len() as u32).to_le_bytes());
        for e in &spec.envs {
            out.extend_from_slice(&(e.len() as u32).to_le_bytes());
            out.extend_from_slice(e.as_bytes());
        }
    }
    out
}

fn decode_manifest(bytes: &[u8]) -> Option<Vec<WatchSpec>> {
    if bytes.len() < 12 || &bytes[..8] != BS_MANIFEST_MAGIC {
        return None;
    }
    let mut pos = 8usize;
    let count = read_u32_le(bytes, &mut pos)? as usize;
    if count > MAX_MANIFEST_VARIANTS {
        return None;
    }
    let mut specs = Vec::with_capacity(count);
    for _ in 0..count {
        let p_count = read_u32_le(bytes, &mut pos)? as usize;
        let mut paths = Vec::with_capacity(p_count);
        for _ in 0..p_count {
            let b = read_len_bytes(bytes, &mut pos, MAX_PATH_BYTES)?;
            paths.push(std::str::from_utf8(b).ok()?.to_string());
        }
        let e_count = read_u32_le(bytes, &mut pos)? as usize;
        let mut envs = Vec::with_capacity(e_count);
        for _ in 0..e_count {
            let b = read_len_bytes(bytes, &mut pos, MAX_PATH_BYTES)?;
            envs.push(std::str::from_utf8(b).ok()?.to_string());
        }
        specs.push(WatchSpec { paths, envs });
    }
    Some(specs)
}

fn encode_bs_result(bundle_digest: &Digest, bundle_bytes: u64, stdout_placeholder: &str) -> Vec<u8> {
    let mut out = Vec::with_capacity(8 + 32 + 8 + 4 + stdout_placeholder.len());
    out.extend_from_slice(BS_RESULT_MAGIC);
    out.extend_from_slice(&bundle_digest.0);
    out.extend_from_slice(&bundle_bytes.to_le_bytes());
    out.extend_from_slice(&(stdout_placeholder.len() as u32).to_le_bytes());
    out.extend_from_slice(stdout_placeholder.as_bytes());
    out
}

fn decode_bs_result(bytes: &[u8]) -> Option<(Digest, u64, String)> {
    if bytes.len() < 8 + 32 + 8 + 4 || &bytes[..8] != BS_RESULT_MAGIC {
        return None;
    }
    let mut digest_arr = [0u8; 32];
    digest_arr.copy_from_slice(&bytes[8..40]);
    let mut pos = 40usize;
    let bundle_bytes = read_u64_le(bytes, &mut pos)?;
    let stdout_bytes = read_len_bytes(bytes, &mut pos, 4 * 1024 * 1024)?;
    let stdout = std::str::from_utf8(stdout_bytes).ok()?.to_string();
    Some((Digest(digest_arr), bundle_bytes, stdout))
}

pub fn lookup_build_script(req: &BuildScriptCacheRequest<'_>) -> Option<BuildScriptCacheHit> {
    if !build_cache_enabled() {
        return None;
    }
    let manifest_bytes = fs::read(bs_manifest_path(req.store_root, req.base_key)).ok()?;
    let specs = decode_manifest(&manifest_bytes)?;
    for spec in specs {
        let concrete_key = compute_concrete_key(req.base_key, req.manifest_dir, &spec);
        let result_path = bs_result_path(req.store_root, &concrete_key);
        let Ok(result_bytes) = fs::read(&result_path) else {
            continue;
        };
        let Some((bundle_digest, bundle_bytes, stdout_placeholder)) = decode_bs_result(&result_bytes) else {
            continue;
        };
        let Ok(bundle_raw) = get_store_blob(req.store_root, &bundle_digest) else {
            continue;
        };
        let Ok(file_count) = unpack_out_dir(&bundle_raw, req.out_dir) else {
            continue;
        };
        if let Ok(file) = fs::File::open(&result_path) {
            let _ = file.set_modified(SystemTime::now());
        }
        let stdout = restore_str_from_placeholder(&stdout_placeholder, req.out_dir);
        return Some(BuildScriptCacheHit {
            stdout,
            file_count,
            bundle_bytes,
        });
    }
    None
}

pub fn store_build_script(
    req: &BuildScriptCacheRequest<'_>,
    stdout: &str,
    rerun_if_changed: &[PathBuf],
    rerun_if_env_changed: &[String],
) -> Result<(), String> {
    if !build_cache_enabled() {
        return Ok(());
    }
    let keep = referenced_out_dir_rel_paths(stdout, req.out_dir);
    let bundle_bytes = pack_out_dir(req.out_dir, &keep)?;
    let bundle_len = bundle_bytes.len() as u64;
    let bundle_digest = put_store_blob(req.store_root, &bundle_bytes)?;
    let variants = out_dir_variants(req.out_dir);
    let stdout_placeholder = rewrite_str_to_placeholder(stdout, &variants);
    let spec = normalize_watch_spec(req.manifest_dir, rerun_if_changed, rerun_if_env_changed);
    let concrete_key = compute_concrete_key(req.base_key, req.manifest_dir, &spec);
    let result_bytes = encode_bs_result(&bundle_digest, bundle_len, &stdout_placeholder);
    write_file_atomic(&bs_result_path(req.store_root, &concrete_key), &result_bytes, 0o644).map_err(|e| format!("write bs result: {e}"))?;

    let mpath = bs_manifest_path(req.store_root, req.base_key);
    let mut specs = fs::read(&mpath).ok().and_then(|b| decode_manifest(&b)).unwrap_or_default();
    specs.retain(|s| s != &spec);
    specs.insert(0, spec);
    if specs.len() > MAX_MANIFEST_VARIANTS {
        specs.truncate(MAX_MANIFEST_VARIANTS);
    }
    let encoded_manifest = encode_manifest(&specs);
    write_file_atomic(&mpath, &encoded_manifest, 0o644).map_err(|e| format!("write bs manifest: {e}"))?;
    Ok(())
}

const CC_SEPARATE_VALUE_FLAGS: &[&str] = &[
    "-I",
    "-isystem",
    "-iquote",
    "-idirafter",
    "-iprefix",
    "-iwithprefix",
    "-iwithprefixbefore",
    "-D",
    "-U",
    "-include",
    "-imacros",
    "-F",
    "-iframework",
    "-o",
    "-MF",
    "-MT",
    "-MQ",
    "-x",
    "-target",
    "--target",
    "-arch",
    "-Xclang",
    "-mllvm",
    "-param",
    "--param",
    "-G",
    "-B",
    "--sysroot",
    "-isysroot",
];

const CC_STRIPPED_VALUE_FLAGS: &[&str] = &[
    "-o",
    "-I",
    "-isystem",
    "-iquote",
    "-idirafter",
    "-iprefix",
    "-iwithprefixbefore",
    "-iwithprefix",
    "-D",
    "-U",
    "-include",
    "-imacros",
    "-F",
    "-iframework",
    "-MF",
    "-MT",
    "-MQ",
    "-isysroot",
];

const CC_POST_PREPROCESS_ENV: &[&str] = &[
    "COMPILER_PATH",
    "GCC_EXEC_PREFIX",
    "IPHONEOS_DEPLOYMENT_TARGET",
    "MACOSX_DEPLOYMENT_TARGET",
    "SDKROOT",
    "SOURCE_DATE_EPOCH",
];

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CcInvocation {
    pub input_path: PathBuf,
    pub output_path: PathBuf,
    pub language_mode: String,
    pub depfile_path: Option<PathBuf>,
    pub has_mt_or_mq: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CcClassification {
    Eligible(CcInvocation),
    PassThrough(&'static str),
}

fn is_rejected_cc_flag(arg: &str) -> bool {
    matches!(
        arg,
        "-E" | "-S"
            | "-M"
            | "-MM"
            | "-MG"
            | "-MP"
            | "-save-temps"
            | "--save-temps"
            | "-fsyntax-only"
            | "-emit-llvm"
            | "--analyze"
            | "-ftime-trace"
            | "-dumpmachine"
            | "-dumpversion"
            | "-v"
            | "--version"
            | "-wrapper"
            | "-dumpbase"
    ) || arg.starts_with("-fprofile-generate")
        || arg.starts_with("-fprofile-use")
        || arg.starts_with("-fprofile-instr-generate")
        || arg.starts_with("-fprofile-instr-use")
        || arg.starts_with("-print-")
}

fn parse_x_lang(lang: &str) -> Option<&'static str> {
    match lang {
        "c" => Some("c"),
        "c++" => Some("c++"),
        "objective-c" => Some("objective-c"),
        "objective-c++" => Some("objective-c++"),
        _ => None,
    }
}

pub fn classify_cc_args(args: &[String], is_cxx: bool) -> CcClassification {
    let mut saw_c = false;
    let mut output_path: Option<PathBuf> = None;
    let mut depfile_path: Option<PathBuf> = None;
    let mut has_md_or_mmd = false;
    let mut has_mt_or_mq = false;
    let mut explicit_lang: Option<&'static str> = None;
    let mut inputs: Vec<PathBuf> = Vec::new();

    let mut i = 0usize;
    while i < args.len() {
        let arg = args[i].as_str();
        if arg.starts_with('@') {
            return CcClassification::PassThrough("response file");
        }
        if arg == "-" || arg == "--" {
            return CcClassification::PassThrough("special arg");
        }
        if is_rejected_cc_flag(arg) {
            return CcClassification::PassThrough("rejected flag");
        }
        if arg == "-o" {
            let Some(val) = args.get(i + 1) else {
                return CcClassification::PassThrough("dangling -o");
            };
            if val == "-" || val == "/dev/null" || output_path.is_some() {
                return CcClassification::PassThrough("bad output");
            }
            output_path = Some(PathBuf::from(val));
            i += 2;
            continue;
        }
        if let Some(val) = arg.strip_prefix("-o")
            && !val.is_empty()
        {
            if val == "-" || val == "/dev/null" || output_path.is_some() {
                return CcClassification::PassThrough("bad output");
            }
            output_path = Some(PathBuf::from(val));
            i += 1;
            continue;
        }
        if arg == "-MF" {
            let Some(val) = args.get(i + 1) else {
                return CcClassification::PassThrough("dangling -MF");
            };
            depfile_path = Some(PathBuf::from(val));
            i += 2;
            continue;
        }
        if let Some(val) = arg.strip_prefix("-MF")
            && !val.is_empty()
        {
            depfile_path = Some(PathBuf::from(val));
            i += 1;
            continue;
        }
        if arg == "-MT" || arg == "-MQ" {
            if i + 1 >= args.len() {
                return CcClassification::PassThrough("dangling -MT");
            }
            has_mt_or_mq = true;
            i += 2;
            continue;
        }
        if (arg.starts_with("-MT") || arg.starts_with("-MQ")) && arg.len() > 3 {
            has_mt_or_mq = true;
            i += 1;
            continue;
        }
        if arg == "-MD" || arg == "-MMD" {
            has_md_or_mmd = true;
            i += 1;
            continue;
        }
        if arg == "-x" {
            let Some(lang) = args.get(i + 1).map(String::as_str) else {
                return CcClassification::PassThrough("dangling -x");
            };
            let Some(canon) = parse_x_lang(lang) else {
                return CcClassification::PassThrough("unsupported -x");
            };
            explicit_lang = Some(canon);
            i += 2;
            continue;
        }
        if let Some(lang) = arg.strip_prefix("-x")
            && !lang.is_empty()
        {
            let Some(canon) = parse_x_lang(lang) else {
                return CcClassification::PassThrough("unsupported -x");
            };
            explicit_lang = Some(canon);
            i += 1;
            continue;
        }
        if CC_SEPARATE_VALUE_FLAGS.contains(&arg) {
            if i + 1 >= args.len() {
                return CcClassification::PassThrough("dangling flag value");
            }
            i += 2;
            continue;
        }
        if arg == "-c" {
            saw_c = true;
            i += 1;
            continue;
        }
        if arg.starts_with('-') {
            i += 1;
            continue;
        }
        inputs.push(PathBuf::from(arg));
        i += 1;
    }

    if !saw_c {
        return CcClassification::PassThrough("missing -c");
    }
    let Some(output_path) = output_path else {
        return CcClassification::PassThrough("missing -o");
    };
    if inputs.len() != 1 {
        return CcClassification::PassThrough("not single input");
    }
    let input_path = inputs.remove(0);
    let ext = input_path.extension().and_then(|e| e.to_str()).unwrap_or("");
    if !matches!(ext, "c" | "cc" | "cpp" | "cxx" | "C" | "m" | "mm") {
        return CcClassification::PassThrough("non-C/C++ extension");
    }
    if input_path.file_stem().and_then(|s| s.to_str()).is_some_and(|s| s == "conftest") {
        return CcClassification::PassThrough("configure probe");
    }
    if has_md_or_mmd && depfile_path.is_none() {
        return CcClassification::PassThrough("-MD without -MF");
    }
    let language_mode = if let Some(lang) = explicit_lang {
        lang.to_string()
    } else if ext == "m" {
        if is_cxx { "objective-c++" } else { "objective-c" }.to_string()
    } else if ext == "mm" {
        "objective-c++".to_string()
    } else if is_cxx || ext != "c" {
        "c++".to_string()
    } else {
        "c".to_string()
    };

    CcClassification::Eligible(CcInvocation {
        input_path,
        output_path,
        language_mode,
        depfile_path,
        has_mt_or_mq,
    })
}

fn resolve_compiler_path(program: &str) -> PathBuf {
    let candidate = PathBuf::from(program);
    if candidate.components().count() > 1 {
        return candidate;
    }
    if let Some(path_env) = env::var_os("PATH") {
        for dir in env::split_paths(&path_env) {
            let full = dir.join(program);
            if full.is_file() {
                return full;
            }
        }
    }
    candidate
}

fn probe_compiler_identity(real_cc: &str, store_root: &Path, lang: &str) -> Option<String> {
    let resolved = resolve_compiler_path(real_cc);
    let canon = fs::canonicalize(&resolved).unwrap_or(resolved);
    let meta = fs::metadata(&canon).ok()?;
    let mtime_ns = meta
        .modified()
        .ok()
        .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
        .map_or(0u128, |d| d.as_nanos());
    let probe_input = format!("{}|{}|{}|{}", canon.display(), lang, mtime_ns, meta.len());
    let probe_key = crate::sha256::digest(probe_input.as_bytes()).hex();
    let cache_path = store_root.join("build_cache").join("cc_probes").join(&probe_key);
    if let Ok(cached) = fs::read_to_string(&cache_path)
        && !cached.is_empty()
    {
        return Some(cached);
    }
    let ver = Command::new(real_cc).arg("--version").stdin(Stdio::null()).output().ok()?;
    let mach = Command::new(real_cc).arg("-dumpmachine").stdin(Stdio::null()).output().ok();
    let mut id_hasher = Sha256::new();
    id_hasher.update(b"cc-id-v1\0");
    id_hasher.update(&ver.stdout);
    id_hasher.update(&ver.stderr);
    if let Some(m) = mach {
        id_hasher.update(b"\0");
        id_hasher.update(&m.stdout);
    }
    let identity = id_hasher.finish().hex();
    let _ = write_file_atomic(&cache_path, identity.as_bytes(), 0o644);
    Some(identity)
}

fn build_preprocess_args(args: &[String], inv: &CcInvocation, with_date_time_warn: bool) -> Vec<String> {
    let mut out = Vec::with_capacity(args.len() + 4);
    let mut i = 0usize;
    while i < args.len() {
        let arg = args[i].as_str();
        if arg == "-c" {
            i += 1;
            continue;
        }
        if arg == "-o" {
            i += 2;
            continue;
        }
        if arg.starts_with("-o") && arg.len() > 2 {
            i += 1;
            continue;
        }
        out.push(args[i].clone());
        i += 1;
    }
    out.push("-E".to_string());
    if with_date_time_warn {
        out.push("-Wdate-time".to_string());
    }
    if inv.depfile_path.is_some() && !inv.has_mt_or_mq {
        out.push("-MT".to_string());
        out.push(inv.output_path.to_string_lossy().into_owned());
    }
    out
}

fn normalize_cc_flags(args: &[String], input_path: &Path, path_pairs: &[(String, &str)]) -> Vec<String> {
    let input_str = input_path.to_string_lossy();
    let mut normalized = Vec::new();
    let mut i = 0usize;
    while i < args.len() {
        let arg = args[i].as_str();
        if arg == input_str.as_ref() || arg == "-c" || arg == "-MD" || arg == "-MMD" {
            i += 1;
            continue;
        }
        if CC_STRIPPED_VALUE_FLAGS.contains(&arg) {
            i += 2;
            continue;
        }
        if CC_STRIPPED_VALUE_FLAGS.iter().any(|p| arg.starts_with(p) && arg.len() > p.len()) {
            i += 1;
            continue;
        }
        let mut item = arg.to_string();
        for (prefix, placeholder) in path_pairs {
            if !prefix.is_empty() && item.contains(prefix.as_str()) {
                item = item.replace(prefix.as_str(), placeholder);
            }
        }
        normalized.push(item);
        i += 1;
    }
    normalized
}

fn normalize_preprocessed_linemarkers(raw: &[u8], path_pairs: &[(String, &str)]) -> Vec<u8> {
    let mut out = Vec::with_capacity(raw.len());
    for line in raw.split_inclusive(|&b| b == b'\n') {
        if line.starts_with(b"# ")
            && let Ok(text) = std::str::from_utf8(line)
        {
            let mut rewritten = text.to_string();
            for (prefix, placeholder) in path_pairs {
                if !prefix.is_empty() && rewritten.contains(prefix.as_str()) {
                    rewritten = rewritten.replace(prefix.as_str(), placeholder);
                }
            }
            out.extend_from_slice(rewritten.as_bytes());
        } else {
            out.extend_from_slice(line);
        }
    }
    out
}

fn cc_entry_path(store_root: &Path, key: &str) -> PathBuf {
    let prefix = if key.len() >= 2 { &key[..2] } else { "00" };
    store_root.join("build_cache").join("cc").join(prefix).join(key)
}

fn encode_cc_entry(obj_digest: &Digest, stderr: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(8 + 32 + 4 + stderr.len());
    out.extend_from_slice(CC_ENTRY_MAGIC);
    out.extend_from_slice(&obj_digest.0);
    out.extend_from_slice(&(stderr.len() as u32).to_le_bytes());
    out.extend_from_slice(stderr);
    out
}

fn decode_cc_entry(bytes: &[u8]) -> Option<(Digest, Vec<u8>)> {
    if bytes.len() < 8 + 32 + 4 || &bytes[..8] != CC_ENTRY_MAGIC {
        return None;
    }
    let mut arr = [0u8; 32];
    arr.copy_from_slice(&bytes[8..40]);
    let mut pos = 40usize;
    let stderr = read_len_bytes(bytes, &mut pos, 1024 * 1024)?;
    Some((Digest(arr), stderr.to_vec()))
}

fn passthrough_cc(real_cc: &str, args: &[String]) -> i32 {
    match Command::new(real_cc).args(args).status() {
        Ok(status) => status.code().unwrap_or(1),
        Err(err) => {
            eprintln!("nanorust cc-wrap: cannot run {real_cc}: {err}");
            1
        }
    }
}

pub fn run_cc_wrap(real_cc: &str, args: &[String], store_root: &Path) -> i32 {
    if env::var("NANORUST_CC_WRAP").is_ok_and(|v| v.trim() == "0") {
        return passthrough_cc(real_cc, args);
    }
    let is_cxx = real_cc.ends_with("++") || real_cc.ends_with("cxx");
    let inv = match classify_cc_args(args, is_cxx) {
        CcClassification::Eligible(inv) => inv,
        CcClassification::PassThrough(_) => return passthrough_cc(real_cc, args),
    };
    let Some(compiler_id) = probe_compiler_identity(real_cc, store_root, &inv.language_mode) else {
        return passthrough_cc(real_cc, args);
    };
    let pp_args = build_preprocess_args(args, &inv, true);
    let pp_out = match Command::new(real_cc).args(&pp_args).stdin(Stdio::null()).output() {
        Ok(out) if out.status.success() => out,
        _ => {
            let fallback_pp = build_preprocess_args(args, &inv, false);
            match Command::new(real_cc).args(&fallback_pp).stdin(Stdio::null()).output() {
                Ok(out) if out.status.success() => out,
                _ => return passthrough_cc(real_cc, args),
            }
        }
    };
    let pp_stderr = String::from_utf8_lossy(&pp_out.stderr);
    if pp_stderr.contains("__DATE__") || pp_stderr.contains("__TIME__") || pp_stderr.contains("-Wdate-time") {
        return passthrough_cc(real_cc, args);
    }

    let mut path_pairs: Vec<(String, &str)> = Vec::new();
    if let Ok(out_dir) = env::var("OUT_DIR")
        && !out_dir.is_empty()
    {
        for v in out_dir_variants(Path::new(&out_dir)) {
            path_pairs.push((v, OUT_DIR_PLACEHOLDER));
        }
    }
    if let Ok(cwd) = env::current_dir() {
        for v in out_dir_variants(&cwd) {
            path_pairs.push((v, CWD_PLACEHOLDER));
        }
    }
    path_pairs.sort_by(|a, b| b.0.len().cmp(&a.0.len()).then_with(|| a.0.cmp(&b.0)));

    let norm_flags = normalize_cc_flags(args, &inv.input_path, &path_pairs);
    let norm_pp = normalize_preprocessed_linemarkers(&pp_out.stdout, &path_pairs);

    let mut kh = Sha256::new();
    kh.update(b"nanorust-cc-wrap-v1\0");
    kh.update(compiler_id.as_bytes());
    kh.update(b"\0");
    kh.update(inv.language_mode.as_bytes());
    kh.update(b"\0flags\0");
    kh.update(&(norm_flags.len() as u32).to_le_bytes());
    for f in &norm_flags {
        kh.update(&(f.len() as u32).to_le_bytes());
        kh.update(f.as_bytes());
    }
    kh.update(b"\0env\0");
    for var in CC_POST_PREPROCESS_ENV {
        kh.update(var.as_bytes());
        match env::var(var) {
            Ok(v) => {
                kh.update(&[1]);
                kh.update(&(v.len() as u32).to_le_bytes());
                kh.update(v.as_bytes());
            }
            Err(_) => {
                kh.update(&[0]);
            }
        }
    }
    kh.update(b"\0pp\0");
    kh.update(&norm_pp);
    let key = kh.finish().hex();
    let entry_path = cc_entry_path(store_root, &key);

    if let Ok(entry_bytes) = fs::read(&entry_path)
        && let Some((obj_digest, cached_stderr)) = decode_cc_entry(&entry_bytes)
        && let Ok(obj_bytes) = get_store_blob(store_root, &obj_digest)
        && write_file_atomic(&inv.output_path, &obj_bytes, 0o644).is_ok()
    {
        if !cached_stderr.is_empty() {
            let _ = io::stderr().write_all(&cached_stderr);
        }
        if env::var("NANORUST_DEBUG").is_ok_and(|v| v == "1") {
            eprintln!(
                "nanorust cc-wrap: hit {} -> {}",
                inv.input_path.display(),
                inv.output_path.display()
            );
        }
        return 0;
    }

    let compiled = match Command::new(real_cc).args(args).stdin(Stdio::null()).output() {
        Ok(out) => out,
        Err(err) => {
            eprintln!("nanorust cc-wrap: cannot run {real_cc}: {err}");
            return 1;
        }
    };
    if !compiled.stdout.is_empty() {
        let _ = io::stdout().write_all(&compiled.stdout);
    }
    if !compiled.stderr.is_empty() {
        let _ = io::stderr().write_all(&compiled.stderr);
    }
    if !compiled.status.success() {
        return compiled.status.code().unwrap_or(1);
    }
    if let Ok(obj_bytes) = fs::read(&inv.output_path)
        && let Ok(obj_digest) = put_store_blob(store_root, &obj_bytes)
    {
        let encoded = encode_cc_entry(&obj_digest, &compiled.stderr);
        let _ = write_file_atomic(&entry_path, &encoded, 0o644);
    }
    if env::var("NANORUST_DEBUG").is_ok_and(|v| v == "1") {
        eprintln!(
            "nanorust cc-wrap: miss {} -> {}",
            inv.input_path.display(),
            inv.output_path.display()
        );
    }
    0
}

pub fn store_root_from_env() -> PathBuf {
    if let Some(store) = env::var_os("NANORUST_STORE").filter(|v| !v.is_empty()) {
        return PathBuf::from(store);
    }
    let home = env::var_os("NANORUST_HOME")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            env::var_os("HOME")
                .map(PathBuf::from)
                .unwrap_or_else(|| PathBuf::from("/"))
                .join(".nanorust")
        });
    home.join("store")
}

pub fn run_cc_wrap_cli(args: &[String]) -> i32 {
    let Some((real_cc, rest)) = args.split_first() else {
        eprintln!("usage: nanorust cc-wrap <real-cc> <args...>");
        return 2;
    };
    let store_root = store_root_from_env();
    run_cc_wrap(real_cc, rest, &store_root)
}

pub fn ensure_cc_wrap_shim(home: &Path, is_cxx: bool) -> Option<PathBuf> {
    let exe = env::current_exe().ok()?;
    let bin_dir = home.join("bin");
    fs::create_dir_all(&bin_dir).ok()?;
    let name = if is_cxx { "nanorust-cxx-wrap" } else { "nanorust-cc-wrap" };
    let link_path = bin_dir.join(name);
    if fs::read_link(&link_path).ok().as_deref() == Some(exe.as_path()) {
        return Some(link_path);
    }
    let _ = fs::remove_file(&link_path);
    #[cfg(unix)]
    symlink(&exe, &link_path).ok()?;
    Some(link_path)
}

fn walk_count_and_bytes(dir: &Path) -> (usize, u64) {
    let mut count = 0usize;
    let mut bytes = 0u64;
    let mut stack = vec![dir.to_path_buf()];
    while let Some(cur) = stack.pop() {
        let Ok(rd) = fs::read_dir(&cur) else {
            continue;
        };
        for entry in rd.flatten() {
            let Ok(meta) = entry.metadata() else {
                continue;
            };
            if meta.is_dir() {
                stack.push(entry.path());
            } else if meta.is_file() {
                count += 1;
                bytes = bytes.saturating_add(meta.len());
            }
        }
    }
    (count, bytes)
}

pub fn collect_stats(store_root: &Path, home: &Path) -> BuildCacheStats {
    let bc = store_root.join("build_cache");
    let (bs_entries, bs_bytes) = walk_count_and_bytes(&bc.join("bs_result"));
    let (cc_entries, cc_bytes) = walk_count_and_bytes(&bc.join("cc"));
    let (_, manifest_bytes) = walk_count_and_bytes(&bc.join("bs_manifest"));
    let (_, probe_bytes) = walk_count_and_bytes(&bc.join("cc_probes"));
    let history = crate::trace::CrateTimeHistory::load(&home.join("crate_times.json"));
    BuildCacheStats {
        bs_entries,
        cc_entries,
        total_bytes: bs_bytes
            .saturating_add(cc_bytes)
            .saturating_add(manifest_bytes)
            .saturating_add(probe_bytes),
        crate_times_entries: history.len(),
    }
}

pub fn hash_file_digest(path: &Path) -> io::Result<Digest> {
    let mut file = fs::File::open(path)?;
    let mut hasher = Sha256::new();
    let mut buf = [0u8; 64 * 1024];
    loop {
        let n = file.read(&mut buf)?;
        if n == 0 {
            break;
        }
        hasher.update(&buf[..n]);
    }
    Ok(hasher.finish())
}

pub fn collect_sibling_rs_digests(bs_path: &Path) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    let Some(parent) = bs_path.parent() else {
        return out;
    };
    let build_sub = parent.join("build");
    if build_sub.is_dir() {
        let mut stack = vec![build_sub];
        while let Some(cur) = stack.pop() {
            let Ok(rd) = fs::read_dir(&cur) else {
                continue;
            };
            for entry in rd.flatten() {
                let p = entry.path();
                if p.is_dir() {
                    stack.push(p);
                } else if p.extension().and_then(|e| e.to_str()) == Some("rs")
                    && let Ok(rel) = p.strip_prefix(parent)
                    && let Ok(d) = hash_file_digest(&p)
                {
                    out.insert(rel.to_string_lossy().replace('\\', "/"), d.hex());
                }
            }
        }
    }
    out
}
