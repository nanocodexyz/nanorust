use crate::direct::{Unit, Units};
use nanorust_front::collect::SourceFile;
use nanorust_front::import::map_file;
use nanorust_front::patch;
use nanorust_front::splice::{DiskSources, Target, compile_bodies, compile_bodies_with_upstream, splice_crate_with_upstream};
use nanorust_ir::Signature;
use nanorust_syntax::Edition;
use nanorust_syntax::crate_table;
use nanorust_syntax::identity::Change;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::{Instant, SystemTime};

pub const EXPORT_DIRECTORY: &str = "nanorust-export";
pub const SESSION_RECORD: &str = "nanorust-export.bin";
pub const PANICS_FILE: &str = "nanorust-panics.txt";
pub const SYNTAX_TABLE: &str = "nanorust-syntax.bin";
const SHARD_EXTENSION: &str = "nrm";
pub const REASONS_SHOWN_MAX: usize = 8;

pub fn enabled() -> bool {
    std::env::var("NANORUST_FASTPATH").map_or(true, |value| value != "0")
}

fn strict_mode() -> bool {
    std::env::var("NANORUST_STRICT_FASTPATH").is_ok_and(|value| value == "1")
}

struct StageTrace {
    crate_name: String,
    session_us: u128,
    diff_us: u128,
    targets_us: u128,
    nrx_us: u128,
    compile_us: u128,
    obj_us: u128,
    patch_us: u128,
}

impl StageTrace {
    fn new(crate_name: &str) -> Self {
        Self {
            crate_name: crate_name.to_string(),
            session_us: 0,
            diff_us: 0,
            targets_us: 0,
            nrx_us: 0,
            compile_us: 0,
            obj_us: 0,
            patch_us: 0,
        }
    }

    fn emit(&self, total_us: u128) {
        eprintln!(
            "nanorust-fastpath: stages crate={} session={}us diff={}us targets={}us nrx={}us compile={}us obj={}us patch={}us total={}us",
            self.crate_name,
            self.session_us,
            self.diff_us,
            self.targets_us,
            self.nrx_us,
            self.compile_us,
            self.obj_us,
            self.patch_us,
            total_us
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn refuse_body_edit(
    strict: bool,
    trace: bool,
    stages: &StageTrace,
    start: Instant,
    crate_name: &str,
    target_desc: &str,
    changes: &[String],
    only: &HashSet<String>,
    reason: &str,
) {
    let mut fns: Vec<&str> = only.iter().map(String::as_str).collect();
    fns.sort_unstable();
    if trace {
        stages.emit(start.elapsed().as_micros());
        eprintln!("nanorust-fastpath: refused crate={crate_name} target={target_desc} files={changes:?} fns={fns:?} reason={reason}");
    }
    if strict {
        panic!(
            "NANORUST_STRICT_FASTPATH: refused live-patch: crate={crate_name} target={target_desc} files={changes:?} fns={fns:?} reason={reason}"
        );
    }
}

fn floor_char_boundary(s: &str, mut idx: usize) -> usize {
    if idx >= s.len() {
        return s.len();
    }
    while idx > 0 && !s.is_char_boundary(idx) {
        idx -= 1;
    }
    idx
}

fn ceil_char_boundary(s: &str, mut idx: usize) -> usize {
    if idx >= s.len() {
        return s.len();
    }
    while idx < s.len() && !s.is_char_boundary(idx) {
        idx += 1;
    }
    idx
}

fn attr_matching_close(src: &nanorust_front::syn::Src<'_>, open: u32, limit: u32) -> Option<u32> {
    let mut depth = 0u32;
    for tok in open..limit {
        let k = src.tok(tok);
        if k.is_open() {
            depth += 1;
        } else if k.is_close() {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                return Some(tok);
            }
        }
    }
    None
}

fn eval_cfg_pred(src: &nanorust_front::syn::Src<'_>, at: u32, end: u32, cfg: &[(String, Option<String>)]) -> Option<(bool, u32)> {
    use nanorust_syntax::T;
    if at >= end {
        return None;
    }
    let kind = src.tok(at);
    if kind == T::KwTrue {
        return Some((true, at + 1));
    }
    if kind == T::KwFalse {
        return Some((false, at + 1));
    }
    if kind != T::Ident {
        return None;
    }
    let name = src.text(at);
    let next = at + 1;
    if next < end && src.tok(next) == T::OpenParen && matches!(name, "all" | "any" | "not") {
        let close = attr_matching_close(src, next, end)?;
        let mut values = Vec::new();
        let mut inner = next + 1;
        while inner < close {
            let (value, after) = eval_cfg_pred(src, inner, close, cfg)?;
            values.push(value);
            inner = after;
            if inner < close && src.tok(inner) == T::Comma {
                inner += 1;
            }
        }
        let value = match name {
            "all" => values.iter().all(|value| *value),
            "any" => values.iter().any(|value| *value),
            _ => !*values.first()?,
        };
        return Some((value, close + 1));
    }
    if next + 1 < end && src.tok(next) == T::Eq {
        let raw = src.text(next + 1);
        let unescaped = nanorust_syntax::builtin::unescape(raw);
        let literal = unescaped.as_deref().unwrap_or_else(|| raw.trim_matches('"'));
        let value = cfg.iter().any(|(key, value)| key == name && value.as_deref() == Some(literal));
        return Some((value, next + 2));
    }
    Some((cfg.iter().any(|(key, value)| key == name && value.is_none()), next))
}

fn cfg_attr_list_off(src: &nanorust_front::syn::Src<'_>, lo: u32, hi: u32, cfg: &[(String, Option<String>)], depth: u8) -> bool {
    use nanorust_syntax::T;
    if depth >= 8 || lo >= hi {
        return false;
    }
    let Some((cond_val, mut pos)) = eval_cfg_pred(src, lo, hi, cfg) else {
        return false;
    };
    if !cond_val {
        return false;
    }
    while pos < hi {
        if src.tok(pos) == T::Comma {
            pos += 1;
            continue;
        }
        let item_start = pos;
        let mut paren_depth = 0u32;
        while pos < hi {
            let k = src.tok(pos);
            if k.is_open() {
                paren_depth += 1;
            } else if k.is_close() {
                paren_depth = paren_depth.saturating_sub(1);
            } else if paren_depth == 0 && k == T::Comma {
                break;
            }
            pos += 1;
        }
        let item_end = pos;
        if item_start < item_end && src.tok(item_start) == T::Ident {
            let attr_name = src.text(item_start);
            if item_start + 1 < item_end
                && src.tok(item_start + 1) == T::OpenParen
                && let Some(close) = attr_matching_close(src, item_start + 1, item_end)
            {
                if attr_name == "cfg" {
                    if let Some((v, _)) = eval_cfg_pred(src, item_start + 2, close, cfg)
                        && !v
                    {
                        return true;
                    }
                } else if attr_name == "cfg_attr" && cfg_attr_list_off(src, item_start + 2, close, cfg, depth + 1) {
                    return true;
                }
            }
        }
    }
    false
}

fn item_cfg_off(src: &nanorust_front::syn::Src<'_>, cfg: &[(String, Option<String>)], node: u32) -> bool {
    use nanorust_syntax::{N, T};
    if nanorust_front::collect::cfg_off(src, Some(cfg), node) {
        return true;
    }
    for child in src.children(node) {
        if src.kind(child) != N::Attr {
            continue;
        }
        let lo = src.lo(child);
        let hi = src.hi(child);
        let Some(at) = (lo..hi).find(|token| src.tok(*token) == T::Ident) else {
            continue;
        };
        if at + 1 >= hi || src.tok(at + 1) != T::OpenParen {
            continue;
        }
        let Some(close) = attr_matching_close(src, at + 1, hi) else {
            continue;
        };
        let name = src.text(at);
        if name == "cfg" {
            if let Some((v, _)) = eval_cfg_pred(src, at + 2, close, cfg)
                && !v
            {
                return true;
            }
        } else if name == "cfg_attr" && cfg_attr_list_off(src, at + 2, close, cfg, 0) {
            return true;
        }
    }
    false
}

pub fn export_directory(target: &str) -> PathBuf {
    Path::new(target).join(EXPORT_DIRECTORY)
}

pub struct DryRun {
    pub accepted: usize,
    pub refused: usize,
    pub changed: usize,
    pub changed_refused: Vec<String>,
    pub millis: u128,
}

pub struct LivePatchReport {
    pub units: usize,
    pub symbols: usize,
    pub bytes: usize,
    pub elapsed_ms: f64,
    pub patched_paths: Vec<PathBuf>,
}

fn panics(session: &Path) -> HashMap<String, (String, Signature)> {
    let path = session.join(PANICS_FILE);
    let Ok(text) = fs::read_to_string(&path) else {
        return HashMap::new();
    };
    let mut table = HashMap::new();
    for line in text.lines() {
        let mut parts = line.splitn(3, '\t');
        let (Some(name), Some(symbol), Some(sig)) = (parts.next(), parts.next(), parts.next()) else {
            return HashMap::new();
        };
        let Some(sig) = nanorust_front::import::parse_sig(sig) else {
            return HashMap::new();
        };
        table.insert(name.to_string(), (symbol.to_string(), sig));
    }
    table
}

pub fn latest_session(incremental: &Path, crate_name: &str) -> Option<PathBuf> {
    latest_session_for(incremental, crate_name, None)
}

struct IncDirCache {
    dirs: HashMap<PathBuf, HashMap<String, Vec<PathBuf>>>,
    sessions: HashMap<(PathBuf, String), Option<PathBuf>>,
}

impl IncDirCache {
    fn new() -> IncDirCache {
        IncDirCache {
            dirs: HashMap::new(),
            sessions: HashMap::new(),
        }
    }
}

fn cached_inc_dirs<'a>(cache: &'a mut IncDirCache, incremental: &Path) -> &'a HashMap<String, Vec<PathBuf>> {
    cache.dirs.entry(incremental.to_path_buf()).or_insert_with(|| {
        let mut map: HashMap<String, Vec<PathBuf>> = HashMap::new();
        if let Ok(entries) = fs::read_dir(incremental) {
            for entry in entries.flatten() {
                let name = entry.file_name();
                let s = name.to_string_lossy();
                if let Some((prefix, _)) = s.rsplit_once('-') {
                    map.entry(prefix.to_string()).or_default().push(entry.path());
                }
            }
        }
        for list in map.values_mut() {
            list.sort();
        }
        map
    })
}

fn strip_ws_alias(path: &str) -> Option<&str> {
    let (_, rest) = path.split_once("/links/")?;
    let (tag, tail) = rest.split_once('/')?;
    if tag.len() == crate::store::WS_ALIAS_HEX && tag.bytes().all(|b| b.is_ascii_hexdigit()) {
        Some(tail)
    } else {
        None
    }
}

fn path_matches_root(syn_root: &str, want: &str) -> bool {
    if syn_root == want {
        return true;
    }
    if strip_ws_alias(syn_root).is_some_and(|tail| want.ends_with(tail)) {
        return true;
    }
    if !syn_root.starts_with('/')
        && want.ends_with(syn_root)
        && want.as_bytes().get(want.len().saturating_sub(syn_root.len() + 1)) == Some(&b'/')
    {
        return true;
    }
    if !want.starts_with('/')
        && syn_root.ends_with(want)
        && syn_root.as_bytes().get(syn_root.len().saturating_sub(want.len() + 1)) == Some(&b'/')
    {
        return true;
    }
    false
}

fn find_latest_session(crate_dirs: &[PathBuf], norm_root: Option<&str>) -> Option<PathBuf> {
    let mut candidates: Vec<(SystemTime, PathBuf)> = Vec::new();
    for crate_dir in crate_dirs {
        let Ok(sessions) = fs::read_dir(crate_dir) else { continue };
        for session in sessions.flatten() {
            let dir = session.path();
            let record = dir.join(SESSION_RECORD);
            let Ok(meta) = fs::metadata(&record) else { continue };
            let modified = meta.modified().unwrap_or(SystemTime::UNIX_EPOCH);
            candidates.push((modified, dir));
        }
    }
    if candidates.len() <= 1 || norm_root.is_none() {
        return candidates.into_iter().max_by_key(|(time, _)| *time).map(|(_, dir)| dir);
    }
    let want = norm_root.expect("checked above");
    let mut best_match: Option<(SystemTime, PathBuf)> = None;
    let mut best_any: Option<(SystemTime, PathBuf)> = None;
    for (modified, dir) in candidates {
        if let Some(syn_bytes) = map_file(&dir.join(SYNTAX_TABLE))
            && let Ok(syn_rec) = crate_table::Record::parse(syn_bytes)
        {
            let syn_root = syn_rec.root();
            if path_matches_root(syn_root, want) && best_match.as_ref().is_none_or(|(best_time, _)| modified > *best_time) {
                best_match = Some((modified, dir.clone()));
            }
        }
        if best_any.as_ref().is_none_or(|(best_time, _)| modified > *best_time) {
            best_any = Some((modified, dir));
        }
    }
    best_match.or(best_any).map(|(_, dir)| dir)
}

fn latest_session_for(incremental: &Path, crate_name: &str, root_file: Option<&str>) -> Option<PathBuf> {
    let mut cache = IncDirCache::new();
    latest_session_cached(&mut cache, incremental, crate_name, root_file)
}

fn latest_session_cached(cache: &mut IncDirCache, incremental: &Path, crate_name: &str, root_file: Option<&str>) -> Option<PathBuf> {
    if root_file.is_none()
        && let Some(cached) = cache.sessions.get(&(incremental.to_path_buf(), crate_name.to_string()))
    {
        return cached.clone();
    }
    let norm_root = root_file.map(crate_table::normalize);
    let found = cached_inc_dirs(cache, incremental)
        .get(crate_name)
        .and_then(|dirs| find_latest_session(dirs, norm_root.as_deref()));
    if root_file.is_none() {
        cache
            .sessions
            .insert((incremental.to_path_buf(), crate_name.to_string()), found.clone());
    }
    found
}

fn resolve_path(path: &str, cwd: &str) -> String {
    let p = Path::new(path);
    if p.is_absolute() {
        path.to_string()
    } else {
        Path::new(cwd).join(p).to_string_lossy().into_owned()
    }
}

fn last_segment(key: &str) -> &str {
    key.rsplit("::").next().unwrap_or("")
}

fn flag_values<'a>(args: &'a [String], name: &str) -> Vec<&'a str> {
    let mut out = Vec::new();
    let prefix = format!("{name}=");
    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        if arg == name {
            if let Some(next) = args.get(i + 1) {
                out.push(next.as_str());
                i += 2;
                continue;
            }
        } else if let Some(rest) = arg.strip_prefix(&prefix) {
            out.push(rest);
        }
        i += 1;
    }
    out
}

fn codegen_values<'a>(args: &'a [String], key: &str) -> Vec<&'a str> {
    let mut out = Vec::new();
    let prefix = format!("{key}=");
    let full_prefix = format!("-C{key}=");
    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        if arg == "-C" {
            if let Some(next) = args.get(i + 1) {
                if let Some(val) = next.strip_prefix(&prefix) {
                    out.push(val);
                } else if next == key {
                    out.push("");
                }
                i += 2;
                continue;
            }
        } else if let Some(rest) = arg.strip_prefix(&full_prefix) {
            out.push(rest);
        }
        i += 1;
    }
    out
}

fn is_optimized(args: &[String]) -> bool {
    codegen_values(args, "opt-level")
        .into_iter()
        .any(|val| !val.is_empty() && val != "0")
}

fn is_test_build(args: &[String]) -> bool {
    args.iter().any(|arg| arg == "--test")
}

fn crate_types(args: &[String]) -> Vec<String> {
    let mut out = Vec::new();
    for value in flag_values(args, "--crate-type") {
        for part in value.split(',') {
            if !part.is_empty() {
                out.push(part.to_string());
            }
        }
    }
    if out.is_empty() {
        out.push("bin".to_string());
    }
    out
}

fn cfg_from_args(args: &[String]) -> Vec<(String, Option<String>)> {
    let mut out: Vec<(String, Option<String>)> = vec![
        ("unix".to_string(), None),
        ("target_family".to_string(), Some("unix".to_string())),
        ("target_os".to_string(), Some("linux".to_string())),
        ("target_env".to_string(), Some("gnu".to_string())),
        ("target_pointer_width".to_string(), Some("64".to_string())),
        ("target_endian".to_string(), Some("little".to_string())),
        (
            "target_arch".to_string(),
            Some(if cfg!(target_arch = "aarch64") {
                "aarch64".to_string()
            } else {
                "x86_64".to_string()
            }),
        ),
    ];
    let debug_off = codegen_values(args, "debug-assertions")
        .into_iter()
        .any(|v| matches!(v, "no" | "n" | "off" | "false" | "0"));
    if !debug_off {
        out.push(("debug_assertions".to_string(), None));
    }
    if is_test_build(args) {
        out.push(("test".to_string(), None));
    }
    for entry in flag_values(args, "--cfg") {
        if let Some((key, val)) = entry.split_once('=') {
            let trimmed = val.trim_matches('"').to_string();
            out.push((key.to_string(), Some(trimmed)));
        } else {
            out.push((entry.to_string(), None));
        }
    }
    out
}

fn overflow_checks_from_args(args: &[String]) -> bool {
    let off = codegen_values(args, "overflow-checks")
        .into_iter()
        .any(|v| matches!(v, "no" | "n" | "off" | "false" | "0"));
    let debug_off = codegen_values(args, "debug-assertions")
        .into_iter()
        .any(|v| matches!(v, "no" | "n" | "off" | "false" | "0"));
    !off && !debug_off
}

fn binary_outputs_for_unit(unit: &Unit) -> Vec<PathBuf> {
    let mut out = Vec::new();
    let mut seen: BTreeSet<PathBuf> = BTreeSet::new();
    for output in &unit.outputs {
        if output.ends_with(".d")
            || output.ends_with(".rlib")
            || output.ends_with(".rmeta")
            || output.ends_with(".o")
            || output.ends_with(".a")
        {
            continue;
        }
        let path = PathBuf::from(output);
        if seen.insert(path.clone()) && patch::find_state_for_binary(&path).is_ok() {
            out.push(path);
        }
    }
    if out.is_empty() {
        for (from, to) in &unit.uplifts {
            for candidate in [from, to] {
                if candidate.ends_with(".a") || candidate.ends_with(".rlib") || candidate.ends_with(".rmeta") || candidate.ends_with(".d") {
                    continue;
                }
                let path = PathBuf::from(candidate);
                if seen.insert(path.clone()) && patch::find_state_for_binary(&path).is_ok() {
                    out.push(path);
                }
            }
        }
    }
    out
}

fn archive_outputs_for_unit(unit: &Unit, ext: &str) -> Vec<(PathBuf, Vec<PathBuf>)> {
    let mut out = Vec::new();
    let mut seen: BTreeSet<PathBuf> = BTreeSet::new();
    for output in &unit.outputs {
        if !output.ends_with(ext) {
            continue;
        }
        let path = PathBuf::from(output);
        if path.is_file() && seen.insert(path.clone()) {
            let uplifts = matching_uplifts(unit, &path);
            out.push((path, uplifts));
        }
    }
    out
}

fn relink_uplift(src: &Path, dst: &Path) -> Result<(), String> {
    let Some(parent) = dst.parent() else {
        return Err(format!("uplift has no parent: {}", dst.display()));
    };
    let tmp = parent.join(crate::store::temporary_name("nr-uplift"));
    if fs::hard_link(src, &tmp).is_ok() {
        if let Err(e) = fs::rename(&tmp, dst) {
            let _ = fs::remove_file(&tmp);
            return Err(format!("rename uplift {}: {e}", dst.display()));
        }
        return Ok(());
    }
    let _ = fs::remove_file(&tmp);
    crate::store::copy_file_fast(src, &tmp).map_err(|e| format!("copy uplift {}: {e}", dst.display()))?;
    if let Err(e) = fs::rename(&tmp, dst) {
        let _ = fs::remove_file(&tmp);
        return Err(format!("rename uplift {}: {e}", dst.display()));
    }
    Ok(())
}

fn matching_uplifts(unit: &Unit, bin_out: &Path) -> Vec<PathBuf> {
    let bin_str = bin_out.to_string_lossy();
    let bin_name = bin_out.file_name();
    unit.uplifts
        .iter()
        .filter_map(|(from, to)| {
            if from == bin_str.as_ref() || Path::new(from).file_name() == bin_name {
                (to != bin_str.as_ref()).then(|| PathBuf::from(to))
            } else if to == bin_str.as_ref() {
                (from != bin_str.as_ref()).then(|| PathBuf::from(from))
            } else {
                None
            }
        })
        .collect()
}

const SHARD_IDX_MAGIC: [u8; 8] = *b"NRSI0010";
const SHARD_PRUNE_MIN: usize = 12;
const SHARD_SEED_FANOUT_MAX: usize = 12;
const STD_TAG_FANOUT_CAP: usize = 2;
const MISSING_TAG_FANOUT_CAP: usize = 4;
const MAX_UPSTREAM_SHARD_CRATES: usize = 128;
const MAX_UPSTREAM_SHARDS: usize = 64;
const MAX_UPSTREAM_FALLBACK_DIRS: usize = 2;
const MAX_FALLBACK_DIR_SHARDS: usize = 24;

fn collect_file_idents(changed_files: &[String], parsed_cache: &HashMap<String, SourceFile>) -> HashSet<String> {
    let mut idents: HashSet<String> = HashSet::with_capacity(128);
    for file_path in changed_files {
        let norm = crate_table::normalize(file_path);
        let owned: Option<String>;
        let text: &str = if let Some(sf) = parsed_cache.get(&norm) {
            sf.source.as_str()
        } else if let Ok(s) = fs::read_to_string(&norm) {
            owned = Some(s);
            owned.as_deref().unwrap_or("")
        } else {
            continue;
        };
        let bytes = text.as_bytes();
        let mut i = 0usize;
        while i < bytes.len() {
            let b = bytes[i];
            if b.is_ascii_alphabetic() || b == b'_' {
                let start = i;
                i += 1;
                while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
                if i - start >= 2
                    && let Ok(s) = std::str::from_utf8(&bytes[start..i])
                {
                    idents.insert(s.to_string());
                }
            } else {
                i += 1;
            }
        }
    }
    idents
}

fn is_core_std_crate(name: &str) -> bool {
    matches!(
        name,
        "core"
            | "alloc"
            | "std"
            | "proc_macro"
            | "libc"
            | "unwind"
            | "panic_unwind"
            | "panic_abort"
            | "compiler_builtins"
            | "cfg_if"
            | "hashbrown"
            | "memchr"
            | "rustc_std_workspace_core"
            | "rustc_std_workspace_alloc"
            | "rustc_std_workspace_std"
            | "std_detect"
            | "test"
    )
}

fn prune_nrx_tier0(pruned_paths: &[PathBuf], file_idents: &HashSet<String>) -> Option<Vec<PathBuf>> {
    if pruned_paths.len() <= 6 || file_idents.is_empty() {
        return None;
    }
    let filtered: Vec<PathBuf> = pruned_paths
        .iter()
        .filter(|path| {
            let Some(name) = nrx_crate_prefix(path) else {
                return true;
            };
            is_core_std_crate(name) || file_idents.contains(name)
        })
        .cloned()
        .collect();
    (filtered.len() < pruned_paths.len() && !filtered.is_empty()).then_some(filtered)
}

fn fnv1a_bytes(bytes: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf29ce484222325;
    for &b in bytes {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x100000001b3);
    }
    h
}

fn fnv1a_lower_tagged(tag: u8, bytes: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf29ce484222325 ^ u64::from(tag);
    h = h.wrapping_mul(0x100000001b3);
    for &b in bytes {
        h ^= u64::from(b.to_ascii_lowercase());
        h = h.wrapping_mul(0x100000001b3);
    }
    h
}

fn is_rust_keyword(token: &[u8]) -> bool {
    matches!(
        token,
        b"as"
            | b"async"
            | b"await"
            | b"break"
            | b"const"
            | b"continue"
            | b"crate"
            | b"dyn"
            | b"else"
            | b"enum"
            | b"extern"
            | b"false"
            | b"fn"
            | b"for"
            | b"if"
            | b"impl"
            | b"in"
            | b"let"
            | b"loop"
            | b"match"
            | b"mod"
            | b"move"
            | b"mut"
            | b"pub"
            | b"ref"
            | b"return"
            | b"self"
            | b"Self"
            | b"static"
            | b"struct"
            | b"super"
            | b"trait"
            | b"true"
            | b"type"
            | b"unsafe"
            | b"use"
            | b"where"
            | b"while"
    )
}

fn push_ident_tokens(text: &str, out: &mut Vec<u64>) {
    let bytes = text.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' {
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            continue;
        }
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            i += 1;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let token = &bytes[start..i];
            if token.len() >= 2 && !is_rust_keyword(token) {
                out.push(fnv1a_bytes(token));
                out.push(fnv1a_lower_tagged(1, token));
            }
        } else {
            i += 1;
        }
    }
}

fn collect_body_seed_hashes(
    only: &HashSet<String>,
    only_names: &HashSet<&str>,
    changed_files: &[String],
    parsed_cache: &HashMap<String, SourceFile>,
) -> (Vec<u64>, Vec<u64>) {
    let mut hashes: Vec<u64> = Vec::with_capacity(128);
    let mut std_tags: Vec<u64> = Vec::with_capacity(16);
    for key in only {
        for seg in key.split("::") {
            let clean = seg.strip_prefix("fn ").unwrap_or(seg);
            let base = clean.split_once('#').map_or(clean, |(n, _)| n);
            if !base.is_empty() {
                hashes.push(fnv1a_bytes(base.as_bytes()));
            }
        }
    }
    for name in only_names {
        if !name.is_empty() {
            hashes.push(fnv1a_bytes(name.as_bytes()));
        }
    }
    for file_path in changed_files {
        let norm = crate_table::normalize(file_path);
        let text_owned: Option<String>;
        let text: &str = if let Some(sf) = parsed_cache.get(&norm) {
            sf.source.as_str()
        } else if let Ok(s) = fs::read_to_string(&norm) {
            text_owned = Some(s);
            text_owned.as_deref().unwrap_or("")
        } else {
            continue;
        };
        let bytes = text.as_bytes();
        let mut found_any = false;
        for name in only_names {
            let needle = format!("fn {name}");
            let mut search_from = 0usize;
            while let Some(rel) = text[search_from..].find(&needle) {
                let pos = search_from + rel;
                search_from = pos + needle.len();
                let before_ok = pos == 0 || !(bytes[pos - 1].is_ascii_alphanumeric() || bytes[pos - 1] == b'_');
                let after = pos + needle.len();
                let after_ok = after >= bytes.len() || !(bytes[after].is_ascii_alphanumeric() || bytes[after] == b'_');
                if !before_ok || !after_ok {
                    continue;
                }
                found_any = true;
                let lo = floor_char_boundary(text, pos.saturating_sub(256));
                let mut hi = after;
                let mut depth = 0i32;
                let mut seen_open = false;
                while hi < bytes.len() {
                    let c = bytes[hi];
                    if c == b'"' {
                        hi += 1;
                        while hi < bytes.len() {
                            if bytes[hi] == b'\\' {
                                hi += 2;
                                continue;
                            }
                            if bytes[hi] == b'"' {
                                hi += 1;
                                break;
                            }
                            hi += 1;
                        }
                        continue;
                    }
                    if c == b'{' {
                        depth += 1;
                        seen_open = true;
                    } else if c == b'}' && seen_open {
                        depth -= 1;
                        if depth == 0 {
                            hi += 1;
                            break;
                        }
                    } else if c == b';' && !seen_open {
                        hi += 1;
                        break;
                    }
                    hi += 1;
                }
                let hi_clamped = ceil_char_boundary(text, hi.min(bytes.len()));
                let snippet = &text[lo..hi_clamped];
                push_ident_tokens(snippet, &mut hashes);
                if snippet.contains("print!")
                    || snippet.contains("println!")
                    || snippet.contains("eprint!")
                    || snippet.contains("eprintln!")
                    || snippet.contains("format!")
                    || snippet.contains("write!")
                    || snippet.contains("writeln!")
                    || snippet.contains("panic!")
                    || snippet.contains("assert")
                {
                    for s in [
                        "_print",
                        "_eprint",
                        "new_v1",
                        "new_v1_formatted",
                        "new_display",
                        "new_debug",
                        "new_const",
                    ] {
                        let h = fnv1a_bytes(s.as_bytes());
                        hashes.push(h);
                        std_tags.push(h);
                    }
                    if snippet.contains('{') {
                        for s in [
                            "__fmt_display",
                            "__fmt_disp_string",
                            "__fmt_disp_ref_string",
                            "__fmt_disp_str",
                            "__fmt_disp_int",
                            "__fmt_disp_bool",
                            "__fmt_std",
                            "__drop_string",
                        ] {
                            let h = fnv1a_bytes(s.as_bytes());
                            hashes.push(h);
                            std_tags.push(h);
                        }
                    }
                    if snippet.contains(":?}") || snippet.contains(":#?}") {
                        for s in ["__fmt_debug", "__fmt_dbg_string", "__fmt_dbg_str", "__fmt_dbg_int"] {
                            let h = fnv1a_bytes(s.as_bytes());
                            hashes.push(h);
                            std_tags.push(h);
                        }
                    }
                }
                if snippet.contains(".join(") {
                    let h = fnv1a_bytes(b"__slice_join");
                    hashes.push(h);
                    std_tags.push(h);
                }
            }
        }
        if !found_any && bytes.len() <= 65_536 {
            push_ident_tokens(text, &mut hashes);
        } else {
            push_type_ident_tokens(text, &mut hashes);
        }
    }
    hashes.sort_unstable();
    hashes.dedup();
    std_tags.sort_unstable();
    std_tags.dedup();
    (hashes, std_tags)
}

fn is_common_std_type(seg: &[u8]) -> bool {
    matches!(
        seg,
        b"String"
            | b"Vec"
            | b"Option"
            | b"Result"
            | b"Box"
            | b"Arc"
            | b"Cow"
            | b"Path"
            | b"PathBuf"
            | b"OsStr"
            | b"OsString"
            | b"Error"
            | b"Formatter"
            | b"Display"
            | b"Debug"
            | b"Clone"
            | b"Copy"
            | b"Default"
            | b"Send"
            | b"Sync"
            | b"Sized"
            | b"PhantomData"
            | b"ManuallyDrop"
            | b"MaybeUninit"
            | b"NonNull"
            | b"Pin"
            | b"Range"
            | b"Ordering"
            | b"Iterator"
            | b"IntoIterator"
            | b"Some"
            | b"None"
            | b"Err"
            | b"Self"
    )
}

fn push_type_ident_tokens(text: &str, out: &mut Vec<u64>) {
    let bytes = text.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_uppercase() {
            let start = i;
            let mut has_lower = false;
            i += 1;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                if bytes[i].is_ascii_lowercase() {
                    has_lower = true;
                }
                i += 1;
            }
            let seg = &bytes[start..i];
            if has_lower && seg.len() >= 3 && !is_common_std_type(seg) {
                out.push(fnv1a_bytes(seg));
            }
        } else if b.is_ascii_lowercase() || b == b'_' {
            i += 1;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
        } else {
            i += 1;
        }
    }
}

fn push_mangled_type_hashes(sym: &str, shard_idx: u16, out: &mut Vec<(u64, u16)>) {
    let bytes = sym.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i].is_ascii_digit() {
            let mut n = 0usize;
            while i < bytes.len() && bytes[i].is_ascii_digit() {
                n = n.saturating_mul(10).saturating_add((bytes[i] - b'0') as usize);
                i += 1;
            }
            if i < bytes.len() && bytes[i] == b'_' {
                i += 1;
            }
            if (3..=128).contains(&n) && i + n <= bytes.len() {
                let seg = &bytes[i..i + n];
                if seg[0].is_ascii_uppercase()
                    && !is_common_std_type(seg)
                    && seg.iter().any(|b| b.is_ascii_lowercase())
                    && seg.iter().all(|b| b.is_ascii_alphanumeric() || *b == b'_')
                {
                    out.push((fnv1a_bytes(seg), shard_idx));
                    out.push((fnv1a_lower_tagged(1, seg), shard_idx));
                }
            }
        } else {
            i += 1;
        }
    }
}

fn fnv1a_pair(a: &[u8], b: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf29ce484222325;
    for &x in a {
        h ^= u64::from(x);
        h = h.wrapping_mul(0x100000001b3);
    }
    h ^= 0xff;
    h = h.wrapping_mul(0x100000001b3);
    for &x in b {
        h ^= u64::from(x);
        h = h.wrapping_mul(0x100000001b3);
    }
    h
}

fn session_stamp(session_dir: &Path) -> Option<(i64, i64)> {
    use std::os::unix::fs::MetadataExt;
    if let Ok(meta) = fs::metadata(session_dir.join(SESSION_RECORD)) {
        let mtime = meta.mtime().wrapping_mul(1_000_000_000).wrapping_add(meta.mtime_nsec());
        let len = meta.len() as i64;
        return Some((mtime, len));
    }
    dir_mtime_pair(session_dir)
}

fn shard_index_path(session_dir: &Path) -> Option<PathBuf> {
    let parent = session_dir.parent()?;
    let name = session_dir.file_name()?.to_str()?;
    Some(parent.join(format!(".{name}.nrsi")))
}

fn list_sorted_shard_names(session_dir: &Path) -> Option<Vec<String>> {
    let entries = fs::read_dir(session_dir).ok()?;
    let mut names: Vec<String> = Vec::new();
    for entry in entries.flatten() {
        let name_os = entry.file_name();
        let Some(name) = name_os.to_str() else {
            continue;
        };
        if Path::new(name).extension().and_then(|ext| ext.to_str()) == Some(SHARD_EXTENSION) {
            names.push(name.to_string());
        }
    }
    names.sort_unstable();
    Some(names)
}

struct ShardQueryResult {
    paths: Vec<PathBuf>,
    total_shards: usize,
    only_hit: bool,
    missed_tags: Vec<u64>,
}

fn shard_idx_lookup(pairs: &[u8], pairs_n: usize, key: u64) -> (usize, usize) {
    let mut lo = 0usize;
    let mut hi = pairs_n;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let off = mid * 10;
        let k = u64::from_le_bytes([
            pairs[off],
            pairs[off + 1],
            pairs[off + 2],
            pairs[off + 3],
            pairs[off + 4],
            pairs[off + 5],
            pairs[off + 6],
            pairs[off + 7],
        ]);
        if k < key {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    let mut end = lo;
    while end < pairs_n {
        let off = end * 10;
        let k = u64::from_le_bytes([
            pairs[off],
            pairs[off + 1],
            pairs[off + 2],
            pairs[off + 3],
            pairs[off + 4],
            pairs[off + 5],
            pairs[off + 6],
            pairs[off + 7],
        ]);
        if k != key {
            break;
        }
        end += 1;
    }
    (lo, end)
}

#[allow(clippy::too_many_arguments)]
fn query_shard_index_v9(
    session_dir: &Path,
    data: &[u8],
    expected_mtime: i64,
    expected_ctime: i64,
    only_hashes: &[u64],
    capped_tags: &[u64],
    tag_cap: usize,
    seed_hashes: &[u64],
    fanout_cap: usize,
) -> Option<ShardQueryResult> {
    if data.len() < 36 || data[0..8] != SHARD_IDX_MAGIC {
        return None;
    }
    let rec_mtime = i64::from_le_bytes(data[8..16].try_into().ok()?);
    let rec_ctime = i64::from_le_bytes(data[16..24].try_into().ok()?);
    if rec_mtime != expected_mtime || rec_ctime != expected_ctime {
        return None;
    }
    let count = u32::from_le_bytes(data[24..28].try_into().ok()?) as usize;
    let names_len = u32::from_le_bytes(data[28..32].try_into().ok()?) as usize;
    let pairs_n = u32::from_le_bytes(data[32..36].try_into().ok()?) as usize;
    let pairs_start = 36usize.checked_add(names_len)?;
    let expected_len = pairs_start.checked_add(pairs_n.checked_mul(10)?)?;
    if data.len() != expected_len {
        return None;
    }
    let names_blob = &data[36..pairs_start];
    let pairs = &data[pairs_start..];
    let mut selected = vec![false; count];
    let mut only_hit = false;
    for &key in only_hashes {
        let (lo, end) = shard_idx_lookup(pairs, pairs_n, key);
        if lo < end {
            only_hit = true;
            for pos in lo..end {
                let off = pos * 10;
                let idx = u16::from_le_bytes([pairs[off + 8], pairs[off + 9]]) as usize;
                if idx < count {
                    selected[idx] = true;
                }
            }
        }
    }
    let mut missed_tags = Vec::new();
    for &tag in capped_tags {
        let (lo, end) = shard_idx_lookup(pairs, pairs_n, tag);
        if lo == end {
            missed_tags.push(tag);
            continue;
        }
        let limit = if tag_cap > 0 { (lo + tag_cap).min(end) } else { end };
        for pos in lo..limit {
            let off = pos * 10;
            let idx = u16::from_le_bytes([pairs[off + 8], pairs[off + 9]]) as usize;
            if idx < count {
                selected[idx] = true;
            }
        }
    }
    for &seed in seed_hashes {
        if only_hashes.binary_search(&seed).is_ok() || capped_tags.binary_search(&seed).is_ok() {
            continue;
        }
        let (lo, end) = shard_idx_lookup(pairs, pairs_n, seed);
        if lo == end {
            continue;
        }
        if fanout_cap > 0 && end - lo > fanout_cap {
            continue;
        }
        for pos in lo..end {
            let off = pos * 10;
            let idx = u16::from_le_bytes([pairs[off + 8], pairs[off + 9]]) as usize;
            if idx < count {
                selected[idx] = true;
            }
        }
    }
    let mut paths = Vec::new();
    let mut cur = 0usize;
    let mut idx = 0usize;
    while idx < count && cur < names_blob.len() {
        let rel = names_blob[cur..].iter().position(|&b| b == 0)?;
        if selected[idx]
            && let Ok(name) = std::str::from_utf8(&names_blob[cur..cur + rel])
        {
            paths.push(session_dir.join(name));
        }
        cur += rel + 1;
        idx += 1;
    }
    if idx != count {
        return None;
    }
    Some(ShardQueryResult {
        paths,
        total_shards: count,
        only_hit,
        missed_tags,
    })
}

fn build_shard_index_v9(session_dir: &Path, mtime: i64, ctime: i64, idx_path: &Path) -> Option<Vec<u8>> {
    use nanorust_export::section::S;
    let names = list_sorted_shard_names(session_dir)?;
    if names.len() > u16::MAX as usize {
        return None;
    }
    let paths: Vec<PathBuf> = names.iter().map(|n| session_dir.join(n)).collect();
    let workers = crate::noop::parallelism().min(8).min(paths.len().max(1));
    let chunk = paths.len().div_ceil(workers).max(1);
    let parts: Vec<Vec<(u64, u16)>> = std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(workers);
        for (ci, slice) in paths.chunks(chunk).enumerate() {
            let base = ci * chunk;
            handles.push(scope.spawn(move || {
                let mut local: Vec<(u64, u16)> = Vec::new();
                for (off, path) in slice.iter().enumerate() {
                    let shard_idx = (base + off) as u16;
                    let Some(buf) = map_file(path) else {
                        continue;
                    };
                    let Ok(rec) = nanorust_export::Record::open(buf) else {
                        continue;
                    };
                    let none = nanorust_export::Record::none();
                    let def_n_m = rec.rows(S::DefName) as u32;
                    let sym_n = rec.rows(S::MonoSymbol);
                    let mono_n = rec.rows(S::MonoDef);
                    for r in 0..mono_n {
                        let def = rec.u32(S::MonoDef, r);
                        if def == none || def >= def_n_m {
                            continue;
                        }
                        let name = rec.def_name(def);
                        if !name.is_empty() {
                            local.push((fnv1a_bytes(name.as_bytes()), shard_idx));
                            let krate_name = rec.str_bytes(rec.u32(S::DefKrate, def as usize));
                            if !krate_name.is_empty() {
                                local.push((fnv1a_pair(krate_name, name.as_bytes()), shard_idx));
                            }
                            if name == "fmt" && r < sym_n {
                                let sym = rec.str(rec.u32(S::MonoSymbol, r));
                                push_mangled_type_hashes(sym, shard_idx, &mut local);
                                let is_display = sym.contains("Display3fmt") || sym.contains("7Display");
                                let is_debug = sym.contains("Debug3fmt") || sym.contains("5Debug");
                                if is_display {
                                    local.push((fnv1a_bytes(b"__fmt_display"), shard_idx));
                                    if (sym.contains("5alloc6stringNt")
                                        || (sym.contains("5alloc6string6String") && !sym.contains("4core3fmtR")))
                                        && sym.contains("6String")
                                    {
                                        local.push((fnv1a_bytes(b"__fmt_disp_string"), shard_idx));
                                    } else if sym.contains("6String") || sym.contains("6string") {
                                        local.push((fnv1a_bytes(b"__fmt_disp_ref_string"), shard_idx));
                                    }
                                    if sym.contains("3str") {
                                        local.push((fnv1a_bytes(b"__fmt_disp_str"), shard_idx));
                                    }
                                    if sym.contains("3num") {
                                        local.push((fnv1a_bytes(b"__fmt_disp_int"), shard_idx));
                                    }
                                    if sym.contains("4bool") {
                                        local.push((fnv1a_bytes(b"__fmt_disp_bool"), shard_idx));
                                    }
                                }
                                if is_debug {
                                    local.push((fnv1a_bytes(b"__fmt_debug"), shard_idx));
                                    if sym.contains("6String") || sym.contains("6string") {
                                        local.push((fnv1a_bytes(b"__fmt_dbg_string"), shard_idx));
                                    }
                                    if sym.contains("3str") {
                                        local.push((fnv1a_bytes(b"__fmt_dbg_str"), shard_idx));
                                    }
                                    if sym.contains("3num") {
                                        local.push((fnv1a_bytes(b"__fmt_dbg_int"), shard_idx));
                                    }
                                }
                                if sym.contains("alloc") || sym.contains("core") || sym.contains("std") {
                                    local.push((fnv1a_bytes(b"__fmt_std"), shard_idx));
                                }
                            } else if (name == "drop_glue" || name == "drop_in_place") && r < sym_n {
                                let sym = rec.str(rec.u32(S::MonoSymbol, r));
                                push_mangled_type_hashes(sym, shard_idx, &mut local);
                                if sym.contains("String") {
                                    local.push((fnv1a_bytes(b"__drop_string"), shard_idx));
                                }
                                if sym.contains("Vec") {
                                    local.push((fnv1a_bytes(b"__drop_vec"), shard_idx));
                                }
                            } else if name == "join" && r < sym_n {
                                let sym = rec.str(rec.u32(S::MonoSymbol, r));
                                if sym.contains("slice") || sym.contains("str") {
                                    local.push((fnv1a_bytes(b"__slice_join"), shard_idx));
                                }
                            }
                        }
                        let parent = rec.def_parent(def);
                        if parent != none && parent < def_n_m {
                            let pname = rec.def_name(parent);
                            if !pname.is_empty() {
                                local.push((fnv1a_bytes(pname.as_bytes()), shard_idx));
                            }
                        }
                    }
                }
                local.sort_unstable();
                local.dedup();
                local
            }));
        }
        handles.into_iter().map(|h| h.join().unwrap_or_default()).collect()
    });
    let total_est: usize = parts.iter().map(Vec::len).sum();
    let mut all: Vec<(u64, u16)> = Vec::with_capacity(total_est);
    for part in parts {
        all.extend(part);
    }
    all.sort_unstable();
    all.dedup();
    let names_len: usize = names.iter().map(|n| n.len() + 1).sum();
    let mut out = Vec::with_capacity(36 + names_len + all.len() * 10);
    out.extend_from_slice(&SHARD_IDX_MAGIC);
    out.extend_from_slice(&mtime.to_le_bytes());
    out.extend_from_slice(&ctime.to_le_bytes());
    out.extend_from_slice(&(names.len() as u32).to_le_bytes());
    out.extend_from_slice(&(names_len as u32).to_le_bytes());
    out.extend_from_slice(&(all.len() as u32).to_le_bytes());
    for name in &names {
        out.extend_from_slice(name.as_bytes());
        out.push(0);
    }
    for (k, idx) in all {
        out.extend_from_slice(&k.to_le_bytes());
        out.extend_from_slice(&idx.to_le_bytes());
    }
    let _ = crate::store::write_atomic(idx_path, &out, 0o644);
    Some(out)
}

fn query_session_index(
    session_dir: &Path,
    only_hashes: &[u64],
    capped_tags: &[u64],
    tag_cap: usize,
    seed_hashes: &[u64],
    fanout_cap: usize,
) -> Option<ShardQueryResult> {
    let (mtime, ctime) = session_stamp(session_dir)?;
    let idx_path = shard_index_path(session_dir)?;
    if let Some(mapped) = map_file(&idx_path)
        && let Some(hit) = query_shard_index_v9(
            session_dir,
            mapped,
            mtime,
            ctime,
            only_hashes,
            capped_tags,
            tag_cap,
            seed_hashes,
            fanout_cap,
        )
    {
        return Some(hit);
    }
    let built = build_shard_index_v9(session_dir, mtime, ctime, &idx_path)?;
    query_shard_index_v9(
        session_dir,
        &built,
        mtime,
        ctime,
        only_hashes,
        capped_tags,
        tag_cap,
        seed_hashes,
        fanout_cap,
    )
}

fn map_shards_pruned_ex(
    session_dir: &Path,
    only_hashes: &[u64],
    std_tags: &[u64],
    seed_hashes: &[u64],
    fanout_cap: usize,
) -> (Vec<&'static [u8]>, bool, bool, Vec<u64>) {
    if seed_hashes.is_empty() && only_hashes.is_empty() && std_tags.is_empty() {
        return (map_shards(session_dir), false, true, Vec::new());
    }
    if let Some(res) = query_session_index(session_dir, only_hashes, std_tags, STD_TAG_FANOUT_CAP, seed_hashes, fanout_cap) {
        if res.total_shards <= SHARD_PRUNE_MIN {
            let all = map_shards(session_dir);
            return (all, false, res.only_hit, res.missed_tags);
        }
        let pruned = res.paths.len() < res.total_shards;
        let mapped = map_nrx_paths(&res.paths).into_iter().flatten().collect();
        return (mapped, pruned, res.only_hit, res.missed_tags);
    }
    (map_shards(session_dir), false, true, Vec::new())
}

fn map_shards(session_dir: &Path) -> Vec<&'static [u8]> {
    let mut paths: Vec<PathBuf> = fs::read_dir(session_dir)
        .ok()
        .into_iter()
        .flatten()
        .flatten()
        .map(|entry| entry.path())
        .filter(|path| path.extension().and_then(|ext| ext.to_str()) == Some(SHARD_EXTENSION))
        .collect();
    paths.sort();
    map_nrx_paths(&paths).into_iter().flatten().collect()
}

fn unit_crate_name(args: &[String]) -> Option<&str> {
    flag_values(args, "--crate-name").into_iter().next()
}

fn unit_incremental(args: &[String]) -> Option<&str> {
    codegen_values(args, "incremental").into_iter().next()
}

fn collect_reachable(units: &Units, deps: &[Vec<usize>], root_idx: usize) -> (HashSet<String>, Vec<(PathBuf, String)>) {
    let mut visited = vec![false; units.units.len()];
    if root_idx < visited.len() {
        visited[root_idx] = true;
    }
    let mut queue = std::collections::VecDeque::with_capacity(deps.len().min(64));
    let mut names = HashSet::with_capacity(64);
    for sys in ["core", "alloc", "std", "proc_macro", "test"] {
        names.insert(sys.to_string());
    }
    let root_args = &units.units[root_idx].argv[1..];
    if let Some(name) = unit_crate_name(root_args) {
        names.insert(name.to_string());
    }
    for ext in flag_values(root_args, "--extern") {
        if let Some((name, _)) = ext.split_once('=') {
            names.insert(name.rsplit(':').next().unwrap_or(name).to_string());
        } else {
            names.insert(ext.to_string());
        }
    }
    let mut scratch: Vec<usize> = deps[root_idx].clone();
    scratch.sort_unstable();
    for dep in scratch.drain(..) {
        if dep < visited.len() && !visited[dep] {
            visited[dep] = true;
            queue.push_back(dep);
        }
    }
    let mut pending_lookups: Vec<(PathBuf, String)> = Vec::new();
    let mut seen_lookups: HashSet<(PathBuf, String)> = HashSet::new();
    while let Some(idx) = queue.pop_front() {
        let unit = &units.units[idx];
        let args = &unit.argv[1..];
        if let Some(name) = unit_crate_name(args) {
            names.insert(name.to_string());
            if !unit.is_build_script()
                && let Some(inc) = unit_incremental(args)
            {
                let inc_path = PathBuf::from(resolve_path(inc, &unit.cwd));
                let key = (inc_path, name.to_string());
                if seen_lookups.insert(key.clone()) {
                    pending_lookups.push(key);
                }
            }
        }
        for ext in flag_values(args, "--extern") {
            if let Some((name, _)) = ext.split_once('=') {
                names.insert(name.rsplit(':').next().unwrap_or(name).to_string());
            } else {
                names.insert(ext.to_string());
            }
        }
        scratch.extend_from_slice(&deps[idx]);
        scratch.sort_unstable();
        for dep in scratch.drain(..) {
            if dep < visited.len() && !visited[dep] {
                visited[dep] = true;
                queue.push_back(dep);
            }
        }
    }
    (names, pending_lookups)
}

fn resolve_upstream_shard_dirs(pending_lookups: &[(PathBuf, String)], inc_cache: &mut IncDirCache) -> Vec<PathBuf> {
    if pending_lookups.is_empty() {
        return Vec::new();
    }
    let mut to_resolve: Vec<(usize, Vec<PathBuf>)> = Vec::new();
    let mut resolved: Vec<Option<PathBuf>> = vec![None; pending_lookups.len()];
    for (pos, (inc_path, name)) in pending_lookups.iter().enumerate() {
        let key = (inc_path.clone(), name.clone());
        if let Some(cached) = inc_cache.sessions.get(&key) {
            resolved[pos] = cached.clone();
        } else if let Some(crate_dirs) = cached_inc_dirs(inc_cache, inc_path).get(name) {
            to_resolve.push((pos, crate_dirs.clone()));
        } else {
            inc_cache.sessions.insert(key, None);
        }
    }
    if to_resolve.len() < 8 {
        for (pos, crate_dirs) in to_resolve {
            let found = find_latest_session(&crate_dirs, None);
            inc_cache.sessions.insert(pending_lookups[pos].clone(), found.clone());
            resolved[pos] = found;
        }
    } else {
        let threads = crate::noop::parallelism().min(16).min(to_resolve.len().div_ceil(4)).max(1);
        let chunk = to_resolve.len().div_ceil(threads);
        let parts: Vec<Vec<(usize, Option<PathBuf>)>> = std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(threads);
            for slice in to_resolve.chunks(chunk) {
                handles.push(scope.spawn(move || {
                    slice
                        .iter()
                        .map(|(pos, crate_dirs)| (*pos, find_latest_session(crate_dirs, None)))
                        .collect()
                }));
            }
            handles.into_iter().map(|h| h.join().unwrap_or_default()).collect()
        });
        for part in parts {
            for (pos, found) in part {
                inc_cache.sessions.insert(pending_lookups[pos].clone(), found.clone());
                resolved[pos] = found;
            }
        }
    }
    let mut dirs = Vec::new();
    let mut seen_dirs = BTreeSet::new();
    for sess in resolved.into_iter().flatten() {
        if seen_dirs.insert(sess.clone()) {
            dirs.push(sess);
        }
    }
    dirs
}

struct ResolvedUpstream {
    shards: Vec<&'static [u8]>,
    fallback_dirs: Vec<PathBuf>,
}

fn extract_missing_callee_hints(missing_msgs: &[String]) -> (HashSet<String>, Vec<u64>) {
    let mut crates: HashSet<String> = HashSet::new();
    let mut hashes: Vec<u64> = Vec::new();
    for msg in missing_msgs {
        let tail = msg.rsplit_once(':').map_or(msg.as_str(), |(_, r)| r).trim();
        let target = msg.split_once("dependencies: ").map_or(tail, |(_, r)| r.trim());
        let first_seg = target.split("::").next().unwrap_or("").trim_start_matches('<');
        if !first_seg.is_empty() && first_seg.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
            crates.insert(first_seg.to_string());
        }
        if target.contains("fmt") {
            if target.contains("string") || target.contains("String") {
                hashes.push(fnv1a_bytes(b"__fmt_disp_string"));
                hashes.push(fnv1a_bytes(b"__fmt_disp_ref_string"));
                hashes.push(fnv1a_bytes(b"__fmt_dbg_string"));
            }
            if target.contains("str") {
                hashes.push(fnv1a_bytes(b"__fmt_disp_str"));
                hashes.push(fnv1a_bytes(b"__fmt_dbg_str"));
            }
            if target.contains("num") {
                hashes.push(fnv1a_bytes(b"__fmt_disp_int"));
                hashes.push(fnv1a_bytes(b"__fmt_dbg_int"));
            }
            if target.contains("bool") {
                hashes.push(fnv1a_bytes(b"__fmt_disp_bool"));
            }
            if target.contains("alloc") || target.contains("core") || target.contains("std") {
                hashes.push(fnv1a_bytes(b"__fmt_std"));
            }
            hashes.push(fnv1a_bytes(b"__fmt_display"));
            hashes.push(fnv1a_bytes(b"__fmt_debug"));
        }
        let last_fn = target.split('(').next().unwrap_or("").rsplit("::").next().unwrap_or("").trim();
        if !first_seg.is_empty() && !last_fn.is_empty() {
            hashes.push(fnv1a_pair(first_seg.as_bytes(), last_fn.as_bytes()));
        }
        if target.contains("drop_in_place") || target.contains("drop_glue") {
            if target.contains("String") {
                hashes.push(fnv1a_bytes(b"__drop_string"));
            }
            if target.contains("Vec") {
                hashes.push(fnv1a_bytes(b"__drop_vec"));
            }
        }
        if target.contains("join") {
            hashes.push(fnv1a_bytes(b"__slice_join"));
        }
        let bytes = target.as_bytes();
        let mut i = 0usize;
        while i < bytes.len() {
            if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
                let s = i;
                i += 1;
                while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
                let tok = &bytes[s..i];
                if tok.len() >= 2 && !matches!(tok, b"core" | b"alloc" | b"std" | b"ops" | b"fmt") {
                    hashes.push(fnv1a_bytes(tok));
                    hashes.push(fnv1a_lower_tagged(1, tok));
                }
            } else {
                i += 1;
            }
        }
    }
    hashes.sort_unstable();
    hashes.dedup();
    (crates, hashes)
}

fn peek_direct_upstream_std_tags(
    pending_lookups: &[(PathBuf, String)],
    direct_externs: &HashSet<String>,
    missing_tags: &[u64],
    inc_cache: &mut IncDirCache,
) -> Vec<&'static [u8]> {
    if pending_lookups.is_empty() || missing_tags.is_empty() {
        return Vec::new();
    }
    let direct: Vec<(PathBuf, String)> = pending_lookups
        .iter()
        .filter(|item| direct_externs.contains(&item.1))
        .take(8)
        .cloned()
        .collect();
    if direct.is_empty() {
        return Vec::new();
    }
    let dirs = resolve_upstream_shard_dirs(&direct, inc_cache);
    let mut remaining: Vec<u64> = missing_tags.to_vec();
    let mut chosen_paths: Vec<PathBuf> = Vec::new();
    let mut seen_paths: HashSet<PathBuf> = HashSet::new();
    for dir in &dirs {
        if remaining.is_empty() || chosen_paths.len() >= 8 {
            break;
        }
        if let Some(res) = query_session_index(dir, &[], &remaining, 1, &[], 0) {
            for p in res.paths {
                if seen_paths.insert(p.clone()) {
                    chosen_paths.push(p);
                    if chosen_paths.len() >= 8 {
                        break;
                    }
                }
            }
            remaining = res.missed_tags;
        }
    }
    if chosen_paths.is_empty() {
        return Vec::new();
    }
    map_nrx_paths(&chosen_paths).into_iter().flatten().collect()
}

#[allow(clippy::too_many_arguments)]
fn resolve_upstream_bounded(
    pending_lookups: &[(PathBuf, String)],
    direct_externs: &HashSet<String>,
    file_idents: &HashSet<String>,
    only_hashes: &[u64],
    std_tags: &[u64],
    seed_hashes: &[u64],
    missing_msgs: &[String],
    inc_cache: &mut IncDirCache,
) -> ResolvedUpstream {
    if pending_lookups.is_empty() {
        return ResolvedUpstream {
            shards: Vec::new(),
            fallback_dirs: Vec::new(),
        };
    }
    let (missing_crates, missing_hashes) = extract_missing_callee_hints(missing_msgs);
    let mut prioritized: Vec<(PathBuf, String)> = Vec::with_capacity(pending_lookups.len().min(MAX_UPSTREAM_SHARD_CRATES));
    let mut used = vec![false; pending_lookups.len()];
    for (idx, item) in pending_lookups.iter().enumerate() {
        if prioritized.len() >= MAX_UPSTREAM_SHARD_CRATES {
            break;
        }
        if missing_crates.contains(&item.1) {
            used[idx] = true;
            prioritized.push(item.clone());
        }
    }
    for (idx, item) in pending_lookups.iter().enumerate() {
        if prioritized.len() >= MAX_UPSTREAM_SHARD_CRATES {
            break;
        }
        if !used[idx] && direct_externs.contains(&item.1) {
            used[idx] = true;
            prioritized.push(item.clone());
        }
    }
    for (idx, item) in pending_lookups.iter().enumerate() {
        if prioritized.len() >= MAX_UPSTREAM_SHARD_CRATES {
            break;
        }
        if !used[idx] && file_idents.contains(&item.1) {
            used[idx] = true;
            prioritized.push(item.clone());
        }
    }
    for (idx, item) in pending_lookups.iter().enumerate() {
        if prioritized.len() >= MAX_UPSTREAM_SHARD_CRATES {
            break;
        }
        if !used[idx] {
            used[idx] = true;
            prioritized.push(item.clone());
        }
    }
    let dirs = resolve_upstream_shard_dirs(&prioritized, inc_cache);
    if dirs.is_empty() {
        return ResolvedUpstream {
            shards: Vec::new(),
            fallback_dirs: Vec::new(),
        };
    }
    let mut combined_tags: Vec<u64> = Vec::with_capacity(std_tags.len() + missing_hashes.len());
    combined_tags.extend_from_slice(std_tags);
    combined_tags.extend_from_slice(&missing_hashes);
    combined_tags.sort_unstable();
    combined_tags.dedup();
    let tag_cap = if !missing_hashes.is_empty() {
        MISSING_TAG_FANOUT_CAP
    } else {
        STD_TAG_FANOUT_CAP
    };
    let use_seeds: &[u64] = if !missing_hashes.is_empty() { &[] } else { seed_hashes };
    let use_only: &[u64] = if !missing_hashes.is_empty() { &[] } else { only_hashes };
    let workers = crate::noop::parallelism().min(8).min(dirs.len()).max(1);
    let chunk = dirs.len().div_ceil(workers).max(1);
    let per_dir: Vec<(usize, Vec<PathBuf>, usize)> = std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(workers);
        for (ci, slice) in dirs.chunks(chunk).enumerate() {
            let base = ci * chunk;
            let tags_ref = combined_tags.as_slice();
            handles.push(scope.spawn(move || {
                let mut local = Vec::with_capacity(slice.len());
                for (off, dir) in slice.iter().enumerate() {
                    if let Some(res) = query_session_index(dir, use_only, tags_ref, tag_cap, use_seeds, SHARD_SEED_FANOUT_MAX) {
                        local.push((base + off, res.paths, res.total_shards));
                    }
                }
                local
            }));
        }
        let mut out = Vec::with_capacity(dirs.len());
        for h in handles {
            out.extend(h.join().unwrap_or_default());
        }
        out
    });
    let mut ordered = per_dir;
    ordered.sort_by_key(|(pos, _, _)| *pos);
    let mut chosen_paths: Vec<PathBuf> = Vec::new();
    let mut seen_paths: HashSet<PathBuf> = HashSet::new();
    let mut small_fallback: Vec<PathBuf> = Vec::new();
    for (pos, paths, total_shards) in ordered {
        if paths.is_empty() {
            if total_shards > 0 && total_shards <= MAX_FALLBACK_DIR_SHARDS && small_fallback.len() < MAX_UPSTREAM_FALLBACK_DIRS {
                small_fallback.push(dirs[pos].clone());
            }
            continue;
        }
        for p in paths {
            if chosen_paths.len() >= MAX_UPSTREAM_SHARDS {
                break;
            }
            if seen_paths.insert(p.clone()) {
                chosen_paths.push(p);
            }
        }
        if chosen_paths.len() >= MAX_UPSTREAM_SHARDS {
            break;
        }
    }
    let shards: Vec<&'static [u8]> = if chosen_paths.is_empty() {
        Vec::new()
    } else {
        map_nrx_paths(&chosen_paths).into_iter().flatten().collect()
    };
    let fallback_dirs = if shards.is_empty() { small_fallback } else { Vec::new() };
    ResolvedUpstream { shards, fallback_dirs }
}

fn collect_record_dep_krates<'a>(rec: &nanorust_export::Record<'a>, out: &mut HashSet<&'a str>) {
    let mut seen_ids: HashSet<u32> = HashSet::new();
    for d in 0..rec.defs() {
        let str_id = rec.u32(nanorust_export::section::S::DefKrate, d);
        if seen_ids.insert(str_id) {
            out.insert(rec.str(str_id));
        }
    }
}

fn direct_extern_crates(args: &[String]) -> Vec<String> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let arg = &args[i];
        let spec = if arg == "--extern" {
            i += 1;
            args.get(i).map(String::as_str)
        } else {
            arg.strip_prefix("--extern=")
        };
        if let Some(spec) = spec {
            let spec = spec.split_once(':').map_or(spec, |(_, rest)| rest);
            let name = spec.split_once('=').map_or(spec, |(n, _)| n);
            if !name.is_empty() {
                out.push(name.to_string());
            }
        }
        i += 1;
    }
    out
}

fn prune_dep_records(
    local_static: &'static [u8],
    local_shards: &[&'static [u8]],
    nrx_records: &[(&'static [u8], nanorust_export::Record<'static>)],
    root_args: &[String],
    root_is_test: bool,
) -> Vec<&'static [u8]> {
    let mut needed: HashSet<&'static str> = HashSet::new();
    needed.insert("core");
    needed.insert("alloc");
    needed.insert("std");
    if root_is_test {
        needed.insert("test");
    }
    if let Ok(local_rec) = nanorust_export::Record::open(local_static) {
        collect_record_dep_krates(&local_rec, &mut needed);
    }
    for &shard in local_shards {
        if let Ok(shard_rec) = nanorust_export::Record::open(shard) {
            collect_record_dep_krates(&shard_rec, &mut needed);
        }
    }
    let extern_names = direct_extern_crates(root_args);
    let extern_set: HashSet<&str> = extern_names.iter().map(String::as_str).collect();
    let mut by_name: HashMap<&'static str, Vec<usize>> = HashMap::with_capacity(nrx_records.len());
    for (idx, (_, rec)) in nrx_records.iter().enumerate() {
        let name = rec.krate();
        if extern_set.contains(name) {
            needed.insert(name);
        }
        by_name.entry(name).or_default().push(idx);
    }
    let mut expanded: HashSet<&'static str> = HashSet::new();
    let mut queue: Vec<&'static str> = needed.iter().copied().collect();
    while let Some(krate) = queue.pop() {
        if !expanded.insert(krate) {
            continue;
        }
        if matches!(krate, "core" | "alloc" | "std") {
            continue;
        }
        if let Some(indices) = by_name.get(krate) {
            for &idx in indices {
                let mut found: HashSet<&'static str> = HashSet::new();
                collect_record_dep_krates(&nrx_records[idx].1, &mut found);
                for dep in found {
                    if needed.insert(dep) {
                        queue.push(dep);
                    }
                }
            }
        }
    }
    let mut out = Vec::with_capacity(local_shards.len() + needed.len());
    out.extend_from_slice(local_shards);
    for (buf, rec) in nrx_records {
        if needed.contains(rec.krate()) {
            out.push(*buf);
        }
    }
    out
}

fn map_nrx_paths(nrx_paths: &[PathBuf]) -> Vec<Option<&'static [u8]>> {
    if nrx_paths.len() < 8 {
        return nrx_paths.iter().map(|path| map_file(path)).collect();
    }
    let threads = std::thread::available_parallelism()
        .map_or(1, |cores| cores.get())
        .min(16)
        .min(nrx_paths.len().div_ceil(4))
        .max(1);
    let chunk = nrx_paths.len().div_ceil(threads);
    let parts: Vec<Vec<Option<&'static [u8]>>> = std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(threads);
        for slice in nrx_paths.chunks(chunk) {
            handles.push(scope.spawn(move || slice.iter().map(|path| map_file(path)).collect()));
        }
        handles.into_iter().map(|h| h.join().unwrap_or_default()).collect()
    });
    let mut out = Vec::with_capacity(nrx_paths.len());
    for part in parts {
        out.extend(part);
    }
    out
}

fn append_unique_nrx(dst: &mut Vec<&'static [u8]>, paths: &[PathBuf], seen_crates: &mut HashSet<u64>) {
    for mapped in map_nrx_paths(paths) {
        if let Some(buf) = mapped
            && let Ok(rec) = nanorust_export::Record::open(buf)
            && seen_crates.insert(rec.stable_crate_id())
        {
            dst.push(buf);
        }
    }
}

fn push_unique_record(dst: &mut Vec<&'static [u8]>, buf: &'static [u8], seen_crates: &mut HashSet<u64>) {
    if let Ok(rec) = nanorust_export::Record::open(buf)
        && seen_crates.insert(rec.stable_crate_id())
    {
        dst.push(buf);
    }
}

enum DeltaResult {
    Compiled(Vec<u8>, u128),
    NoInstances,
    MissingCallee(Vec<String>),
    Failed(String),
    HardRefused(String),
}

impl DeltaResult {
    fn reason(&self) -> String {
        match self {
            Self::Compiled(_, _) => "compiled".to_string(),
            Self::NoInstances => "no instances in export".to_string(),
            Self::MissingCallee(msgs) => format!("missing callee: {}", msgs.join("; ")),
            Self::Failed(msg) | Self::HardRefused(msg) => msg.clone(),
        }
    }
}

fn is_no_instances_refusal(err: &nanorust_front::Error) -> bool {
    matches!(
        err,
        nanorust_front::Error::Unsupported("generic fn without instances in the export", _)
            | nanorust_front::Error::Unsupported("fn without a mono item in the export", _)
    )
}

fn transitive_dirty_deps(deps: &[Vec<usize>], start: usize, root_idx: usize, all_dirty: &BTreeSet<usize>) -> Vec<usize> {
    let mut visited = vec![false; deps.len()];
    let mut stack = Vec::with_capacity(16);
    if start < visited.len() {
        visited[start] = true;
        stack.push(start);
    }
    let mut out = Vec::new();
    while let Some(idx) = stack.pop() {
        if idx != start && idx != root_idx && all_dirty.contains(&idx) {
            out.push(idx);
        }
        for &dep in &deps[idx] {
            if dep < visited.len() && !visited[dep] {
                visited[dep] = true;
                stack.push(dep);
            }
        }
    }
    out.sort_unstable();
    out
}

#[allow(clippy::too_many_arguments)]
fn compile_delta_object(
    full_table: Option<&crate_table::Table>,
    parsed_cache: &mut HashMap<String, SourceFile>,
    changed_paths: &HashSet<String>,
    root_file: &str,
    edition: Edition,
    local_static: &'static [u8],
    deps_static: Vec<&'static [u8]>,
    panic_symbols: HashMap<String, (String, Signature)>,
    cfg: Vec<(String, Option<String>)>,
    overflow_checks: bool,
    upstream_shard_dirs: Vec<PathBuf>,
    only: &HashSet<String>,
    allow_no_instances: bool,
    trace: bool,
    start: Instant,
) -> DeltaResult {
    let cfg_ref = cfg.clone();
    let target_cfg = Target {
        record: local_static,
        deps: deps_static,
        panic_symbols,
        cfg: Some(cfg),
        overflow_checks,
    };
    let splice = match full_table {
        Some(table) => compile_bodies_with_upstream(table, &mut DiskSources, target_cfg, upstream_shard_dirs, Some(only)),
        None => {
            let only_fn_names = extract_only_fn_names(only);
            let expand_sf = |sf: SourceFile| -> SourceFile {
                if only_fn_names.is_empty()
                    || (!changed_paths.is_empty() && !changed_paths.contains(&sf.path))
                    || !sf.source.contains('!')
                    || !only_fn_names.iter().any(|name| sf.source.contains(*name))
                {
                    return sf;
                }
                let (source, file) = nanorust_front::macros::expand_only_parsed(
                    sf.source,
                    sf.file,
                    &sf.path,
                    edition,
                    overflow_checks,
                    Some(&cfg_ref),
                    &only_fn_names,
                );
                SourceFile {
                    path: sf.path,
                    source,
                    file,
                }
            };
            let norm_root = crate_table::normalize(root_file);
            let root_sf = expand_sf(match parsed_cache.remove(&norm_root) {
                Some(sf) => sf,
                None => {
                    let Ok(source) = fs::read_to_string(&norm_root) else {
                        return DeltaResult::Failed(format!("read root source {norm_root}"));
                    };
                    let mut file = nanorust_syntax::File::default();
                    if file.parse(&source, edition).is_some() {
                        return DeltaResult::Failed(format!("parse root source {norm_root}"));
                    }
                    SourceFile {
                        path: norm_root,
                        source,
                        file,
                    }
                }
            });
            let mut load = |parent_path: &str, name: &str, _prefix: &str| -> Option<SourceFile> {
                let dir = Path::new(parent_path).parent().unwrap_or(Path::new(""));
                let stem = Path::new(parent_path).file_stem().and_then(|s| s.to_str()).unwrap_or("");
                let is_root_like = matches!(stem, "lib" | "main" | "mod");
                let mut candidates = Vec::new();
                if is_root_like {
                    candidates.push(dir.join(format!("{name}.rs")));
                    candidates.push(dir.join(name).join("mod.rs"));
                } else {
                    candidates.push(dir.join(stem).join(format!("{name}.rs")));
                    candidates.push(dir.join(stem).join(name).join("mod.rs"));
                    candidates.push(dir.join(format!("{name}.rs")));
                    candidates.push(dir.join(name).join("mod.rs"));
                }
                for cand in candidates {
                    let norm = crate_table::normalize(&cand.to_string_lossy());
                    if let Some(sf) = parsed_cache.remove(&norm) {
                        return Some(expand_sf(sf));
                    }
                    if let Ok(source) = fs::read_to_string(&norm) {
                        let mut file = nanorust_syntax::File::default();
                        if file.parse(&source, edition).is_some() {
                            return None;
                        }
                        return Some(expand_sf(SourceFile { path: norm, source, file }));
                    }
                }
                None
            };
            splice_crate_with_upstream(root_sf, &mut load, target_cfg, upstream_shard_dirs, Some(only))
        }
    };
    let splice = match splice {
        Ok(s) => s,
        Err(e) => {
            let msg = format!("compile_bodies err: {e:?}");
            if trace {
                eprintln!("nanorust-fastpath: {msg} ({:.1} ms)", start.elapsed().as_secs_f64() * 1e3);
            }
            return DeltaResult::Failed(msg);
        }
    };
    if trace {
        let phase_str: Vec<String> = splice.phases.iter().skip(1).map(|(n, _, ms)| format!("{n}={ms:.1}ms")).collect();
        eprintln!(
            "nanorust-fastpath: phases [{}] total={:.1}ms",
            phase_str.join(" "),
            start.elapsed().as_secs_f64() * 1e3
        );
    }
    if !splice.refused.is_empty() {
        let only_no_instances = allow_no_instances && splice.refused.iter().all(|(_, err)| is_no_instances_refusal(err));
        if !only_no_instances {
            let mut summary_parts = Vec::with_capacity(splice.refused.len());
            let mut missing_msgs = Vec::new();
            for (sym, err) in &splice.refused {
                let s = format!("{sym}: {err:?}");
                if trace {
                    eprintln!("nanorust-fastpath: refused {s}");
                }
                summary_parts.push(s);
                if let nanorust_front::Error::Missing(msg) = err {
                    missing_msgs.push(msg.clone());
                }
            }
            let summary = summary_parts.join("; ");
            let all_missing_callee = splice.refused.iter().all(|(_, err)| match err {
                nanorust_front::Error::Missing(msg) => msg.contains("callee instance missing"),
                _ => false,
            });
            if all_missing_callee {
                return DeltaResult::MissingCallee(missing_msgs);
            }
            let all_hard = splice.refused.iter().all(|(_, err)| match err {
                nanorust_front::Error::Missing(msg) => !msg.contains("callee instance missing"),
                _ => true,
            });
            return if all_hard {
                DeltaResult::HardRefused(summary)
            } else {
                DeltaResult::Failed(summary)
            };
        }
        if splice.bodies.is_empty() {
            return DeltaResult::NoInstances;
        }
    } else if splice.bodies.is_empty() {
        return DeltaResult::Failed("splice produced 0 bodies".to_string());
    }
    let obj_t0 = Instant::now();
    match patch::compile_object(&splice.module) {
        Ok(o) => DeltaResult::Compiled(o, obj_t0.elapsed().as_micros()),
        Err(e) => {
            let msg = format!("codegen err: {e}");
            if trace {
                eprintln!("nanorust-fastpath: {msg}");
            }
            DeltaResult::Failed(msg)
        }
    }
}

fn nrx_crate_prefix(path: &Path) -> Option<&str> {
    let stem = path.file_stem()?.to_str()?;
    let (name, _) = stem.rsplit_once('-')?;
    Some(name)
}

fn has_inline_always_in_text(text: &str, fn_name: &str) -> bool {
    let needle = format!("fn {fn_name}");
    let lines: Vec<&str> = text.lines().collect();
    for (idx, line) in lines.iter().enumerate() {
        if line.contains(&needle) {
            let start = idx.saturating_sub(4);
            for prev in &lines[start..=idx] {
                if prev.contains("inline(always)") {
                    return true;
                }
            }
        }
    }
    false
}

fn has_inline_always_near(source_path: &str, fn_name: &str) -> bool {
    let Ok(text) = fs::read_to_string(source_path) else {
        return false;
    };
    has_inline_always_in_text(&text, fn_name)
}

type MappedSession = (Vec<&'static [u8]>, Option<(&'static [u8], u64)>, BTreeSet<String>);

fn extract_only_fn_names(only: &HashSet<String>) -> HashSet<&str> {
    only.iter()
        .filter_map(|key| {
            let name = last_segment(key).strip_prefix("fn ")?;
            Some(name.split_once('#').map_or(name, |(n, _)| n))
        })
        .collect()
}

fn matching_mono_symbols(bufs: &[&[u8]], local_krate: &[u8], only_names: &HashSet<&str>) -> BTreeSet<String> {
    let mut symbols = BTreeSet::new();
    if only_names.is_empty() {
        return symbols;
    }
    let only_bytes: HashSet<&[u8]> = only_names.iter().map(|s| s.as_bytes()).collect();
    for buf in bufs {
        let Ok(rec) = nanorust_export::Record::open(buf) else {
            continue;
        };
        let rows = rec.rows(nanorust_export::S::MonoDef);
        for row in 0..rows {
            if rec.u8(nanorust_export::S::MonoKind, row) == nanorust_export::schema::MONO_STATIC {
                continue;
            }
            let def = rec.u32(nanorust_export::S::MonoDef, row);
            let def_name = rec.str_bytes(rec.u32(nanorust_export::S::DefName, def as usize));
            if only_bytes.contains(def_name) && rec.str_bytes(rec.u32(nanorust_export::S::DefKrate, def as usize)) == local_krate {
                symbols.insert(rec.str(rec.u32(nanorust_export::S::MonoSymbol, row)).to_string());
            }
        }
    }
    symbols
}

pub fn try_live_patch(
    units: &Units,
    deps: &[Vec<usize>],
    root_dirty: &BTreeSet<usize>,
    all_dirty: &BTreeSet<usize>,
    changes: &[String],
    target: &Path,
) -> Option<(LivePatchReport, bool)> {
    let start = Instant::now();
    let trace = std::env::var("NANORUST_FASTPATH_TRACE").is_ok_and(|v| v == "1");
    let strict = strict_mode();
    if !enabled() || root_dirty.is_empty() || root_dirty.len() > 8 || changes.is_empty() {
        return None;
    }
    if !changes.iter().all(|path| path.ends_with(".rs")) {
        return None;
    }
    let mut inc_cache = IncDirCache::new();
    if root_dirty.len() == 1 {
        let root_idx = *root_dirty.iter().next()?;
        return try_live_patch_root(
            units,
            deps,
            root_idx,
            all_dirty,
            changes,
            target,
            &mut inc_cache,
            start,
            trace,
            strict,
        );
    }
    let mut dependents: Vec<Vec<usize>> = vec![Vec::new(); deps.len()];
    for (index, list) in deps.iter().enumerate() {
        for &dep in list {
            if dep < dependents.len() {
                dependents[dep].push(index);
            }
        }
    }
    let mut total_symbols = 0usize;
    let mut total_bytes = 0usize;
    let mut any_lib = false;
    let mut patched_paths: Vec<PathBuf> = Vec::new();
    let mut visited = vec![false; deps.len()];
    let mut stack = Vec::with_capacity(32);
    for &root_idx in root_dirty {
        visited.fill(false);
        stack.clear();
        let mut sub_dirty = BTreeSet::new();
        if root_idx < visited.len() {
            visited[root_idx] = true;
            stack.push(root_idx);
            sub_dirty.insert(root_idx);
        }
        while let Some(node) = stack.pop() {
            for &next in &dependents[node] {
                if !visited[next] {
                    visited[next] = true;
                    sub_dirty.insert(next);
                    stack.push(next);
                }
            }
        }
        let (report, is_lib) = try_live_patch_root(
            units,
            deps,
            root_idx,
            &sub_dirty,
            changes,
            target,
            &mut inc_cache,
            start,
            trace,
            strict,
        )?;
        total_symbols += report.symbols;
        total_bytes += report.bytes;
        patched_paths.extend(report.patched_paths);
        any_lib |= is_lib;
    }
    Some((
        LivePatchReport {
            units: all_dirty.len(),
            symbols: total_symbols,
            bytes: total_bytes,
            elapsed_ms: start.elapsed().as_secs_f64() * 1000.0,
            patched_paths,
        },
        any_lib,
    ))
}

#[allow(clippy::too_many_arguments)]
fn try_live_patch_root(
    units: &Units,
    deps: &[Vec<usize>],
    root_idx: usize,
    all_dirty: &BTreeSet<usize>,
    changes: &[String],
    target: &Path,
    inc_cache: &mut IncDirCache,
    start: Instant,
    trace: bool,
    strict: bool,
) -> Option<(LivePatchReport, bool)> {
    let stage_t0 = Instant::now();
    let root_unit = &units.units[root_idx];
    if root_unit.is_build_script() {
        return None;
    }
    let root_inv = nanorust::invocation::parse(&root_unit.argv[1..]).ok()?;
    if is_optimized(&root_inv.args) {
        return None;
    }
    let root_types = crate_types(&root_inv.args);
    if root_types.iter().any(|ct| ct == "proc-macro") {
        return None;
    }
    let mut stages = StageTrace::new(&root_inv.crate_name);
    let target_desc = if root_types.is_empty() {
        "bin".to_string()
    } else {
        root_types.join(",")
    };
    let empty_only: HashSet<String> = HashSet::new();
    let edition = crate::neutral::edition_of(&root_inv.args);
    let root_file = resolve_path(&root_inv.source, &root_unit.cwd);
    let Some(incremental) = root_inv.incremental.as_deref() else {
        refuse_body_edit(
            strict,
            trace,
            &stages,
            start,
            &root_inv.crate_name,
            &target_desc,
            changes,
            &empty_only,
            "incremental compilation disabled",
        );
        return None;
    };
    let inc_path = PathBuf::from(resolve_path(incremental, &root_unit.cwd));
    let session_dir = match latest_session_cached(inc_cache, &inc_path, &root_inv.crate_name, Some(&root_file)) {
        Some(dir) => dir,
        None => {
            let key_file = inc_path.join(format!("{}.seed-key", root_inv.crate_name));
            let seeded = fs::read_to_string(&key_file)
                .ok()
                .and_then(|hex| nanorust::sha256::Digest::from_hex(hex.trim()))
                .and_then(|key| {
                    let store_path = crate::config::Config::from_env().store?;
                    let store = crate::store::Store::open_existing(&store_path).ok()?;
                    crate::incremental::seed_by_key(&store, &key, &inc_path, &root_inv.crate_name)
                        .ok()
                        .filter(|ok| *ok)
                })
                .is_some();
            if seeded {
                inc_cache.dirs.remove(&inc_path);
                inc_cache.sessions.remove(&(inc_path.clone(), root_inv.crate_name.clone()));
                match latest_session_cached(inc_cache, &inc_path, &root_inv.crate_name, Some(&root_file)) {
                    Some(dir) => dir,
                    None => {
                        refuse_body_edit(
                            strict,
                            trace,
                            &stages,
                            start,
                            &root_inv.crate_name,
                            &target_desc,
                            changes,
                            &empty_only,
                            "no incremental session after seed",
                        );
                        return None;
                    }
                }
            } else {
                refuse_body_edit(
                    strict,
                    trace,
                    &stages,
                    start,
                    &root_inv.crate_name,
                    &target_desc,
                    changes,
                    &empty_only,
                    "no incremental session",
                );
                return None;
            }
        }
    };
    let syntax_path = session_dir.join(SYNTAX_TABLE);
    let Some(old_syntax) = map_file(&syntax_path) else {
        refuse_body_edit(
            strict,
            trace,
            &stages,
            start,
            &root_inv.crate_name,
            &target_desc,
            changes,
            &empty_only,
            "missing nanorust-syntax.bin",
        );
        return None;
    };
    let Ok(old_rec) = crate_table::Record::parse(old_syntax) else {
        refuse_body_edit(
            strict,
            trace,
            &stages,
            start,
            &root_inv.crate_name,
            &target_desc,
            changes,
            &empty_only,
            "corrupt nanorust-syntax.bin",
        );
        return None;
    };
    stages.session_us = stage_t0.elapsed().as_micros();
    let diff_t0 = Instant::now();

    let root_is_test = is_test_build(&root_inv.args);
    let root_is_elf = root_is_test || root_types.iter().any(|ct| ct == "bin" || ct == "cdylib" || ct == "dylib");
    let root_is_staticlib = !root_is_test && root_types.iter().any(|ct| ct == "staticlib");
    let root_is_rlib = !root_is_test && root_types.iter().any(|ct| ct == "lib" || ct == "rlib");
    let is_root_bin = root_is_elf && !root_is_staticlib && !root_is_rlib && all_dirty.len() == 1;
    let has_non_elf = root_is_rlib || root_is_staticlib;
    let is_lib_edit = !is_root_bin || has_non_elf;
    let cfg = cfg_from_args(&root_inv.args);
    let overflow_checks = overflow_checks_from_args(&root_inv.args);

    enum FastDiff {
        BodyOnly(HashSet<String>, Vec<u8>, HashMap<String, SourceFile>, bool, bool),
        NotBodyOnly,
        Fallback,
    }

    let fast_diff = (|| -> FastDiff {
        let norm_root = crate_table::normalize(&root_file);
        let rel_root = Path::new(&norm_root)
            .strip_prefix(&root_unit.cwd)
            .ok()
            .map(|p| crate_table::normalize(&p.to_string_lossy()));
        let rec_root = old_rec.root();
        let root_matches = rec_root == norm_root
            || rel_root.as_deref() == Some(rec_root)
            || rec_root.ends_with(&format!("/{}", root_inv.source))
            || rec_root == root_inv.source
            || strip_ws_alias(rec_root).is_some_and(|tail| norm_root.ends_with(tail));
        if !root_matches {
            return FastDiff::Fallback;
        }
        let files_n = old_rec.file_count();
        let entries_n = old_rec.entry_count();
        if old_syntax.len() < crate_table::HEADER_BYTES {
            return FastDiff::Fallback;
        }
        let strings_off = u32::from_le_bytes(old_syntax[40..44].try_into().unwrap()) as usize;
        if strings_off != crate_table::HEADER_BYTES + crate_table::FILE_BYTES * files_n + crate_table::ENTRY_BYTES * entries_n {
            return FastDiff::Fallback;
        }
        let mut fi_by_path: HashMap<String, usize> = HashMap::with_capacity(files_n);
        for fi in 0..files_n {
            let (p, _, present) = old_rec.file(fi);
            if present {
                let abs = crate_table::normalize(&resolve_path(p, &root_unit.cwd));
                fi_by_path.insert(abs, fi);
                fi_by_path.insert(p.to_string(), fi);
                if let Some(stripped) = p.strip_prefix("/nanorust/ws/") {
                    fi_by_path.insert(stripped.to_string(), fi);
                    fi_by_path.insert(crate_table::normalize(&resolve_path(stripped, &root_unit.cwd)), fi);
                }
                if let Some(stripped) = strip_ws_alias(p) {
                    fi_by_path.insert(stripped.to_string(), fi);
                    fi_by_path.insert(crate_table::normalize(&resolve_path(stripped, &root_unit.cwd)), fi);
                }
            }
        }
        let root_dir = Path::new(&norm_root).parent().unwrap_or(Path::new(""));
        let mut changed_fis: Vec<(usize, String)> = Vec::new();
        let mut seen_fi: BTreeSet<usize> = BTreeSet::new();
        for changed_path in changes {
            let norm = crate_table::normalize(&resolve_path(changed_path, &root_unit.cwd));
            let rel = Path::new(&norm)
                .strip_prefix(&root_unit.cwd)
                .ok()
                .map(|p| crate_table::normalize(&p.to_string_lossy()));
            let found = fi_by_path
                .get(&norm)
                .copied()
                .or_else(|| rel.as_deref().and_then(|r| fi_by_path.get(r).copied()));
            if let Some(fi) = found {
                if seen_fi.insert(fi) {
                    changed_fis.push((fi, norm));
                }
            } else if norm.ends_with(".rs") && Path::new(&norm).starts_with(root_dir) {
                return FastDiff::Fallback;
            }
        }
        if changed_fis.is_empty() {
            return FastDiff::Fallback;
        }
        let mut new_syntax = old_syntax.to_vec();
        let mut only = HashSet::new();
        let mut parsed_cache: HashMap<String, SourceFile> = HashMap::new();
        let mut all_cfg_off = true;
        let mut rlib_safe = true;
        for (fi, path) in changed_fis {
            let Ok(bytes) = fs::read(&path) else {
                return FastDiff::Fallback;
            };
            let Ok(source) = String::from_utf8(bytes.clone()) else {
                return FastDiff::NotBodyOnly;
            };
            let mut file = nanorust_syntax::File::default();
            if file.parse(&source, edition).is_some() {
                return FastDiff::NotBodyOnly;
            }
            let mut items = Vec::new();
            nanorust_syntax::identity::items(&source, &file.tokens, &file.ast, &mut items);
            let mut old_entries: Vec<(usize, crate_table::EntryView<'_>)> = Vec::new();
            let mut prefix: Option<String> = None;
            for ei in 0..entries_n {
                let e = old_rec.entry(ei);
                if e.file == fi as u32 {
                    if e.key.contains("#include ") {
                        return FastDiff::Fallback;
                    }
                    if let Some(p) = e.key.strip_suffix(crate_table::FILE_KEY) {
                        prefix = Some(p.to_string());
                    }
                    old_entries.push((ei, e));
                }
            }
            let Some(prefix) = prefix else {
                return FastDiff::Fallback;
            };
            let mut seen_keys: HashMap<String, u32> = HashMap::new();
            let mut new_entries: Vec<(String, u32, u32, u128, u128, u128, usize)> = Vec::with_capacity(items.len());
            let mut has_macro_item = false;
            for (item_idx, item) in items.iter().enumerate() {
                if matches!(
                    item.kind,
                    nanorust_syntax::ast::N::ItemMacCall | nanorust_syntax::ast::N::ItemMacroRules
                ) {
                    has_macro_item = true;
                }
                let base_key = if item.key.is_empty() {
                    format!("{prefix}{}", crate_table::FILE_KEY)
                } else {
                    format!("{prefix}{}", item.key)
                };
                let count = seen_keys.entry(base_key.clone()).or_insert(0);
                *count += 1;
                let key = if *count == 1 { base_key } else { format!("{base_key}#{}", *count) };
                new_entries.push((key, item.kind as u32, item.anchor, item.interface, item.body, item.layout, item_idx));
            }
            new_entries.sort_by(|a, b| a.0.cmp(&b.0));
            if new_entries.len() != old_entries.len() {
                if has_macro_item {
                    return FastDiff::Fallback;
                }
                return FastDiff::NotBodyOnly;
            }
            let mut changed_item_indices: Vec<usize> = Vec::new();
            let mut anchor_moved = vec![false; items.len()];
            for ((ei, old_e), (key, kind, anchor, interface, body, layout, item_idx)) in old_entries.iter().zip(new_entries) {
                if old_e.key != key || old_e.kind != kind || old_e.interface != interface {
                    return FastDiff::NotBodyOnly;
                }
                if old_e.anchor != anchor {
                    anchor_moved[item_idx] = true;
                }
                if old_e.body != body {
                    if old_e.key.ends_with(crate_table::FILE_KEY) {
                        return FastDiff::NotBodyOnly;
                    }
                    let Some(fn_name) = last_segment(&key).strip_prefix("fn ") else {
                        return FastDiff::NotBodyOnly;
                    };
                    let base_fn_name = fn_name.split_once('#').map_or(fn_name, |(name, _)| name);
                    if has_inline_always_in_text(&source, base_fn_name) {
                        return FastDiff::NotBodyOnly;
                    }
                    changed_item_indices.push(item_idx);
                    only.insert(key);
                }
                let base = crate_table::HEADER_BYTES + crate_table::FILE_BYTES * files_n + crate_table::ENTRY_BYTES * (*ei);
                new_syntax[base + 16..base + 20].copy_from_slice(&anchor.to_le_bytes());
                new_syntax[base + 40..base + 56].copy_from_slice(&body.to_le_bytes());
                new_syntax[base + 56..base + 72].copy_from_slice(&layout.to_le_bytes());
            }
            let mut hasher = nanorust_syntax::hash::Hasher::new();
            hasher.bytes(&bytes);
            let content_hash = hasher.finish();
            let fbase = crate_table::HEADER_BYTES + crate_table::FILE_BYTES * fi;
            new_syntax[fbase + 8..fbase + 24].copy_from_slice(&content_hash.to_le_bytes());
            if rlib_safe && !changed_item_indices.is_empty() {
                for &idx in &changed_item_indices {
                    if !is_rlib_safe_fn(&source, &file.tokens, &items, idx) {
                        rlib_safe = false;
                        break;
                    }
                }
            }
            let sf = SourceFile {
                path: path.clone(),
                source,
                file,
            };
            if all_cfg_off && !changed_item_indices.is_empty() {
                let src = sf.src();
                let mut disabled = vec![false; items.len()];
                for (i, item) in items.iter().enumerate() {
                    let parent_off = item.parent != nanorust_syntax::identity::ROOT && disabled[item.parent as usize];
                    let self_off = !item.key.is_empty() && item_cfg_off(&src, &cfg, item.node);
                    disabled[i] = parent_off || self_off;
                }
                let min_changed_tok = changed_item_indices
                    .iter()
                    .map(|&idx| items[idx].token_lo)
                    .min()
                    .unwrap_or(u32::MAX);
                let all_changed_disabled = changed_item_indices.iter().all(|&idx| disabled[idx]);
                let no_active_shifted = items
                    .iter()
                    .enumerate()
                    .all(|(j, item)| item.key.is_empty() || disabled[j] || item.token_lo <= min_changed_tok || !anchor_moved[j]);
                if !all_changed_disabled || !no_active_shifted {
                    all_cfg_off = false;
                }
            }
            parsed_cache.insert(path, sf);
        }
        if only.is_empty() {
            return FastDiff::NotBodyOnly;
        }
        FastDiff::BodyOnly(only, new_syntax, parsed_cache, all_cfg_off, rlib_safe)
    })();

    let (only, new_syntax, mut parsed_cache, full_table, all_cfg_off, rlib_safe) = match fast_diff {
        FastDiff::BodyOnly(only, new_syntax, cache, cfg_off_only, rlib_ok) => (only, new_syntax, cache, None, cfg_off_only, rlib_ok),
        FastDiff::NotBodyOnly => {
            if trace {
                eprintln!(
                    "nanorust-fastpath: decline: not body_only ({:.1} ms)",
                    start.elapsed().as_secs_f64() * 1e3
                );
            }
            return None;
        }
        FastDiff::Fallback => {
            let table = crate_table::build(&root_file, edition, "", &mut DiskSources).ok()?;
            let mut new_syntax = Vec::new();
            crate_table::encode(&table, &mut new_syntax);
            let new_rec = crate_table::Record::parse(&new_syntax).ok()?;
            let mut diff_changes = Vec::new();
            crate_table::diff(&old_rec, &new_rec, &mut diff_changes);
            if !crate_table::body_only(&diff_changes) {
                if trace {
                    eprintln!("nanorust-fastpath: decline: not body_only");
                }
                return None;
            }
            let mut only: HashSet<String> = HashSet::new();
            for (key, change) in &diff_changes {
                if *change == Change::Body {
                    let Some(fn_name) = last_segment(key).strip_prefix("fn ") else {
                        if trace {
                            eprintln!("nanorust-fastpath: decline: non-fn body change {key}");
                        }
                        return None;
                    };
                    if changes.iter().any(|path| has_inline_always_near(path, fn_name)) {
                        return None;
                    }
                    only.insert((*key).to_string());
                }
            }
            if only.is_empty() {
                return None;
            }
            (only, new_syntax, HashMap::new(), Some(table), false, false)
        }
    };

    stages.diff_us = diff_t0.elapsed().as_micros();
    if all_cfg_off {
        let _ = crate::store::write_atomic(&syntax_path, &new_syntax, 0o644);
        let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
        if trace {
            stages.emit(start.elapsed().as_micros());
            eprintln!("nanorust-fastpath: cfg-disabled no-op ({elapsed_ms:.1} ms)");
        }
        return Some((
            LivePatchReport {
                units: all_dirty.len(),
                symbols: 0,
                bytes: 0,
                elapsed_ms,
                patched_paths: Vec::new(),
            },
            false,
        ));
    }

    let targets_t0 = Instant::now();
    type BinSessionKey = (PathBuf, String, String);
    let mut bin_targets: Vec<(usize, PathBuf, Vec<PathBuf>, Option<BinSessionKey>)> = Vec::new();
    let mut elf_candidates: Vec<(usize, &crate::direct::Unit, Option<BinSessionKey>)> = Vec::new();
    let mut archive_targets: Vec<(PathBuf, Vec<PathBuf>)> = Vec::new();
    if root_is_staticlib {
        if !rlib_safe {
            refuse_body_edit(
                strict,
                trace,
                &stages,
                start,
                &root_inv.crate_name,
                &target_desc,
                changes,
                &only,
                "staticlib edit is not rlib-safe",
            );
            return None;
        }
        let outs = archive_outputs_for_unit(root_unit, ".a");
        if outs.is_empty() {
            refuse_body_edit(
                strict,
                trace,
                &stages,
                start,
                &root_inv.crate_name,
                &target_desc,
                changes,
                &only,
                "staticlib archive output missing",
            );
            return None;
        }
        archive_targets.extend(outs);
    }
    if root_is_rlib && (root_is_elf || root_is_staticlib) {
        if !rlib_safe {
            refuse_body_edit(
                strict,
                trace,
                &stages,
                start,
                &root_inv.crate_name,
                &target_desc,
                changes,
                &only,
                "rlib+elf/staticlib edit is not rlib-safe",
            );
            return None;
        }
        archive_targets.extend(archive_outputs_for_unit(root_unit, ".rlib"));
    }
    if !is_root_bin {
        for &idx in all_dirty {
            if idx == root_idx {
                continue;
            }
            let unit = &units.units[idx];
            if unit.is_build_script() {
                refuse_body_edit(
                    strict,
                    trace,
                    &stages,
                    start,
                    &root_inv.crate_name,
                    &target_desc,
                    changes,
                    &only,
                    "dependent unit is a build script",
                );
                return None;
            }
            let Ok(inv) = nanorust::invocation::parse(&unit.argv[1..]) else {
                refuse_body_edit(
                    strict,
                    trace,
                    &stages,
                    start,
                    &root_inv.crate_name,
                    &target_desc,
                    changes,
                    &only,
                    "failed to parse dependent unit invocation",
                );
                return None;
            };
            if is_optimized(&inv.args) {
                refuse_body_edit(
                    strict,
                    trace,
                    &stages,
                    start,
                    &root_inv.crate_name,
                    &target_desc,
                    changes,
                    &only,
                    "dependent unit is optimized",
                );
                return None;
            }
            let cts = crate_types(&inv.args);
            if cts.iter().any(|ct| ct == "proc-macro") {
                refuse_body_edit(
                    strict,
                    trace,
                    &stages,
                    start,
                    &root_inv.crate_name,
                    &target_desc,
                    changes,
                    &only,
                    "dependent unit is proc-macro",
                );
                return None;
            }
            let is_elf_dep = is_test_build(&inv.args) || cts.iter().any(|ct| ct == "bin" || ct == "cdylib" || ct == "dylib");
            let is_static_dep = !is_test_build(&inv.args) && cts.iter().any(|ct| ct == "staticlib");
            if is_elf_dep {
                let sess_key = inv.incremental.as_deref().map(|inc| {
                    let bin_root = resolve_path(&inv.source, &unit.cwd);
                    (PathBuf::from(resolve_path(inc, &unit.cwd)), inv.crate_name, bin_root)
                });
                elf_candidates.push((idx, unit, sess_key));
            }
            if is_static_dep {
                if !rlib_safe {
                    refuse_body_edit(
                        strict,
                        trace,
                        &stages,
                        start,
                        &root_inv.crate_name,
                        &target_desc,
                        changes,
                        &only,
                        "dependent staticlib edit is not rlib-safe",
                    );
                    return None;
                }
                let outs = archive_outputs_for_unit(unit, ".a");
                if outs.is_empty() {
                    refuse_body_edit(
                        strict,
                        trace,
                        &stages,
                        start,
                        &root_inv.crate_name,
                        &target_desc,
                        changes,
                        &only,
                        "dependent staticlib archive output missing",
                    );
                    return None;
                }
                archive_targets.extend(outs);
            }
        }
    }

    let export_dir = target.join(EXPORT_DIRECTORY);
    let Some(local_static) = map_file(&session_dir.join(SESSION_RECORD)) else {
        refuse_body_edit(
            strict,
            trace,
            &stages,
            start,
            &root_inv.crate_name,
            &target_desc,
            changes,
            &only,
            "missing nanorust-export.bin",
        );
        return None;
    };
    let Ok(local_meta) = nanorust_export::Record::open(local_static) else {
        refuse_body_edit(
            strict,
            trace,
            &stages,
            start,
            &root_inv.crate_name,
            &target_desc,
            changes,
            &only,
            "corrupt nanorust-export.bin",
        );
        return None;
    };
    let local_krate = local_meta.krate().to_string();
    let local_stable = local_meta.stable_crate_id();
    let only_names = extract_only_fn_names(&only);
    let mut only_hashes: Vec<u64> = only_names.iter().map(|n| fnv1a_bytes(n.as_bytes())).collect();
    only_hashes.sort_unstable();
    only_hashes.dedup();
    let (seed_hashes, mut std_tags) = collect_body_seed_hashes(&only, &only_names, changes, &parsed_cache);
    let mut changed_paths: HashSet<String> = HashSet::with_capacity(changes.len());
    let mut has_for_loop = false;
    let mut has_try_op = false;
    for path in changes {
        let norm = crate_table::normalize(&resolve_path(path, &root_unit.cwd));
        if let Some(sf) = parsed_cache.get(&norm) {
            if !has_for_loop && sf.source.contains("for ") {
                has_for_loop = true;
            }
            if !has_try_op && sf.source.contains('?') {
                has_try_op = true;
            }
        }
        changed_paths.insert(norm);
    }
    if has_for_loop {
        std_tags.push(fnv1a_bytes(b"into_iter"));
        std_tags.push(fnv1a_bytes(b"next"));
    }
    if has_try_op {
        std_tags.push(fnv1a_bytes(b"branch"));
        std_tags.push(fnv1a_bytes(b"from_residual"));
        std_tags.push(fnv1a_bytes(b"from"));
    }
    std_tags.sort_unstable();
    std_tags.dedup();
    let file_idents = collect_file_idents(changes, &parsed_cache);

    let norm_root_path = crate_table::normalize(&root_file);
    let files_to_preparse: Vec<String> = if full_table.is_none() && old_rec.file_count() <= 1024 {
        let selective = old_rec.file_count() > 48;
        let mut out = Vec::with_capacity(old_rec.file_count().min(64));
        for fi in 0..old_rec.file_count() {
            let (p, _, present) = old_rec.file(fi);
            if present {
                let abs = crate_table::normalize(&resolve_path(p, &root_unit.cwd));
                if parsed_cache.contains_key(&abs) {
                    continue;
                }
                if selective && abs != norm_root_path {
                    let stem = Path::new(&abs).file_stem().and_then(|s| s.to_str()).unwrap_or("");
                    let parent_stem = Path::new(&abs)
                        .parent()
                        .and_then(|d| d.file_name())
                        .and_then(|s| s.to_str())
                        .unwrap_or("");
                    if !file_idents.contains(stem) && !(stem == "mod" && file_idents.contains(parent_stem)) {
                        continue;
                    }
                }
                out.push(abs);
            }
        }
        out
    } else {
        Vec::new()
    };

    let (
        root_bin_outs,
        cand_bin_outs,
        all_export_paths,
        local_shards,
        mut local_shards_pruned,
        local_only_hit,
        local_missed_tags,
        panic_map,
        preparsed,
        reachable_and_upstream,
    ) = std::thread::scope(|scope| {
        let preparse_h = scope.spawn(|| {
            if files_to_preparse.is_empty() {
                return Vec::new();
            }
            let threads = std::thread::available_parallelism()
                .map_or(1, |c| c.get())
                .min(8)
                .min(files_to_preparse.len());
            if threads <= 1 {
                files_to_preparse
                    .iter()
                    .filter_map(|p| {
                        let source = fs::read_to_string(p).ok()?;
                        let mut file = nanorust_syntax::File::default();
                        if file.parse(&source, edition).is_some() {
                            return None;
                        }
                        Some((
                            p.clone(),
                            SourceFile {
                                path: p.clone(),
                                source,
                                file,
                            },
                        ))
                    })
                    .collect()
            } else {
                let chunk = files_to_preparse.len().div_ceil(threads);
                std::thread::scope(|inner| {
                    let handles: Vec<_> = files_to_preparse
                        .chunks(chunk)
                        .map(|slice| {
                            inner.spawn(move || {
                                slice
                                    .iter()
                                    .filter_map(|p| {
                                        let source = fs::read_to_string(p).ok()?;
                                        let mut file = nanorust_syntax::File::default();
                                        if file.parse(&source, edition).is_some() {
                                            return None;
                                        }
                                        Some((
                                            p.clone(),
                                            SourceFile {
                                                path: p.clone(),
                                                source,
                                                file,
                                            },
                                        ))
                                    })
                                    .collect::<Vec<_>>()
                            })
                        })
                        .collect();
                    let mut out = Vec::with_capacity(files_to_preparse.len());
                    for h in handles {
                        if let Ok(part) = h.join() {
                            out.extend(part);
                        }
                    }
                    out
                })
            }
        });
        let root_bin_h = scope.spawn(|| {
            if root_is_elf {
                binary_outputs_for_unit(root_unit)
            } else {
                Vec::new()
            }
        });
        let cand_h = scope.spawn(|| {
            let workers = std::thread::available_parallelism()
                .map_or(1, |c| c.get())
                .min(8)
                .min(elf_candidates.len());
            if workers <= 1 || elf_candidates.len() <= 2 {
                elf_candidates
                    .iter()
                    .map(|(_, u, _)| binary_outputs_for_unit(u))
                    .collect::<Vec<_>>()
            } else {
                let chunk = elf_candidates.len().div_ceil(workers);
                std::thread::scope(|inner| {
                    let handles: Vec<_> = elf_candidates
                        .chunks(chunk)
                        .map(|slice| inner.spawn(move || slice.iter().map(|(_, u, _)| binary_outputs_for_unit(u)).collect::<Vec<_>>()))
                        .collect();
                    let mut out = Vec::with_capacity(elf_candidates.len());
                    for h in handles {
                        if let Ok(part) = h.join() {
                            out.extend(part);
                        }
                    }
                    out
                })
            }
        });
        let export_dir_h = scope.spawn(|| {
            fs::read_dir(&export_dir).ok().map(|entries| {
                let mut paths: Vec<PathBuf> = entries
                    .flatten()
                    .map(|entry| entry.path())
                    .filter(|path| path.extension().and_then(|ext| ext.to_str()) == Some("nrx"))
                    .collect();
                paths.sort();
                paths
            })
        });
        let only_ref = &only_hashes;
        let tags_ref = &std_tags;
        let seed_ref = &seed_hashes;
        let shards_h = scope.spawn(|| map_shards_pruned_ex(&session_dir, only_ref, tags_ref, seed_ref, SHARD_SEED_FANOUT_MAX));
        let panics_h = scope.spawn(|| panics(&session_dir));
        let reachable_and_upstream = collect_reachable(units, deps, root_idx);
        let root_bin_outs = root_bin_h.join().unwrap_or_default();
        let cand_bin_outs = cand_h.join().unwrap_or_default();
        let all_export_paths = export_dir_h.join().ok().flatten();
        let (local_shards, local_shards_pruned, local_only_hit, local_missed_tags) = shards_h.join().unwrap_or_default();
        let panic_map = panics_h.join().unwrap_or_default();
        let preparsed = preparse_h.join().unwrap_or_default();
        (
            root_bin_outs,
            cand_bin_outs,
            all_export_paths,
            local_shards,
            local_shards_pruned,
            local_only_hit,
            local_missed_tags,
            panic_map,
            preparsed,
            reachable_and_upstream,
        )
    });
    stages.targets_us = targets_t0.elapsed().as_micros();

    if root_is_elf {
        if root_bin_outs.is_empty() {
            refuse_body_edit(
                strict,
                trace,
                &stages,
                start,
                &root_inv.crate_name,
                &target_desc,
                changes,
                &only,
                "root binary output or link state missing",
            );
            return None;
        }
        for bin_out in root_bin_outs {
            let uplifts = matching_uplifts(root_unit, &bin_out);
            bin_targets.push((root_idx, bin_out, uplifts, None));
        }
    }
    if !is_root_bin {
        for ((idx, unit, sess_key), outs) in elf_candidates.into_iter().zip(cand_bin_outs) {
            if outs.is_empty() {
                refuse_body_edit(
                    strict,
                    trace,
                    &stages,
                    start,
                    &root_inv.crate_name,
                    &target_desc,
                    changes,
                    &only,
                    "dependent binary output or link state missing",
                );
                return None;
            }
            for bin_out in outs {
                let uplifts = matching_uplifts(unit, &bin_out);
                bin_targets.push((idx, bin_out, uplifts, sess_key.clone()));
            }
        }
    }
    if !root_is_elf && bin_targets.is_empty() && archive_targets.is_empty() {
        if !rlib_safe || all_dirty.len() != 1 {
            refuse_body_edit(
                strict,
                trace,
                &stages,
                start,
                &root_inv.crate_name,
                &target_desc,
                changes,
                &only,
                "rlib-only edit is not rlib-safe or has dirty dependents without elf/staticlib outputs",
            );
            return None;
        }
        let outs = archive_outputs_for_unit(root_unit, ".rlib");
        if outs.is_empty() {
            refuse_body_edit(
                strict,
                trace,
                &stages,
                start,
                &root_inv.crate_name,
                &target_desc,
                changes,
                &only,
                "rlib output missing",
            );
            return None;
        }
        archive_targets.extend(outs);
    }
    for (p, sf) in preparsed {
        parsed_cache.entry(p).or_insert(sf);
    }

    let nrx_t0 = Instant::now();
    let (reachable, pending_upstream) = reachable_and_upstream;
    let direct_extern_set: HashSet<String> = direct_extern_crates(&root_inv.args).into_iter().collect();
    let mut resolved_upstream: Option<ResolvedUpstream> = None;
    let Some(all_export_paths) = all_export_paths else {
        refuse_body_edit(
            strict,
            trace,
            &stages,
            start,
            &root_inv.crate_name,
            &target_desc,
            changes,
            &only,
            "missing nanorust-export directory",
        );
        return None;
    };
    let nrx_paths: Vec<PathBuf> = all_export_paths
        .into_iter()
        .filter(|path| nrx_crate_prefix(path).is_none_or(|name| reachable.contains(name)))
        .collect();
    let local_check_end = local_shards.len();
    let mut all_deps_static: Vec<&'static [u8]> = Vec::with_capacity(local_shards.len() + nrx_paths.len());
    all_deps_static.extend(local_shards);

    let mut seen_crates: HashSet<u64> = HashSet::with_capacity(nrx_paths.len() + 8);
    seen_crates.insert(local_stable);
    let mut all_seen_crates: HashSet<u64> = HashSet::with_capacity(nrx_paths.len() + 8);
    all_seen_crates.insert(local_stable);
    let mut nrx_tier0_pruned = false;
    let mut deps_static = if let Some(tier0_paths) = prune_nrx_tier0(&nrx_paths, &file_idents) {
        nrx_tier0_pruned = true;
        let mut out = Vec::with_capacity(local_check_end + tier0_paths.len());
        out.extend_from_slice(&all_deps_static[..local_check_end]);
        append_unique_nrx(&mut out, &tier0_paths, &mut seen_crates);
        out
    } else if let Some(pruned_paths) = prune_nrx_paths_indexed(
        &export_dir,
        &nrx_paths,
        local_static,
        &all_deps_static[..local_check_end],
        &root_inv.args,
        root_is_test,
    ) {
        let mut out = Vec::with_capacity(local_check_end + pruned_paths.len());
        out.extend_from_slice(&all_deps_static[..local_check_end]);
        append_unique_nrx(&mut out, &pruned_paths, &mut seen_crates);
        out
    } else {
        let mapped_nrx = map_nrx_paths(&nrx_paths);
        let mut nrx_records: Vec<(&'static [u8], nanorust_export::Record<'static>)> = Vec::with_capacity(mapped_nrx.len());
        for mapped in mapped_nrx {
            if let Some(buf) = mapped
                && let Ok(rec) = nanorust_export::Record::open(buf)
            {
                let key = rec.stable_crate_id();
                if seen_crates.insert(key) {
                    all_seen_crates.insert(key);
                    all_deps_static.push(buf);
                    nrx_records.push((buf, rec));
                }
            }
        }
        write_nrx_index(&export_dir, &nrx_paths, &nrx_records);
        prune_dep_records(
            local_static,
            &all_deps_static[..local_check_end],
            &nrx_records,
            &root_inv.args,
            root_is_test,
        )
    };
    let mut all_deps_loaded = all_deps_static.len() > local_check_end;
    if !local_missed_tags.is_empty() && !pending_upstream.is_empty() {
        let peeked = peek_direct_upstream_std_tags(&pending_upstream, &direct_extern_set, &local_missed_tags, inc_cache);
        if !peeked.is_empty() {
            deps_static.extend(peeked);
        }
    }
    stages.nrx_us = nrx_t0.elapsed().as_micros();
    let upstream_shards_pruned = !pending_upstream.is_empty();
    let fast_upstream_dirs: Vec<PathBuf> = Vec::new();
    let mut shards_pruned = local_shards_pruned || upstream_shards_pruned || nrx_tier0_pruned;
    if trace {
        let total_mb = deps_static.iter().map(|b| b.len()).sum::<usize>() as f64 / (1024.0 * 1024.0);
        eprintln!(
            "nanorust-fastpath: deps={} ({total_mb:.1} MB, local_shards={local_check_end}, tier0_nrx={nrx_tier0_pruned}, up_pruned={upstream_shards_pruned})",
            deps_static.len()
        );
    }

    let mut total_symbols = 0usize;
    let mut total_bytes = 0usize;
    let mut patched_paths: Vec<PathBuf> = Vec::new();
    if bin_targets.is_empty() && !archive_targets.is_empty() {
        let arch_pruned = shards_pruned || !all_deps_loaded || deps_static.len() < all_deps_static.len();
        let compile_t0 = Instant::now();
        let pass1 = compile_delta_object(
            full_table.as_ref(),
            &mut parsed_cache,
            &changed_paths,
            &root_file,
            edition,
            local_static,
            deps_static,
            panic_map.clone(),
            cfg.clone(),
            overflow_checks,
            fast_upstream_dirs,
            &only,
            false,
            trace,
            start,
        );
        let delta_obj = match pass1 {
            DeltaResult::Compiled(bytes, obj_us) => {
                stages.obj_us += obj_us;
                bytes
            }
            DeltaResult::MissingCallee(missing_msgs) if arch_pruned => {
                if local_shards_pruned {
                    let full_local = map_shards(&session_dir);
                    let rest = all_deps_static.split_off(local_check_end);
                    all_deps_static = full_local;
                    all_deps_static.extend(rest);
                }
                if !all_deps_loaded {
                    append_unique_nrx(&mut all_deps_static, &nrx_paths, &mut all_seen_crates);
                }
                let up = resolve_upstream_bounded(
                    &pending_upstream,
                    &direct_extern_set,
                    &file_idents,
                    &only_hashes,
                    &std_tags,
                    &seed_hashes,
                    &missing_msgs,
                    inc_cache,
                );
                all_deps_static.extend(up.shards.iter().copied());
                let up_dirs = up.fallback_dirs;
                match compile_delta_object(
                    full_table.as_ref(),
                    &mut parsed_cache,
                    &changed_paths,
                    &root_file,
                    edition,
                    local_static,
                    all_deps_static,
                    panic_map,
                    cfg,
                    overflow_checks,
                    up_dirs,
                    &only,
                    false,
                    trace,
                    start,
                ) {
                    DeltaResult::Compiled(bytes, obj_us) => {
                        stages.obj_us += obj_us;
                        bytes
                    }
                    other => {
                        stages.compile_us += compile_t0.elapsed().as_micros();
                        refuse_body_edit(
                            strict,
                            trace,
                            &stages,
                            start,
                            &root_inv.crate_name,
                            &target_desc,
                            changes,
                            &only,
                            &other.reason(),
                        );
                        return None;
                    }
                }
            }
            DeltaResult::Failed(_) | DeltaResult::HardRefused(_) if local_shards_pruned || nrx_tier0_pruned || !all_deps_loaded => {
                if local_shards_pruned {
                    let full_local = map_shards(&session_dir);
                    let rest = all_deps_static.split_off(local_check_end);
                    all_deps_static = full_local;
                    all_deps_static.extend(rest);
                }
                if !all_deps_loaded {
                    append_unique_nrx(&mut all_deps_static, &nrx_paths, &mut all_seen_crates);
                }
                match compile_delta_object(
                    full_table.as_ref(),
                    &mut parsed_cache,
                    &changed_paths,
                    &root_file,
                    edition,
                    local_static,
                    all_deps_static,
                    panic_map,
                    cfg,
                    overflow_checks,
                    Vec::new(),
                    &only,
                    false,
                    trace,
                    start,
                ) {
                    DeltaResult::Compiled(bytes, obj_us) => {
                        stages.obj_us += obj_us;
                        bytes
                    }
                    other => {
                        stages.compile_us += compile_t0.elapsed().as_micros();
                        refuse_body_edit(
                            strict,
                            trace,
                            &stages,
                            start,
                            &root_inv.crate_name,
                            &target_desc,
                            changes,
                            &only,
                            &other.reason(),
                        );
                        return None;
                    }
                }
            }
            other => {
                stages.compile_us += compile_t0.elapsed().as_micros();
                refuse_body_edit(
                    strict,
                    trace,
                    &stages,
                    start,
                    &root_inv.crate_name,
                    &target_desc,
                    changes,
                    &only,
                    &other.reason(),
                );
                return None;
            }
        };
        stages.compile_us += compile_t0.elapsed().as_micros();
        let patch_t0 = Instant::now();
        let (syms, bytes, archive_patched_paths) = match patch_archive_targets(&delta_obj, &archive_targets) {
            Ok(v) => v,
            Err(e) => {
                stages.patch_us += patch_t0.elapsed().as_micros();
                refuse_body_edit(
                    strict,
                    trace,
                    &stages,
                    start,
                    &root_inv.crate_name,
                    &target_desc,
                    changes,
                    &only,
                    &format!("archive patch err: {e}"),
                );
                return None;
            }
        };
        let _ = crate::store::write_atomic(&syntax_path, &new_syntax, 0o644);
        stages.patch_us += patch_t0.elapsed().as_micros();
        let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
        if trace {
            stages.emit(start.elapsed().as_micros());
            eprintln!(
                "nanorust-fastpath: live-patched {} archive(s) ({syms} syms, {bytes} bytes, {elapsed_ms:.1} ms)",
                archive_targets.len()
            );
        }
        return Some((
            LivePatchReport {
                units: all_dirty.len(),
                symbols: syms,
                bytes,
                elapsed_ms,
                patched_paths: archive_patched_paths,
            },
            true,
        ));
    }
    if is_root_bin || bin_targets.len() == 1 {
        let compile_t0 = Instant::now();
        if !is_root_bin
            && let Some((inc_dir, cn, bin_root)) = bin_targets[0].3.as_ref()
            && let Some(sess) = latest_session_cached(inc_cache, inc_dir, cn, Some(bin_root))
        {
            let (bin_shards, bin_pruned, _, _) = map_shards_pruned_ex(&sess, &only_hashes, &std_tags, &seed_hashes, SHARD_SEED_FANOUT_MAX);
            if bin_pruned {
                shards_pruned = true;
            }
            deps_static.extend(bin_shards);
            if let Some(bin_rec) = map_file(&sess.join(SESSION_RECORD)) {
                push_unique_record(&mut deps_static, bin_rec, &mut seen_crates);
            }
        }
        let pruned_was_smaller = shards_pruned || !all_deps_loaded || deps_static.len() < all_deps_static.len();
        let local_pruned_any = local_shards_pruned || nrx_tier0_pruned || !all_deps_loaded || !is_root_bin;
        let pass1 = compile_delta_object(
            full_table.as_ref(),
            &mut parsed_cache,
            &changed_paths,
            &root_file,
            edition,
            local_static,
            deps_static,
            panic_map.clone(),
            cfg.clone(),
            overflow_checks,
            fast_upstream_dirs,
            &only,
            false,
            trace,
            start,
        );
        let delta_obj = match pass1 {
            DeltaResult::Compiled(bytes, obj_us) => {
                stages.obj_us += obj_us;
                bytes
            }
            DeltaResult::MissingCallee(missing_msgs) if pruned_was_smaller || !is_root_bin => {
                if local_shards_pruned {
                    let full_local = map_shards(&session_dir);
                    let rest = all_deps_static.split_off(local_check_end);
                    all_deps_static = full_local;
                    all_deps_static.extend(rest);
                }
                if !all_deps_loaded {
                    append_unique_nrx(&mut all_deps_static, &nrx_paths, &mut all_seen_crates);
                }
                if !is_root_bin
                    && let Some((inc_dir, cn, bin_root)) = bin_targets[0].3.as_ref()
                    && let Some(sess) = latest_session_cached(inc_cache, inc_dir, cn, Some(bin_root))
                {
                    all_deps_static.extend(map_shards(&sess));
                    if let Some(bin_rec) = map_file(&sess.join(SESSION_RECORD)) {
                        push_unique_record(&mut all_deps_static, bin_rec, &mut all_seen_crates);
                    }
                }
                let up = resolve_upstream_bounded(
                    &pending_upstream,
                    &direct_extern_set,
                    &file_idents,
                    &only_hashes,
                    &std_tags,
                    &seed_hashes,
                    &missing_msgs,
                    inc_cache,
                );
                all_deps_static.extend(up.shards.iter().copied());
                let up_dirs = up.fallback_dirs;
                match compile_delta_object(
                    full_table.as_ref(),
                    &mut parsed_cache,
                    &changed_paths,
                    &root_file,
                    edition,
                    local_static,
                    all_deps_static,
                    panic_map,
                    cfg,
                    overflow_checks,
                    up_dirs,
                    &only,
                    false,
                    trace,
                    start,
                ) {
                    DeltaResult::Compiled(bytes, obj_us) => {
                        stages.obj_us += obj_us;
                        bytes
                    }
                    other => {
                        stages.compile_us += compile_t0.elapsed().as_micros();
                        refuse_body_edit(
                            strict,
                            trace,
                            &stages,
                            start,
                            &root_inv.crate_name,
                            &target_desc,
                            changes,
                            &only,
                            &other.reason(),
                        );
                        return None;
                    }
                }
            }
            DeltaResult::Failed(_) | DeltaResult::HardRefused(_) if local_pruned_any => {
                if local_shards_pruned {
                    let full_local = map_shards(&session_dir);
                    let rest = all_deps_static.split_off(local_check_end);
                    all_deps_static = full_local;
                    all_deps_static.extend(rest);
                }
                if !all_deps_loaded {
                    append_unique_nrx(&mut all_deps_static, &nrx_paths, &mut all_seen_crates);
                }
                if !is_root_bin
                    && let Some((inc_dir, cn, bin_root)) = bin_targets[0].3.as_ref()
                    && let Some(sess) = latest_session_cached(inc_cache, inc_dir, cn, Some(bin_root))
                {
                    all_deps_static.extend(map_shards(&sess));
                    if let Some(bin_rec) = map_file(&sess.join(SESSION_RECORD)) {
                        push_unique_record(&mut all_deps_static, bin_rec, &mut all_seen_crates);
                    }
                }
                match compile_delta_object(
                    full_table.as_ref(),
                    &mut parsed_cache,
                    &changed_paths,
                    &root_file,
                    edition,
                    local_static,
                    all_deps_static,
                    panic_map,
                    cfg,
                    overflow_checks,
                    Vec::new(),
                    &only,
                    false,
                    trace,
                    start,
                ) {
                    DeltaResult::Compiled(bytes, obj_us) => {
                        stages.obj_us += obj_us;
                        bytes
                    }
                    other => {
                        stages.compile_us += compile_t0.elapsed().as_micros();
                        refuse_body_edit(
                            strict,
                            trace,
                            &stages,
                            start,
                            &root_inv.crate_name,
                            &target_desc,
                            changes,
                            &only,
                            &other.reason(),
                        );
                        return None;
                    }
                }
            }
            other => {
                stages.compile_us += compile_t0.elapsed().as_micros();
                refuse_body_edit(
                    strict,
                    trace,
                    &stages,
                    start,
                    &root_inv.crate_name,
                    &target_desc,
                    changes,
                    &only,
                    &other.reason(),
                );
                return None;
            }
        };
        stages.compile_us += compile_t0.elapsed().as_micros();
        let patch_t0 = Instant::now();
        let (_, bin_out, uplifts, _) = &bin_targets[0];
        let extra_refs: Vec<&Path> = uplifts.iter().map(PathBuf::as_path).collect();
        let report = match patch::patch_binary_with(&delta_obj, bin_out, &extra_refs, is_root_bin) {
            Ok(r) => r,
            Err(e) => {
                stages.patch_us += patch_t0.elapsed().as_micros();
                refuse_body_edit(
                    strict,
                    trace,
                    &stages,
                    start,
                    &root_inv.crate_name,
                    &bin_out.display().to_string(),
                    changes,
                    &only,
                    &format!("patch err: {e}"),
                );
                return None;
            }
        };
        total_symbols += report.patched_symbols;
        total_bytes += report.bytes_written;
        if report.patched_symbols > 0 {
            patched_paths.push(bin_out.clone());
            patched_paths.extend(uplifts.iter().cloned());
        }
        if !archive_targets.is_empty() {
            let (syms, bytes, arch_paths) = match patch_archive_targets(&delta_obj, &archive_targets) {
                Ok(v) => v,
                Err(e) => {
                    stages.patch_us += patch_t0.elapsed().as_micros();
                    refuse_body_edit(
                        strict,
                        trace,
                        &stages,
                        start,
                        &root_inv.crate_name,
                        &target_desc,
                        changes,
                        &only,
                        &format!("archive patch err: {e}"),
                    );
                    return None;
                }
            };
            total_symbols += syms;
            total_bytes += bytes;
            patched_paths.extend(arch_paths);
        }
        stages.patch_us += patch_t0.elapsed().as_micros();
    } else {
        let compile_t0 = Instant::now();
        let mut local_has_mono = if local_only_hit {
            let mut local_bufs: Vec<&[u8]> = Vec::with_capacity(local_check_end + 1);
            local_bufs.push(local_static);
            local_bufs.extend_from_slice(&deps_static[..local_check_end]);
            !matching_mono_symbols(&local_bufs, local_krate.as_bytes(), &only_names).is_empty()
        } else {
            !matching_mono_symbols(&[local_static], local_krate.as_bytes(), &only_names).is_empty()
        };
        if !local_has_mono && local_shards_pruned && local_only_hit {
            let full_local = map_shards(&session_dir);
            let mut full_bufs: Vec<&[u8]> = Vec::with_capacity(full_local.len() + 1);
            full_bufs.push(local_static);
            full_bufs.extend_from_slice(&full_local);
            if !matching_mono_symbols(&full_bufs, local_krate.as_bytes(), &only_names).is_empty() {
                let rest = all_deps_static.split_off(local_check_end);
                let deps_rest = deps_static.split_off(local_check_end);
                all_deps_static = full_local.clone();
                all_deps_static.extend(rest);
                deps_static = full_local;
                deps_static.extend(deps_rest);
                local_shards_pruned = false;
                local_has_mono = true;
            }
        }
        let mut retry_indices: Vec<usize> = Vec::new();
        let mut need_archive_patch = false;
        if local_has_mono {
            let mut shared_delta = compile_delta_object(
                full_table.as_ref(),
                &mut parsed_cache,
                &changed_paths,
                &root_file,
                edition,
                local_static,
                deps_static.clone(),
                panic_map.clone(),
                cfg.clone(),
                overflow_checks,
                fast_upstream_dirs.clone(),
                &only,
                true,
                trace,
                start,
            );
            let retry_missing: Option<Vec<String>> = match &shared_delta {
                DeltaResult::MissingCallee(msgs) if shards_pruned || !all_deps_loaded || deps_static.len() < all_deps_static.len() => {
                    Some(msgs.clone())
                }
                DeltaResult::Failed(_) | DeltaResult::HardRefused(_) if local_shards_pruned || nrx_tier0_pruned || !all_deps_loaded => {
                    Some(Vec::new())
                }
                _ => None,
            };
            if let Some(missing_msgs) = retry_missing {
                if local_shards_pruned {
                    let full_local = map_shards(&session_dir);
                    let rest = all_deps_static.split_off(local_check_end);
                    all_deps_static = full_local;
                    all_deps_static.extend(rest);
                    local_shards_pruned = false;
                }
                if !all_deps_loaded {
                    append_unique_nrx(&mut all_deps_static, &nrx_paths, &mut all_seen_crates);
                    all_deps_loaded = true;
                }
                seen_crates = all_seen_crates.clone();
                deps_static = all_deps_static.clone();
                let up_dirs = if !missing_msgs.is_empty() {
                    let up = resolve_upstream_bounded(
                        &pending_upstream,
                        &direct_extern_set,
                        &file_idents,
                        &only_hashes,
                        &std_tags,
                        &seed_hashes,
                        &missing_msgs,
                        inc_cache,
                    );
                    deps_static.extend(up.shards.iter().copied());
                    let dirs = up.fallback_dirs.clone();
                    resolved_upstream = Some(up);
                    dirs
                } else {
                    Vec::new()
                };
                shared_delta = compile_delta_object(
                    full_table.as_ref(),
                    &mut parsed_cache,
                    &changed_paths,
                    &root_file,
                    edition,
                    local_static,
                    deps_static.clone(),
                    panic_map.clone(),
                    cfg.clone(),
                    overflow_checks,
                    up_dirs,
                    &only,
                    true,
                    trace,
                    start,
                );
            }
            stages.compile_us += compile_t0.elapsed().as_micros();
            match &shared_delta {
                DeltaResult::Compiled(delta_obj, obj_us) => {
                    stages.obj_us += *obj_us;
                    let patch_t0 = Instant::now();
                    let patch_workers = crate::noop::parallelism().min(8).min(bin_targets.len().max(1));
                    let patch_chunk = bin_targets.len().div_ceil(patch_workers);
                    type ArchivePatchResult = Result<(usize, usize, Vec<PathBuf>), String>;
                    type BinPatchResult = Result<(usize, usize, usize), usize>;
                    let (arch_res, results): (Option<ArchivePatchResult>, Vec<BinPatchResult>) = std::thread::scope(|scope| {
                        let arch_handle =
                            (!archive_targets.is_empty()).then(|| scope.spawn(|| patch_archive_targets(delta_obj, &archive_targets)));
                        let mut handles = Vec::with_capacity(patch_workers);
                        for (ci, slice) in bin_targets.chunks(patch_chunk).enumerate() {
                            let base_pos = ci * patch_chunk;
                            handles.push(scope.spawn(move || {
                                let mut local = Vec::with_capacity(slice.len());
                                for (offset, (_, bin_out, uplifts, _)) in slice.iter().enumerate() {
                                    let pos = base_pos + offset;
                                    let extra_refs: Vec<&Path> = uplifts.iter().map(PathBuf::as_path).collect();
                                    let item = match patch::patch_binary_with(delta_obj, bin_out, &extra_refs, false) {
                                        Ok(r) => Ok((pos, r.patched_symbols, r.bytes_written)),
                                        Err(_) => Err(pos),
                                    };
                                    local.push(item);
                                }
                                local
                            }));
                        }
                        let mut out = Vec::with_capacity(bin_targets.len());
                        for (ci, h) in handles.into_iter().enumerate() {
                            match h.join() {
                                Ok(part) => out.extend(part),
                                Err(_) => {
                                    let start_pos = ci * patch_chunk;
                                    let end_pos = (start_pos + patch_chunk).min(bin_targets.len());
                                    for pos in start_pos..end_pos {
                                        out.push(Err(pos));
                                    }
                                }
                            }
                        }
                        let arch = arch_handle.map(|h| h.join().unwrap_or_else(|_| Err("archive patch panic".to_string())));
                        (arch, out)
                    });
                    stages.patch_us += patch_t0.elapsed().as_micros();
                    if let Some(arch) = arch_res {
                        let (syms, bytes, arch_paths) = match arch {
                            Ok(v) => v,
                            Err(e) => {
                                refuse_body_edit(
                                    strict,
                                    trace,
                                    &stages,
                                    start,
                                    &root_inv.crate_name,
                                    &target_desc,
                                    changes,
                                    &only,
                                    &format!("archive patch err: {e}"),
                                );
                                return None;
                            }
                        };
                        total_symbols += syms;
                        total_bytes += bytes;
                        patched_paths.extend(arch_paths);
                    }
                    for res in results {
                        match res {
                            Ok((pos, s, b)) => {
                                total_symbols += s;
                                total_bytes += b;
                                if s > 0 {
                                    let (_, bin_out, uplifts, _) = &bin_targets[pos];
                                    patched_paths.push(bin_out.clone());
                                    patched_paths.extend(uplifts.iter().cloned());
                                }
                            }
                            Err(pos) => retry_indices.push(pos),
                        }
                    }
                }
                DeltaResult::NoInstances => {
                    if !archive_targets.is_empty() {
                        refuse_body_edit(
                            strict,
                            trace,
                            &stages,
                            start,
                            &root_inv.crate_name,
                            &target_desc,
                            changes,
                            &only,
                            "no instances in local export for archive targets",
                        );
                        return None;
                    }
                    retry_indices.extend(0..bin_targets.len());
                }
                DeltaResult::MissingCallee(_) => {
                    need_archive_patch = !archive_targets.is_empty();
                    retry_indices.extend(0..bin_targets.len());
                }
                DeltaResult::Failed(msg) | DeltaResult::HardRefused(msg) => {
                    refuse_body_edit(
                        strict,
                        trace,
                        &stages,
                        start,
                        &root_inv.crate_name,
                        &target_desc,
                        changes,
                        &only,
                        msg,
                    );
                    return None;
                }
            }
        } else {
            if !archive_targets.is_empty() {
                refuse_body_edit(
                    strict,
                    trace,
                    &stages,
                    start,
                    &root_inv.crate_name,
                    &target_desc,
                    changes,
                    &only,
                    "no local mono symbols for archive targets",
                );
                return None;
            }
            retry_indices.extend(0..bin_targets.len());
        }
        if !retry_indices.is_empty() {
            let mut extra_sessions: Vec<(Vec<PathBuf>, bool)> = Vec::with_capacity(retry_indices.len());
            let mut unique_sessions: BTreeSet<PathBuf> = BTreeSet::new();
            for &pos in &retry_indices {
                let (bin_idx, _, _, sess_key) = &bin_targets[pos];
                let mut sessions = Vec::new();
                let mut complete = false;
                if let Some((inc_dir, cn, bin_root)) = sess_key.as_ref()
                    && let Some(sess) = latest_session_cached(inc_cache, inc_dir, cn, Some(bin_root))
                {
                    complete = true;
                    unique_sessions.insert(sess.clone());
                    sessions.push(sess);
                }
                for mid_idx in transitive_dirty_deps(deps, *bin_idx, root_idx, all_dirty) {
                    let mid_unit = &units.units[mid_idx];
                    let mid_args = &mid_unit.argv[1..];
                    if let (Some(name), Some(inc)) = (unit_crate_name(mid_args), unit_incremental(mid_args)) {
                        let inc_path = PathBuf::from(resolve_path(inc, &mid_unit.cwd));
                        if let Some(sess) = latest_session_cached(inc_cache, &inc_path, name, None) {
                            unique_sessions.insert(sess.clone());
                            sessions.push(sess);
                        } else {
                            complete = false;
                        }
                    } else {
                        complete = false;
                    }
                }
                extra_sessions.push((sessions, complete));
            }
            let unique_vec: Vec<PathBuf> = unique_sessions.into_iter().collect();
            let local_krate_bytes = local_krate.as_bytes();
            let only_names_ref = &only_names;
            let only_ref = &only_hashes;
            let tags_ref = &std_tags;
            let seed_ref = &seed_hashes;
            let sess_workers = crate::noop::parallelism().min(8).min(unique_vec.len().max(1));
            let sess_chunk = unique_vec.len().div_ceil(sess_workers).max(1);
            let mapped_sessions: HashMap<PathBuf, MappedSession> = std::thread::scope(|scope| {
                let handles: Vec<_> = unique_vec
                    .chunks(sess_chunk)
                    .map(|slice| {
                        scope.spawn(move || {
                            let mut local = Vec::with_capacity(slice.len());
                            for sess in slice {
                                let (mut shards, pruned, only_hit, _) =
                                    map_shards_pruned_ex(sess, only_ref, tags_ref, seed_ref, SHARD_SEED_FANOUT_MAX);
                                let rec = map_file(&sess.join(SESSION_RECORD)).and_then(|buf| {
                                    let parsed = nanorust_export::Record::open(buf).ok()?;
                                    Some((buf, parsed.stable_crate_id()))
                                });
                                let mut bufs: Vec<&[u8]> = Vec::with_capacity(shards.len() + usize::from(rec.is_some()));
                                if only_hit {
                                    bufs.extend(shards.iter().copied());
                                }
                                if let Some((buf, _)) = rec {
                                    bufs.push(buf);
                                }
                                let mut matched = matching_mono_symbols(&bufs, local_krate_bytes, only_names_ref);
                                if matched.is_empty() && pruned && only_hit {
                                    shards = map_shards(sess);
                                    bufs.clear();
                                    bufs.extend(shards.iter().copied());
                                    if let Some((buf, _)) = rec {
                                        bufs.push(buf);
                                    }
                                    matched = matching_mono_symbols(&bufs, local_krate_bytes, only_names_ref);
                                }
                                local.push((sess.clone(), (shards, rec, matched)));
                            }
                            local
                        })
                    })
                    .collect();
                let mut out = HashMap::with_capacity(unique_vec.len());
                for h in handles {
                    if let Ok(part) = h.join() {
                        out.extend(part);
                    }
                }
                out
            });
            let mut groups: BTreeMap<Vec<String>, Vec<usize>> = BTreeMap::new();
            let mut ungrouped: Vec<usize> = Vec::new();
            let mut slot_deps: Vec<Vec<&'static [u8]>> = Vec::with_capacity(retry_indices.len());
            for (slot, (sessions, complete)) in extra_sessions.iter().enumerate() {
                let mut bin_deps = deps_static.clone();
                let mut bin_seen = seen_crates.clone();
                let mut matched = BTreeSet::new();
                for sess in sessions {
                    if let Some((shards, rec, sess_matched)) = mapped_sessions.get(sess) {
                        bin_deps.extend(shards.iter().copied());
                        matched.extend(sess_matched.iter().cloned());
                        if let Some((buf, key)) = rec
                            && bin_seen.insert(*key)
                        {
                            bin_deps.push(*buf);
                        }
                    }
                }
                slot_deps.push(bin_deps);
                if matched.is_empty() {
                    if !*complete {
                        ungrouped.push(slot);
                    }
                } else {
                    let key: Vec<String> = matched.into_iter().collect();
                    groups.entry(key).or_default().push(slot);
                }
            }
            let mut group_lists: Vec<Vec<usize>> = groups.into_values().collect();
            for slot in ungrouped {
                group_lists.push(vec![slot]);
            }
            if group_lists.len() > 1 {
                let u_compile_t0 = Instant::now();
                let all_slots: Vec<usize> = group_lists.iter().flat_map(|slots| slots.iter().copied()).collect();
                let all_complete = all_slots.iter().all(|&slot| extra_sessions[slot].1);
                let mut union_deps = deps_static.clone();
                let mut union_seen = seen_crates.clone();
                let mut added_sess: HashSet<&Path> = HashSet::new();
                for &slot in &all_slots {
                    for sess in &extra_sessions[slot].0 {
                        if !added_sess.insert(sess.as_path()) {
                            continue;
                        }
                        if let Some((shards, rec, _)) = mapped_sessions.get(sess) {
                            union_deps.extend(shards.iter().copied());
                            if let Some((buf, key)) = rec
                                && union_seen.insert(*key)
                            {
                                union_deps.push(*buf);
                            }
                        }
                    }
                }
                let mut union_res = compile_delta_object(
                    full_table.as_ref(),
                    &mut parsed_cache,
                    &changed_paths,
                    &root_file,
                    edition,
                    local_static,
                    union_deps.clone(),
                    panic_map.clone(),
                    cfg.clone(),
                    overflow_checks,
                    fast_upstream_dirs.clone(),
                    &only,
                    all_complete,
                    trace,
                    start,
                );
                let union_retry_missing: Option<Vec<String>> = match &union_res {
                    DeltaResult::MissingCallee(msgs) => Some(msgs.clone()),
                    DeltaResult::Failed(_) | DeltaResult::HardRefused(_) => Some(Vec::new()),
                    _ => None,
                };
                if let Some(missing_msgs) = union_retry_missing {
                    if local_shards_pruned {
                        let full_local = map_shards(&session_dir);
                        let rest = all_deps_static.split_off(local_check_end);
                        all_deps_static = full_local;
                        all_deps_static.extend(rest);
                        local_shards_pruned = false;
                    }
                    if !all_deps_loaded {
                        append_unique_nrx(&mut all_deps_static, &nrx_paths, &mut all_seen_crates);
                        all_deps_loaded = true;
                    }
                    let mut full_union = all_deps_static.clone();
                    let mut full_union_crates = all_seen_crates.clone();
                    let mut full_seen: HashSet<&Path> = HashSet::new();
                    for &slot in &all_slots {
                        for sess in &extra_sessions[slot].0 {
                            if full_seen.insert(sess.as_path()) {
                                full_union.extend(map_shards(sess));
                                if let Some(buf) = map_file(&sess.join(SESSION_RECORD)) {
                                    push_unique_record(&mut full_union, buf, &mut full_union_crates);
                                }
                            }
                        }
                    }
                    let up_dirs = if !missing_msgs.is_empty() {
                        let up = resolve_upstream_bounded(
                            &pending_upstream,
                            &direct_extern_set,
                            &file_idents,
                            &only_hashes,
                            &std_tags,
                            &seed_hashes,
                            &missing_msgs,
                            inc_cache,
                        );
                        full_union.extend(up.shards.iter().copied());
                        let dirs = up.fallback_dirs.clone();
                        resolved_upstream = Some(up);
                        dirs
                    } else {
                        Vec::new()
                    };
                    union_res = compile_delta_object(
                        full_table.as_ref(),
                        &mut parsed_cache,
                        &changed_paths,
                        &root_file,
                        edition,
                        local_static,
                        full_union,
                        panic_map.clone(),
                        cfg.clone(),
                        overflow_checks,
                        up_dirs,
                        &only,
                        all_complete,
                        trace,
                        start,
                    );
                }
                stages.compile_us += u_compile_t0.elapsed().as_micros();
                match union_res {
                    DeltaResult::NoInstances => {
                        group_lists.clear();
                    }
                    DeltaResult::Compiled(union_obj, obj_us) => {
                        stages.obj_us += obj_us;
                        let u_patch_t0 = Instant::now();
                        if need_archive_patch {
                            let (syms, bytes, arch_paths) = match patch_archive_targets(&union_obj, &archive_targets) {
                                Ok(v) => v,
                                Err(e) => {
                                    stages.patch_us += u_patch_t0.elapsed().as_micros();
                                    refuse_body_edit(
                                        strict,
                                        trace,
                                        &stages,
                                        start,
                                        &root_inv.crate_name,
                                        &target_desc,
                                        changes,
                                        &only,
                                        &format!("archive patch err: {e}"),
                                    );
                                    return None;
                                }
                            };
                            total_symbols += syms;
                            total_bytes += bytes;
                            patched_paths.extend(arch_paths);
                            need_archive_patch = false;
                        }
                        let union_ref = &union_obj;
                        let retry_indices_ref = &retry_indices;
                        let bin_targets_ref = &bin_targets;
                        type UnionPatchResult = (usize, usize, Option<(usize, usize)>);
                        let union_workers = std::thread::available_parallelism()
                            .map_or(1, |c| c.get())
                            .min(8)
                            .min(all_slots.len().max(1));
                        let union_chunk = all_slots.len().div_ceil(union_workers).max(1);
                        let results: Vec<UnionPatchResult> = std::thread::scope(|inner| {
                            let handles: Vec<_> = all_slots
                                .chunks(union_chunk)
                                .map(|slice| {
                                    inner.spawn(move || {
                                        let mut local = Vec::with_capacity(slice.len());
                                        for &slot in slice {
                                            let pos = retry_indices_ref[slot];
                                            let (_, bin_out, uplifts, _) = &bin_targets_ref[pos];
                                            let extra_refs: Vec<&Path> = uplifts.iter().map(PathBuf::as_path).collect();
                                            let res = patch::patch_binary_with(union_ref, bin_out, &extra_refs, false)
                                                .ok()
                                                .map(|r| (r.patched_symbols, r.bytes_written));
                                            local.push((slot, pos, res));
                                        }
                                        local
                                    })
                                })
                                .collect();
                            let mut out = Vec::with_capacity(all_slots.len());
                            for h in handles {
                                if let Ok(part) = h.join() {
                                    out.extend(part);
                                }
                            }
                            out
                        });
                        stages.patch_us += u_patch_t0.elapsed().as_micros();
                        let mut succeeded: HashSet<usize> = HashSet::new();
                        for (slot, pos, res) in results {
                            if let Some((s, b)) = res {
                                succeeded.insert(slot);
                                total_symbols += s;
                                total_bytes += b;
                                if s > 0 {
                                    let (_, bin_out, uplifts, _) = &bin_targets[pos];
                                    patched_paths.push(bin_out.clone());
                                    patched_paths.extend(uplifts.iter().cloned());
                                }
                            }
                        }
                        group_lists.retain_mut(|slots| {
                            slots.retain(|slot| !succeeded.contains(slot));
                            !slots.is_empty()
                        });
                    }
                    DeltaResult::MissingCallee(msgs) => {
                        refuse_body_edit(
                            strict,
                            trace,
                            &stages,
                            start,
                            &root_inv.crate_name,
                            &target_desc,
                            changes,
                            &only,
                            &format!("union missing callee: {}", msgs.join("; ")),
                        );
                        return None;
                    }
                    DeltaResult::HardRefused(msg) => {
                        refuse_body_edit(
                            strict,
                            trace,
                            &stages,
                            start,
                            &root_inv.crate_name,
                            &target_desc,
                            changes,
                            &only,
                            &msg,
                        );
                        return None;
                    }
                    DeltaResult::Failed(_) => {}
                }
            }
            if group_lists.len() == 1 {
                let p_compile_t0 = Instant::now();
                let slots = &group_lists[0];
                let primary_slot = slots[0];
                let (primary_sessions, complete) = &extra_sessions[primary_slot];
                let allow_none = *complete;
                let mut primary_res = compile_delta_object(
                    full_table.as_ref(),
                    &mut parsed_cache,
                    &changed_paths,
                    &root_file,
                    edition,
                    local_static,
                    slot_deps[primary_slot].clone(),
                    panic_map.clone(),
                    cfg.clone(),
                    overflow_checks,
                    fast_upstream_dirs.clone(),
                    &only,
                    allow_none,
                    trace,
                    start,
                );
                let primary_retry_missing: Option<Vec<String>> = match &primary_res {
                    DeltaResult::MissingCallee(msgs) => Some(msgs.clone()),
                    DeltaResult::Failed(_) | DeltaResult::HardRefused(_) => Some(Vec::new()),
                    _ => None,
                };
                if let Some(missing_msgs) = primary_retry_missing {
                    if local_shards_pruned {
                        let full_local = map_shards(&session_dir);
                        let rest = all_deps_static.split_off(local_check_end);
                        all_deps_static = full_local;
                        all_deps_static.extend(rest);
                    }
                    if !all_deps_loaded {
                        append_unique_nrx(&mut all_deps_static, &nrx_paths, &mut all_seen_crates);
                    }
                    let mut full_primary = all_deps_static.clone();
                    let mut full_crates = all_seen_crates.clone();
                    let mut seen_sess: HashSet<&Path> = HashSet::new();
                    for sess in primary_sessions {
                        if seen_sess.insert(sess.as_path()) {
                            full_primary.extend(map_shards(sess));
                            if let Some(buf) = map_file(&sess.join(SESSION_RECORD)) {
                                push_unique_record(&mut full_primary, buf, &mut full_crates);
                            }
                        }
                    }
                    let up_dirs = if !missing_msgs.is_empty() {
                        let up = resolve_upstream_bounded(
                            &pending_upstream,
                            &direct_extern_set,
                            &file_idents,
                            &only_hashes,
                            &std_tags,
                            &seed_hashes,
                            &missing_msgs,
                            inc_cache,
                        );
                        full_primary.extend(up.shards.iter().copied());
                        let dirs = up.fallback_dirs.clone();
                        resolved_upstream = Some(up);
                        dirs
                    } else {
                        Vec::new()
                    };
                    primary_res = compile_delta_object(
                        full_table.as_ref(),
                        &mut parsed_cache,
                        &changed_paths,
                        &root_file,
                        edition,
                        local_static,
                        full_primary,
                        panic_map.clone(),
                        cfg.clone(),
                        overflow_checks,
                        up_dirs,
                        &only,
                        allow_none,
                        trace,
                        start,
                    );
                }
                stages.compile_us += p_compile_t0.elapsed().as_micros();
                match primary_res {
                    DeltaResult::NoInstances => {
                        if need_archive_patch {
                            refuse_body_edit(
                                strict,
                                trace,
                                &stages,
                                start,
                                &root_inv.crate_name,
                                &target_desc,
                                changes,
                                &only,
                                "primary group had no instances for archive patch",
                            );
                            return None;
                        }
                    }
                    DeltaResult::Compiled(bin_delta, obj_us) => {
                        stages.obj_us += obj_us;
                        let p_patch_t0 = Instant::now();
                        if need_archive_patch {
                            let (syms, bytes, arch_paths) = match patch_archive_targets(&bin_delta, &archive_targets) {
                                Ok(v) => v,
                                Err(e) => {
                                    stages.patch_us += p_patch_t0.elapsed().as_micros();
                                    refuse_body_edit(
                                        strict,
                                        trace,
                                        &stages,
                                        start,
                                        &root_inv.crate_name,
                                        &target_desc,
                                        changes,
                                        &only,
                                        &format!("archive patch err: {e}"),
                                    );
                                    return None;
                                }
                            };
                            total_symbols += syms;
                            total_bytes += bytes;
                            patched_paths.extend(arch_paths);
                        }
                        let retry_indices_ref = &retry_indices;
                        let bin_targets_ref = &bin_targets;
                        let slot_deps_ref = &slot_deps;
                        let extra_sessions_ref = &extra_sessions;
                        let full_table_ref = full_table.as_ref();
                        let changed_paths_ref = &changed_paths;
                        let root_file_ref = root_file.as_str();
                        let panic_ref = &panic_map;
                        let cfg_ref = &cfg;
                        let resolved_up_slice: Vec<PathBuf> =
                            resolved_upstream.as_ref().map(|up| up.fallback_dirs.clone()).unwrap_or_default();
                        let upstream_ref = &resolved_up_slice;
                        let only_ref = &only;
                        let bin_delta_ref = &bin_delta;
                        let patch_one = |slot: usize| -> Option<Option<(usize, usize, usize)>> {
                            let pos = retry_indices_ref[slot];
                            let (_, bin_out, uplifts, _) = &bin_targets_ref[pos];
                            let extra_refs: Vec<&Path> = uplifts.iter().map(PathBuf::as_path).collect();
                            match patch::patch_binary_with(bin_delta_ref, bin_out, &extra_refs, false) {
                                Ok(r) => Some(Some((pos, r.patched_symbols, r.bytes_written))),
                                Err(e) => {
                                    if slot == primary_slot {
                                        if trace {
                                            eprintln!("nanorust-fastpath: patch err ({}): {e}", bin_out.display());
                                        }
                                        return None;
                                    }
                                    let mut retry_cache = HashMap::new();
                                    let fallback_delta = match compile_delta_object(
                                        full_table_ref,
                                        &mut retry_cache,
                                        changed_paths_ref,
                                        root_file_ref,
                                        edition,
                                        local_static,
                                        slot_deps_ref[slot].clone(),
                                        panic_ref.clone(),
                                        cfg_ref.clone(),
                                        overflow_checks,
                                        upstream_ref.clone(),
                                        only_ref,
                                        extra_sessions_ref[slot].1,
                                        trace,
                                        start,
                                    ) {
                                        DeltaResult::Compiled(bytes, _) => bytes,
                                        DeltaResult::NoInstances => return Some(None),
                                        DeltaResult::Failed(_) | DeltaResult::MissingCallee(_) | DeltaResult::HardRefused(_) => {
                                            return None;
                                        }
                                    };
                                    match patch::patch_binary_with(&fallback_delta, bin_out, &extra_refs, false) {
                                        Ok(r) => Some(Some((pos, r.patched_symbols, r.bytes_written))),
                                        Err(e2) => {
                                            if trace {
                                                eprintln!("nanorust-fastpath: patch err ({}): {e2}", bin_out.display());
                                            }
                                            None
                                        }
                                    }
                                }
                            }
                        };
                        let results: Vec<Option<Option<(usize, usize, usize)>>> = if slots.len() == 1 {
                            vec![patch_one(slots[0])]
                        } else {
                            std::thread::scope(|inner| {
                                let mut sub = Vec::with_capacity(slots.len());
                                for &slot in slots {
                                    sub.push(inner.spawn(move || patch_one(slot)));
                                }
                                sub.into_iter().map(|h| h.join().ok().flatten()).collect()
                            })
                        };
                        stages.patch_us += p_patch_t0.elapsed().as_micros();
                        for res in results {
                            let Some(entry) = res else {
                                refuse_body_edit(
                                    strict,
                                    trace,
                                    &stages,
                                    start,
                                    &root_inv.crate_name,
                                    &target_desc,
                                    changes,
                                    &only,
                                    "binary patch failed in primary group",
                                );
                                return None;
                            };
                            if let Some((pos, s, b)) = entry {
                                total_symbols += s;
                                total_bytes += b;
                                if s > 0 {
                                    let (_, bin_out, uplifts, _) = &bin_targets[pos];
                                    patched_paths.push(bin_out.clone());
                                    patched_paths.extend(uplifts.iter().cloned());
                                }
                            }
                        }
                    }
                    other => {
                        refuse_body_edit(
                            strict,
                            trace,
                            &stages,
                            start,
                            &root_inv.crate_name,
                            &target_desc,
                            changes,
                            &only,
                            &other.reason(),
                        );
                        return None;
                    }
                }
            } else if !group_lists.is_empty() {
                if need_archive_patch {
                    refuse_body_edit(
                        strict,
                        trace,
                        &stages,
                        start,
                        &root_inv.crate_name,
                        &target_desc,
                        changes,
                        &only,
                        "multi-group fallback incompatible with archive patch",
                    );
                    return None;
                }
                let g_t0 = Instant::now();
                let group_results: Vec<Option<Vec<(usize, usize, usize)>>> = std::thread::scope(|scope| {
                    let mut handles = Vec::with_capacity(group_lists.len());
                    for slots in &group_lists {
                        let primary_slot = slots[0];
                        let (_, complete) = &extra_sessions[primary_slot];
                        let primary_deps = slot_deps[primary_slot].clone();
                        let full_table_ref = full_table.as_ref();
                        let changed_paths_ref = &changed_paths;
                        let root_file_ref = root_file.as_str();
                        let panic_clone = panic_map.clone();
                        let cfg_clone = cfg.clone();
                        let fast_up_clone = fast_upstream_dirs.clone();
                        let upstream_clone = resolved_upstream
                            .get_or_insert_with(|| {
                                resolve_upstream_bounded(
                                    &pending_upstream,
                                    &direct_extern_set,
                                    &file_idents,
                                    &only_hashes,
                                    &std_tags,
                                    &seed_hashes,
                                    &[],
                                    inc_cache,
                                )
                            })
                            .fallback_dirs
                            .clone();
                        let only_ref = &only;
                        let allow_none = *complete;
                        let retry_indices_ref = &retry_indices;
                        let bin_targets_ref = &bin_targets;
                        let slot_deps_ref = &slot_deps;
                        let extra_sessions_ref = &extra_sessions;
                        handles.push(scope.spawn(move || {
                            let mut empty_cache = HashMap::new();
                            let bin_delta = match compile_delta_object(
                                full_table_ref,
                                &mut empty_cache,
                                changed_paths_ref,
                                root_file_ref,
                                edition,
                                local_static,
                                primary_deps,
                                panic_clone.clone(),
                                cfg_clone.clone(),
                                overflow_checks,
                                fast_up_clone,
                                only_ref,
                                allow_none,
                                trace,
                                start,
                            ) {
                                DeltaResult::Compiled(bytes, _) => bytes,
                                DeltaResult::NoInstances => return Some(Vec::new()),
                                DeltaResult::Failed(_) | DeltaResult::MissingCallee(_) | DeltaResult::HardRefused(_) => return None,
                            };
                            let patch_one = |slot: usize| -> Option<Option<(usize, usize, usize)>> {
                                let pos = retry_indices_ref[slot];
                                let (_, bin_out, uplifts, _) = &bin_targets_ref[pos];
                                let extra_refs: Vec<&Path> = uplifts.iter().map(PathBuf::as_path).collect();
                                match patch::patch_binary_with(&bin_delta, bin_out, &extra_refs, false) {
                                    Ok(r) => Some(Some((pos, r.patched_symbols, r.bytes_written))),
                                    Err(e) => {
                                        if slot == primary_slot {
                                            if trace {
                                                eprintln!("nanorust-fastpath: patch err ({}): {e}", bin_out.display());
                                            }
                                            return None;
                                        }
                                        let mut retry_cache = HashMap::new();
                                        let fallback_delta = match compile_delta_object(
                                            full_table_ref,
                                            &mut retry_cache,
                                            changed_paths_ref,
                                            root_file_ref,
                                            edition,
                                            local_static,
                                            slot_deps_ref[slot].clone(),
                                            panic_clone.clone(),
                                            cfg_clone.clone(),
                                            overflow_checks,
                                            upstream_clone.clone(),
                                            only_ref,
                                            extra_sessions_ref[slot].1,
                                            trace,
                                            start,
                                        ) {
                                            DeltaResult::Compiled(bytes, _) => bytes,
                                            DeltaResult::NoInstances => return Some(None),
                                            DeltaResult::Failed(_) | DeltaResult::MissingCallee(_) | DeltaResult::HardRefused(_) => {
                                                return None;
                                            }
                                        };
                                        match patch::patch_binary_with(&fallback_delta, bin_out, &extra_refs, false) {
                                            Ok(r) => Some(Some((pos, r.patched_symbols, r.bytes_written))),
                                            Err(e2) => {
                                                if trace {
                                                    eprintln!("nanorust-fastpath: patch err ({}): {e2}", bin_out.display());
                                                }
                                                None
                                            }
                                        }
                                    }
                                }
                            };
                            if slots.len() == 1 {
                                let item = patch_one(slots[0])?;
                                return Some(item.into_iter().collect());
                            }
                            let results: Vec<Option<Option<(usize, usize, usize)>>> = std::thread::scope(|inner| {
                                let mut sub = Vec::with_capacity(slots.len());
                                for &slot in slots {
                                    sub.push(inner.spawn(move || patch_one(slot)));
                                }
                                sub.into_iter().map(|h| h.join().ok().flatten()).collect()
                            });
                            let mut out = Vec::with_capacity(slots.len());
                            for res in results {
                                if let Some(entry) = res? {
                                    out.push(entry);
                                }
                            }
                            Some(out)
                        }));
                    }
                    handles.into_iter().map(|h| h.join().ok().flatten()).collect()
                });
                stages.compile_us += g_t0.elapsed().as_micros();
                for group_res in group_results {
                    let Some(list) = group_res else {
                        refuse_body_edit(
                            strict,
                            trace,
                            &stages,
                            start,
                            &root_inv.crate_name,
                            &target_desc,
                            changes,
                            &only,
                            "multi-group compile or patch failed",
                        );
                        return None;
                    };
                    for (pos, s, b) in list {
                        total_symbols += s;
                        total_bytes += b;
                        if s > 0 {
                            let (_, bin_out, uplifts, _) = &bin_targets[pos];
                            patched_paths.push(bin_out.clone());
                            patched_paths.extend(uplifts.iter().cloned());
                        }
                    }
                }
            }
        }
    }
    if total_symbols == 0 {
        refuse_body_edit(
            strict,
            trace,
            &stages,
            start,
            &root_inv.crate_name,
            &target_desc,
            changes,
            &only,
            "0 symbols patched",
        );
        return None;
    }

    let _ = crate::store::write_atomic(&syntax_path, &new_syntax, 0o644);
    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
    if trace {
        stages.emit(start.elapsed().as_micros());
    }
    Some((
        LivePatchReport {
            units: all_dirty.len(),
            symbols: total_symbols,
            bytes: total_bytes,
            elapsed_ms,
            patched_paths,
        },
        is_lib_edit,
    ))
}

fn resolve_changed_keys(table: &crate_table::Table, changed: &[String]) -> HashSet<String> {
    let mut out = HashSet::new();
    for entry in &table.entries {
        let tail = entry.key.rsplit("::").next().unwrap_or(&entry.key);
        let name = tail.strip_prefix("fn ").unwrap_or(tail);
        if changed.iter().any(|wanted| wanted == name || wanted == &entry.key) {
            out.insert(entry.key.clone());
        }
    }
    out
}

fn is_rlib_safe_fn(source: &str, tokens: &nanorust_syntax::lex::Tokens, items: &[nanorust_syntax::identity::Item], idx: usize) -> bool {
    use nanorust_syntax::ast::N;
    use nanorust_syntax::token::T;
    let item = &items[idx];
    if item.kind != N::ItemFn {
        return false;
    }
    let bytes = source.as_bytes();
    let tok_text = |t: usize| -> &str {
        let lo = tokens.start[t] as usize;
        let hi = tokens.end[t] as usize;
        std::str::from_utf8(&bytes[lo..hi]).unwrap_or("")
    };
    let mut parent = item.parent;
    while parent != nanorust_syntax::identity::ROOT {
        let p = &items[parent as usize];
        if p.kind == N::ItemTrait {
            return false;
        }
        if p.kind == N::ItemImpl {
            let mut t = p.token_lo as usize;
            let hi = (p.token_hi as usize).min(tokens.kind.len());
            while t < hi {
                match tokens.kind[t] {
                    T::OpenBrace => break,
                    T::Lt | T::KwWhere => return false,
                    _ => {}
                }
                t += 1;
            }
        }
        parent = p.parent;
    }
    let lo = item.token_lo as usize;
    let hi = (item.token_hi as usize).min(tokens.kind.len());
    let mut t = lo;
    let mut saw_fn = false;
    let mut after_fn_ident = false;
    let mut in_attr_depth = 0usize;
    let mut in_params_depth = 0usize;
    while t < hi {
        let kind = tokens.kind[t];
        if !saw_fn {
            if kind == T::Pound && t + 1 < hi && tokens.kind[t + 1] == T::OpenBracket {
                in_attr_depth += 1;
                t += 2;
                let mut attr_inline = false;
                let mut attr_never = false;
                while t < hi && in_attr_depth > 0 {
                    match tokens.kind[t] {
                        T::OpenBracket => in_attr_depth += 1,
                        T::CloseBracket => in_attr_depth -= 1,
                        T::Ident => {
                            let name = tok_text(t);
                            if name == "inline" {
                                attr_inline = true;
                            } else if name == "never" {
                                attr_never = true;
                            }
                        }
                        _ => {}
                    }
                    t += 1;
                }
                if attr_inline && !attr_never {
                    return false;
                }
                continue;
            }
            if matches!(kind, T::KwConst | T::KwAsync) {
                return false;
            }
            if kind == T::KwFn {
                saw_fn = true;
            }
            t += 1;
            continue;
        }
        if !after_fn_ident {
            if matches!(kind, T::Ident | T::RawIdent) {
                after_fn_ident = true;
            }
            t += 1;
            continue;
        }
        match kind {
            T::OpenBrace if in_params_depth == 0 => break,
            T::OpenParen => in_params_depth += 1,
            T::CloseParen => in_params_depth = in_params_depth.saturating_sub(1),
            T::Lt if in_params_depth == 0 => return false,
            T::KwImpl | T::KwWhere => return false,
            _ => {}
        }
        t += 1;
    }
    saw_fn && after_fn_ident
}

const NRX_IDX_MAGIC: &[u8; 8] = b"NRX2\0\0\0\0";

fn nrx_index_path(export_dir: &Path) -> PathBuf {
    match export_dir.file_name().and_then(|n| n.to_str()) {
        Some(name) => export_dir.with_file_name(format!(".{name}.idx")),
        None => export_dir.join(".nrx-index.bin"),
    }
}

fn dir_mtime_pair(dir: &Path) -> Option<(i64, i64)> {
    use std::os::unix::fs::MetadataExt;
    let meta = fs::metadata(dir).ok()?;
    Some((
        meta.mtime() * 1_000_000_000 + meta.mtime_nsec(),
        meta.ctime() * 1_000_000_000 + meta.ctime_nsec(),
    ))
}

fn load_nrx_index_entries(
    idx_path: &Path,
    expected_mtime: i64,
    expected_ctime: i64,
) -> std::collections::BTreeMap<String, (String, Vec<String>)> {
    let mut out = std::collections::BTreeMap::new();
    let Ok(bytes) = fs::read(idx_path) else {
        return out;
    };
    if bytes.len() < 28 || !bytes.starts_with(NRX_IDX_MAGIC) {
        return out;
    }
    let Ok(m_arr) = bytes[8..16].try_into() else { return out };
    let Ok(c_arr) = bytes[16..24].try_into() else { return out };
    if i64::from_le_bytes(m_arr) != expected_mtime || i64::from_le_bytes(c_arr) != expected_ctime {
        return out;
    }
    let Ok(n_arr) = bytes[24..28].try_into() else { return out };
    let count = u32::from_le_bytes(n_arr) as usize;
    let mut pos = 28usize;
    let take_u32 = |pos: &mut usize| -> Option<u32> {
        let s = bytes.get(*pos..*pos + 4)?;
        *pos += 4;
        Some(u32::from_le_bytes(s.try_into().ok()?))
    };
    let take_str = |pos: &mut usize| -> Option<&str> {
        let len = take_u32(pos)? as usize;
        let s = bytes.get(*pos..*pos + len)?;
        *pos += len;
        std::str::from_utf8(s).ok()
    };
    for _ in 0..count {
        let Some(krate) = take_str(&mut pos) else {
            return std::collections::BTreeMap::new();
        };
        let Some(path) = take_str(&mut pos) else {
            return std::collections::BTreeMap::new();
        };
        let Some(n_deps) = take_u32(&mut pos) else {
            return std::collections::BTreeMap::new();
        };
        let mut deps = Vec::with_capacity(n_deps as usize);
        for _ in 0..n_deps {
            let Some(dep) = take_str(&mut pos) else {
                return std::collections::BTreeMap::new();
            };
            deps.push(dep.to_string());
        }
        out.insert(krate.to_string(), (path.to_string(), deps));
    }
    out
}

fn write_nrx_index(export_dir: &Path, nrx_paths: &[PathBuf], nrx_records: &[(&'static [u8], nanorust_export::Record<'static>)]) {
    let Some((mtime, ctime)) = dir_mtime_pair(export_dir) else {
        return;
    };
    if nrx_records.is_empty() || nrx_paths.len() < 8 {
        return;
    }
    let mut path_by_krate: HashMap<&str, &Path> = HashMap::with_capacity(nrx_paths.len());
    for p in nrx_paths {
        if let Some(name) = nrx_crate_prefix(p) {
            path_by_krate.insert(name, p.as_path());
        }
    }
    let idx_path = nrx_index_path(export_dir);
    let mut merged = load_nrx_index_entries(&idx_path, mtime, ctime);
    for (_, rec) in nrx_records {
        let krate = rec.krate();
        let Some(path) = path_by_krate.get(krate).and_then(|p| p.to_str()) else {
            continue;
        };
        let mut dep_set: HashSet<&str> = HashSet::new();
        collect_record_dep_krates(rec, &mut dep_set);
        let mut deps: Vec<String> = dep_set.into_iter().map(str::to_string).collect();
        deps.sort_unstable();
        merged.insert(krate.to_string(), (path.to_string(), deps));
    }
    let mut out = Vec::with_capacity(64 + merged.len() * 128);
    out.extend_from_slice(NRX_IDX_MAGIC);
    out.extend_from_slice(&mtime.to_le_bytes());
    out.extend_from_slice(&ctime.to_le_bytes());
    out.extend_from_slice(&(merged.len() as u32).to_le_bytes());
    for (krate, (path, deps)) in &merged {
        let kb = krate.as_bytes();
        out.extend_from_slice(&(kb.len() as u32).to_le_bytes());
        out.extend_from_slice(kb);
        let pb = path.as_bytes();
        out.extend_from_slice(&(pb.len() as u32).to_le_bytes());
        out.extend_from_slice(pb);
        out.extend_from_slice(&(deps.len() as u32).to_le_bytes());
        for d in deps {
            let db = d.as_bytes();
            out.extend_from_slice(&(db.len() as u32).to_le_bytes());
            out.extend_from_slice(db);
        }
    }
    let _ = crate::store::write_atomic(&idx_path, &out, 0o644);
}

fn prune_nrx_paths_indexed(
    export_dir: &Path,
    nrx_paths: &[PathBuf],
    local_static: &'static [u8],
    local_shards: &[&'static [u8]],
    root_args: &[String],
    root_is_test: bool,
) -> Option<Vec<PathBuf>> {
    if nrx_paths.len() < 8 {
        return None;
    }
    let (cur_mtime, cur_ctime) = dir_mtime_pair(export_dir)?;
    let bytes = fs::read(nrx_index_path(export_dir)).ok()?;
    if bytes.len() < 28 || !bytes.starts_with(NRX_IDX_MAGIC) {
        return None;
    }
    let rec_mtime = i64::from_le_bytes(bytes[8..16].try_into().ok()?);
    let rec_ctime = i64::from_le_bytes(bytes[16..24].try_into().ok()?);
    if rec_mtime != cur_mtime || rec_ctime != cur_ctime {
        return None;
    }
    let count = u32::from_le_bytes(bytes[24..28].try_into().ok()?) as usize;
    let mut pos = 28usize;
    let take_u32 = |pos: &mut usize| -> Option<u32> {
        let s = bytes.get(*pos..*pos + 4)?;
        *pos += 4;
        Some(u32::from_le_bytes(s.try_into().ok()?))
    };
    let take_str = |pos: &mut usize| -> Option<&str> {
        let len = take_u32(pos)? as usize;
        let s = bytes.get(*pos..*pos + len)?;
        *pos += len;
        std::str::from_utf8(s).ok()
    };
    let mut by_krate: HashMap<&str, (&str, Vec<&str>)> = HashMap::with_capacity(count);
    for _ in 0..count {
        let krate = take_str(&mut pos)?;
        let path = take_str(&mut pos)?;
        let dep_n = take_u32(&mut pos)? as usize;
        let mut deps = Vec::with_capacity(dep_n);
        for _ in 0..dep_n {
            deps.push(take_str(&mut pos)?);
        }
        by_krate.insert(krate, (path, deps));
    }
    let mut needed: HashSet<String> = HashSet::new();
    for base in ["core", "alloc", "std", "proc_macro"] {
        needed.insert(base.to_string());
    }
    if root_is_test {
        needed.insert("test".to_string());
    }
    for name in direct_extern_crates(root_args) {
        needed.insert(name);
    }
    let mut local_dep_set: HashSet<&str> = HashSet::new();
    if let Ok(rec) = nanorust_export::Record::open(local_static) {
        collect_record_dep_krates(&rec, &mut local_dep_set);
    }
    for shard in local_shards {
        if let Ok(rec) = nanorust_export::Record::open(shard) {
            collect_record_dep_krates(&rec, &mut local_dep_set);
        }
    }
    for name in local_dep_set {
        needed.insert(name.to_string());
    }
    let mut queue: Vec<String> = needed.iter().cloned().collect();
    while let Some(krate) = queue.pop() {
        if let Some((_, deps)) = by_krate.get(krate.as_str()) {
            for &dep in deps {
                if needed.insert(dep.to_string()) {
                    queue.push(dep.to_string());
                }
            }
        }
    }
    let mut out = Vec::with_capacity(needed.len());
    for p in nrx_paths {
        let name = nrx_crate_prefix(p)?;
        if !by_krate.contains_key(name) {
            return None;
        }
        if needed.contains(name) {
            out.push(p.clone());
        }
    }
    Some(out)
}

fn read_u16_le(bytes: &[u8], off: usize) -> Option<u16> {
    Some(u16::from_le_bytes(bytes.get(off..off + 2)?.try_into().ok()?))
}

fn read_u32_le(bytes: &[u8], off: usize) -> Option<u32> {
    Some(u32::from_le_bytes(bytes.get(off..off + 4)?.try_into().ok()?))
}

fn read_u64_le(bytes: &[u8], off: usize) -> Option<u64> {
    Some(u64::from_le_bytes(bytes.get(off..off + 8)?.try_into().ok()?))
}

fn cstr_at(table: &[u8], off: usize) -> Option<&[u8]> {
    if off >= table.len() {
        return None;
    }
    let rest = &table[off..];
    let end = rest.iter().position(|&b| b == 0).unwrap_or(rest.len());
    Some(&rest[..end])
}

struct ElfSymInfo {
    symtab_off: usize,
    symtab_size: usize,
    symtab_entsize: usize,
    symtab_sh_info: usize,
    strtab_off: usize,
    strtab_size: usize,
    shoff: usize,
    shentsize: usize,
    shnum: usize,
    shstrtab_off: usize,
    shstrtab_size: usize,
}

fn parse_elf64_sym_info(obj: &[u8]) -> Option<ElfSymInfo> {
    if obj.len() < 64 || &obj[0..4] != b"\x7fELF" || obj[4] != 2 || obj[5] != 1 {
        return None;
    }
    let shoff = read_u64_le(obj, 40)? as usize;
    let shentsize = read_u16_le(obj, 58)? as usize;
    let shnum = read_u16_le(obj, 60)? as usize;
    let shstrndx = read_u16_le(obj, 62)? as usize;
    if shentsize < 64 || shnum == 0 || shoff.checked_add(shentsize.checked_mul(shnum)?)? > obj.len() {
        return None;
    }
    let shstr_hdr = shoff + shstrndx * shentsize;
    let shstrtab_off = read_u64_le(obj, shstr_hdr + 24)? as usize;
    let shstrtab_size = read_u64_le(obj, shstr_hdr + 32)? as usize;
    if shstrtab_off.checked_add(shstrtab_size)? > obj.len() {
        return None;
    }
    for i in 0..shnum {
        let hdr = shoff + i * shentsize;
        let sh_type = read_u32_le(obj, hdr + 4)?;
        if sh_type == 2 {
            let symtab_off = read_u64_le(obj, hdr + 24)? as usize;
            let symtab_size = read_u64_le(obj, hdr + 32)? as usize;
            let symtab_link = read_u32_le(obj, hdr + 40)? as usize;
            let symtab_sh_info = read_u32_le(obj, hdr + 44)? as usize;
            let symtab_entsize = read_u64_le(obj, hdr + 56)? as usize;
            if symtab_entsize < 24 || symtab_link >= shnum || symtab_off.checked_add(symtab_size)? > obj.len() {
                return None;
            }
            let str_hdr = shoff + symtab_link * shentsize;
            let strtab_off = read_u64_le(obj, str_hdr + 24)? as usize;
            let strtab_size = read_u64_le(obj, str_hdr + 32)? as usize;
            if strtab_off.checked_add(strtab_size)? > obj.len() {
                return None;
            }
            return Some(ElfSymInfo {
                symtab_off,
                symtab_size,
                symtab_entsize,
                symtab_sh_info,
                strtab_off,
                strtab_size,
                shoff,
                shentsize,
                shnum,
                shstrtab_off,
                shstrtab_size,
            });
        }
    }
    None
}

fn collect_elf64_defined_globals(obj: &[u8]) -> Option<Vec<Vec<u8>>> {
    let info = parse_elf64_sym_info(obj)?;
    let strtab = &obj[info.strtab_off..info.strtab_off + info.strtab_size];
    let count = info.symtab_size / info.symtab_entsize;
    let mut out = Vec::new();
    for idx in info.symtab_sh_info..count {
        let ent = info.symtab_off + idx * info.symtab_entsize;
        let st_name = read_u32_le(obj, ent)? as usize;
        let st_info = obj[ent + 4];
        let st_shndx = read_u16_le(obj, ent + 6)?;
        let bind = st_info >> 4;
        if (bind == 1 || bind == 2) && st_shndx != 0 && st_shndx < 0xff00 {
            let name = cstr_at(strtab, st_name)?;
            if !name.is_empty() {
                out.push(name.to_vec());
            }
        }
    }
    Some(out)
}

fn demote_elf64_symbols(obj: &mut [u8], targets: &HashSet<Vec<u8>>) -> Result<(usize, bool), String> {
    let info = parse_elf64_sym_info(obj).ok_or_else(|| "invalid elf64 object".to_string())?;
    let strtab = &obj[info.strtab_off..info.strtab_off + info.strtab_size];
    let shstrtab = &obj[info.shstrtab_off..info.shstrtab_off + info.shstrtab_size];
    let count = info.symtab_size / info.symtab_entsize;
    let mut to_demote: Vec<(usize, u16)> = Vec::new();
    let mut total_globals = 0usize;
    for idx in 0..count {
        let ent = info.symtab_off + idx * info.symtab_entsize;
        let st_name = read_u32_le(obj, ent).ok_or_else(|| "bad sym name".to_string())? as usize;
        let st_info = obj[ent + 4];
        let st_shndx = read_u16_le(obj, ent + 6).ok_or_else(|| "bad shndx".to_string())?;
        let bind = st_info >> 4;
        if st_shndx == 0 || st_shndx >= 0xff00 {
            continue;
        }
        let Some(name) = cstr_at(strtab, st_name) else {
            continue;
        };
        if idx >= info.symtab_sh_info && (bind == 1 || bind == 2) && !name.is_empty() {
            total_globals += 1;
        }
        if targets.contains(name) {
            if idx < info.symtab_sh_info || (bind != 1 && bind != 2) {
                return Err("target symbol is local in rlib object".to_string());
            }
            to_demote.push((idx, st_shndx));
        }
    }
    if to_demote.is_empty() {
        return Ok((0, false));
    }
    let replaced_sections: HashSet<u16> = to_demote.iter().map(|(_, sh)| *sh).collect();
    let mut section_sym_indices: HashSet<u32> = HashSet::new();
    for idx in 0..info.symtab_sh_info {
        let ent = info.symtab_off + idx * info.symtab_entsize;
        let st_info = obj[ent + 4];
        let st_shndx = read_u16_le(obj, ent + 6).unwrap_or(0);
        if (st_info & 0x0f) == 3 && replaced_sections.contains(&st_shndx) {
            section_sym_indices.insert(idx as u32);
        }
    }
    if !section_sym_indices.is_empty() {
        for i in 0..info.shnum {
            let hdr = info.shoff + i * info.shentsize;
            let sh_name = read_u32_le(obj, hdr).unwrap_or(0) as usize;
            let sh_type = read_u32_le(obj, hdr + 4).unwrap_or(0);
            if sh_type != 4 && sh_type != 9 {
                continue;
            }
            let target_sec = read_u32_le(obj, hdr + 44).unwrap_or(0) as u16;
            if replaced_sections.contains(&target_sec) {
                continue;
            }
            let sec_name = cstr_at(shstrtab, sh_name).unwrap_or(b"");
            if sec_name.starts_with(b".rela.debug")
                || sec_name.starts_with(b".rel.debug")
                || sec_name == b".rela.eh_frame"
                || sec_name == b".rel.eh_frame"
            {
                continue;
            }
            let rela_off = read_u64_le(obj, hdr + 24).unwrap_or(0) as usize;
            let rela_size = read_u64_le(obj, hdr + 32).unwrap_or(0) as usize;
            let rela_ent = read_u64_le(obj, hdr + 56).unwrap_or(0) as usize;
            if rela_ent < 16 || rela_off + rela_size > obj.len() {
                return Err("corrupt relocation section".to_string());
            }
            let nrel = rela_size / rela_ent;
            for r in 0..nrel {
                let r_info = read_u64_le(obj, rela_off + r * rela_ent + 8).unwrap_or(0);
                let sym = (r_info >> 32) as u32;
                if section_sym_indices.contains(&sym) {
                    return Err("section-relative relocation targets replaced function".to_string());
                }
            }
        }
    }
    let all_superseded = total_globals > 0 && to_demote.len() == total_globals;
    for (idx, _) in &to_demote {
        let ent = info.symtab_off + idx * info.symtab_entsize;
        obj[ent + 4] = 1u8 << 4;
        obj[ent + 5] = 0;
        obj[ent + 6..ent + 8].copy_from_slice(&0u16.to_le_bytes());
        obj[ent + 8..ent + 16].copy_from_slice(&0u64.to_le_bytes());
        obj[ent + 16..ent + 24].copy_from_slice(&0u64.to_le_bytes());
    }
    Ok((to_demote.len(), all_superseded))
}

fn format_ar_header(name_field: &[u8; 16], size: usize) -> [u8; 60] {
    let mut hdr = [b' '; 60];
    hdr[0..16].copy_from_slice(name_field);
    hdr[16..17].copy_from_slice(b"0");
    hdr[28..29].copy_from_slice(b"0");
    hdr[34..35].copy_from_slice(b"0");
    hdr[40..46].copy_from_slice(b"100644");
    let size_str = size.to_string();
    let sb = size_str.as_bytes();
    hdr[48..48 + sb.len().min(10)].copy_from_slice(&sb[..sb.len().min(10)]);
    hdr[58] = b'`';
    hdr[59] = b'\n';
    hdr
}

enum ArPayload<'a> {
    Borrowed(&'a [u8]),
    Owned(Vec<u8>),
}

impl<'a> ArPayload<'a> {
    fn as_slice(&self) -> &[u8] {
        match self {
            Self::Borrowed(s) => s,
            Self::Owned(v) => v.as_slice(),
        }
    }
}

fn parse_gnu_ar_symtab(symtab: &[u8], is_sym64: bool) -> Option<Vec<(&[u8], u64)>> {
    let word = if is_sym64 { 8usize } else { 4usize };
    if symtab.len() < word {
        return None;
    }
    let nsyms = if is_sym64 {
        u64::from_be_bytes(symtab[0..8].try_into().ok()?) as usize
    } else {
        u32::from_be_bytes(symtab[0..4].try_into().ok()?) as usize
    };
    let names_start = word.checked_add(nsyms.checked_mul(word)?)?;
    if names_start > symtab.len() {
        return None;
    }
    let mut out = Vec::with_capacity(nsyms);
    let mut name_pos = names_start;
    for i in 0..nsyms {
        let off_pos = word + i * word;
        let mem_off = if is_sym64 {
            u64::from_be_bytes(symtab[off_pos..off_pos + 8].try_into().ok()?)
        } else {
            u64::from(u32::from_be_bytes(symtab[off_pos..off_pos + 4].try_into().ok()?))
        };
        let rel_nul = symtab[name_pos..].iter().position(|&b| b == 0)?;
        let name = &symtab[name_pos..name_pos + rel_nul];
        name_pos += rel_nul + 1;
        out.push((name, mem_off));
    }
    Some(out)
}

struct MappedArchive {
    ptr: *mut std::ffi::c_void,
    len: usize,
}

impl MappedArchive {
    fn open(file: &fs::File) -> Result<Self, String> {
        use std::os::unix::io::AsRawFd;
        let len = file.metadata().map_err(|e| format!("stat archive: {e}"))?.len() as usize;
        if len == 0 {
            return Err("empty archive".to_string());
        }
        const PROT_READ: i32 = 1;
        const MAP_PRIVATE: i32 = 2;
        const MAP_FAILED: *mut std::ffi::c_void = !0usize as *mut std::ffi::c_void;
        unsafe extern "C" {
            fn mmap(addr: *mut std::ffi::c_void, length: usize, prot: i32, flags: i32, fd: i32, offset: i64) -> *mut std::ffi::c_void;
        }
        let ptr = unsafe { mmap(std::ptr::null_mut(), len, PROT_READ, MAP_PRIVATE, file.as_raw_fd(), 0) };
        if ptr == MAP_FAILED {
            return Err("mmap archive failed".to_string());
        }
        Ok(Self { ptr, len })
    }

    fn as_slice(&self) -> &[u8] {
        unsafe { std::slice::from_raw_parts(self.ptr as *const u8, self.len) }
    }
}

impl Drop for MappedArchive {
    fn drop(&mut self) {
        unsafe extern "C" {
            fn munmap(addr: *mut std::ffi::c_void, length: usize) -> i32;
        }
        unsafe {
            let _ = munmap(self.ptr, self.len);
        }
    }
}

#[cfg(target_os = "linux")]
fn copy_range_to_file(src: &fs::File, src_bytes: &[u8], start: usize, len: usize, dst: &mut fs::File) -> Result<(), String> {
    use std::io::Write;
    use std::os::unix::io::AsRawFd;
    unsafe extern "C" {
        fn copy_file_range(fd_in: i32, off_in: *mut i64, fd_out: i32, off_out: *mut i64, len: usize, flags: u32) -> isize;
    }
    let mut off_in = start as i64;
    let mut remaining = len;
    while remaining > 0 {
        let copied = unsafe { copy_file_range(src.as_raw_fd(), &mut off_in, dst.as_raw_fd(), std::ptr::null_mut(), remaining, 0) };
        if copied > 0 {
            remaining -= copied as usize;
            continue;
        }
        if copied == 0 {
            return Err("unexpected eof in copy_file_range".to_string());
        }
        let err = std::io::Error::last_os_error();
        if err.kind() == std::io::ErrorKind::Interrupted {
            continue;
        }
        let fallback_start = off_in as usize;
        dst.write_all(&src_bytes[fallback_start..fallback_start + remaining])
            .map_err(|e| format!("write archive fallback: {e}"))?;
        return Ok(());
    }
    Ok(())
}

#[cfg(not(target_os = "linux"))]
fn copy_range_to_file(_src: &fs::File, src_bytes: &[u8], start: usize, len: usize, dst: &mut fs::File) -> Result<(), String> {
    use std::io::Write;
    dst.write_all(&src_bytes[start..start + len])
        .map_err(|e| format!("write archive range: {e}"))
}

fn patch_archive_to_temp(delta_obj: &[u8], archive_path: &Path) -> Result<(PathBuf, usize, usize), String> {
    use std::io::Write;
    use std::os::unix::fs::PermissionsExt;
    let delta_syms_vec = collect_elf64_defined_globals(delta_obj).ok_or_else(|| "delta elf64 parse failed".to_string())?;
    if delta_syms_vec.is_empty() {
        return Err("delta has no global defined symbols".to_string());
    }
    let delta_syms: HashSet<Vec<u8>> = delta_syms_vec.iter().cloned().collect();
    let delta_sym_refs: HashSet<&[u8]> = delta_syms_vec.iter().map(Vec::as_slice).collect();
    let src_file = fs::File::open(archive_path).map_err(|e| format!("open archive {}: {e}", archive_path.display()))?;
    let mapped = MappedArchive::open(&src_file)?;
    let rlib_bytes = mapped.as_slice();
    if rlib_bytes.len() < 8 || &rlib_bytes[..8] != b"!<arch>\n" {
        return Err("not a GNU ar archive".to_string());
    }
    struct ArMember<'a> {
        raw_name: [u8; 16],
        resolved_name: String,
        old_off: u64,
        orig_span: Option<(usize, usize)>,
        data: ArPayload<'a>,
    }
    let mut long_names: &[u8] = &[];
    let mut gnu_symtab: Option<(&[u8], bool)> = None;
    let mut raw_members: Vec<([u8; 16], u64, usize, &[u8])> = Vec::new();
    let mut pos = 8usize;
    while pos + 60 <= rlib_bytes.len() {
        let hdr = &rlib_bytes[pos..pos + 60];
        if hdr[58] != b'`' || hdr[59] != b'\n' {
            return Err("corrupt ar member header".to_string());
        }
        let size_str = std::str::from_utf8(&hdr[48..58]).map_err(|_| "bad ar size".to_string())?.trim();
        let size = size_str.parse::<usize>().map_err(|_| "bad ar size parse".to_string())?;
        let data_start = pos + 60;
        let data_end = data_start.checked_add(size).ok_or_else(|| "ar size overflow".to_string())?;
        if data_end > rlib_bytes.len() {
            return Err("truncated ar member".to_string());
        }
        let total_span = 60 + size + (size & 1);
        let mut raw_name = [b' '; 16];
        raw_name.copy_from_slice(&hdr[0..16]);
        let trimmed = std::str::from_utf8(&raw_name).unwrap_or("").trim_end();
        if trimmed == "/" {
            gnu_symtab = Some((&rlib_bytes[data_start..data_end], false));
        } else if trimmed == "/SYM64/" {
            gnu_symtab = Some((&rlib_bytes[data_start..data_end], true));
        } else if trimmed == "__.SYMDEF" || trimmed == "__.SYMDEF SORTED" {
            gnu_symtab = None;
        } else if trimmed.len() == 2 && trimmed.bytes().all(|b| b == b'/') {
            long_names = &rlib_bytes[data_start..data_end];
        } else {
            let can_splice = pos + total_span <= rlib_bytes.len();
            raw_members.push((
                raw_name,
                pos as u64,
                if can_splice { total_span } else { 0 },
                &rlib_bytes[data_start..data_end],
            ));
        }
        pos = data_end + (size & 1);
    }

    let parsed_symtab = gnu_symtab.and_then(|(tab, sym64)| parse_gnu_ar_symtab(tab, sym64));
    let mut target_offsets: BTreeSet<u64> = BTreeSet::new();
    if let Some(entries) = &parsed_symtab {
        for &(name, mem_off) in entries {
            if delta_sym_refs.contains(name) {
                target_offsets.insert(mem_off);
            }
        }
    }
    let use_symtab_fast = parsed_symtab.is_some() && !target_offsets.is_empty();

    let mut members: Vec<ArMember<'_>> = Vec::with_capacity(raw_members.len() + 1);
    let mut replaced_count = 0usize;
    let mut max_delta_id = 0u32;
    for (raw_name, old_off, total_span, data) in raw_members {
        let trimmed = std::str::from_utf8(&raw_name).unwrap_or("").trim_end();
        let resolved_name = if let Some(rest) = trimmed.strip_prefix('/') {
            let off = rest.parse::<usize>().map_err(|_| "bad long name offset".to_string())?;
            let tail = long_names.get(off..).ok_or_else(|| "long name oob".to_string())?;
            let end = tail.iter().position(|&b| b == b'/' || b == b'\n').unwrap_or(tail.len());
            String::from_utf8_lossy(&tail[..end]).into_owned()
        } else {
            trimmed.trim_end_matches('/').to_string()
        };
        if let Some(id_str) = resolved_name.strip_prefix("nr_d").and_then(|s| s.strip_suffix(".o"))
            && let Ok(id) = id_str.parse::<u32>()
        {
            max_delta_id = max_delta_id.max(id + 1);
        }
        let should_inspect = if use_symtab_fast {
            target_offsets.contains(&old_off)
        } else {
            resolved_name.ends_with(".o")
        };
        let (payload, orig_span) = if should_inspect {
            let mut owned = data.to_vec();
            let (demoted, superseded) = demote_elf64_symbols(&mut owned, &delta_syms)?;
            replaced_count += demoted;
            if superseded && resolved_name.starts_with("nr_d") {
                continue;
            }
            if demoted > 0 {
                (ArPayload::Owned(owned), None)
            } else {
                (
                    ArPayload::Borrowed(data),
                    (total_span > 0).then_some((old_off as usize, total_span)),
                )
            }
        } else {
            (
                ArPayload::Borrowed(data),
                (total_span > 0).then_some((old_off as usize, total_span)),
            )
        };
        members.push(ArMember {
            raw_name,
            resolved_name,
            old_off,
            orig_span,
            data: payload,
        });
    }
    if replaced_count == 0 {
        return Err("no matching global symbol in archive".to_string());
    }
    let delta_name = format!("nr_d{max_delta_id}.o/");
    let mut delta_raw = [b' '; 16];
    let nb = delta_name.as_bytes();
    delta_raw[..nb.len().min(16)].copy_from_slice(&nb[..nb.len().min(16)]);
    let delta_member_idx = members.len();
    members.push(ArMember {
        raw_name: delta_raw,
        resolved_name: delta_name.trim_end_matches('/').to_string(),
        old_off: u64::MAX,
        orig_span: None,
        data: ArPayload::Borrowed(delta_obj),
    });

    let mut fast_syms: Vec<(&[u8], usize)> = Vec::new();
    let mut slow_syms: Vec<(Vec<u8>, usize)> = Vec::new();
    if use_symtab_fast {
        let old_entries = parsed_symtab.as_ref().unwrap();
        let orig_members = &members[..delta_member_idx];
        fast_syms.reserve(old_entries.len() + delta_syms_vec.len());
        for &(name, old_off) in old_entries {
            if delta_sym_refs.contains(name) {
                continue;
            }
            if let Ok(new_idx) = orig_members.binary_search_by_key(&old_off, |m| m.old_off) {
                fast_syms.push((name, new_idx));
            }
        }
        for sym in &delta_syms_vec {
            fast_syms.push((sym.as_slice(), delta_member_idx));
        }
    } else {
        for (m_idx, member) in members.iter().enumerate() {
            if member.resolved_name.ends_with(".o")
                && let Some(syms) = collect_elf64_defined_globals(member.data.as_slice())
            {
                for s in syms {
                    slow_syms.push((s, m_idx));
                }
            }
        }
    }

    let (sym_count, sym_strings_len) = if use_symtab_fast {
        let slen: usize = fast_syms.iter().map(|(s, _)| s.len() + 1).sum();
        (fast_syms.len(), slen)
    } else {
        let slen: usize = slow_syms.iter().map(|(s, _)| s.len() + 1).sum();
        (slow_syms.len(), slen)
    };
    let symtab_payload_len = 4 + sym_count * 4 + sym_strings_len;
    let symtab_padded = symtab_payload_len + (symtab_payload_len & 1);
    let long_section_len = if long_names.is_empty() {
        0
    } else {
        60 + long_names.len() + (long_names.len() & 1)
    };
    let mut member_offsets: Vec<u32> = Vec::with_capacity(members.len());
    let mut cursor: usize = 8 + 60 + symtab_padded + long_section_len;
    for member in &members {
        let len = member.data.as_slice().len();
        if cursor > u32::MAX as usize {
            return Err("archive exceeds 4GiB".to_string());
        }
        member_offsets.push(cursor as u32);
        cursor += 60 + len + (len & 1);
    }
    assert_eq!(member_offsets.len(), members.len());

    let mut header_buf = Vec::with_capacity(8 + 60 + symtab_padded + long_section_len);
    header_buf.extend_from_slice(b"!<arch>\n");
    let mut slash = [b' '; 16];
    slash[0] = b'/';
    header_buf.extend_from_slice(&format_ar_header(&slash, symtab_payload_len));
    header_buf.extend_from_slice(&(sym_count as u32).to_be_bytes());
    if use_symtab_fast {
        for &(_, m_idx) in &fast_syms {
            header_buf.extend_from_slice(&member_offsets[m_idx].to_be_bytes());
        }
        for &(name, _) in &fast_syms {
            header_buf.extend_from_slice(name);
            header_buf.push(0);
        }
    } else {
        for &(_, m_idx) in &slow_syms {
            header_buf.extend_from_slice(&member_offsets[m_idx].to_be_bytes());
        }
        for (name, _) in &slow_syms {
            header_buf.extend_from_slice(name);
            header_buf.push(0);
        }
    }
    if symtab_payload_len & 1 == 1 {
        header_buf.push(b'\n');
    }
    if !long_names.is_empty() {
        let mut dslash = [b' '; 16];
        dslash[0] = b'/';
        dslash[1] = b'/';
        header_buf.extend_from_slice(&format_ar_header(&dslash, long_names.len()));
        header_buf.extend_from_slice(long_names);
        if long_names.len() & 1 == 1 {
            header_buf.push(b'\n');
        }
    }

    let Some(parent) = archive_path.parent() else {
        return Err(format!("archive has no parent: {}", archive_path.display()));
    };
    let tmp_path = parent.join(crate::store::temporary_name("nr-arch"));
    let write_res = (|| -> Result<(), String> {
        let mut dst = fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&tmp_path)
            .map_err(|e| format!("create temp archive: {e}"))?;
        let mut written = 0usize;
        dst.write_all(&header_buf).map_err(|e| format!("write archive header: {e}"))?;
        written += header_buf.len();

        let mut i = 0usize;
        while i < members.len() {
            if let Some((run_start, first_len)) = members[i].orig_span {
                let mut run_len = first_len;
                let mut j = i + 1;
                while j < members.len() {
                    if let Some((next_start, next_len)) = members[j].orig_span
                        && next_start == run_start + run_len
                    {
                        run_len += next_len;
                        j += 1;
                    } else {
                        break;
                    }
                }
                copy_range_to_file(&src_file, rlib_bytes, run_start, run_len, &mut dst)?;
                written += run_len;
                i = j;
            } else {
                let slice = members[i].data.as_slice();
                let hdr = format_ar_header(&members[i].raw_name, slice.len());
                dst.write_all(&hdr).map_err(|e| format!("write member hdr: {e}"))?;
                dst.write_all(slice).map_err(|e| format!("write member data: {e}"))?;
                written += 60 + slice.len();
                if slice.len() & 1 == 1 {
                    dst.write_all(b"\n").map_err(|e| format!("write member pad: {e}"))?;
                    written += 1;
                }
                i += 1;
            }
        }
        assert_eq!(written, cursor);
        fs::set_permissions(&tmp_path, fs::Permissions::from_mode(0o644)).map_err(|e| format!("chmod temp archive: {e}"))?;
        Ok(())
    })();
    if let Err(e) = write_res {
        let _ = fs::remove_file(&tmp_path);
        return Err(e);
    }
    Ok((tmp_path, replaced_count, delta_obj.len()))
}

fn patch_archive_targets(delta_obj: &[u8], targets: &[(PathBuf, Vec<PathBuf>)]) -> Result<(usize, usize, Vec<PathBuf>), String> {
    assert!(!targets.is_empty());
    let workers = std::thread::available_parallelism()
        .map_or(1, |c| c.get())
        .min(8)
        .min(targets.len());
    let prepared: Vec<Result<(PathBuf, usize, usize), String>> = if workers <= 1 || targets.len() <= 1 {
        targets.iter().map(|(path, _)| patch_archive_to_temp(delta_obj, path)).collect()
    } else {
        let chunk = targets.len().div_ceil(workers);
        std::thread::scope(|scope| {
            let handles: Vec<_> = targets
                .chunks(chunk)
                .map(|slice| {
                    scope.spawn(move || {
                        slice
                            .iter()
                            .map(|(path, _)| patch_archive_to_temp(delta_obj, path))
                            .collect::<Vec<_>>()
                    })
                })
                .collect();
            let mut out = Vec::with_capacity(targets.len());
            for h in handles {
                match h.join() {
                    Ok(part) => out.extend(part),
                    Err(_) => out.push(Err("archive patch thread panicked".to_string())),
                }
            }
            out
        })
    };
    let mut ready: Vec<(PathBuf, usize, usize)> = Vec::with_capacity(targets.len());
    let mut first_err: Option<String> = None;
    for res in prepared {
        match res {
            Ok(item) => ready.push(item),
            Err(e) => {
                if first_err.is_none() {
                    first_err = Some(e);
                }
            }
        }
    }
    if let Some(err) = first_err {
        for (tmp, _, _) in ready {
            let _ = fs::remove_file(&tmp);
        }
        return Err(err);
    }
    let mut total_syms = 0usize;
    let mut total_bytes = 0usize;
    let mut patched_paths: Vec<PathBuf> = Vec::with_capacity(targets.len() * 2);
    for ((path, uplifts), (tmp, syms, bytes)) in targets.iter().zip(ready) {
        if let Err(e) = fs::rename(&tmp, path) {
            let _ = fs::remove_file(&tmp);
            return Err(format!("rename archive {}: {e}", path.display()));
        }
        patched_paths.push(path.clone());
        for dst in uplifts {
            relink_uplift(path, dst)?;
            patched_paths.push(dst.clone());
        }
        total_syms += syms;
        total_bytes += bytes;
    }
    Ok((total_syms, total_bytes, patched_paths))
}

pub fn dry_run(session: &Path, export_dir: &Path, root_file: &str, changed: &[String], overflow_checks: bool) -> Result<DryRun, String> {
    if !std::env::var("NANORUST_FASTPATH_DRY_RUN").is_ok_and(|value| value == "1") {
        return Ok(DryRun {
            accepted: 0,
            refused: 0,
            changed: 0,
            changed_refused: Vec::new(),
            millis: 0,
        });
    }
    let start = Instant::now();
    let local = map_file(&session.join(SESSION_RECORD)).ok_or_else(|| "session record unreadable".to_string())?;
    let mut deps = map_shards(session);
    if let Ok(entries) = fs::read_dir(export_dir) {
        let mut paths: Vec<PathBuf> = entries
            .flatten()
            .map(|e| e.path())
            .filter(|p| p.extension().and_then(|ext| ext.to_str()) == Some("nrx"))
            .collect();
        paths.sort();
        for path in paths {
            if let Some(bytes) = map_file(&path) {
                deps.push(bytes);
            }
        }
    }
    let table = crate_table::build(root_file, Edition::E2024, "", &mut DiskSources).map_err(|e| format!("{e:?}"))?;
    let only = resolve_changed_keys(&table, changed);
    let mut cfg: Vec<(String, Option<String>)> = vec![("unix".to_string(), None)];
    if overflow_checks {
        cfg.push(("debug_assertions".to_string(), None));
    }
    let target = Target {
        record: local,
        deps,
        panic_symbols: panics(session),
        cfg: Some(cfg),
        overflow_checks,
    };
    let result =
        compile_bodies(&table, &mut DiskSources, target, if only.is_empty() { None } else { Some(&only) }).map_err(|e| format!("{e:?}"))?;
    let changed_refused: Vec<String> = result.refused.iter().map(|r| format!("{}: {:?}", r.0, r.1)).collect();
    Ok(DryRun {
        accepted: result.bodies.len(),
        refused: result.refused.len(),
        changed: only.len(),
        changed_refused,
        millis: start.elapsed().as_millis(),
    })
}
